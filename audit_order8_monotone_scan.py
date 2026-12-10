# Independent audit of monotone-pruned exact-cover scan for H=C5+3K1 / G=K3 join C5.
from itertools import combinations
from collections import Counter

n = 8
h = [0] * n
for i in range(5):
    h[i] |= 1 << ((i + 1) % 5)
    h[(i + 1) % 5] |= 1 << i

g = [0] * n
for i in range(n):
    for j in range(i + 1, n):
        if not (h[i] >> j) & 1:
            g[i] |= 1 << j
            g[j] |= 1 << i

edges = [(i, j) for i in range(n) for j in range(i + 1, n) if (g[i] >> j) & 1]
eid = {e: k for k, e in enumerate(edges)}
full = (1 << len(edges)) - 1
cliques = []
by = [[] for _ in edges]
for r in range(2, 6):
    for c in combinations(range(n), r):
        if all((g[a] >> b) & 1 for a, b in combinations(c, 2)):
            em = 0
            for a, b in combinations(c, 2):
                em |= 1 << eid[(min(a, b), max(a, b))]
            ci = len(cliques)
            cliques.append((c, em))
            x = em
            while x:
                b = x & -x
                by[b.bit_length() - 1].append(ci)
                x -= b

def cost_size(s):
    return s * (s - 1) // 2 - 1

def lower_cost(deg):
    return sum(cost_size(max(3, x)) for x in deg)

covers = []
nodes = 0
pruned = 0

def rec(cov, path, deg):
    global nodes, pruned
    nodes += 1
    if lower_cost(deg) > 23:
        pruned += 1
        return
    if cov == full:
        covers.append((tuple(path), tuple(deg)))
        return
    rem = (~cov) & full
    avbest = None
    while rem:
        k = (rem & -rem).bit_length() - 1
        rem &= rem - 1
        av = []
        for ci in by[k]:
            c, em = cliques[ci]
            if not (em & cov) and all(deg[x] < 5 for x in c):
                av.append(ci)
        if not av:
            return
        if avbest is None or len(av) < len(avbest):
            avbest = av
    for ci in avbest:
        c, em = cliques[ci]
        for x in c:
            deg[x] += 1
        rec(cov | em, path + [ci], deg)
        for x in c:
            deg[x] -= 1

rec(0, [], [0] * n)
stats = Counter()
for path, deg in covers:
    lc = lower_cost(deg)
    ls = len(path) + sum(max(0, 3 - x) for x in deg)
    stats[(lc, ls)] += 1

print('edges', len(edges), 'nodes', nodes, 'pruned', pruned, 'covers', len(covers))
print('lcost/lsup stats', sorted(stats.items()))
print('lcost dist', sorted(Counter(k[0] for k, v in stats.items() for _ in range(v)).items()))
