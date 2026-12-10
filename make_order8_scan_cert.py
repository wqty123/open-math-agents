import struct
from itertools import combinations

MAGIC = b'O8T1'
STATUS_DEAD = 0
STATUS_PRUNED = 1
STATUS_LEAF = 2
STATUS_BRANCH = 3

def build_graph():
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
    return n, g, edges

def cost_size(s):
    return s * (s - 1) // 2 - 1

def lower_cost(deg):
    return sum(cost_size(max(3, x)) for x in deg)

def setup():
    n, g, edges = build_graph()
    eid = {e: k for k, e in enumerate(edges)}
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
    return n, edges, cliques, by

def scan_tree():
    n, edges, cliques, by = setup()
    full = (1 << len(edges)) - 1

    def options_for(cov, deg):
        rem = (~cov) & full
        avbest = None
        bestedge = None
        while rem:
            k = (rem & -rem).bit_length() - 1
            rem &= rem - 1
            av = []
            for ci in by[k]:
                c, em = cliques[ci]
                if not (em & cov) and all(deg[x] < 5 for x in c):
                    av.append(ci)
            if not av:
                return k, []
            if avbest is None or len(av) < len(avbest):
                bestedge = k
                avbest = av
        return bestedge, avbest

    def rec(cov, deg):
        if lower_cost(deg) > 23:
            return (cov, tuple(deg), STATUS_PRUNED, 255, [], [])
        if cov == full:
            return (cov, tuple(deg), STATUS_LEAF, 255, [], [])
        edge, opts = options_for(cov, deg)
        if not opts:
            return (cov, tuple(deg), STATUS_DEAD, edge if edge is not None else 255, [], [])
        children = []
        for ci in opts:
            c, em = cliques[ci]
            nd = list(deg)
            for x in c:
                nd[x] += 1
            children.append(rec(cov | em, tuple(nd)))
        return (cov, tuple(deg), STATUS_BRANCH, edge, tuple(opts), children)

    return rec(0, tuple([0] * n)), (n, edges, cliques)

def flatten(root):
    out = []
    def walk(node):
        cov, deg, status, edge, opts, children = node
        out.append((cov, deg, status, edge, opts))
        for ch in children:
            walk(ch)
    walk(root)
    return out

def write(path):
    root, (n, edges, cliques) = scan_tree()
    nodes = flatten(root)
    leaves = sum(1 for x in nodes if x[2] == STATUS_LEAF)
    chunks = []
    chunks.append(MAGIC)
    chunks.append(struct.pack('<BBHII', n, len(edges), len(cliques), len(nodes), leaves))
    for c, em in cliques:
        chunks.append(struct.pack('<B', len(c)))
        chunks.append(bytes(c))
        chunks.append(struct.pack('<I', em))
    for cov, deg, status, edge, opts in nodes:
        chunks.append(struct.pack('<I8sBBB', cov, bytes(deg), status, edge, len(opts)))
        for ci in opts:
            chunks.append(struct.pack('<H', ci))
    data = b''.join(chunks)
    open(path, 'wb').write(data)
    print('nodes', len(nodes), 'leaves', leaves, 'cliques', len(cliques), 'bytes', len(data))

if __name__ == '__main__':
    write('/tmp/r2h2handoff/order8_scan_cert.bin')
