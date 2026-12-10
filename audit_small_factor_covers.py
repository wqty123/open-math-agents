from itertools import combinations

def decg6(s):
    s = s.strip()
    n = ord(s[0]) - 63
    bits = []
    for c in s[1:]:
        v = ord(c) - 63
        bits.extend((v >> (5 - i)) & 1 for i in range(6))
    a = [0] * n
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                a[i] |= 1 << j
                a[j] |= 1 << i
            k += 1
    return a

def connected(a):
    n = len(a)
    seen = 1
    stack = [0]
    while stack:
        x = stack.pop()
        bits = a[x] & ~seen
        while bits:
            y = (bits & -bits).bit_length() - 1
            if not (seen >> y) & 1:
                seen |= 1 << y
                stack.append(y)
            bits &= bits - 1
    return seen == (1 << n) - 1

def pm_mask(a, rem):
    if not rem:
        return True
    x = (rem & -rem).bit_length() - 1
    rr = rem & ~(1 << x)
    bits = a[x] & rr
    while bits:
        y = (bits & -bits).bit_length() - 1
        if pm_mask(a, rr & ~(1 << y)):
            return True
        bits &= bits - 1
    return False

def induced(a, keep):
    inds = [u for u in range(len(a)) if (keep >> u) & 1]
    pos = {u: i for i, u in enumerate(inds)}
    aa = [0] * len(inds)
    for i, u in enumerate(inds):
        for j, v in enumerate(inds):
            if (a[u] >> v) & 1:
                aa[i] |= 1 << j
    return aa

def triangle_plus_pm(a):
    n = len(a)
    for x, y, z in combinations(range(n), 3):
        if ((a[x] >> y) & 1) and ((a[x] >> z) & 1) and ((a[y] >> z) & 1):
            rem = ((1 << n) - 1) & ~(1 << x) & ~(1 << y) & ~(1 << z)
            if pm_mask(induced(a, rem), (1 << (n - 3)) - 1):
                return True
    return False

def audit(path):
    rows = connected_count = pm_hits = tri_hits = total = 0
    for line in open(path):
        a = decg6(line)
        n = len(a)
        rows += 1
        connected_count += connected(a)
        total += n
        for v in range(n):
            aa = induced(a, ((1 << n) - 1) & ~(1 << v))
            if pm_mask(aa, (1 << (n - 1)) - 1):
                pm_hits += 1
            if triangle_plus_pm(aa):
                tri_hits += 1
    return rows, connected_count, pm_hits, tri_hits, total

if __name__ == '__main__':
    for path in [
        '/tmp/r2h2handoff/g9_exactcrit4_complements.graph6',
        '/tmp/r2h2handoff/g10_exactcrit5_complements.graph6',
    ]:
        print(path, audit(path))
