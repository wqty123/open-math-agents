import struct
from itertools import combinations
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

class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0
    def take(self, n):
        z = self.data[self.pos:self.pos+n]
        if len(z) != n:
            raise ValueError('truncated')
        self.pos += n
        return z
    def u8(self): return self.take(1)[0]
    def u16(self): return struct.unpack('<H', self.take(2))[0]
    def u32(self): return struct.unpack('<I', self.take(4))[0]

def verify(path):
    r = Reader(open(path, 'rb').read())
    if r.take(4) != b'O8T1':
        raise ValueError('bad magic')
    n = r.u8(); ne = r.u8(); nc = r.u16(); declared_nodes = r.u32(); declared_leaves = r.u32()
    if n != 8:
        raise ValueError('unexpected n')
    n0, g, edges = build_graph()
    if len(edges) != ne:
        raise ValueError('edge count mismatch')
    eid = {e: k for k, e in enumerate(edges)}
    cliques = []
    for _ in range(nc):
        sz = r.u8()
        c = tuple(r.take(sz))
        em = r.u32()
        if len(set(c)) != sz or any(x >= n for x in c):
            raise ValueError('bad clique vertices')
        if not all((g[a] >> b) & 1 for a, b in combinations(c, 2)):
            raise ValueError('nonclique')
        em2 = 0
        for a, b in combinations(c, 2):
            em2 |= 1 << eid[(min(a, b), max(a, b))]
        if em != em2:
            raise ValueError('bad clique edgemask')
        cliques.append((c, em))
    # require canonical clique ordering/uniqueness, so options are deterministic
    expected = []
    for rr in range(2, 6):
        for c in combinations(range(n), rr):
            if all((g[a] >> b) & 1 for a, b in combinations(c, 2)):
                expected.append(c)
    if [c for c, em in cliques] != expected:
        raise ValueError('clique list is not the canonical complete size2..5 list')
    by = [[] for _ in edges]
    for ci, (c, em) in enumerate(cliques):
        x = em
        while x:
            b = x & -x
            by[b.bit_length() - 1].append(ci)
            x -= b
    full = (1 << ne) - 1

    def options_for(cov, deg):
        rem = (~cov) & full
        avbest = None
        bestedge = None
        dead_edge = None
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

    stats = {'nodes': 0, 'leaves': 0, 'pruned': 0, 'dead': 0, 'branch': 0, 'leaf_stats': {}}

    def parse_node(exp_cov, exp_deg, depth):
        cov = r.u32()
        deg = tuple(r.take(8))
        status = r.u8()
        edge = r.u8()
        nopts = r.u8()
        opts = tuple(r.u16() for _ in range(nopts))
        stats['nodes'] += 1
        if cov != exp_cov or deg != exp_deg:
            raise ValueError('node state mismatch')
        if lower_cost(deg) > 23:
            if status != STATUS_PRUNED or opts:
                raise ValueError('bad pruned node')
            stats['pruned'] += 1
            return
        if cov == full:
            if status != STATUS_LEAF or opts:
                raise ValueError('bad leaf')
            lc = lower_cost(deg)
            ls = depth + sum(max(0, 3 - x) for x in deg)
            stats['leaf_stats'][(lc, ls)] = stats['leaf_stats'].get((lc, ls), 0) + 1
            stats['leaves'] += 1
            return
        k, av = options_for(cov, deg)
        if not av:
            if status != STATUS_DEAD or opts or edge != k:
                raise ValueError('bad dead node')
            stats['dead'] += 1
            return
        if status != STATUS_BRANCH or edge != k or tuple(av) != opts:
            raise ValueError('branch options mismatch')
        stats['branch'] += 1
        for ci in opts:
            c, em = cliques[ci]
            nd = list(deg)
            for x in c:
                nd[x] += 1
            parse_node(cov | em, tuple(nd), depth + 1)

    parse_node(0, tuple([0] * n), 0)
    if r.pos != len(r.data):
        raise ValueError('trailing bytes')
    if stats['nodes'] != declared_nodes or stats['leaves'] != declared_leaves:
        raise ValueError('header count mismatch')
    print('verified', stats)

if __name__ == '__main__':
    verify('/tmp/r2h2handoff/order8_scan_cert.bin')
