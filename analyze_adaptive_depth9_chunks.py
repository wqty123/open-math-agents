#!/usr/bin/env python3
"""Analyze contiguous depth9 type0-subtree chunk packing.

Uses discovery-order depth9 nodes. Edge weights are child-assigned, so the edge
entering a depth9 root belongs to that root's subtree. This leaves exactly the
shallow child-depth<=8 edge prefix outside the depth9 forest.
"""
import struct
import numpy as np

raw = np.fromfile('/tmp/sicm0001_edges.bin', dtype='<u4').reshape(-1, 6)
t0 = ((raw[:, 2] >> 16) & 255) == 0
NS = 7256376
par = np.zeros(NS, dtype=np.int32)
par[raw[t0, 1].astype(np.int32)] = raw[t0, 0].astype(np.int32)
dep = np.zeros(NS, dtype=np.uint8)
for i in range(1, NS):
    dep[i] = dep[par[i]] + 1

order = np.fromfile('/tmp/sicm0001_order.bin', dtype='<u4')
cat_target = np.zeros(NS, dtype=bool)
with open('/tmp/target_rows_sicm0001.bin', 'rb') as f:
    while True:
        h = f.read(10)
        if len(h) < 10:
            break
        gi, _no, k, _res = struct.unpack('<IIBB', h)
        f.seek(2 * k, 1)
        cat_target[gi] = 1
is_target = cat_target[order]

in_edges = np.bincount(raw[:, 1], minlength=NS).astype(np.int64)
# Treat every nonzero type as a reference edge.  Some expanded-format variants
# use type 2 for nonidentity-permutation references instead of folding this into type 1.
in_refs = np.bincount(raw[((raw[:, 2] >> 16) & 255) != 0, 1], minlength=NS).astype(np.int64)
wt = is_target.astype(np.int64)
we = in_edges.copy()
wr = in_refs.copy()
for i in range(NS - 1, 0, -1):
    p = par[i]
    wt[p] += wt[i]
    we[p] += we[i]
    wr[p] += wr[i]

d9 = np.nonzero(dep == 9)[0]
print('depth9 nodes', len(d9))
print('target sum/max', int(wt[d9].sum()), int(wt[d9].max()))
print('child-edge sum/max', int(we[d9].sum()), int(we[d9].max()))
print('child-ref sum/max', int(wr[d9].sum()), int(wr[d9].max()))
print('shallow targets depth<9', int(is_target[dep < 9].sum()))
print('shallow edges child-depth<=8', int(in_edges[dep <= 8].sum()))

def greedy(vals, width):
    cur = 0
    chunks = []
    for x0 in vals:
        x = int(x0)
        if cur + x > width:
            chunks.append(cur)
            cur = 0
        cur += x
    chunks.append(cur)
    return chunks

for width in (4096, 8192):
    for name, arr in [('target', wt), ('childEdges', we), ('childRefs', wr), ('target+childRefs', wt + wr)]:
        chunks = greedy(arr[d9], width)
        total = sum(chunks)
        print('greedy', name, 'W', width, 'bins', len(chunks), 'util', total/(len(chunks)*width),
              'mean', total/len(chunks), 'p50', float(np.quantile(chunks, .5)), 'max', max(chunks),
              'over', sum(x > width for x in chunks))
    combined = []
    ct = ce = 0
    for t0, e0 in zip(wt[d9], we[d9]):
        t, e = int(t0), int(e0)
        if ct + t > width or ce + e > width:
            combined.append((ct, ce))
            ct = ce = 0
        ct += t
        ce += e
    combined.append((ct, ce))
    ts = sum(x[0] for x in combined)
    es = sum(x[1] for x in combined)
    print('greedy combined target+childEdges W', width, 'bins', len(combined),
          'targetutil', ts/(len(combined)*width), 'edgeutil', es/(len(combined)*width),
          'meanT', ts/len(combined), 'meanE', es/len(combined),
          'maxT', max(x[0] for x in combined), 'maxE', max(x[1] for x in combined))
