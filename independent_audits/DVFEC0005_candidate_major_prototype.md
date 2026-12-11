# DVFEC0005 candidate-major prototype

Status: experimental format prototype, generated and independently replay-validated.  It is not yet
the preferred certificate format; its value depends on whether candidate-major ordering materially
reduces kernel bit-sliced control-flow cost.

## Result

```
magic                    DVFC0005
states incl empty root   7,256,376
edges                   12,666,227
definition edges         7,256,375
identity references      1,604,216
nonidentity references   3,805,636
scanning states          1,147,086
candidate scans        398,250,710
legal candidates        85,550,529
raw bytes               55,535,299
raw sha256 0401c2c38066dfc37f73906f9157ed87609914210f7e1ea23b36d29d6b54fe03
xz -1 bytes             22,936,428
xz sha256 933494d50bbf52c83d673d30e657937ae2ae8b748f96d74bb3728ae68a7161b3
```

Independent validator output:

```
VALID states 7256376 edges 12666227 types 7256375,1604216,3805636
scanstates 1147086 candidates 398250710 legal 85550529
```

## Scan order

Within each parent level `k`, candidate-major order is:

```
for size in 3,4,5:
  for candidate mask in ascending-combination order of that size:
    for parent state of level k in first-discovery order:
      scan and emit at most one transition
```

This differs from DVFEC0004 parent-major order.  The set of accepted `(parent,candidate)` pairs is
unchanged, so total edges and scan counters are unchanged.  First-discovery representatives,
definition/reference split, and reference permutations do change.

Definitions remain implicit in emission order.  References are backward in emission order.  Level
`k+1` states are never scanned until all level-`k` scanning is complete.

## Compression observations

Candidate-major slightly increases identity references and slightly reduces raw interleaved size,
but xz compression worsens because parent-major locality is lost.  The ordering is therefore only
attractive if it simplifies kernel bit-slicing.  It is not a compression improvement by itself.

Approximate transposed lane sizes, excluding headers:

```
type bits, 2 bits/edge              3.17 MB
child indices, 23 bits/reference   15.54 MB
permutation bits, 52 bits/ref      24.74 MB
total                              43.45 MB
```

Using factorial permutation ranks at about 33 bits would reduce the total to about 28.6 MB before
any more advanced encoding.
