# Corrected order8 aggregate-shape audit

## Status

This note supersedes the earlier incomplete 52-solution draft.  That draft omitted the `bbb` and
`aabbb` clique shapes and its conclusion is withdrawn.

The corrected shape system has exactly63 integer solutions.  For the exact no-extra-block (`m=8`)
terminal arithmetic layer, only four shape vectors survive.  A shape-count-constrained exact-cover
prototype scan rejects all four in 287 total search nodes:

```text
(0,1,1,3,0,0,2,0,0):  61 nodes, 0 solutions
(1,1,0,2,1,0,2,0,0): 140 nodes, 0 solutions
(1,3,0,3,0,0,0,0,1):  40 nodes, 0 solutions
(2,3,0,0,0,0,3,0,0):  46 nodes, 0 solutions
```

Tuple order is

```text
(aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb)
```

Files:

```text
audit_order8_aggregate_obstruction.py  corrected integer/enumeration audit
scan_order8_shape_vectors.py           shape-count exact-cover prototype
order8_shape_scan_output.txt           scan output
```

## Corrected shape equations

For `G=C5 join K3`, every clique projects to one of the nine shapes above.  Exact edge coverage
gives

```text
aa+aab+aabb+aabbb                     = 5    AA edges
bb+abb+aabb+3bbb+3abbb+3aabbb         = 3    BB edges
ab+2aab+2abb+4aabb+3abbb+6aabbb       = 15   AB edges
```

Independent enumeration gives exactly63 nonnegative integer solutions.

## Exact incidence lower bounds

Two structural lower bounds are valid:

1. `x_A≥2`: each A vertex has two incident AA edges, and no clique can cover both because
   `G[A]=C5` is triangle-free.
2. `x_B≥3`: each B vertex has five incident AB edges, while one clique contains at most two A
   vertices and therefore covers at most two of them.

## Important filtering caveat

The coarse condition `(lcost≤23, lsup≥12)` is not by itself a sound necessary terminal condition.
Here

```text
lsup = q + Σ max(0,3-x_v)
```

is the support of the incidence-minimal size assignment.  A cover with `lsup<12` may sometimes be
upgraded (triple→quad etc.) to support12/13, at additional cost.  Therefore the six-vector filter
reported in the correction message is not sufficient as stated.

For the strict no-extra-block case this audit instead solves the exact finite arithmetic problem:
choose `s_v∈[max(3,x_v),5]` with total cost≤23 and exact support12/13.  This leaves precisely the
four vectors above.

## Constrained replay validation

The prototype scanner uses all79 labeled cliques of the correct shapes in `C5 join K3`.  It
backtracks on the first uncovered edge with fewest currently legal candidates, requiring exact edge
disjointness and the fixed shape counts.  As a positive control, the two shape vectors actually
occurring among the 60 O8T1 leaves are found by the same scanner:

```text
(1,3,1,2,0,0,2,0,0): 30 solutions
(2,3,0,2,2,0,1,0,0): 90 solutions before cost filtering
```

This validates that the scanner can find real covers when they exist.

## Structural eliminations

The last two vectors also have short structural contradictions:

- `(2,3,0,0,0,0,3,0,0)`: three of the five C5 edges are covered by `aabb`.  Two are adjacent.  At
  their shared A vertex, exactness forces their two B-pairs to be disjoint, impossible inside a
  3-element B set.
- `(1,3,0,3,0,0,0,0,1)`: the unique `aabbb` edge has B-contribution3 at each endpoint.  At least
  one neighboring C5 edge is `aab`, adding positive B-contribution at the same endpoint and exceeding
  the three available AB edges.

The first two vectors currently need the small replay (61+140 nodes) unless a similarly short exact
intersection argument is found.

## Scope limitation

This is not yet a full replacement for the O8T1 terminal certificate.  The exact arithmetic filtering
above is for the no-extra-block (`m=8`) layer.  Extra residual blocks require the broader cost/support
composition context.  Until that layer is formalized, O8T1 remains the safe independent certificate.
