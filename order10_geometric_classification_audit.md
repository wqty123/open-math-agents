# Order10 geometric classification: uniform universal-triple context

## Result

The order10 exact5 connected-complement abstract catalog (`2707` types) was scanned under the
uniform terminal geometric context

```text
depth11 all-triple core = order10 exact5 factor + one H-isolated residual triple X
```

using the exact support12/13 terminal constraint.  Result:

```text
abstract connected-complement order10 exact5 types: 2707
terminal geometrically feasible types:                  6
feasible catalog indices: 1347,1992,2209,2254,2463,2581
search nodes total:                                  87,157
proper 3-colorings tested:                           23,131
scan runtime (8 processes, Python):                   ~5 s
```

These six are exactly the positive order10 types whose observed ambient rows have terminal
support12/13.  The other two geometrically positive catalog types (`2192`, `2266`) occur only at
support11; they are correctly infeasible under the terminal support12/13 constraint.  Relaxing the
excess cap to support11 makes exactly those two feasible, confirming the model boundary.

## Exact geometric model

Let `H` be the complement of the order10 factor intersection graph `G`.  The residual triple `X`
is H-isolated, hence universal in `G`: it intersects every factor block.

Because every block is a triple:

1. each factor block uses exactly one position for its intersection with `X`, leaving exactly two
   positions for direct factor-factor intersections/private vertices;
2. the map `c(v)` sending a factor block to the point of `X` through which it meets `X` is a
   proper3-coloring of `H`;
3. same-color pairs already intersect through `X`, so by linearity no direct intersection point may
   contain such a pair;
4. therefore every direct intersection point corresponds to a clique of the direct graph `D`, where
   `D` consists of cross-color edges of `G`;
5. every cross-color edge of `G` must be covered exactly once by such a direct clique;
6. each factor vertex occurs in at most two direct cliques.

## Support/excess arithmetic

Let `q` be the number of direct intersection-point cliques and let `d_v` be the number of direct
cliques incident to factor vertex `v`.  Since factor blocks are triples, private filler count at `v`
is `2-d_v`.  Hence total support is

```text
3 (points of X) + q + Σ(2-d_v) = 23 - Σ(|C|-1),
```

where the sum is over direct cliques `C`.  Thus terminal support12/13 is exactly

```text
Σ(|C|-1) = 11   (support12)
Σ(|C|-1) = 10   (support13).
```

## Positive witnesses

| catalog index | support | direct clique sizes |
|---:|---:|---|
| 1347 | 12 | 2,2,2,3,3,3,3 |
| 1992 | 13 | 2,2,2,2,3,3,3 |
| 2209 | 12 | 2,2,2,2,2,3,3,3 |
| 2254 | 12 | 2,2,2,3,3,3,3 |
| 2463 | 13 | 2,2,3,3,3,3 |
| 2581 | 12 | 2,2,2,3,3,3,3 |

Witness colorings and clique masks are in `order10_geom_positive_witnesses.json`.  The validator
rechecks proper coloring, exact cross-color edge coverage, incidence≤2, excess/support arithmetic,
and clique sizes.

## Completeness argument for the scan

For each proper3-coloring, the scanner chooses the first uncovered direct edge with fewest currently
legal cliques.  In any exact cover, that edge is covered by exactly one direct clique, so branching
over all legal cliques containing it is complete.  Incidence only increases downward, so incidence≤2
pruning is sound.  Excess also only increases, and any excess above11 cannot lead to terminal
support12/13, so that pruning is sound.  Therefore absence of a leaf means no terminal geometric
realization exists for that coloring; enumerating all proper3-colorings completes the type.

## Files

```text
scan_order10_geom_full.py                  full 2707-row scanner
scan_order10_geom_stats.py                 statistics + witness validator
order10_geom_positive_witnesses.json       six positive witness records
```

## Caveats

- This classifies only the uniform order10+universal-triple terminal context, not context-free
  order10 geometry.
- The scan currently has no kernel binary trace.  However total search size is only87,157 nodes
  across all2707 types, so a kernel-checkable trace is realistic.
- The abstract input catalog `g10_exactcrit5_complements.graph6` is still an external finite census;
  this theorem is the geometric/exclusion layer above it.
- The two support11 positive types are not counterexamples: cost22 leaves no extension budget, so
  they cannot occur in terminal support12/13 rows.
