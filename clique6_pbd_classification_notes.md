# Clique-six rooted classification as PBD(6)

## Exact mathematical reduction

Let `B0,...,B5` be six pairwise-intersecting large blocks in a linear hypergraph.  For every
primal point `x`, let

```text
Q_x = { i : x ∈ B_i }.
```

If `|Q_x|≥2`, then `Q_x` is an intersection clique in the dual index set `{0,...,5}`.
Linearity implies:

1. distinct `Q_x` share at most one index;
2. because the six blocks are pairwise intersecting, every pair `ij` is contained in exactly one
   `Q_x`.

Thus the intersection pattern is exactly a pairwise balanced design `PBD(6)`: a partition of the
15 edges of `K6` into cliques `Q_x` of size at least2.  This is an exact correspondence, not a
heuristic.

For each block index `i`, define its incidence degree

```text
d_i = #{ x : i ∈ Q_x, |Q_x|≥2 }.
```

The remaining points of `B_i` are private **relative to these six clique blocks**: they do not lie in any other of the six blocks, although they may belong to external blocks of the ambient configuration.  If `p_i` is their number, then

```text
|B_i| = d_i + p_i,    p_i ≥ 0,
support = q + Σ_i p_i,
```

where `q` is the number of intersection points/design blocks.  Conversely, every pair `(PBD,p)`
with `3≤d_i+p_i≤5` uniquely determines a linear pairwise-intersecting six-block configuration up
to isomorphism.  Core-relative private points are indistinguishable inside the isolated six-block core, so no additional geometric choices remain for the core isomorphism type.

## Exhaustive PBD(6) census

A small exact-cover enumeration over the 15 pairs of `K6` gives exactly10 unlabeled PBD(6)
types.  In the output order of `enumerate_clique6_pbd.py`:

```text
D0  15 pair design blocks; incidence (5,5,5,5,5,5)
D1  12 pairs + one triple; incidence (5,5,5,4,4,4)
D2  9 pairs + one quadruple; incidence (5,5,3,3,3,3)
D3  9 pairs + two triples; incidence (5,4,4,4,3,4)
D4  5 pairs + one quintuple; incidence (5,2,2,2,2,2)
D5  6 pairs + three triples; incidence (4,4,4,3,3,3)
D6  9 pairs + two triples; incidence (4,4,4,4,4,4)
D7  6 pairs + one triple + one quadruple; incidence (4,3,3,3,2,4)
D8  3 pairs + four triples; incidence (3,3,3,3,3,3)
D9  one sextuple; incidence (1,1,1,1,1,1)
```

Types `D0,D1,D2,D3,D6` admit no filler vector satisfying cost≤23/support≤13.  The viable types
are only `D4,D5,D7,D8,D9`.

## Arithmetic filler census

Enumerating `p_i` with `3≤d_i+p_i≤5`, cost≤23, support≤13 gives exactly18 unlabeled
`(PBD,private)` types.  Fifteen are exactly the reconstructed clique-six cores, key-for-key.
The three extra types all have:

```text
size composition: four triples + one quadruple + one quintuple
core cost:        22
core support:     10
```

They are valid isolated linear configurations, so a statement using only
“linearity + sizes3–5 + cost≤23” would be false.  They are excluded only after importing the
ambient reduced-leaf assumption that large-block support is at least12:

- any additional large block costs at least2;
- cost22 leaves residual budget1;
- hence no additional large block can exist;
- the ambient large-block support would remain10, contradicting support≥12.

After this terminal-viability filter, exactly15 types remain and they match the reconstructed
core list precisely:

```text
core0   D8 sizes 3,3,3,3,3,3      cost12 support7
core1   D8 sizes 3,3,3,3,4,4      cost18 support9
core2   D8 sizes 3,3,3,3,4,4      cost18 support9
core3   D5 sizes 3,3,3,4,4,4      cost21 support9
core4   D7 sizes 3,3,3,3,4,4      cost18 support9
core5   D8 sizes 3,3,3,4,4,4      cost21 support10
core6   D8 sizes 3,3,3,4,4,4      cost21 support10
core7   D8 sizes 3,3,3,4,4,4      cost21 support10
core8   D8 sizes 3,3,3,3,3,5      cost19 support9
core9   D8 sizes 3,3,3,3,3,4      cost15 support8
core10  D4 sizes 3,3,3,3,4,5      cost22 support12
core11  D7 sizes 3,3,3,4,4,4      cost21 support10
core12  D7 sizes 3,3,3,4,4,4      cost21 support10
core13  D9 sizes 3,3,3,3,3,3      cost12 support13
core14  D4 sizes 3,3,3,3,3,5      cost19 support11
```

The detailed arithmetic filler table is in `clique6_pbd_solutions.txt`; the independently runnable
proof-of-enumeration prototype is `enumerate_clique6_pbd.py`.

## Exact solution-index/core map

The filler solutions are indexed as in `clique6_pbd_solutions.txt`.  The reconstructed-core map is:

```text
core0→7   core1→12  core2→10  core3→2   core4→3
core5→16  core6→15  core7→13  core8→9   core9→8
core10→1  core11→5  core12→6  core13→17 core14→0
```

The three terminal-viability exclusions are exactly solutions `4,11,14`, all cost22/support10.
Private positions matter up to the PBD automorphism group: solutions `10` and `12` have the same
size multiset and the same raw private-count multiset, but are distinct non-isomorphic cores.
Thus a formal certificate must canonize `(design, private vector)` jointly, not merely record
size composition or sorted private multiplicities.

## Consequence for the rooted-classification bridge

The clique-six classification does not need a large hypergraph search.  Its kernel-oriented proof
can be organized as:

1. linearity turns intersection points into a PBD(6);
2. finite exact-cover enumeration gives 10 PBD types;
3. incidence/private arithmetic `|B_i|=d_i+p_i` filters them to 18 types;
4. ambient support≥12 eliminates the 3 cost22/support10 types;
5. the remaining 15 are the reconstructed cores.

This is a substantially smaller and more explainable mathematical bridge than anchored labeled
backtracking alone.
