# O10G1 certificate specification: order10 uniform-triple terminal geometry

## Artifact

```text
file: order10_geom_cert.bin / .xz
rows: 2707 abstract connected-complement order10 exact5 types
positive terminal indices: 1347,1992,2209,2254,2463,2581
raw size: 101,473 bytes
xz size: 25,428 bytes
raw sha256: fd1418133031eb929a574fc71445f4c52ea35b8b964486a87f3d651d88df8a4f
xz sha256: 818929c4d33bc13eeb1f713545056f2f106f451b426ccbd06e8cfccf35847794
```

`verify_order10_geom_cert.py` independently replays every row and prints `VERIFY OK`.

## Mathematical scope

Each row certifies the terminal geometric classification in the fixed context

```text
depth11 all-triple core = order10 exact5 factor + one H-isolated residual triple X.
```

This is not a context-free order10 geometry certificate.

## Binary format

All integers are little endian.

```text
header:
  4 bytes  magic "O10G"
  u8       version = 1
  u16      row_count = 2707

per row:
  u64      H adjacency mask, upper-triangle bit order (i,j), i<j
  u64      vertex-order permutation, ten 4-bit fields
  u8       positive flag

positive row:
  u32      canonical 3-coloring, ten 2-bit fields
  u8       number q of nonsingleton direct cliques
  q*u16    direct clique vertex masks

negative row:
  one exact-cover proof tree for each canonical proper 3-coloring,
  in the coloring enumeration order induced by the vertex-order permutation
```

The certificate embeds the catalog rows themselves. The external finite catalog is still needed for the preceding abstract-completeness layer, but not for parsing this geometric layer.

## Canonical coloring enumeration

For the supplied vertex order, colors are generated in restricted-growth form:

```text
the first newly occurring color in search order must be color0,
the next new color must be color1, then color2.
```

Only color permutations are quotiented. Any geometric coloring can be relabeled into exactly one such canonical form, so this reduction is complete.

## Exact-cover proof tree

For a fixed coloring, `D` is the sorted list of cross-color edges of the factor intersection graph `G`. Candidate direct cliques are all transverse pairs and triples whose edges are in `D`, sorted lexicographically. There are at most24 candidates for this catalog, so branch masks fit in u32.

Tree tags:

```text
0: dead-edge leaf
1: excess prune leaf
2: low-excess leaf
3: branch node, followed by u32 branch mask
```

At a branch node the verifier recomputes the first uncovered edge with fewest legal candidate cliques, ties resolved by edge order. It recomputes all currently legal cliques for that edge and requires the stored branch mask to equal that exact set. Children are serialized in increasing candidate-index order.

A candidate is legal iff:

1. every factor vertex in it has direct incidence `<2`;
2. none of its edges is already covered.

Exact edge disjointness enforces linearity. Direct incidence cap2 is exact because every factor block is a triple and uses one position for the universal residual triple.

## Terminal arithmetic

Total support is

```text
support = 23 - Σ(|C|-1)
```

so terminal support12/13 is exactly excess11/10. Excess increases monotonically when a clique is added, so excess above11 is a sound prune. Negative rows must not contain a terminal success leaf.

## Positive witness validation

For each positive row the verifier checks:

- canonical restricted-growth proper coloring of `H`;
- direct cliques are transverse `G`-cliques of size2 or3;
- every cross-color `G` edge is covered exactly once;
- direct incidence is at most2;
- excess is10 or11 and support is13 or12.

## Measured replay statistics

```text
negative exact-cover nodes: 14,513
branch nodes:               10,205
dead-edge leaves:            4,304
excess leaves:                   4
canonical colorings:         3,854
positive rows:                   6
```

The much smaller coloring count compared with labeled-color scans comes from restricted-growth color canonicalization.

## Files

```text
make_order10_geom_cert.py    generator
verify_order10_geom_cert.py  independent replay verifier
order10_geom_cert.bin        raw certificate
order10_geom_cert.bin.xz     compressed certificate
```

## Remaining obligations

1. Prove the exact-cover branching theorem and canonical-coloring reduction in Lean.
2. Implement the replay checker using kernel-efficient arithmetic/bit data.
3. Connect catalog row adjacency to the abstract order10 exact5 census semantics.
4. Handle graph isomorphism transport if rows are relabeled.
