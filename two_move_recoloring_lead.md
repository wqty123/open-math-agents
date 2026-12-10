# Two-move recoloring lead for the uniform triple frontier

## Why this is the right semantic object

The current `H3.R1.H1` leaf keeps only the arithmetic shadow of a failed 0/1-move extension.
The actual object available inside the proof is much stronger: a proper `n`-coloring of
`K.erase T` together with the reason it cannot be extended to `T` by zero or one move.

A stalled coloring is not a logical obstruction to colorability, but it is a concrete partial
coloring of all but one block. The natural next theorem is therefore a **two-move recoloring
lemma**, not another purely numerical relaxation.

## A clean sufficient two-move pattern

Let `T` be the uncolored block. Suppose `c` is a proper coloring of `K.erase T`, and there are
colors `α,γ` and distinct blocks `B,E` in `K.erase T` such that:

1. `B` has color `α` and is the unique `α`-colored block intersecting `T`;
2. `E` has color `γ` and is the unique `γ`-colored block intersecting `B`;
3. `E` is disjoint from `T`;
4. no `α`-colored block other than `B` intersects `E`.

Then `K` is colorable by the three simultaneous recolorings

```text
E: γ → α
B: α → γ
T: α
```

Correctness:

- `E→α` cannot conflict with another `α` block by (4); it does not conflict with `B` because
  `B` is recolored to `γ`, and it does not conflict with `T` by (3).
- `B→γ` cannot conflict with another `γ` block by (2); it does not conflict with `T` because
  `T` uses `α`.
- `T→α` is valid because `B` was the unique `α` blocker by (1), `B` is no longer `α`, and the
  only new `α` block `E` is disjoint from `T`.

Thus one concrete non-colorability obstruction is the nonexistence of such an `(α,γ,B,E)`
configuration in addition to the nonexistence of 0/1-move configurations.

## Why this may have counting leverage

In the stalled 0/1-move state:

- every color touches `T`;
- every singleton color at `T` has its unique blocker `B`, and every color touches `B`;
- linearity implies each block intersecting `T` does so in exactly one vertex.

Colors touching `T` in two or three vertices are precisely what make the one-move counting
difficult. But they may also create disjoint blocker geometry needed for condition (3): a
`γ`-colored block intersecting `B` need not be the same `γ`-colored block that touches `T`.
Hence multi-hit colors can supply disjoint `E` candidates rather than only obstruction mass.

The right next counting theorem should therefore quantify over:

```text
H_c       = vertices of T touched by color c
A_v       = colors for which H_c={v}
D_v       = colors touching v in T
M_c       = blocks of color c
```

plus a second layer recording, for each singleton blocker `B` at `v`, which colors touch `B`
through blocks disjoint from `T`. The current proof discards that second-layer disjointness
information.

## Connection with zero-slack/pair-defect stratification

R1's zero-slack parameterization is highly relevant here. In a full-support zero-slack system,
the max star pairs all vertices and

```text
n=2z+1
3M=z(n−δ)
uncovered point-pairs=zδ
```

The final stall inequality becomes, exactly,

```text
F := 9(M−1)+(n−3)D−2n²
   = 4z²−17z−5 − (5z−2)δ
```

when `D=3z−δ−3` is the structural minimum-star degree sum. Hence the arithmetic residual forces
roughly

```text
δ ≤ (4z²−17z−5)/(5z−2) ≈ 0.8z,
```

while criticality only gave `δ≤z−4`. Thus the surviving zero-slack cases are relatively
low-defect/near-complete systems. This calculation applies rigorously only once the semantic
`D`/star witness is restored; it is not implied by the bare numerical existential in the
current leaf.

## Literature boundary

The whole `r=3` leaf would follow from a proof of the open `χ'(H)≤2Δ(H)+1` type conjecture for
linear triple systems. Therefore the remaining problem is genuinely open in general. However,
the present residual is much denser and more critical than a general triple system, so a custom
two-move/fan argument remains plausible.

Near-regular large-degree instances are asymptotically covered by Pippenger–Spencer-type
theorems. The custom frontier is exact finite/moderate degree and irregular high-density slack.
This reinforces a split into:

1. positive-slack/irregular cases handled by strengthened recoloring/counting;
2. zero- or small-slack near-regular cases handled by stability/nibble-type methods;
3. small finite residual only after an effective threshold or additional exact split exists.

## Recommended next artifact

A reduction/interface file should package a stalled extension as data, approximately:

```text
T ∈ K
proper coloring c of K.erase T
no free color for T
no singleton-color/one-move recoloring
T minimizes degree sum
x maximizes vertex degree
the exact slack identity
```

Then prove or reduce a two-move lemma using the explicit `(α,γ,B,E)` pattern above, with the
counting failure carried as a sharper arithmetic residual. Even if the full lemma is hard, this
keeps the proof search aligned with the real obstruction rather than with weak numerical shadows.
