# Zero-slack residual star formulation

This note sharpens the zero-slack/full-support case from `uniform_triple_frontier_notes.md`
and R1's independent audit.

## Exact decomposition

Assume `slack4=0` and every vertex has positive degree. Choose a maximum-degree vertex `x`.
Then:

```text
n=2z+1
z=d_x
```

and the `z` blocks through `x` pair the remaining `2z` vertices:

```text
{x,a_i,b_i},  i=1..z.
```

No non-star block can use both `a_i,b_i`, because that pair already occurs in a star block.
Hence every non-star block chooses at most one endpoint from each star pair.

Remove the `z` star blocks and write the residual triple system as `K0`. Then every residual
vertex degree is at most `z−1`, because total degree is at most `z` and one unit is used by the
star block.

## Defect parameter

As in R1's audit, let `s` be the constant degree-sum of each star pair and set

```text
δ=2z−s.
```

Then

```text
|K|  = z(n−δ)/3
|K0| = z(n−δ−3)/3
```

and the average residual degree is

```text
3|K0|/(2z) = z−1−δ/2.
```

Thus `δ` simultaneously measures:

- missing point-pairs (`zδ`);
- deviation below complete STS density;
- average residual-degree deficit `δ/2`.

The complete STS endpoint is `δ=0`, where `K0` is exactly `(z−1)`-regular on `2z` vertices.
Positive `δ` gives irregularity/sparsity that may be exploitable by recoloring or counting.

## Arithmetic constraint under the semantic witness

For a minimum-degree-sum star block,

```text
D=3z−δ−3.
```

Substitution gives the exact stall margin

```text
9(M−1)+(n−3)D−2n²
  = 4z²−17z−5 − (5z−2)δ.
```

Therefore, once the semantic witness is restored, the arithmetic residual forces

```text
δ ≤ (4z²−17z−5)/(5z−2),
```

asymptotically about `0.8z`, whereas criticality alone gives only `δ≤z−4`.

## Coloring reformulation

Color the `z` star blocks with distinct colors. A residual block hitting star pairs `i,j,k`
cannot use colors `i,j,k`, because it intersects exactly those star blocks. Thus the remaining
problem is a constrained edge-coloring/list-coloring problem on `K0`:

```text
palette size n=2z+1
forbidden colors for e: the 3 star-pair colors hit by e
intersecting residual blocks must receive different colors.
```

This is not just a small arithmetic residual. In the `δ=0` endpoint it is essentially the
edge-coloring problem for a dense `(z−1)`-regular residual triple system with additional large
lists. That explains both why the case is hard and why near-regular large-degree asymptotic
results (Pippenger–Spencer type) are relevant.

## Possible exact splits

1. **Small `δ`**: near-regular dense residual; target stability/nibble or explicit regularity
   variance control.
2. **Large positive `δ`**: use degree deficit as a resource for two-move/fan recoloring.
3. **Parity/integrality**: `3 | z(n−δ)`, so admissible `(z,δ)` pairs are congruence-restricted.
4. **Residual regularity variance**: zero slack only fixes pair sums `d_{a_i}+d_{b_i}=s`;
   endpoints inside a pair may still be unequal. Criticality of every non-star block constrains
   how often low-degree endpoints can occur.

This formulation is a better target than the bare numerical `(D,m)` existential: it preserves
the exact geometric object that makes the one-move proof stall.
