# Anchored-saturation state-automorphism orbit evaluation

## Soundness

Full-state stabilizer symmetry is mathematically sound, including automorphisms that mix core and
extension blocks.  The essential requirement is not preservation of the core as a labeled subset;
it is preservation of the **total parent block set**.  If `phi(T)=T` for the parent state `T` and
`phi(a)=b`, then `phi(T∪{a})=T∪{b}`.  Thus saturation/terminal witnesses for one child transfer
to the other even if `phi` permutes core and extension blocks across that distinction.

Moreover, a kernel certificate does not need a completeness proof for the automorphism group.  Any
verified subgroup gives valid orbits; using a subgroup only loses compression, never soundness.
This makes a generator-based orbit certificate plausible.

## Independent measurement

I measured orbit equivalence directly: two missing additions are equivalent exactly when the two
child hypergraphs are isomorphic with the new block distinguished.  This is equivalent to the
additions lying in one orbit of the parent's full-state stabilizer.  No nauty/canonicalization is
used; the checker is exact backtracking isomorphism on the colored incidence graph.

Stratified sample ratios by depth:

```text
core0:
depth1 adds3039 orbits220 ratio0.072  (all depth1 states)
depth2 adds7663 orbits1217 ratio0.159  (all depth2 states)
depth3 sample adds16091 orbits5255 ratio0.327
depth4 sample adds2737 orbits1405 ratio0.513

core9:
depth1 adds3285 orbits592 ratio0.180  (all depth1 states)
depth2 sample adds5036 orbits1673 ratio0.332
depth3 sample adds10917 orbits6064 ratio0.555
```

Because indirect additions are heavily concentrated in the deepest layer, an unweighted per-state
sample overestimates compression.  Weighting these ratios by the exact missing-addition depth
distribution gives approximately:

```text
core0 weighted orbit/missing-addition ratio ≈ 0.41
core9 weighted orbit/missing-addition ratio ≈ 0.51
```

The often-quoted 36% therefore looks optimistic or at least sensitive to sampling/weighting.  It
may describe an unweighted state-level sample rather than the bitstream-cost-weighted quantity.
The exact orbit ratio also depends on whether the baseline is v1 or the v6 unused-point quotient:
unused-point permutations are themselves part of the full stabilizer, so incremental benefit over
v6 is smaller than the raw orbit ratio suggests.

## Recommendation

The symmetry is sound and kernel-plausible, but not automatically worth the complexity.  Since the
v6 stream is already about404KiB and the dominant remaining obstruction is checker/proof complexity
rather than size, full-state orbit compression should be added only if Lean source-size pressure
makes it necessary.  If added, measure the exact depth-weighted/orbit-bit cost after subtracting
the v6 unused-point quotient rather than relying on the36% estimate.
