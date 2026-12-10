# Lowclique kernel obligations: current precise proof skeleton

## Critical-core existence

Any full configuration whose large-block intersection graph is not 5-colorable contains an
induced vertex-critical subgraph of chromatic number at least6: repeatedly delete vertices whose
deletion does not reduce the chromatic number.  The critical core automatically has chromatic number exactly6: it is not
5-colorable, but deleting any vertex leaves a5-colorable graph, and reinserting that vertex with
one fresh sixth color gives a6-coloring.

Pair-edge blocks are not needed in this core: a coloring of all blocks restricts to a proper
coloring of the large-block intersection graph, so large-block non5colorability already implies
the desired obstruction.

## Cost and order bounds

Block sizes are3–5.  A size6 block costs14, and even with five further minimum-cost triples the
total is at least24, above the cap23.  Since every block has positive cost and a triple costs2,
order at most11 follows from cost≤23.  Order6 is the excluded high-clique `K6` case; order7 is
structurally empty.

Cost composition is kernelized in `CostComposition.lean`:

```text
order11: all3
order10: all3 or one4
order9:  all3 or one4
order8:  all3, one4, two4, or one5
```

## Two generation-prune justifications

### Minimum degree

Every vertex-critical 6-chromatic graph has minimum degree at least5.  Indeed, if `deg(v)≤4`,
criticality gives a5-coloring of `G−v`; at most four colors occur on the neighbors of `v`, so one
of the five colors is absent and can be assigned to `v`, giving a5-coloring of `G`, contradiction.

Therefore a partial block whose intersection degree cannot reach5 after adding the remaining
blocks can be rejected.  This is a forward feasibility rule, not a claim that intermediate cores
are already critical.

### Replication cap

If six blocks share one primal point, those six blocks pairwise intersect and form a shadow K6.
The lowclique branch excludes that case, so every primal point has replication at most5.  This is
not an additional geometric restriction.

## Layer-closure induction

The exact-iso generator keeps one representative for every isomorphism class at each depth.  For
completeness, take any final configuration and delete blocks one at a time.  Every monotone
necessary condition (linearity, cost bound, no shadow K6, replication≤5) remains true in the
predecessor.  The forward minimum-degree/cost feasibility checks also remain true because the
deleted blocks that witness final feasibility are exactly among the remaining allowance.

By induction the predecessor is isomorphic to a stored representative.  The generator tries every
size3–5 block addition on that representative.  Transporting the deleted block through the
isomorphism gives one tried addition whose result is isomorphic to the original child.  Exact-iso
dedup therefore either already contains a representative or adds this child representative.
Canonical labels are never needed for soundness.

## Support rule

No support pruning is sound at core-generation time.  Terminal-only support bounds would discard
low-support exact-critical cores that later acquire support through extension blocks.  Support is
computed only after exact clique-cover reconstruction:

```text
support = sum block sizes - sum over nonsingleton shared-point cliques (clique_size - 1)
```

Equivalently, private padded points contribute zero excess.  The terminal constraint is
support12/13; core support may be10/11.

## Extension completeness

Every catalog critical core has cost at least20.  Under the terminal cost cap23:

- a size4/5 extension is impossible;
- two triple extensions are impossible;
- the only possible nonzero extension is one triple.

The fixed13-universe enumeration over all `C(13,3)` triples includes triples passing through old
intersection points and triples adding private support.  Excluding triples that create shadow K6
is a branch split only: those configurations belong to the high-clique branch.

Use `extension_cert_aligned.jsonl`: its `extensions` are transported to canonical core
coordinates.  The older realization-labeled coordinate mixing must not be used.

## Sound chromatic-horizon and connectivity pruning

Exact-critical graphs are connected.  Therefore every critical core has a spanning-tree block
ordering for which every prefix intersection graph remains connected; requiring generated
configurations to be connected loses nothing.  Connectivity is isomorphism-invariant, so arbitrary
representative ordering does not affect the induction.

There is also a sound chromatic-horizon rule.  At depth `t` with `r=maxd-t` blocks remaining, if
the current intersection graph is `(5-r)`-colorable, then even after adding `r` further vertices
its chromatic number is at most5: color the prefix with `5-r` colors and give each new vertex a
distinct additional color.  Such a prefix cannot end in an exact6-critical core.  Hence it may be
rejected.  R1 reports that this preserves the exact order11 terminal census while reducing the
depth10 layer from164,212 to46,888 states and total exact-iso tests from3,877,045 to1,399,579.

This is a mathematical prune, not a heuristic.  It should be included in the kernel generation
specification.

## Terminal-relevant support horizon

Support pruning becomes sound if it is formulated as a terminal-relevant upper bound rather than as
a constraint on the abstract core itself.  At a partial configuration with cost `c` and depth `t`,
let `S=23-c` be the remaining cost slack.  No terminal configuration can contain more than
`11-t` further large blocks, because every large block costs at least2 and order/cost arithmetic
bounds the total number by11.  Cost slack may further reduce this number to
`m=min(11-t,floor(S/2))`.

A block of size3 has support/cost ratio3/2; size4 and size5 have smaller ratios4/5 and5/9.  Thus
the maximum possible additional support is bounded by first counting `m` triples and then allowing
size4 upgrades costing3 per extra support point:

```text
potential_gain <= 3*m + floor((S-2*m)/3)
```

This is only an upper bound, which is exactly what a prune requires.  If current support plus this
gain is below12, no terminal support12/13 configuration can descend from the prefix, regardless of
whether the later blocks belong to the critical core or are extension blocks.  The layer-closure
induction therefore remains valid for terminal-relevant generation.  It is not valid as a catalog
of all abstract exact-critical cores.

With this interpretation the terminal-relevant core catalog has245 keys:

```text
d8 0, d9 2, d10 94, d11 149
```

The319-key nosup catalog remains the correct museum/full-core catalog.

## Unified smart generation: necessary correction to target-depth pruning

The earlier target-depth11 forward-cost rule is valid only for order11 cores.  It must not be
used as a unified generator for order8/9/10 cores, because it assumes every path eventually uses
all11 blocks.  The corrected unified rule is terminal-leaf based:

1. a non5colorable state is stored as a terminal leaf and never expanded;
2. only5colorable states are expanded;
3. `rmax=min(11-depth,floor((23-cost)/2))` is the actual largest possible number of further large
   blocks under the global cost cap;
4. degree feasibility uses `current_degree+rmax>=5`;
5. chromatic horizon rejects a prefix colorable with `5-rmax` colors.

The terminal-leaf rule is sound because every proper induced subgraph of an exact6-critical graph
is5colorable.  Any exact-critical core containing the current blocks therefore cannot have a
non5colorable proper prefix.  The `rmax` rules are sound upper bounds: they may count extension
blocks that do not belong to the eventual core, but overestimating the remaining room cannot make
a necessary-condition prune unsound.

This unified generation reproduces the full319-key abstract critical-core catalog, unlike the
terminal-relevant245 compression.  The two interfaces should remain distinct.

## Extension-cost census closure

The unified smart terminal census rules out low-cost exact-critical cores:

```text
d8:  cost22/23
d9:  cost21
d10: cost20 or23
d11: cost22
```

Therefore every extension-capable critical core has cost20 or21.  Under terminal cost cap23 a
quadruple costs5 and two triples cost4, so neither can occur; the only possible nonzero terminal
extension is exactly one triple.  This closes the remaining cost-composition gap independently of
the explicit114-state extension isomorphism audit.
