# Evaluation: EFL small-n Brooks/matching-complement transfer to dense finite leaves

## Direct Brooks/greedy transfer fails

The dense terminal hypergraph is mixed-rank: large blocks plus residual uncovered pair edges.
After including residual pair edges, the line/intersection graph is dense.  Measurements over the
terminal-support nodes of the two dominant saturation cores give:

```text
core0: 11,298 terminal nodes; full line maxdegree 23..40
core9: 11,494 terminal nodes; full line maxdegree 27..36
```

Thus neither greedy 13-coloring nor Brooks at low degree applies to the full mixed line graph.
Brooks' `edgeColorable_of_brooks` is useful only after a strong degree/clique reduction, as in
the 3-uniform n13 proof.  Those reductions rely on uniformity and edge-count bounds that fail here.

## The useful structural fact is a local residual margin

For a vertex `v`, let:

- `r(v)` = number of large blocks incident with `v`;
- `d(v)` = degree of `v` in the residual uncovered-pair graph.

Linearity gives the exact identity

```text
d(v) + sum_{B contains v} (|B|-1) = support_size - 1.
```

Since every large block has size at least3,

```text
d(v) + 2r(v) <= support_size - 1.
```

For support at most13 this implies

```text
d(v) + r(v) <= 11,
13 - r(v) - d(v) >= 2.
```

Measured terminal rows are tight: the worst margin distribution in dominant cores is mostly
exactly2.  Thus there is a real but sharp two-color slack at every vertex.  This is the correct
structural quantity to exploit.  Any structural terminal proof should be a precolored/list
edge-coloring or matching/Hall argument with this margin, not a direct Brooks application.

## Why matching-complement is relevant but not yet sufficient

The EFL small-n `critical_compl_matching_setup` is general linear-hypergraph machinery and is
conceptually relevant: a minimal terminal-coloring counterexample would have large complement
degree and bounded maximum pair-matching.  However, the killer theorem
`no_critical_delta_le_k_small` only covers `(k=12, |S|≤18)` and `(k=7, |S|≤12)`, reached in the
3-uniform proof after uniformity-specific clique and max-cut reductions.

Our mixed terminal line graph has maxdegree23–40 and many more pair edges.  The 3-uniform
`S.card≤26`, `ω≤6`, and `Δ/2≤7` reductions do not carry over.  Therefore the existing theorem
cannot yet replace per-row terminal witnesses.

## Round-robin witnesses are solving the real bottleneck

In the round-robin formulation, the pair edges receive a proper 13-edge-coloring of `K13`, and
the remaining problem is an SDR/Hall problem for safe colors of large blocks.  Identity permutation
measurements show that this is genuinely fragile:

```text
core0 identity round-robin: min safe size0 in 4,290/11,298 terminal nodes
core9 identity round-robin: min safe size0 in 5,577/11,494 terminal nodes
```

So the large permutation library/SDR witnesses are not redundant compression; they encode a real
matching obstruction.  A structural replacement would need a theorem proving existence of a
suitable round-robin permutation (or a more general completion) from cost/support/replication
constraints.

## Recommended direction

Do not port Brooks as a terminal witness replacement.  Instead use the EFL machinery as a model
for a specialized criticality theorem for mixed hypergraphs with:

- at most11 large blocks of sizes3–5;
- residual edges of size2;
- support12/13;
- cost≤23;
- the local margin `d(v)+r(v)≤11`.

The plausible mathematical route is a Vizing-fan/list-edge-coloring or matching-complement proof
that exploits the uniform two-color margin.  If that theorem exists, it would eliminate the dense
terminal witness stream altogether.  Until such a proof is found, keep the permutation/SDR
certificate interface.
