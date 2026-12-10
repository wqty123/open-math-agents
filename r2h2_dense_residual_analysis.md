# Analysis of `Erdos19.erdos_19.R2.H2.R1.H2`

## Exact leaf is still the hard dense core

The current leaf is:

```text
R2.H2.R1.H2: more than n large blocks
```

with assumptions approximately:

```text
complete linear family L on n points
k = number of blocks of size at least3
6 ≤ k
n < k
pair budget holds
maximum large block b exists
n < 2k+b.card+1
b.card < n-b.card+k
not (all large blocks satisfy n < |a|^2 and either subcubic or high-slack extension applies)
```

Several displayed hypotheses are vacuous in this branch:

1. `n ≤ 4*k+(k-1)/2` is automatic from `n < k`.
2. `n < 2*k+b.card+1` is automatic from `n < k`.
3. `b.card < n-b.card+k` is also automatic. Since `k≥n+1` and `b.card≤n`,
   `n-b.card+k ≥ 2n-b.card+1 > b.card`.

Thus the leaf carries essentially only the dense complete-linear-family condition `k>n` plus the negated `sqrt n` extension alternative.

## It contains the Steiner-triple-system case of EFL

Let `n≥9` be admissible for a Steiner triple system (`n≡1,3 mod6`) and let `L` be exactly the blocks of an STS(n). Then:

```text
every block has size3
there are no 2-blocks
k = n(n-1)/6
n < k for n>7
pair budget: k*3*2 = n(n-1)
```

All remaining leaf hypotheses hold:

- the dense inequality is automatic;
- the maximum-block inequalities are automatic;
- the negated `sqrt n` condition holds because `n≥9`, while a triple has `a.card*a.card=9`, so it is not true that every large block satisfies `n < a.card*a.card`.

Since there are no 2-blocks, the required coloring of `L` is exactly the ordinary chromatic index of the STS. Therefore:

```text
any proof of R2.H2.R1.H2 implies χ'(STS(n)) ≤ n for every STS(n).
```

This is not a finite residual or a low-order critical-core problem. The literature explicitly describes EFL as open for designs even in the uniform triple case. Stronger conjectures predict chromatic index about `n/2`, but even the exact `n` bound is not available as a simple theorem. The best general results are asymptotic/nibble-method bounds, not a kernel-friendly exact proof.

Relevant literature signals:

- Colbourn/Rosa-type computations show small STS chromatic indices are nontrivial already at order15.
- Meszka–Nedela–Rosa conjecture concerns bounds around `(n±c)/2`, still conjectural.
- A survey of nibble methods states that the maximum chromatic index of STS is asymptotically about `n/2+o(n)`, not an exact elementary `≤n` theorem.
- A paper on coloring decompositions states that EFL is open for designs even for block size3.

## Consequence for current priorities

The order8/order9/order10 lowclique certificates do not help this leaf mechanically:

- they concern critical-core/lowclique finite geometries with cost/support restrictions;
- this leaf has no critical-core, cost≤23, support12/13, small-depth, or universal-residual hypotheses;
- it quantifies over arbitrary `n`, including all sufficiently large STS.

Likewise, kernelizing O10G1 or PBD scan trees would not advance `R2.H2.R1.H2`.

## Assessment

`R2.H2.R1.H2` currently lacks an independent mathematical route because it is still a broad hard core of the original EFL problem. In particular, it contains the open STS case essentially unchanged. A productive reduction must either:

1. isolate STS/STS-like uniform regular cases explicitly as a hard leaf and make progress on the remaining nonuniform cases;
2. find additional root-side constraints that exclude complete Steiner triple systems but are currently not propagated;
3. use a genuinely new dense hypergraph coloring theorem strong enough to cover STS exactly, not merely asymptotically; or
4. adopt a hybrid literature-plus-finite-computation strategy, though known asymptotic proofs are large and not obviously formalizable.

Without one of these, further finite enumeration work is unlikely to shorten the root proof path.

## Correction/update: Kang–Kelly–Kühn–Methuku–Osthus

After the first version of this note I rechecked the literature. The EFL conjecture **is proved for every sufficiently large `n`** by Kang, Kelly, Kühn, Methuku and Osthus (Annals of Mathematics, 2023, arXiv:2101.04698). Therefore the correct assessment is not “no mathematical route exists”; it is:

1. `R2.H2.R1.H2` still contains the genuinely hard dense core, including STS;
2. the large-`n` part is covered by a deep external theorem;
3. the published theorem states only that a threshold `n0` exists and does **not** compute an explicit effective `n0`;
4. consequently a finite-check completion cannot currently be bounded without extracting/effectiveizing the proof constants;
5. even if an effective threshold were available, the Annals proof is not presently a Mathlib theorem, so using it in the Lean root requires either a very large formalization effort or an explicit external-theorem interface/black-box leaf.

Thus finite enumeration may become relevant again in a hybrid large-`n` theorem + finite verification strategy, but the current order8/9/10 lowclique certificates still do not map mechanically to the exact `H2` assumptions.
