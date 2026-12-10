# Padding automorphism action-direction audit

`PaddingClassification` uses two different-looking actions:

```text
imageMask p m:
  bit at old coordinate i moves to position p[i]

actPad pad p:
  output[j] = pad[p[j]]
```

Thus `imageMask p` is the forward coordinate action, while `actPad pad p` is the pullback action
by the same permutation (equivalently, the forward action of `p⁻¹` on private-count vectors).

This is not a completeness error: the witness permutation ranges over an automorphism group, which
is closed under inversion, so the classified orbit representatives are unchanged.  It is, however,
a real transport-interface caveat.  When consuming

```lean
isAuto (designOf ty) perm = true ∧ actPad pad perm = rep
```

one must not assume that `perm` itself moves private count `pad[i]` to `rep[perm[i]]` in the
forward pointwise sense.  The correct semantic reading is either:

1. `perm` acts forward on incidence masks and backward/pullback on padding vectors; or
2. after converting `perm` to a `Fin 6` equivalence, use its inverse for the padding transport.

The new `NatPermFin6Equiv` artifact supplies the genuine equivalence needed to implement either
reading.  The inverse direction should be fixed explicitly in the final census/transport theorem,
not left implicit in list-index computations.
