# Audit of `OneMoveSlackIdentity.lean`

Independent local compile in the pinned formal-conjectures checkout succeeds. After appending

```lean
#print axioms E19SlackProto.one_move_slack_decomposition
```

the output is exactly:

```text
'E19SlackProto.one_move_slack_decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

The proof is a genuine finite double-counting theorem, not a numerical reflection artifact.
Its addition-only form is suitable for later kernel assembly:

```text
z(D+r+1) + star-degree excess + outside-star degree mass = z²+r|K|.
```

The theorem does not require `x` to maximize degree; that hypothesis is only needed for later
arithmetic bounds. It does require `T` to be degree-sum minimizing, uniformity, linearity, and
`T∈K`, which is the right semantic interface.
