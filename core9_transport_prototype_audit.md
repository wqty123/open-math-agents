# Core9/private-padding transport prototype audit

`Core9TransportProto.lean` compiles locally with `lake env lean` rc0.  After appending
`#print axioms`, both main theorems report exactly the official allowed axioms:

```text
'E19Core9TransportProto.core9_transport_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
'E19Core9TransportProto.core9_transport_state' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

Core9 is the core0/D8 pattern plus one private vertex in block5.  The prototype represents the
private slot by its singleton incidence set `{5}`; since core9 has only one private vertex, this is
enough for a minimal end-to-end smoke test.  It does **not** yet solve the general multi-private
problem, where several vertices share the same singleton incidence and an additional per-index
finite bijection/position label is needed.

Nevertheless, the file validates that the exact same support-cover/permutation extension mechanism
continues to work when support grows from7 to8 and a private vertex is present.
