# Order-8 structural census proof: audit addendum

## Verdict

The theorem is correct: an order-8 graph `G` that is 6-critical with `ω(G)≤5` has complement
`H=C5+3K1`, equivalently `G=K3 join C5`.  Independent component-type enumeration confirms that
this is the unique possibility.

However, both short proof sketches need care at the step bounding the clique-cover number when
`z≤2`.

## Gap in the simple path/cycle bound

The inequality

```text
cc(H) ≤ z + ceil((8-z)/2)
```

is not valid as stated.  It merges odd path/cycle components as if their half-vertex rounding
errors canceled.  Counterexample to the inequality:

```text
H = 2 P3 + 2 K1
z = 2
cc(H) = 2 + 2 + 2 = 6
z + ceil((8-z)/2) = 2 + ceil(6/2) = 5
```

This example is not a counterexample to the final theorem, because `α(H)=6`, hence `ω(G)=6`,
violating `ω(G)≤5`.  But it shows that the inequality itself cannot be a proof step without
additional independence/excess analysis.

## Rigorous finite arithmetic repair

Since `G` is 6-critical, `δ(G)≥5`, so `Δ(H)≤2`; hence every component of `H` is an isolated
vertex, a path, or a cycle.  Also `χ(G)=cc(H)=6` and `ω(G)=α(H)≤5`.

For one connected component `C` of size `s`, define its excess `e(C)=s-cc(C)`.  Then:

```text
isolated vertex:           e=0
P2 or P3:                  e=1
P4,C4,P5,C5, or C3:        e=2
```

and in general larger components have larger excess.  Since `H` has8 vertices and `cc(H)=6`,
the total excess is2.  Therefore the component type must be one of:

```text
C3 + 5K1
P4 + 4K1
C4 + 4K1
P5 + 3K1
C5 + 3K1
2P2 + 4K1
P2 + P3 + 3K1
2P3 + 2K1
```

Now impose `α(H)≤5`.  Every possibility except `C5+3K1` has independence number at least6:

```text
C3+5K1:    1+5=6
P4+4K1:    2+4=6
C4+4K1:    2+4=6
P5+3K1:    3+3=6
2P2+4K1:   1+1+4=6
P2+P3+3K1: 1+2+3=6
2P3+2K1:   2+2+2=6
```

Only `C5+3K1` survives, with `α=2+3=5`.  Finally `C5` is self-complementary, so
`G=K3 join C5`.  It remains only to verify that this graph is indeed6-critical, which is direct:
deleting a universal `K3` vertex leaves `K2 join C5` (chromatic5), and deleting a `C5` vertex
leaves `K3 join P4` (chromatic5).

## Independent brute-force confirmation

A component-type enumerator over isolated vertices, paths, and cycles found exactly one critical
type with `α≤5`:

```text
[(I1,I1,I1,C5)] count1
```

This proof avoids nauty/abstract graph census for order8.  Its kernel formalization burden is
the maxdeg2 component classification, finite component excess table, independence arithmetic,
and join-critical verification—not a large graph search.

## Scope caveat

This structural theorem concerns the order8 exact6 core type.  It does not repair the separate
geometric exact-cover relaxed-scan completeness gap, and it should not be confused with the
order8 exact4 factor that can occur inside larger join decompositions.
