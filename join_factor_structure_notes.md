# Join-factor structure of positive lowclique types

Orientation: `H` is the complement of the dense block-intersection graph `G`.  Connected
components of `H` induce join factors of `G`; chromatic values add, and nonsingleton factors are
vertex-critical at their own chromatic value.

Independent scan of distinct positive abstract complement types in `realization_witnesses.jsonl`:

```text
order8:
  H components 1+1+1+5 -> one exact3-critical order5 factor (C5)

order9:
  H components 1+1+7   -> one exact4-critical order7 factor (2 positive types)

order10:
  H components 1+9     -> one exact5-critical order9 factor (85 types)
  H components 5+5     -> two exact3-critical order5 factors (1 type)
  H components 1+1+8   -> one exact4-critical order8 factor (1 type)

order11:
  connected H          -> one exact6-critical order11 factor (159 types)
  H components 1+10    -> one exact5-critical order10 factor (8 types)
```

Consequences:

1. There are no geometrically positive connected exact6-critical complement types of order8/9/10.
   All lower-order positive cases are join-decomposable.
2. Completeness for orders8–10 can be reduced to much smaller critical-factor classifications:
   - exact3-critical order5;
   - exact4-critical orders7/8;
   - exact5-critical order9.
3. The only genuinely indecomposable exact6critical boundary case is connected order11, plus the
   exact5-critical order10 factors needed for disconnected order11.
4. This separation avoids using join decomposition circularly: factor criticality and chromatic
   values were independently recomputed by the exact clique-cover test.

Script: `analyze_join_factors.py`.
