# Erdos19 integration answers, session 6f80e218

## 1. Is `LeafMinParentShape` final? What do current leaves prove?

`LeafMinParentShapeFirst10Test.lean` is a **shape prototype only**, not a theorem proved by the current production artifacts. It instantiates the intended minimum-parent endpoint shape with real `lo/hi` values for ten support-12 shards, but no production leaf currently has a theorem whose statement is literally that template.

Current mass-produced coloring artifacts prove only the coloring component:

```lean
theorem shardCatalog_properColoring :
  ∀ F ∈ shardCatalog, ∃ c : Finset (Fin 13) → Fin 13, ...
```

and the adapter:

```lean
theorem properColoring_conjunct_of_subset
    (T : Finset (Finset (Finset (Fin 13)))) (hsub : T ⊆ shardCatalog) :
    ∀ F ∈ T, ∃ c : Finset (Fin 13) → Fin 13, ...
```

They do **not** yet prove scan validity/coverage/ancestor-closure, do not instantiate `LeafMinParentShape`, and do not contain an `OMA.solution` endpoint theorem. The accepted toy scan leaf proves:

```lean
theorem b31PlaneLeafEndpoint : LeafEndpoint 31 32 :=
  leafEndpoint_of_bucketWitnesses 31 32 b31PlaneCatalog ...
```

So the honest status is: endpoint glue is validated in toy/prototype form, coloring evidence production is real, but the production v1.1 fused endpoint theorem has not yet been assembled.

## 2. Scan-side endpoint shape and non-dense closure

The accepted scan-side endpoint shape is the toy file's `LeafEndpoint LO HI`:

```lean
def LeafEndpoint (LO HI : Nat) : Prop :=
  ∃ C : Finset (Finset (Finset (Fin 13))),
    (∅ : Finset (Finset (Fin 13))) ∈ C ∧
    (∀ F ∈ C, ValidBigline-shaped conjunction) ∧
    (∀ F ∈ C, ∀ x, scan-step closure ... LO ≤ key F ∧ key F < HI →
      ∃ F' ∈ C, ∃ e, insert x F = F'.image ...) ∧
    (∀ F ∈ C, valid → dense/support → proper-coloring existence) ∧
    (∀ F, valid → LO ≤ key F ∧ key F < HI → F ∈ C)
```

Its catalog deliberately includes non-dense states (`∅`, one-line and two-line states in the toy), while coloring is conditional on density:

```lean
6 ≤ F.card → F.card ≤ 11 → (F.biUnion id).card = 12 → ProperColoring13 F
```

Thus non-dense enumeration closure is borne by the **scan validity/scan-step/coverage conjuncts**, not by coloring. Under v1.1 ancestor closure, each leaf's internal scan catalog includes definitional-parent ancestor chains; only dense/support-correct members need color certificates. The dense-only `LeafMinParentShape` catalog is the terminal/catalog side, not a replacement for non-dense scan closure.

## 3. Root adapter input/output

Current prototype input is exactly:

```lean
Shard 12 0 (220 * modulus)
```

where:

```lean
def Shard (support lo hi : Nat) : Prop :=
  ∃ T : Finset Fam,
    (∀ F ∈ T, V F ∧ D support F) ∧
    (∀ F ∈ T, Coloring F) ∧
    (∀ G : Fam, V G → D support G → CoverMin support lo hi G →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))
```

and output is exactly `ParentH1`:

```lean
theorem rootShard_implies_parentH1 :
    Shard 12 0 (220 * modulus) → ParentH1
```

The bridge constructs the minimum deletion witness inside the root adapter using:

```lean
exists_minParentWitness key3 G hne
key3_lt_rootBound_of_card_le (G.erase x) hcard11
```

So leaf/reduction layers only cover interval-bounded minimum-parent keys. The global key bound is used once at the root, not in every leaf endpoint.

## 4. Support-12/support-13 trees

The generic merge machinery is already support-parametric:

```lean
def D (support : Nat) (F : ...) : Prop :=
  6 ≤ F.card ∧ F.card ≤ 11 ∧ (F.biUnion id).card = support

theorem merge2 (support lo mid hi : Nat) :
    Shard support lo mid → Shard support mid hi → Shard support lo hi
```

Therefore the two trees are disjoint and isomorphic at the shard/merge level: support 13 is the same schema with `support = 13`. `LeafMinParentShapeFirst10Test` hardcodes 12 only because that prototype was for support-12 shards. The non-isomorphic part is the final upstream target: `ParentH1` is presently written with support 12 hardcoded. A support-13 root adapter needs the corresponding upstream support-13 endpoint or a generalized `ParentHsupport`; the leaf/merge mechanics themselves need no new mathematics.

## 5. The 2000-character lint budget

Yes, helper `let`s count. `tools/lint.py` extracts the raw textual body of `def Hn : Prop := ...` after comment stripping and checks:

```python
if len(txt) > 2000:
    errors.append(f"H{i} is longer than 2000 characters")
```

It does not semantic-expand or exclude local `let` helpers. Whitespace compaction matters. Measured on `LeafMinParentShapeShard0` in `LeafMinParentShapeFirst10Test.lean`:

```text
raw pretty-printed body length: 2045
whitespace-compacted body length: 1915
```

So the 1947-class result is plausible only if the endpoint is emitted in compact whitespace form. The key lambda plus q/M/V/D helpers and conjuncts are all inside the counted body. Production generation must emit compact whitespace deliberately; a normally formatted version can exceed 2000 without any semantic change.

Additional critical formatting constraint already confirmed by mother: parenthesize the entire coloring conjunct before `∧`; otherwise a trailing `∧` is parsed inside the preceding implication chain.
