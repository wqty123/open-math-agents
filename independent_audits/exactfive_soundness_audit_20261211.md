
## Packed exact-five certificates and finite completion representation

Packed checker `ExactFiveCertificateCompute.lean` sha256
`96c2cc30316c3c1d114098212181062deae7edd775cc76ab337c846d6e7d3898` compiles rc0.  It is a direct
unpacking wrapper around the already-audited unpacked checker: 3-bit large colors and 4-bit pair
colors in the same deterministic order.  Independent comparison against the previously validated
uncompressed 35,214-row payload showed exact row-by-row agreement for blocks, unpacked large colors,
and unpacked pair colors: **35,214/35,214 match, 0 bad**.

`ExactFiveCertificateSoundness.lean` now includes `exactFivePackedKernelCertificateOK`,
`certificateOfPackedKernelPayload`, and
`exists_subtype_coloring_of_packedKernelPayload_of_family_eq`; all compile rc0 with the three standard
axioms.  `TestPackedExactFiveFirst.lean` evaluates the first packed row through the combined kernel
checker and returns true.

`SplitCertificateCompletionRepresentation.lean` sha256
`7b2adc51d89a9a6fbd9aae726938e93cae7e5865d5772a81d13de13a3506e0c9` independently compiles rc0/three
axioms.  Audit found the representation direction correct: completion is done abstractly in finite
`Fin 12`, then transported by `posEmbedding`; no invalid use of `completionIn` over `ℕ`.

`PackedPermPuncturedEquiv.lean` sha256
`7dbf4df7067d635e3825075783a598f4bf38574b6d9644024253abb3b30b4871` independently compiles rc0 with
only propext/Quot.sound.  Its punctured equivalence and positive-position agreement are directionally
correct for the final hres chain.
