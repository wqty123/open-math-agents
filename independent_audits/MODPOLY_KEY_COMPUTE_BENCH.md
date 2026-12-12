# Modular invariant key compute benchmark

Audit result, not production evidence.

The kernel-style scalar Lean key computation is correct but too slow for naive per-row validation:

- baseline module with imports/data definitions but no computation theorem: 4.32 s / 6.80 GB;
- one K6 key plus one K11 key theorem: 4.48 s / 6.83 GB total;
- 100 K11 rows in one pure `decide +kernel` list equality: 9.93 s / 7.82 GB total;
- incremental cost over baseline: about 5.6 s for 100 rows, i.e. roughly **55-56 ms per K11 row** in this audit environment.

The first-row key exactly matched the kernel session's independent value: `3954019851801679345075` for masks `[7,56,73,448,1537,6145]`; the sampled K11 key was `4045039862255731711210` for masks `[7,56,73,100,138,145,289,448,530,1537,6152]`.

Implication: thousands of scalar per-row key evaluations would dominate a leaf and are not production-viable. Production must either plane-native/vectorize key validation, prevalidate witness key planes structurally, or redesign scan coverage so strong lane-local evidence avoids most explicit key computation. This cost is independent of the successful inline-key lint shape result.
