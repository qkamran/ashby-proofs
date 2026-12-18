# Proved helper lemmas (reuse before writing new ones)

| Lemma | File | Use |
|---|---|---|
| `Info.gibbs_term` | TheoremA.lean | `0 < w → 0 < q → w - q ≤ w * (log w - log q)` |
| `Info.fiber_sum` | TheoremA.lean | regroup `∑ x ∑ m pX·pM/pK(a* x)·h (a* x) m` by classes |
| `Info.sum_ratio_le_card` | TheoremA.lean | `∑ k pK k / pK k ≤ |image a*|` |
| `Info.deficit_ge` | TheoremA.lean | `∑ w log c ≤ ln2·(I(X;M) − H(K))` whenever `∑ pX·pM·c/pK ≤ 1`; the engine for converse-type bounds |
| `Info.errProb_nonneg` | TheoremA.lean | `0 ≤ Pr[E]` |
| `Info.lawM_sum` | TheoremA.lean | `∑ m lawM m = 1` |
| `Info.sum_policy_mass` | TheoremA.lean | `∑ k ∑ m pM m·1{pol m = k} = 1` |
| `Structure.entBits_prod` | Structure.lean | entropy of a product law adds |
| `Structure.zero_levels_initial_segment` | Structure.lean | monotone non-negative sequence: zero at ℓ ⇒ zero below |
| `Info.entropy_le_logb_card` | InfoBounds.lean | `H(p) ≤ log₂ |α|` for any law on a finite type |
| `Info.mutualInfo_le_entropy_lawM` | InfoBounds.lean | `I(X;M) ≤ H(M)` (needs only `pX ≥ 0`, `κ` a kernel) |
| `Info.mutualInfo_le_logb_card` | InfoBounds.lean | `I(X;M) ≤ log₂ |M|` |
