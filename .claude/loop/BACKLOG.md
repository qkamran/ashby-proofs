# Backlog (dependency order). Status: todo · proposed · in progress · checked · blocked · not planned
# Paper refs: chapter (c) / companion 3rd ed. (C). Take the first `todo` whose deps are checked.

| # | Item | Paper | Deps | Status | Next step |
|---|---|---|---|---|---|
| 1 | Norm converse as a corollary of `requisite_info_converse` (the Lean theorem never uses optimality of `astar`) | c Prop 2(i); C Lemma 7, Prop 3(i) | — | checked | Done 2026-12-18 in Normative.lean; statements approved by Qeis and frozen 2026-12-18. |
| 2 | `I(X;M) ≤ H(M) ≤ log₂ |M|` | C Lemma for Prop 6(v) | — | checked | Done 2026-12-18 in InfoBounds.lean; statements approved by Qeis and frozen 2026-12-18. Unblocks item 3. |
| 3 | Central-regulator bound | c Prop 5(ii); C Prop 6(v) | 2 | checked | Done 2026-12-18 in Central.lean: `central_regulator_bound`, general form with H(K) and log₂|K|. The Σᵢ form of Eq. (39) follows once item 10 gives H(K) = Σ H(Kᵢ) for n units. Statement approved by Qeis and frozen 2026-12-18. |
| 4 | Conditional entropy `H(U|V)` for a joint law on finite types; `H(U|V) = H(U,V) − H(V)`; non-negativity | C §1 notation | — | checked | Done 2026-12-18 in CondEntropy.lean: `margV`, `condEntropy`, chain rule, averaged form `∑ p_V(v)·H(U|V=v)`, `0 ≤ H(U|V) ≤ log₂|U|`. All three checks pass. Definitions and statements approved by Qeis and frozen 2026-12-18. Unblocks item 5. |
| 5 | Data processing for conditional entropy: `U − V − W` Markov ⇒ `H(U|V) ≤ H(U|W)` | C Lemma 8 | 4 | checked | Done 2026-12-18 in DataProcessing.lean: `jointUW` (Markov chain in kernel form), `margV_jointUW`, `condEntropy_data_processing`. Proved by Jensen (concavity of entropy over the mixture), not Gibbs. All three checks pass. Definition and statements approved by Qeis and frozen 2026-12-18. Unblocks items 6, 7, 8. |
| 6 | Theorem 6 (structure bound) | c Thm 6; C Thm 7 | 5, converse | checked | Done 2026-12-18 in Fano.lean (conditional Fano, zero-entropy ⇔ determined) and StructureBound.lean (`compKernel`, `jointKY`; Eq. (33) both parts, Eq. (34) error bound, zero-regret iff). Not done: ρ ≥ ρ*(I(X;Y_S)) (needs item 14). All three checks pass. Definitions and statements approved by Qeis and frozen 2026-12-18. |
| 7 | Theorem 8 (i)–(ii) hierarchy | c Thm 8; C Thm 9 | 5 | checked | Done 2026-12-18 in Hierarchy.lean: `levelKernel` (chain of report kernels), Eq. (36) both chains, error bound by level and its monotonicity, zero-error levels an initial segment (information form, via `zero_levels_initial_segment`). One signal type for all levels. All three checks pass. Definition and statements approved by Qeis and frozen 2026-12-18. |
| 8 | Proposition 4 (filters, bypass) | c Prop 4; C Prop 5 | 4, 5, 2 | checked | Done 2026-12-18 in Bypass.lean: general `dropW` lemmas (H(U|V,W) ≤ H(U|V) ≤ H(U|V,W) + log₂|W|); (i) filters raise H(K|·) and the error bound; (ii) Eq. (37) with `bypassY`; a zero-error bypass carries ≥ H(K|Y) bits. All three checks pass. Definitions and statements approved by Qeis and frozen 2026-12-18. |
| 9 | Proposition 6 hysteresis | c Prop 6; C Prop 7 | 5, 6, 8 | todo | Theorem 6 with `K_old` as the structure. |
| 10 | Proposition 5 n units, entropy additivity by induction | c Prop 5; C Prop 6(iii) | — | todo | Induct with `entBits_prod`. |
| 11 | Theorem 2 stochastic (sufficiency ⇔ zero regret) | c Thm 2; C Thm 3 | 4 | todo | Kernel form of `minimal_model`. |
| 12 | Proposition 3 normative attenuation (entropy order, regret iff) | c Prop 3; C Prop 4 | 4, 11 | todo | (i) from `H(f U) ≤ H(U)`; (iv) combinatorial. |
| 13 | Capacity theorem | c Thm 4; C Thm 5 | 11 | todo | Sup over a finite class first. |
| 14 | Information–regret function ρ*, Φ | c Remark 1; C Thm 2, Prop 1 | 11 | todo | Hardest; defer. |
| 15 | Theorem 7 easy direction (garbling ⇒ no worse) | c Thm 7; C Thm 8 | — | todo | Matrix composition; the converse is Blackwell's theorem, not planned. |
| — | Holevo, Nayak bounds | C Lemmas 5–6 | — | not planned | Mathlib lacks the quantum theory. |
