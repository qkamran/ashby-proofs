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
| `Info.margV`, `Info.condEntropy` | CondEntropy.lean | marginal `p_V` and `H(U|V) = H(U,V) − H(V)` on `U × V → ℝ` |
| `Info.condEntropy_eq_sum` | CondEntropy.lean | `H(U|V) = ∑ v, p_V(v)·H(U | V = v)` (needs only `pUV ≥ 0`) |
| `Info.condEntropy_row` | CondEntropy.lean | per-`v`: `∑ u nml p(u,v) − nml p_V(v) = p_V(v)·∑ u nml (p(u,v)/p_V(v))` |
| `Info.condEntropy_nonneg`, `Info.condEntropy_le_logb_card` | CondEntropy.lean | `0 ≤ H(U|V) ≤ log₂ |U|` |
| `Info.jointUW` | DataProcessing.lean | law of `(U, W)` for the Markov chain `U − V − W`: `∑ v, pUV (u, v) * κ v w` |
| `Info.margV_jointUW` | DataProcessing.lean | law of `W` is `∑ v, p_V(v)·κ v w` |
| `Info.condEntropy_data_processing` | DataProcessing.lean | `H(U|V) ≤ H(U|W)` for `U − V − W` (needs `pUV ≥ 0`, `κ` a kernel; no normalisation) |
| `Info.condEntropy_fano` | Fano.lean | `H(U|V) ≤ 1 + Pr[g(V) ≠ U]·log₂|T|` when `U ∈ T` a.s. (Gibbs with weights `1/2`, `1/(2|T|)`) |
| `Info.condEntropy_eq_zero_of_det`, `Info.det_of_condEntropy_eq_zero` | Fano.lean | `H(U|V) = 0` ⇔ `U = g(V)` a.s. |
| `Info.le_margV` | Fano.lean | `p(u,v) ≤ p_V(v)` |
| `Info.compKernel`, `Info.jointKY` | StructureBound.lean | kernel `X → Y → M`; joint law of `(K, Y)` with `K = a*(X)` |
| `Info.jointKY_comp` | StructureBound.lean | `(K, M)` law = `jointUW (K, Y) μ`: the chain `K − Y − M` |
| `Info.errProb_eq_jointKY` | StructureBound.lean | `Pr[E] = ∑ (a, m), p_KM(a, m)·1{pol m ≠ a}` |
| `Info.mutualInfo_eq_sub_condEntropy` | StructureBound.lean | `I(X;M) = H(X) − H(X|M)` |
| `Info.compKernel_nonneg`, `Info.compKernel_sum`, `Info.jointKY_nonneg` | StructureBound.lean | kernel and law facts |
| `Info.levelKernel` | Hierarchy.lean | kernel `X → Y_ℓ` of a chain of report kernels; `levelKernel_nonneg`, `levelKernel_sum` |
| `Info.hierarchy_condEntropy_monotone`, `Info.hierarchy_mutualInfo_antitone` | Hierarchy.lean | `H(K|Y_ℓ)` up, `I(X;Y_ℓ)` down along the chain |
| `Info.entropy_equiv` | Bypass.lean | entropy invariant under relabelling by an `Equiv` |
| `Info.dropW`, `Info.condEntropy_le_dropW`, `Info.condEntropy_dropW_sub_le` | Bypass.lean | `H(U|V) − log₂|W| ≤ H(U|V,W) ≤ H(U|V)` |
| `Info.bypassY`, `Info.jointKY_bypassY` | Bypass.lean | `Y`-kernel of a pair kernel `τ : X → Y × Z`; its `(K, Y)` law is `dropW` of the `(K, (Y, Z))` law |
| `Info.classKernel`, `Info.compKernel_classKernel` | Hysteresis.lean | deterministic kernel of a class map; a model kernel `x ↦ ν (aold x)` is `compKernel (classKernel aold) ν` |
| `Info.prodLaw`, `Info.piMap`, `Info.prodLaw_sum`, `Info.sum_prodLaw_mul_apply` | Recursion.lean | product law of independent parts; `∑ₓ P(x)·g(xᵢ) = ∑ pᵢ·g` |
| `Info.entropy_prodLaw`, `Info.lawK_piMap`, `Info.lawK_sum` | Recursion.lean | `H(∏ pᵢ) = ∑ H(pᵢ)`; class law of a joint map is the product of unit class laws; a class law sums to 1 |
| `Info.regret`, `Info.regret_eq_zero_iff_errProb`, `Info.errProb_eq_zero_iff` | MinimalModel.lean | regret from a loss; under unique minimisers ρ = 0 ⇔ Pr[E] = 0 ⇔ pol(M) = a*(X) a.s. |
| `Info.condEntropy_eq_zero_iff_sufficient`, `Info.sufficient_card` | MinimalModel.lean | `H(K|M) = 0` ⇔ `h(M) = K` a.s.; a sufficient model has `|M| ≥ |K|` under full support |
| `Info.negMulLog_sum_le`, `Info.lawK_comp`, `Info.entropy_lawK_comp_le` | Attenuation.lean | η subadditive on nonnegatives; `H(g(f X)) ≤ H(f X)` |
| `Info.normRegret`, `Info.regret_ge_gap_mul_errProb` | Attenuation.lean | regret of a deterministic norm; `ρ ≥ Δ_min · Pr[E]` |
| `Info.infoK`, `Info.infoK_le_entropy`, `Info.infoK_le_mutualInfo`, `Info.margV_jointKY` | Capacity.lean | `I(K;M) = H(K) − H(K\|M)`; `I(K;M) ≤ H(K)`; Lemma 1 `I(K;M) ≤ I(X;M)`; the `M`-marginal of `(K,M)` is `lawM` |
| `Info.capK`, `Info.cap` | Capacity.lean | `maxᵢ I(K;Mᵢ)`, `maxᵢ I(X;Mᵢ)` over a finite class (`Finset.sup'`) |
| `Info.expLoss`, `Info.rLoss`, `Info.bayesLoss`, `Info.bayesLoss_eq_sum_min`, `Info.bayesLoss_le_rLoss` | Garbling.lean | expected loss of a deterministic / randomised rule under a structure; the best rule is signal-by-signal minimisation; randomising does not help |
| `Info.garbleRule`, `Info.garble_expLoss` | Garbling.lean | a rule on `Z` run on `Y` through `γ` is a randomised rule with the same expected loss |
| `Info.rhoStar`, `Info.regretSet`, `Info.regretSet_mem`, `Info.rhoStar_le_regret` | InfoRegret.lean | ρ*(R) as `sInf` over regulators on `Fin n`; any finite model set is admitted through `Fintype.equivFin` |
| `Info.mutualInfo_const`, `Info.regret_const` | InfoRegret.lean | a one-state constant regulator has I = 0 and regret `E[L(a,X)] − R*` |
| `Info.mixKernel`, `Info.mutualInfo_mix`, `Info.regret_mix` | InfoRegret.lean | time sharing on `M₁ ⊕ M₂`: I and ρ are the `a, b` mixtures |
| `Info.sum_negMulLog_mul` | InfoRegret.lean | `∑ η(t fᵢ) = t ∑ η(fᵢ) + (∑ fᵢ) η(t)` |
| `Info.phiGap`, `Info.regret_ge_phiGap`, `Info.phiGap_mono`, `Info.gap_mul_le_phiGap` | InfoRegret.lean | Φ as `sInf`; ρ ≥ Φ(Pr[E]); monotone; Φ(p) ≥ Δ_min p |
| `Info.sum_lawK`, `Info.errProb_le_one`, `Info.logb_card_nonneg` | InfoRegret.lean | `∑ Pr[K=k] = ∑ pX`; `Pr[E] ≤ ∑ pX`; `0 ≤ log₂ n` |
| `Info.gibbs_eq_of_le` | RhoZero.lean | equality case: `w(log w − log q) − (w − q) ≤ 0` ⇒ `w = q` |
| `Info.mutualInfo_gap_sum` | RhoZero.lean | `I(X;M)·ln 2 = ∑ₓ∑ₘ` of non-negative Gibbs gaps; gives `I ≥ 0` and `I = 0 ⇒` independence |
| `Info.lawM_nonneg`, `Info.joint_pos_imp` | RhoZero.lean | `p_M ≥ 0`; `p(x,m) > 0 ⇒ p(x)p(m) > 0` |

## CareProofs
- `CareProofs.nat_isLittleO_mul_log`: `N = o(N log N)` on ℕ (via `isLittleO_one_left_iff`, log → ∞).
- `CareProofs.nat_mul_log_isLittleO_rpow`: `N log N = o(N^{3/2})` (via `isLittleO_log_rpow_atTop`, `rpow_add`).
- `CareProofs.gap_theta_regimeI/II`: from `N log(1+ε₀δ) ≤ G ≤ N log(1+ε₁δ) + C·N`, bounded δ gives Θ(N), δ ≍ N gives Θ(N log N).
- `CareProofs.log_ratio_pos_iff`: S ⊆ T, μ T < ∞, μ S ≠ 0 ⇒ (0 < log(μT/μS) ↔ μ(T \ S) ≠ 0); private `toReal_split` gives μT = μS + μ(T\S) in ℝ.
- `CareProofs.kl_nonneg`, `kl_eq_zero_iff`: Gibbs' inequality on a finite type with equality case, from per-term `term_ge`/`term_gt` (`p − q ≤ p log(p/q)`, strict unless p = q).
- `CareProofs.kl_habit_eq`: tilting identity KL(π‖h) = KL(π‖gibbs λ) + λ E_π[V] − log Z(λ).
- `CareProofs.isMaxOn_affine_iff`, `depth0_recovery`: positive affine maps preserve maximisers; argmax over S of a·u∘π₀ + b ↔ argmax of u over π₀ '' S (`Set.forall_mem_image`).
- `CareProofs.budget_le_of_utility_ge`: local non-satiation + budget-optimal x + u x ≤ u y ⇒ w ≤ p·y (open strict budget set, `Metric.isOpen_iff`).
- `CareProofs.first_welfare`: sum the per-agent value inequalities (`Finset.sum_lt_sum`), `value_sum` turns Σ p·xᵢ into p·Σxᵢ, feasibility gives a contradiction.
- `CareProofs.norm_exp_le`: ‖exp X‖ ≤ Real.exp ‖X‖ with `NormOneClass` (series: `exp_eq_tsum ℝ`, `norm_tsum_le_tsum_norm`, `Real.exp_eq_exp_ℝ`, `exp_eq_tsum_div`); no completeness needed.
- `CareProofs.commute_of_exp_smul_mul`: compare second derivatives at 0 of t ↦ exp(t(F+P)) and t ↦ exp(tF)exp(tP) (`hasDerivAt_exp_smul_const`, `HasDerivAt.fun_mul`, `.mul_const`, `HasDerivAt.unique`), then cancel with `add_left_cancel`/`add_right_cancel`.
- `CareProofs.representer_project`: projection onto `span ℝ (range k)` (`starProjection`, finite-dim via `FiniteDimensional.span_of_finite`) keeps every ⟪k j, ·⟫, shrinks the norm, strictly off the span (`mem_iff_norm_starProjection`); coefficients from `(Submodule.mem_span_range_iff_exists_fun ℝ).mp`.
- `CareProofs.le_add_fderiv_of_concaveOn`: concave f on s, HasFDerivWithinAt f f' s x ⇒ f y ≤ f x + f'(y − x). Proof: path γ t = x + t•(y−x), `comp_hasDerivWithinAt` on Icc 0 1, restrict to Ioc 0 1, `hasDerivWithinAt_iff_tendsto_slope'`, `left_nhdsWithin_Ioc_neBot`, `ge_of_tendsto`.
- `CareProofs.vi_of_isCareEquilibrium`: Fermat on convex sets via `IsMaxOn.isLocalMaxOn.hasFDerivWithinAt_nonpos` and `sub_mem_posTangentConeAt_of_segment_subset`.
- `CareProofs.linearCouplingGap_ge`: concave chord `(x/S) log(1+ε₀S) ≤ log(1+ε₀x)` on [0,S] from `strictConcaveOn_log_Ioi.concaveOn.2` with endpoints 1 and 1+ε₀S; sum of (S−δ_i)/S is N−1.
- `CareProofs.sharp_regimeI/II`: reuse frozen `gap_theta_regimeI/II` by supplying the hypotheses for an explicit sequence (ε₀ := ε/2 absorbs the (N−1)/N factor for N ≥ 2).
