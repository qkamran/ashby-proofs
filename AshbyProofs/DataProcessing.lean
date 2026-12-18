import AshbyProofs.CondEntropy

set_option linter.style.header false

/-!
# Backlog item 5: data processing for conditional entropy

Companion Lemma 8. If `U − V − W` is a Markov chain, then `H(U|V) ≤ H(U|W)`: processing `V`
into `W` cannot reduce the uncertainty about `U`.

The Markov chain is given in kernel form: a joint law `pUV` on `U × V` and a kernel
`κ v w = Pr[W = w | V = v]`, so that `W` depends on `(U, V)` through `V` alone. The joint law of
`(U, W)` is then `jointUW pUV κ (u, w) = ∑ v, pUV (u, v) * κ v w`.

* `jointUW` (definition): the law of `(U, W)`;
* `margV_jointUW`: the law of `W` is `∑ v, p_V(v) · κ v w`;
* `condEntropy_data_processing`: `H(U|V) ≤ H(U|W)`.

Proof: for each `w`, the conditional law of `U` given `W = w` is a mixture of the conditional
laws of `U` given `V = v`, with weights `Pr[V = v | W = w]`; entropy is concave (Jensen for
`negMulLog`), so the mixture has at least the average entropy. Averaging over `w` gives the
result. No normalisation `∑ pUV = 1` is needed.

Status: proved; definition and statements approved by Qeis and frozen on 18 December 2026.
(freeze.py locks the theorem statements; the definition `jointUW` is not locked by the script
and must not be changed.)
-/

namespace AshbyProofs.Info

open Real Finset

variable {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]

/-- Joint law of `(U, W)` for the Markov chain `U − V − W`,
    with kernel `κ v w = Pr[W = w | V = v]`. -/
noncomputable def jointUW (pUV : U × V → ℝ) (κ : V → W → ℝ) : U × W → ℝ :=
  fun uw => ∑ v, pUV (uw.1, v) * κ v uw.2

omit [Fintype W] in
/-- The law of `W` is `∑ v, p_V(v) · κ v w`. -/
theorem margV_jointUW (pUV : U × V → ℝ) (κ : V → W → ℝ) (w : W) :
    margV (jointUW pUV κ) w = ∑ v, margV pUV v * κ v w := by
  unfold margV jointUW
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]

/-- Data processing for conditional entropy: if `U − V − W` is Markov, `H(U|V) ≤ H(U|W)`. -/
theorem condEntropy_data_processing (pUV : U × V → ℝ) (h0 : ∀ uv, 0 ≤ pUV uv)
    (κ : V → W → ℝ) (hk0 : ∀ v w, 0 ≤ κ v w) (hk1 : ∀ v, ∑ w, κ v w = 1) :
    condEntropy pUV ≤ condEntropy (jointUW pUV κ) := by
  set pV := margV pUV with hpV
  set pUW := jointUW pUV κ with hpUW
  set q := margV pUW with hq_def
  have hq : ∀ w, q w = ∑ v, pV v * κ v w := fun w => margV_jointUW pUV κ w
  have hV0 : ∀ v, 0 ≤ pV v := fun v => Finset.sum_nonneg fun u _ => h0 (u, v)
  have hUW0 : ∀ uw, 0 ≤ pUW uw := fun uw =>
    Finset.sum_nonneg fun v _ => mul_nonneg (h0 _) (hk0 _ _)
  have hzero : ∀ v, pV v = 0 → ∀ u, pUV (u, v) = 0 := fun v hv u =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => h0 (u, v))).1 hv u (mem_univ u)
  -- `S v` is `ln 2 · H(U | V = v)`
  set S : V → ℝ := fun v => ∑ u, negMulLog (pUV (u, v) / pV v) with hS
  have hS0 : ∀ v, 0 ≤ S v := fun v => Finset.sum_nonneg fun u _ => by
    have hle : pUV (u, v) ≤ pV v :=
      Finset.single_le_sum (f := fun u => pUV (u, v)) (fun u _ => h0 (u, v)) (mem_univ u)
    exact Real.negMulLog_nonneg (div_nonneg (h0 _) (hV0 v)) (div_le_one_of_le₀ hle (hV0 v))
  -- per `w`: Jensen for the mixture
  have hw : ∀ w, ∑ v, pV v * κ v w * S v
      ≤ q w * ∑ u, negMulLog (pUW (u, w) / q w) := by
    intro w
    by_cases hqw : q w = 0
    · have hz : ∀ v, pV v * κ v w = 0 := fun v =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => mul_nonneg (hV0 v) (hk0 v w))).1
          ((hq w).symm.trans hqw) v (mem_univ v)
      simp [hz, hqw]
    have hqnn : 0 ≤ q w := by
      rw [hq w]; exact Finset.sum_nonneg fun v _ => mul_nonneg (hV0 v) (hk0 v w)
    have hqpos : 0 < q w := lt_of_le_of_ne hqnn (Ne.symm hqw)
    set lam : V → ℝ := fun v => pV v * κ v w / q w with hlam
    have hlam0 : ∀ v ∈ (univ : Finset V), 0 ≤ lam v := fun v _ =>
      div_nonneg (mul_nonneg (hV0 v) (hk0 v w)) hqpos.le
    have hlam1 : ∑ v, lam v = 1 := by
      rw [hlam, ← Finset.sum_div, ← hq w, div_self hqw]
    have hmix : ∀ u, pUW (u, w) / q w = ∑ v, lam v * (pUV (u, v) / pV v) := by
      intro u
      rw [hpUW, jointUW, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : pV v = 0
      · simp [hzero v hv u, hv, hlam]
      · rw [hlam]; field_simp
    have hJ : ∀ u, ∑ v, lam v * negMulLog (pUV (u, v) / pV v)
        ≤ negMulLog (pUW (u, w) / q w) := by
      intro u
      have := Real.concaveOn_negMulLog.le_map_sum (t := (univ : Finset V)) (w := lam)
        (p := fun v => pUV (u, v) / pV v) hlam0 hlam1
        (fun v _ => Set.mem_Ici.mpr (div_nonneg (h0 _) (hV0 v)))
      simp only [smul_eq_mul] at this
      rw [hmix u]; exact this
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset U)) => hJ u
    rw [Finset.sum_comm] at hsum
    have hL : ∑ v, pV v * κ v w * S v = q w * ∑ v, ∑ u, lam v * negMulLog (pUV (u, v) / pV v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hS, ← Finset.mul_sum, hlam]
      field_simp
    rw [hL]
    exact mul_le_mul_of_nonneg_left hsum hqpos.le
  -- average over `w`
  have hnat : ∑ v, pV v * S v ≤ ∑ w, q w * ∑ u, negMulLog (pUW (u, w) / q w) := by
    calc ∑ v, pV v * S v = ∑ w, ∑ v, pV v * κ v w * S v := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum, hk1 v, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun w _ => hw w
  have hl : 0 < log 2 := Real.log_pos one_lt_two
  rw [condEntropy_eq_sum pUV h0, condEntropy_eq_sum pUW hUW0]
  unfold entropy
  simp only [mul_div_assoc', ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hnat hl.le

end AshbyProofs.Info
