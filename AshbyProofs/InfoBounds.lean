import AshbyProofs.TheoremA

set_option linter.style.header false

/-!
# Backlog item 2: `I(X;M) ≤ H(M) ≤ log₂ |M|`

Companion: the lemma used for Proposition 6(v) (central-regulator bound); chapter Proposition
5(ii) uses it as `I(X;M) ≤ H(M) ≤ C`.

* `entropy_le_logb_card`: the entropy of a law on a finite type is at most `log₂` of its size
  (Jensen for the concave `negMulLog`, uniform weights).
* `mutualInfo_le_entropy_lawM`: `I(X;M) ≤ H(M)`, equivalently `H(X) ≤ H(X,M)`
  (`negMulLog (p·κ) = κ·negMulLog p + p·negMulLog κ`, and `negMulLog κ ≥ 0` on `[0,1]`).
* `mutualInfo_le_logb_card`: the two combined.

Status: proved; statements approved by Qeis and frozen on 18 December 2026.
-/

namespace AshbyProofs.Info

open Real Finset

variable {X M : Type*} [Fintype X] [Fintype M]

/-- `H(p) ≤ log₂ |α|` for every law `p` on a finite type `α`. -/
theorem entropy_le_logb_card {α : Type*} [Fintype α] (p : α → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) : entropy p ≤ logb 2 (Fintype.card α) := by
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  -- Jensen with uniform weights `1/n`
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := (univ : Finset α))
    (w := fun _ => 1 / (Fintype.card α : ℝ)) (p := p)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp)
    (fun a _ => Set.mem_Ici.mpr (hp0 a))
  simp only [smul_eq_mul, ← Finset.mul_sum, hp1, mul_one] at hJ
  -- `negMulLog (1/n) = log n / n`
  have hval : negMulLog (1 / (Fintype.card α : ℝ)) = log (Fintype.card α) / Fintype.card α := by
    rw [negMulLog, one_div, Real.log_inv]; field_simp
  rw [hval] at hJ
  have hsum : ∑ a, negMulLog (p a) ≤ log (Fintype.card α) := by
    have := mul_le_mul_of_nonneg_left hJ hn.le
    rwa [← mul_assoc, mul_one_div_cancel hn.ne', one_mul, mul_div_cancel₀ _ hn.ne'] at this
  unfold entropy
  rw [Real.logb]
  exact div_le_div_of_nonneg_right hsum (Real.log_pos one_lt_two).le

/-- `I(X;M) ≤ H(M)` for a law `pX` and a model kernel `κ`. -/
theorem mutualInfo_le_entropy_lawM (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1) :
    mutualInfo pX κ ≤ entropy (lawM pX κ) := by
  have hk_le : ∀ x m, κ x m ≤ 1 := fun x m => by
    rw [← hk1 x]
    exact Finset.single_le_sum (fun m _ => hk0 x m) (Finset.mem_univ m)
  -- `H(X) ≤ H(X,M)`, termwise in `x`
  have hrow : ∀ x, negMulLog (pX x) ≤ ∑ m, negMulLog (pX x * κ x m) := by
    intro x
    simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, hk1 x, one_mul,
      ← Finset.mul_sum]
    have : 0 ≤ pX x * ∑ m, negMulLog (κ x m) :=
      mul_nonneg (hp0 x) (Finset.sum_nonneg fun m _ => Real.negMulLog_nonneg (hk0 x m) (hk_le x m))
    linarith
  have hjoint : ∑ x, negMulLog (pX x)
      ≤ ∑ xm : X × M, negMulLog (pX xm.1 * κ xm.1 xm.2) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun x _ => hrow x
  have hl : 0 < log 2 := Real.log_pos one_lt_two
  unfold mutualInfo entropy
  have := div_le_div_of_nonneg_right hjoint hl.le
  linarith

/-- `I(X;M) ≤ log₂ |M|`: a model with `|M|` states carries at most `log₂ |M|` bits. -/
theorem mutualInfo_le_logb_card (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1) :
    mutualInfo pX κ ≤ logb 2 (Fintype.card M) := by
  have hM0 : ∀ m, 0 ≤ lawM pX κ m := fun m =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hp0 x) (hk0 x m)
  exact (mutualInfo_le_entropy_lawM pX hp0 κ hk0 hk1).trans
    (entropy_le_logb_card _ hM0 (lawM_sum pX hp1 κ hk1))

end AshbyProofs.Info
