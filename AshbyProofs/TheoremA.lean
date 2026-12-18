import Mathlib

set_option linter.style.header false

/-!
# Theorem A: requisite informational variety (statement stage)

Kamran & Baretto, proofs companion, third edition (December 2026), Theorem 1.
Finite alphabets, entropy in bits.
Status: all three parts are proved. The converse (Fano form, with `I(X;M)`) and the exact
case are proved directly by Gibbs' inequality (`log t ≤ t - 1`) applied to comparison
weights, which yields the data-processing step and Fano's bound in one inequality.
-/

namespace AshbyProofs.Info

open Real Finset

variable {X M A : Type*} [Fintype X] [Fintype M] [Fintype A] [DecidableEq A]

/-- Shannon entropy in bits of a finite weight function `p` (a law when `p ≥ 0`, `∑ p = 1`). -/
noncomputable def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  (∑ a, negMulLog (p a)) / log 2

/-- Law of the decision-relevant class `K = a*(X)`, indexed by the optimal action. -/
noncomputable def lawK (pX : X → ℝ) (astar : X → A) : A → ℝ :=
  fun a => ∑ x ∈ univ.filter (fun x => astar x = a), pX x

/-- Law of the model state `M`, for model kernel `κ x m = Pr[M = m | X = x]`. -/
noncomputable def lawM (pX : X → ℝ) (κ : X → M → ℝ) : M → ℝ :=
  fun m => ∑ x, pX x * κ x m

/-- Mutual information `I(X;M) = H(X) + H(M) - H(X,M)` in bits. -/
noncomputable def mutualInfo (pX : X → ℝ) (κ : X → M → ℝ) : ℝ :=
  entropy pX + entropy (lawM pX κ) - entropy (fun xm : X × M => pX xm.1 * κ xm.1 xm.2)

/-- Probability of a suboptimal action `Pr[pol(M) ≠ a*(X)]`. -/
noncomputable def errProb (pX : X → ℝ) (κ : X → M → ℝ) (astar : X → A) (pol : M → A) : ℝ :=
  ∑ x, ∑ m, pX x * κ x m * (if pol m = astar x then 0 else 1)

/-! ## Lemmas for the converse: an information-deficit bound by Gibbs' inequality -/

/-- Gibbs step: for `w > 0`, `q > 0`, `w - q ≤ w * (log w - log q)` (from `log t ≤ t - 1`). -/
lemma gibbs_term {w q : ℝ} (hw : 0 < w) (hq : 0 < q) : w - q ≤ w * (log w - log q) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq hw)
  rw [Real.log_div hq.ne' hw.ne'] at h
  have : w * (log q - log w) ≤ w * (q / w - 1) := mul_le_mul_of_nonneg_left h hw.le
  have e : w * (q / w - 1) = q - w := by field_simp
  rw [e] at this
  rw [mul_sub]
  linarith

/-- Regrouping a double sum by the fibres of `astar`. -/
lemma fiber_sum (pX : X → ℝ) (pM : M → ℝ) (astar : X → A) (h : A → M → ℝ) :
    ∑ x, ∑ m, pX x * pM m / lawK pX astar (astar x) * h (astar x) m
      = ∑ k, lawK pX astar k / lawK pX astar k * ∑ m, pM m * h k m := by
  have h1 : ∀ x, ∑ m, pX x * pM m / lawK pX astar (astar x) * h (astar x) m
      = pX x / lawK pX astar (astar x) * ∑ m, pM m * h (astar x) m := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  simp only [h1]
  rw [← Finset.sum_fiberwise Finset.univ astar
    (fun x => pX x / lawK pX astar (astar x) * ∑ m, pM m * h (astar x) m)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : ∑ x ∈ univ with astar x = k,
      pX x / lawK pX astar (astar x) * ∑ m, pM m * h (astar x) m
      = ∑ x ∈ univ with astar x = k, pX x / lawK pX astar k * ∑ m, pM m * h k m := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2]
  rw [h2, ← Finset.sum_mul, ← Finset.sum_div]
  rfl

/-- The number of classes of positive probability is at most `|K| = |image a*|`. -/
lemma sum_ratio_le_card (pX : X → ℝ) (astar : X → A) :
    ∑ k, lawK pX astar k / lawK pX astar k ≤ ((univ.image astar).card : ℝ) := by
  rw [← Finset.sum_subset (Finset.subset_univ (univ.image astar))]
  · calc ∑ k ∈ univ.image astar, lawK pX astar k / lawK pX astar k
        ≤ ∑ _k ∈ univ.image astar, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => div_self_le_one _
      _ = ((univ.image astar).card : ℝ) := by simp
  · intro k _ hk
    have : lawK pX astar k = 0 := by
      unfold lawK
      refine Finset.sum_eq_zero fun x hx => ?_
      exact absurd ((Finset.mem_filter.1 hx).2 ▸ Finset.mem_image_of_mem astar
        (Finset.mem_univ x)) hk
    simp [this]

/-- Information-deficit bound. For comparison weights `c` that are positive wherever the joint
law is, and whose induced weights `pX·pM·c/p_K` have total mass at most one,
`∑ w log c ≤ (H(X) + H(M) - H(X,M) - H(K))` in nats. -/
lemma deficit_ge (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1)
    (astar : X → A) (c : X → M → ℝ) (hc0 : ∀ x m, 0 ≤ c x m)
    (hcpos : ∀ x m, 0 < pX x * κ x m → 0 < c x m)
    (hcsum : ∑ x, ∑ m, pX x * lawM pX κ m / lawK pX astar (astar x) * c x m ≤ 1) :
    ∑ x, ∑ m, pX x * κ x m * log (c x m)
      ≤ (∑ x, negMulLog (pX x) + ∑ m, negMulLog (lawM pX κ m)
          - ∑ xm : X × M, negMulLog (pX xm.1 * κ xm.1 xm.2))
        - ∑ a, negMulLog (lawK pX astar a) := by
  set w : X → M → ℝ := fun x m => pX x * κ x m with hw_def
  set pM := lawM pX κ with hpM
  set r := lawK pX astar with hr
  have hw0 : ∀ x m, 0 ≤ w x m := fun x m => mul_nonneg (hp0 x) (hk0 x m)
  have hwx : ∀ x, ∑ m, w x m = pX x := fun x => by
    simp only [hw_def]; rw [← Finset.mul_sum, hk1 x, mul_one]
  have hwsum : ∑ x, ∑ m, w x m = 1 := by simp only [hwx, hp1]
  have hpX_pos : ∀ x m, 0 < w x m → 0 < pX x := by
    intro x m h
    rcases (hp0 x).lt_or_eq with h' | h'
    · exact h'
    · simp [hw_def, ← h'] at h
  have hpM_pos : ∀ x m, 0 < w x m → 0 < pM m := by
    intro x m h
    have : w x m ≤ pM m := by
      simp only [hpM, lawM]
      exact Finset.single_le_sum (f := fun x => pX x * κ x m)
        (fun x _ => hw0 x m) (Finset.mem_univ x)
    linarith
  have hr_ge : ∀ x, pX x ≤ r (astar x) := by
    intro x
    simp only [hr, lawK]
    exact Finset.single_le_sum (fun y _ => hp0 y) (by simp)
  have hr_pos : ∀ x m, 0 < w x m → 0 < r (astar x) :=
    fun x m h => lt_of_lt_of_le (hpX_pos x m h) (hr_ge x)
  have hpM0 : ∀ m, 0 ≤ pM m := fun m => Finset.sum_nonneg fun y _ => hw0 y m
  have hSX : ∑ x, negMulLog (pX x) = ∑ x, ∑ m, -(w x m * log (pX x)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hwx, Real.negMulLog, neg_mul]
  have hSM : ∑ m, negMulLog (pM m) = ∑ x, ∑ m, -(w x m * log (pM m)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, Real.negMulLog, neg_mul]
    rfl
  have hSr : ∑ a, negMulLog (r a) = ∑ x, ∑ m, -(w x m * log (r (astar x))) := by
    have h1 : ∀ x, ∑ m, -(w x m * log (r (astar x))) = -(pX x * log (r (astar x))) := by
      intro x; rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hwx]
    simp only [h1]
    rw [← Finset.sum_fiberwise Finset.univ astar (fun x => -(pX x * log (r (astar x))))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : ∑ x ∈ univ with astar x = a, -(pX x * log (r (astar x)))
        = ∑ x ∈ univ with astar x = a, -(pX x * log (r a)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2]
    rw [h2, Finset.sum_neg_distrib, ← Finset.sum_mul, Real.negMulLog, neg_mul]
    rfl
  have hSW : ∑ xm : X × M, negMulLog (pX xm.1 * κ xm.1 xm.2)
      = ∑ x, ∑ m, -(w x m * log (w x m)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => ?_
    rw [Real.negMulLog, neg_mul]
  set q : X → M → ℝ := fun x m => pX x * pM m / r (astar x) * c x m with hq_def
  have hq0 : ∀ x m, 0 ≤ q x m := fun x m =>
    mul_nonneg (div_nonneg (mul_nonneg (hp0 x) (hpM0 m)) (le_trans (hp0 x) (hr_ge x))) (hc0 x m)
  have hterm : ∀ x m, w x m * log (c x m) + (w x m - q x m)
      ≤ w x m * (log (w x m) - log (pX x) - log (pM m) + log (r (astar x))) := by
    intro x m
    rcases (hw0 x m).lt_or_eq with hpos | hzero
    · have hX := hpX_pos x m hpos
      have hM := hpM_pos x m hpos
      have hR := hr_pos x m hpos
      have hC := hcpos x m hpos
      have hqpos : 0 < q x m := by simp only [hq_def]; positivity
      have hlog : log (q x m)
          = log (pX x) + log (pM m) - log (r (astar x)) + log (c x m) := by
        simp only [hq_def]
        rw [Real.log_mul (by positivity) hC.ne', Real.log_div (by positivity) hR.ne',
          Real.log_mul hX.ne' hM.ne']
      have := gibbs_term hpos hqpos
      rw [hlog] at this
      linarith
    · rw [← hzero]
      simp only [zero_mul, zero_sub, zero_add]
      linarith [hq0 x m]
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ univ) =>
    Finset.sum_le_sum fun m (_ : m ∈ univ) => hterm x m
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hwsum] at hsum
  have hqsum : ∑ x, ∑ m, q x m ≤ 1 := hcsum
  have expand : ∑ x, ∑ m,
      w x m * (log (w x m) - log (pX x) - log (pM m) + log (r (astar x)))
      = (∑ x, ∑ m, -(w x m * log (pX x))) + (∑ x, ∑ m, -(w x m * log (pM m)))
        - (∑ x, ∑ m, -(w x m * log (w x m))) - ∑ x, ∑ m, -(w x m * log (r (astar x))) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hSX, hSM, hSr, hSW]
  linarith

omit [Fintype A] in
lemma errProb_nonneg (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (κ : X → M → ℝ)
    (hk0 : ∀ x m, 0 ≤ κ x m) (astar : X → A) (pol : M → A) :
    0 ≤ errProb pX κ astar pol :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (hp0 x) (hk0 x m)) (by split_ifs <;> norm_num)

lemma lawM_sum (pX : X → ℝ) (hp1 : ∑ x, pX x = 1) (κ : X → M → ℝ)
    (hk1 : ∀ x, ∑ m, κ x m = 1) : ∑ m, lawM pX κ m = 1 := by
  simp only [lawM]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hk1, mul_one, hp1]

/-- Mass of the actions the policy maps to class `k`: `g k = Pr[pol(M) = k]`; they sum to one. -/
lemma sum_policy_mass (pM : M → ℝ) (hpM : ∑ m, pM m = 1) (pol : M → A) :
    ∑ k, ∑ m, pM m * (if pol m = k then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact hpM

/-- Theorem A (i), converse:
`Pr[E] ≥ (H(K) - I(X;M) - 1) / log₂ |K|`. -/
theorem requisite_info_converse (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1)
    (astar : X → A) (pol : M → A) :
    (entropy (lawK pX astar) - mutualInfo pX κ - 1) / logb 2 (univ.image astar).card
      ≤ errProb pX κ astar pol := by
  set N : ℝ := ((univ.image astar).card : ℝ) with hN
  set pM := lawM pX κ with hpM
  set r := lawK pX astar with hr
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hNpos : ∀ x : X, 1 ≤ N := fun x => by
    have : 0 < (univ.image astar).card :=
      Finset.card_pos.2 ⟨astar x, Finset.mem_image_of_mem astar (Finset.mem_univ x)⟩
    simp only [hN]; exact_mod_cast this
  have hpM0 : ∀ m, 0 ≤ pM m := fun m =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hp0 y) (hk0 y m)
  have hpMsum : ∑ m, pM m = 1 := lawM_sum pX hp1 κ hk1
  set h : A → M → ℝ := fun k m => if pol m = k then 1 / 2 else 1 / (2 * N) with hh
  set c : X → M → ℝ := fun x m => h (astar x) m with hc
  have hc0 : ∀ x m, 0 ≤ c x m := fun x m => by
    simp only [hc, hh]; split_ifs <;> positivity
  have hcpos : ∀ x m, 0 < pX x * κ x m → 0 < c x m := fun x m _ => by
    have := hNpos x
    simp only [hc, hh]; split_ifs <;> positivity
  have hcsum : ∑ x, ∑ m, pX x * pM m / r (astar x) * c x m ≤ 1 := by
    have e := fiber_sum pX pM astar h
    simp only [hc]
    rw [e]
    have hrow : ∀ k, ∑ m, pM m * h k m
        ≤ 1 / 2 * ∑ m, pM m * (if pol m = k then (1 : ℝ) else 0) + 1 / (2 * N) := by
      intro k
      have : ∀ m, pM m * h k m
          ≤ 1 / 2 * (pM m * (if pol m = k then (1 : ℝ) else 0)) + 1 / (2 * N) * pM m := by
        intro m
        simp only [hh]
        split_ifs
        · nlinarith [hpM0 m, show (0 : ℝ) ≤ 1 / (2 * N) by positivity]
        · simp only [mul_zero, zero_add]; rw [mul_comm]
      calc ∑ m, pM m * h k m
          ≤ ∑ m, (1 / 2 * (pM m * (if pol m = k then (1 : ℝ) else 0)) + 1 / (2 * N) * pM m) :=
            Finset.sum_le_sum fun m _ => this m
        _ = 1 / 2 * ∑ m, pM m * (if pol m = k then (1 : ℝ) else 0) + 1 / (2 * N) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpMsum, mul_one]
    have hratio0 : ∀ k, 0 ≤ r k / r k := fun k => by
      have : 0 ≤ r k := Finset.sum_nonneg fun y _ => hp0 y
      positivity
    have hg0 : ∀ k, 0 ≤ ∑ m, pM m * (if pol m = k then (1 : ℝ) else 0) := fun k =>
      Finset.sum_nonneg fun m _ => mul_nonneg (hpM0 m) (by split_ifs <;> norm_num)
    calc ∑ k, r k / r k * ∑ m, pM m * h k m
        ≤ ∑ k, r k / r k *
            (1 / 2 * ∑ m, pM m * (if pol m = k then (1 : ℝ) else 0) + 1 / (2 * N)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrow k) (hratio0 k)
      _ = 1 / 2 * ∑ k, r k / r k * ∑ m, pM m * (if pol m = k then (1 : ℝ) else 0)
            + 1 / (2 * N) * ∑ k, r k / r k := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ ≤ 1 / 2 * ∑ k, ∑ m, pM m * (if pol m = k then (1 : ℝ) else 0)
            + 1 / (2 * N) * N := by
          gcongr with k
          · exact mul_le_of_le_one_left (hg0 k) (div_self_le_one _)
          · exact sum_ratio_le_card pX astar
      _ ≤ 1 := by
          rw [sum_policy_mass pM hpMsum pol]
          rcases hN0.lt_or_eq with hpos | hzero
          · have hx : 1 / (2 * N) * N = 1 / 2 := by field_simp
            rw [hx]; norm_num
          · rw [← hzero]; norm_num
  have hdef := deficit_ge pX hp0 hp1 κ hk0 hk1 astar c hc0 hcpos hcsum
  -- evaluate ∑ w log c
  have hlogc : ∀ x m, pX x * κ x m * log (c x m)
      = -(pX x * κ x m * log 2)
        - pX x * κ x m * (if pol m = astar x then 0 else 1) * log N := by
    intro x m
    have hN1 := hNpos x
    simp only [hc, hh]
    split_ifs
    · rw [one_div, Real.log_inv]; ring
    · rw [one_div, Real.log_inv, Real.log_mul two_ne_zero (by linarith)]; ring
  have hsumlogc : ∑ x, ∑ m, pX x * κ x m * log (c x m)
      = -log 2 - errProb pX κ astar pol * log N := by
    simp only [hlogc, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [errProb, Finset.sum_mul]
    have hw1 : ∑ x, ∑ m, pX x * κ x m * log 2 = log 2 := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, hk1, mul_one, hp1, one_mul]
    rw [hw1]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
  rw [hsumlogc] at hdef
  have hL : 0 < log 2 := Real.log_pos one_lt_two
  have hPe := errProb_nonneg pX hp0 κ hk0 astar pol
  have hlogN : 0 ≤ log N := Real.log_natCast_nonneg _
  -- H(K) - I(X;M) ≤ 1 + Pe · log₂ N
  have hmain : entropy r - mutualInfo pX κ - 1
      ≤ errProb pX κ astar pol * (log N / log 2) := by
    unfold mutualInfo entropy
    rw [← add_div, ← sub_div, ← sub_div, div_sub_one hL.ne', mul_div_assoc']
    rw [div_le_div_iff_of_pos_right hL]
    linarith
  have hlb : logb 2 N = log N / log 2 := rfl
  rw [hlb]
  rcases (div_nonneg hlogN hL.le).lt_or_eq with hpos | hzero
  · rw [div_le_iff₀ hpos]; linarith
  · rw [← hzero, div_zero]; exact hPe

/-- Theorem A (i), exact optimality: `Pr[E] = 0` forces `I(X;M) ≥ H(K)`. -/
theorem requisite_info_exact (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1)
    (astar : X → A) (pol : M → A) (hE : errProb pX κ astar pol = 0) :
    entropy (lawK pX astar) ≤ mutualInfo pX κ := by
  set pM := lawM pX κ with hpM
  set r := lawK pX astar with hr
  have hpM0 : ∀ m, 0 ≤ pM m := fun m =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hp0 y) (hk0 y m)
  have hpMsum : ∑ m, pM m = 1 := lawM_sum pX hp1 κ hk1
  have hopt : ∀ x m, 0 < pX x * κ x m → pol m = astar x := by
    intro x m hpos
    by_contra hne
    have hterm : ∀ x m, 0 ≤ pX x * κ x m * (if pol m = astar x then 0 else 1) := by
      intro x m; split_ifs <;> simp [mul_nonneg (hp0 x) (hk0 x m)]
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
      Finset.sum_nonneg (fun m _ => hterm x m))).1 hE x (Finset.mem_univ _)
    have hm :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hterm x m)).1 hx m (Finset.mem_univ _)
    simp only [hne, ite_false, mul_one] at hm
    exact (ne_of_gt hpos) hm
  set h : A → M → ℝ := fun k m => if pol m = k then 1 else 0 with hh
  set c : X → M → ℝ := fun x m => h (astar x) m with hc
  have hc0 : ∀ x m, 0 ≤ c x m := fun x m => by
    simp only [hc, hh]; split_ifs <;> norm_num
  have hcpos : ∀ x m, 0 < pX x * κ x m → 0 < c x m := fun x m hpos => by
    simp only [hc, hh, hopt x m hpos, ite_true]; norm_num
  have hcsum : ∑ x, ∑ m, pX x * pM m / r (astar x) * c x m ≤ 1 := by
    have e := fiber_sum pX pM astar h
    simp only [hc]
    rw [e]
    have hg0 : ∀ k, 0 ≤ ∑ m, pM m * h k m := fun k =>
      Finset.sum_nonneg fun m _ => mul_nonneg (hpM0 m) (by simp only [hh]; split_ifs <;> norm_num)
    calc ∑ k, r k / r k * ∑ m, pM m * h k m ≤ ∑ k, ∑ m, pM m * h k m :=
          Finset.sum_le_sum fun k _ => mul_le_of_le_one_left (hg0 k) (div_self_le_one _)
      _ = 1 := sum_policy_mass pM hpMsum pol
  have hdef := deficit_ge pX hp0 hp1 κ hk0 hk1 astar c hc0 hcpos hcsum
  have hzero : ∑ x, ∑ m, pX x * κ x m * log (c x m) = 0 := by
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
    rcases (mul_nonneg (hp0 x) (hk0 x m)).lt_or_eq with hpos | hz
    · simp only [hc, hh, hopt x m hpos, ite_true, Real.log_one, mul_zero]
    · rw [← hz, zero_mul]
  rw [hzero] at hdef
  have hL : 0 < log 2 := Real.log_pos one_lt_two
  unfold mutualInfo entropy
  rw [← add_div, ← sub_div, div_le_div_iff_of_pos_right hL]
  linarith

/-- Theorem A (ii), achievability: the model `M = K` (here `M = A`, `κ x m = 1 iff m = a*(x)`)
with `pol = id` is exactly optimal and acquires exactly `H(K)` bits. -/
theorem requisite_info_achievable (pX : X → ℝ) (astar : X → A) :
    let κ : X → A → ℝ := fun x a => if a = astar x then 1 else 0
    errProb pX κ astar id = 0 ∧ mutualInfo pX κ = entropy (lawK pX astar) := by
  intro κ
  have hM : lawM pX κ = lawK pX astar := by
    funext a
    simp only [lawM, lawK, κ, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : a = astar x
    · simp [h]
    · simp [h, Ne.symm h]
  have hJ : entropy (fun xm : X × A => pX xm.1 * κ xm.1 xm.2) = entropy pX := by
    unfold entropy
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ∀ a, negMulLog (pX x * κ x a) = if a = astar x then negMulLog (pX x) else 0 := by
      intro a
      by_cases h : a = astar x <;> simp [κ, h]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨?_, ?_⟩
  · unfold errProb
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases h : a = astar x <;> simp [κ, h]
  · unfold mutualInfo
    rw [hM, hJ]
    ring

end AshbyProofs.Info
