import AshbyProofs.InfoRegret

set_option linter.style.header false

/-!
# Backlog item 16: ρ* at zero rate

Companion (4th ed.) Theorem 2(ii), second part: `ρ*(0) = minₐ E[L(a, X)] − E[L(a*(X), X)]`.
The upper half is `rhoStar_zero_le` (InfoRegret.lean). The lower half needs: a regulator with
`I(X;M) ≤ 0` has `M` independent of `X`, i.e. `pX x · κ x m = pX x · p_M(m)` for all `x, m`.
This is the equality case of Gibbs' inequality, proved here from `log t < t − 1` for `t ≠ 1`.

Status: proved; statements approved by Qeis and frozen on 18 December 2026.
-/

namespace AshbyProofs.Info

open Real Finset

variable {X A : Type*} [Fintype X] [Fintype A]

/-- Equality case of the Gibbs step: if `w·(log w − log q) − (w − q) ≤ 0` then `w = q`. -/
lemma gibbs_eq_of_le {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q) (hwq : 0 < w → 0 < q)
    (h : w * (log w - log q) - (w - q) ≤ 0) : w = q := by
  rcases hw.eq_or_lt with h0 | hpos
  · subst h0; simp at h; linarith
  · have hq' := hwq hpos
    by_contra hne
    have hne' : q / w ≠ 1 := by
      intro h1; apply hne; field_simp at h1; linarith
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hq' hpos) hne'
    rw [Real.log_div hq'.ne' hpos.ne'] at hlt
    have h2 : w * (log q - log w) < w * (q / w - 1) := mul_lt_mul_of_pos_left hlt hpos
    have e : w * (q / w - 1) = q - w := by field_simp
    rw [e] at h2
    nlinarith

lemma lawM_nonneg {M : Type*} (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (m : M) : 0 ≤ lawM pX κ m :=
  sum_nonneg fun x _ => mul_nonneg (hp0 x) (hk0 x m)

/-- `I(X;M)·ln 2 = ∑ₓ ∑ₘ p(x,m)·(log p(x,m) − log (p(x)·p(m)))`. -/
lemma mutualInfo_mul_log_two {M : Type*} [Fintype M] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1) :
    mutualInfo pX κ * log 2 = ∑ x, ∑ m, pX x * κ x m *
      (log (pX x * κ x m) - log (pX x * lawM pX κ m)) := by
  have hS1 : ∑ x, ∑ m, pX x * κ x m * log (pX x * lawM pX κ m)
      = ∑ x, pX x * log (pX x) + ∑ m, lawM pX κ m * log (lawM pX κ m) := by
    have step : ∀ x m, pX x * κ x m * log (pX x * lawM pX κ m)
        = pX x * κ x m * log (pX x) + pX x * κ x m * log (lawM pX κ m) := by
      intro x m
      by_cases h : pX x * κ x m = 0
      · simp [h]
      · have hx : pX x ≠ 0 := left_ne_zero_of_mul h
        have hpos : 0 < pX x * κ x m := lt_of_le_of_ne (mul_nonneg (hp0 x) (hk0 x m)) (Ne.symm h)
        have hle : pX x * κ x m ≤ lawM pX κ m :=
          Finset.single_le_sum (f := fun x => pX x * κ x m)
            (fun x _ => mul_nonneg (hp0 x) (hk0 x m)) (mem_univ x)
        rw [Real.log_mul hx (lt_of_lt_of_le hpos hle).ne']
        ring
    simp_rw [step, sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun x _ => ?_
      rw [← sum_mul, ← Finset.mul_sum, hk1, mul_one]
    · rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [← sum_mul]
      rfl
  have hl : log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold mutualInfo entropy
  rw [Fintype.sum_prod_type]
  have e : ∀ a b c : ℝ, (a / log 2 + b / log 2 - c / log 2) * log 2 = a + b - c := by
    intro a b c; field_simp
  rw [e]
  simp only [mul_sub, sum_sub_distrib, hS1, Real.negMulLog, neg_mul, sum_neg_distrib]
  ring

/-- The Gibbs gap `d(x,m) = p(x,m)(log p(x,m) − log p(x)p(m)) − (p(x,m) − p(x)p(m)) ≥ 0`, and
its sum is `I(X;M)·ln 2`. -/
lemma mutualInfo_gap_sum {M : Type*} [Fintype M] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (hp1 : ∑ x, pX x = 1) (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m)
    (hk1 : ∀ x, ∑ m, κ x m = 1) :
    mutualInfo pX κ * log 2 = ∑ x, ∑ m, (pX x * κ x m *
      (log (pX x * κ x m) - log (pX x * lawM pX κ m))
        - (pX x * κ x m - pX x * lawM pX κ m)) := by
  have hJ : ∑ x, ∑ m, pX x * κ x m = 1 := by
    simp_rw [← Finset.mul_sum, hk1, mul_one]; exact hp1
  have hQ : ∑ x, ∑ m, pX x * lawM pX κ m = 1 := by
    simp_rw [← Finset.mul_sum, lawM_sum pX hp1 κ hk1, mul_one]; exact hp1
  rw [mutualInfo_mul_log_two pX hp0 κ hk0 hk1]
  simp only [sum_sub_distrib, hJ, hQ, sub_self, sub_zero]

lemma gap_nonneg {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q) (hwq : 0 < w → 0 < q) :
    0 ≤ w * (log w - log q) - (w - q) := by
  rcases hw.eq_or_lt with h0 | hpos
  · subst h0; simpa using hq
  · linarith [gibbs_term hpos (hwq hpos)]

lemma joint_pos_imp {M : Type*} (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (x : X) (m : M) :
    0 < pX x * κ x m → 0 < pX x * lawM pX κ m := by
  intro h
  have hx : 0 < pX x := lt_of_le_of_ne (hp0 x) fun e => by
    rw [← e, zero_mul] at h; exact lt_irrefl _ h
  have hle : pX x * κ x m ≤ lawM pX κ m :=
    Finset.single_le_sum (f := fun x => pX x * κ x m)
      (fun x _ => mul_nonneg (hp0 x) (hk0 x m)) (mem_univ x)
  exact mul_pos hx (lt_of_lt_of_le h hle)

/-- `I(X;M) ≥ 0`. -/
theorem mutualInfo_nonneg {M : Type*} [Fintype M] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (hp1 : ∑ x, pX x = 1) (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m)
    (hk1 : ∀ x, ∑ m, κ x m = 1) : 0 ≤ mutualInfo pX κ := by
  have h := mutualInfo_gap_sum pX hp0 hp1 κ hk0 hk1
  have hs : 0 ≤ mutualInfo pX κ * log 2 := h ▸ sum_nonneg fun x _ => sum_nonneg fun m _ =>
    gap_nonneg (mul_nonneg (hp0 x) (hk0 x m)) (mul_nonneg (hp0 x) (lawM_nonneg pX hp0 κ hk0 m))
      (joint_pos_imp pX hp0 κ hk0 x m)
  exact nonneg_of_mul_nonneg_left hs (Real.log_pos one_lt_two)

/-- `I(X;M) ≤ 0` (hence `= 0`) forces independence: `p(x,m) = p(x)·p(m)` for all `x, m`. -/
theorem indep_of_mutualInfo_le_zero {M : Type*} [Fintype M] (pX : X → ℝ)
    (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1) (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m)
    (hk1 : ∀ x, ∑ m, κ x m = 1) (hI : mutualInfo pX κ ≤ 0) :
    ∀ x m, pX x * κ x m = pX x * lawM pX κ m := by
  have h := mutualInfo_gap_sum pX hp0 hp1 κ hk0 hk1
  have hd : ∀ x m, 0 ≤ pX x * κ x m * (log (pX x * κ x m) - log (pX x * lawM pX κ m))
      - (pX x * κ x m - pX x * lawM pX κ m) := fun x m =>
    gap_nonneg (mul_nonneg (hp0 x) (hk0 x m)) (mul_nonneg (hp0 x) (lawM_nonneg pX hp0 κ hk0 m))
      (joint_pos_imp pX hp0 κ hk0 x m)
  have hsum : ∑ x, ∑ m, (pX x * κ x m * (log (pX x * κ x m) - log (pX x * lawM pX κ m))
      - (pX x * κ x m - pX x * lawM pX κ m)) = 0 := by
    have hle : mutualInfo pX κ * log 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hI (Real.log_pos one_lt_two).le
    exact le_antisymm (h ▸ hle) (sum_nonneg fun x _ => sum_nonneg fun m _ => hd x m)
  intro x m
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun m _ => hd x m] at hsum
  have hx := hsum x (mem_univ x)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun m _ => hd x m] at hx
  exact gibbs_eq_of_le (mul_nonneg (hp0 x) (hk0 x m))
    (mul_nonneg (hp0 x) (lawM_nonneg pX hp0 κ hk0 m)) (joint_pos_imp pX hp0 κ hk0 x m)
    (hx m (mem_univ m)).le

omit [Fintype A] in
/-- A regulator with `I(X;M) ≤ 0` has regret at least `minₐ E[L(a, X)] − E[L(a*(X), X)]`:
for every `c` below all `E[L(a, X)] − E[L(a*(X), X)]`, the regret is at least `c`. -/
theorem regret_ge_of_mutualInfo_le_zero {M : Type*} [Fintype M] (pX : X → ℝ)
    (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1) (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m)
    (hk1 : ∀ x, ∑ m, κ x m = 1) (hI : mutualInfo pX κ ≤ 0) (L : A → X → ℝ) (astar : X → A)
    (pol : M → A) (c : ℝ) (hc : ∀ a, c ≤ ∑ x, pX x * (L a x - L (astar x) x)) :
    c ≤ regret pX κ L astar pol := by
  have hind := indep_of_mutualInfo_le_zero pX hp0 hp1 κ hk0 hk1 hI
  have e : regret pX κ L astar pol
      = ∑ m, lawM pX κ m * ∑ x, pX x * (L (pol m) x - L (astar x) x) := by
    unfold regret
    simp_rw [hind]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    ring
  rw [e]
  calc c = ∑ m, lawM pX κ m * c := by rw [← sum_mul, lawM_sum pX hp1 κ hk1, one_mul]
    _ ≤ _ := sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_left (hc (pol m)) (lawM_nonneg pX hp0 κ hk0 m)

omit [Fintype A] in
/-- Theorem 2(ii), second part, lower half: `ρ*(0) ≥ c` whenever
`c ≤ E[L(a, X)] − E[L(a*(X), X)]` for every action `a`. -/
theorem rhoStar_zero_ge (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (L : A → X → ℝ) (astar : X → A) (c : ℝ)
    (hc : ∀ a, c ≤ ∑ x, pX x * (L a x - L (astar x) x)) : c ≤ rhoStar pX L astar 0 := by
  refine le_csInf (regretSet_nonempty pX hp1 L astar le_rfl) ?_
  rintro _ ⟨n, κ, pol, hk0, hk1, hI, rfl⟩
  exact regret_ge_of_mutualInfo_le_zero pX hp0 hp1 κ hk0 hk1 hI L astar pol c hc

/-- Theorem 2(ii), second part, in full: `ρ*(0) = minₐ (E[L(a, X)] − E[L(a*(X), X)])`. -/
theorem rhoStar_zero_eq [Nonempty A] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (hp1 : ∑ x, pX x = 1) (L : A → X → ℝ) (astar : X → A)
    (hmin : ∀ x a, L (astar x) x ≤ L a x) :
    rhoStar pX L astar 0
      = univ.inf' univ_nonempty (fun a => ∑ x, pX x * (L a x - L (astar x) x)) := by
  apply le_antisymm
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf' (s := univ) univ_nonempty
      (fun a => ∑ x, pX x * (L a x - L (astar x) x))
    rw [ha]
    exact rhoStar_zero_le pX hp0 hp1 L astar hmin a
  · exact rhoStar_zero_ge pX hp0 hp1 L astar _ fun a => Finset.inf'_le _ (mem_univ a)

end AshbyProofs.Info
