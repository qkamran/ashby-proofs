import AshbyProofs.MinimalModel
import AshbyProofs.Hysteresis

set_option linter.style.header false

/-!
# Backlog item 13: Theorem 4, capacity-limited regulation

Chapter Theorem 4; companion Theorem 5. The admissible class `L` is a finite nonempty family of
learners `κ i : X → M → ℝ`, `i : ι`, all with models in one finite set `M`. Its two
capacities are `capK = maxᵢ I(K; Mᵢ)` and `cap = maxᵢ I(X; Mᵢ)` (Definition 6; for a finite
class the suprema are maxima and are attained). `infoK pX astar κ = H(K) − H(K|M)` is
`I(K; M)`.

* `infoK_le_entropy`: `I(K;M) ≤ H(K)`.
* `infoK_le_mutualInfo`: Lemma 1, `I(K;M) ≤ I(X;M)` along `K − X − M`.
* `capK_le_min`: Eq. (25), `C_K ≤ min{C, H(K)}`.
* `capacity_necessity`: part (i), a zero-regret learner forces `I(K;M) = H(K)`, `C_K = H(K)`
  and `C ≥ H(K)`.
* `capacity_iff`: part (ii), a zero-regret learner exists in `L` iff some learner has
  `I(K;M) = H(K)`.
* `capacity_converse`: part (iii), `Pr[E] ≥ (H(K) − C_K − 1)/log₂|K| ≥ (H(K) − C − 1)/log₂|K|`.
* `capacity_closure`: part (iv), under sufficiency-closure `C_K = min{C, H(K)}`.

Status: proved; statements approved by Qeis and frozen on 18 December 2026.
(freeze.py locks the theorem statements; the definitions `infoK`, `capK` and `cap` are not
locked by the script and must not be changed.)
-/

namespace AshbyProofs.Info

open Real Finset

variable {X M A : Type*} [Fintype X] [Fintype M] [Fintype A] [DecidableEq A]

/-- `I(K;M) = H(K) − H(K|M)`, `K = a*(X)`, for a model kernel `κ`. -/
noncomputable def infoK (pX : X → ℝ) (astar : X → A) (κ : X → M → ℝ) : ℝ :=
  entropy (lawK pX astar) - condEntropy (jointKY pX astar κ)

/-- `I(K;M) ≤ H(K)`. -/
theorem infoK_le_entropy (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (astar : X → A)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) :
    infoK pX astar κ ≤ entropy (lawK pX astar) := by
  unfold infoK
  linarith [condEntropy_nonneg _ (jointKY_nonneg pX hp0 astar κ hk0)]

omit [Fintype M] in
lemma margV_jointKY (pX : X → ℝ) (astar : X → A) (κ : X → M → ℝ) :
    margV (jointKY pX astar κ) = lawM pX κ := by
  funext m
  simp only [margV, jointKY, lawM]
  exact Finset.sum_fiberwise univ astar (fun x => pX x * κ x m)

/-- Lemma 1: `I(K;M) ≤ I(X;M)`, since `K` is a function of `X`. -/
theorem infoK_le_mutualInfo (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (astar : X → A)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1) :
    infoK pX astar κ ≤ mutualInfo pX κ := by
  -- the joint law of `(M, X)` and of `(M, K)`
  set pMX : M × X → ℝ := fun mx => pX mx.2 * κ mx.2 mx.1 with hpMX
  have h0 : ∀ mx, 0 ≤ pMX mx := fun mx => mul_nonneg (hp0 _) (hk0 _ _)
  have hMK : jointUW pMX (classKernel astar) = fun mk => jointKY pX astar κ (mk.2, mk.1) := by
    funext ⟨m, k⟩
    simp only [jointUW, jointKY, hpMX, classKernel, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hdp := condEntropy_data_processing pMX h0 (classKernel astar)
    (classKernel_nonneg astar) (classKernel_sum astar)
  rw [hMK] at hdp
  -- `H(M|X) = H(X,M) − H(X)` and `H(M|K) = H(K,M) − H(K)`
  have hmargX : margV pMX = pX := by
    funext x
    simp only [margV, hpMX, ← Finset.mul_sum, hk1 x, mul_one]
  have hmargK : margV (fun mk : M × A => jointKY pX astar κ (mk.2, mk.1)) = lawK pX astar := by
    funext k
    simp only [margV, jointKY, lawK]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hk1 x, mul_one]
  have hswapX : entropy pMX = entropy (fun xm : X × M => pX xm.1 * κ xm.1 xm.2) :=
    entropy_equiv (Equiv.prodComm M X) (fun xm : X × M => pX xm.1 * κ xm.1 xm.2)
  have hswapK : entropy (fun mk : M × A => jointKY pX astar κ (mk.2, mk.1))
      = entropy (jointKY pX astar κ) :=
    entropy_equiv (Equiv.prodComm M A) _
  unfold condEntropy at hdp
  rw [hmargX, hmargK, hswapX, hswapK] at hdp
  unfold infoK mutualInfo condEntropy
  rw [margV_jointKY]
  linarith

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- `C_K = maxᵢ I(K; Mᵢ)` over the admissible class. -/
noncomputable def capK (pX : X → ℝ) (astar : X → A) (κ : ι → X → M → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i => infoK pX astar (κ i)

/-- `C = maxᵢ I(X; Mᵢ)` over the admissible class. -/
noncomputable def cap (pX : X → ℝ) (κ : ι → X → M → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i => mutualInfo pX (κ i)

/-- Eq. (25): `C_K ≤ min{C, H(K)}`. -/
theorem capK_le_min (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (astar : X → A)
    (κ : ι → X → M → ℝ) (hk0 : ∀ i x m, 0 ≤ κ i x m) (hk1 : ∀ i x, ∑ m, κ i x m = 1) :
    capK pX astar κ ≤ min (cap pX κ) (entropy (lawK pX astar)) := by
  unfold capK
  refine Finset.sup'_le _ _ fun i _ => le_min ?_ ?_
  · exact (infoK_le_mutualInfo pX hp0 astar (κ i) (hk0 i) (hk1 i)).trans
      (Finset.le_sup' (fun i => mutualInfo pX (κ i)) (mem_univ i))
  · exact infoK_le_entropy pX hp0 astar (κ i) (hk0 i)

/-- Theorem 4(i): a zero-regret learner has `I(K;M) = H(K)`, so `C_K = H(K)` and `C ≥ H(K)`. -/
theorem capacity_necessity (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (astar : X → A) (L : A → X → ℝ) (hmin : ∀ x a, a ≠ astar x → L (astar x) x < L a x)
    (κ : ι → X → M → ℝ) (hk0 : ∀ i x m, 0 ≤ κ i x m) (hk1 : ∀ i x, ∑ m, κ i x m = 1)
    (i : ι) (pol : M → A) (hρ : regret pX (κ i) L astar pol = 0) :
    infoK pX astar (κ i) = entropy (lawK pX astar) ∧
      capK pX astar κ = entropy (lawK pX astar) ∧ entropy (lawK pX astar) ≤ cap pX κ := by
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  have hA : Nonempty A := ⟨astar (Classical.arbitrary X)⟩
  have hsuf := (minimal_model_kernel pX hp0 (κ i) (hk0 i) L astar hmin).1 ⟨pol, hρ⟩
  have hH := (condEntropy_eq_zero_iff_sufficient pX hp0 (κ i) (hk0 i) astar).2 hsuf
  have hI : infoK pX astar (κ i) = entropy (lawK pX astar) := by
    unfold infoK; rw [hH, sub_zero]
  have hmin' := capK_le_min pX hp0 astar κ hk0 hk1
  have hge : infoK pX astar (κ i) ≤ capK pX astar κ :=
    Finset.le_sup' (fun i => infoK pX astar (κ i)) (mem_univ i)
  refine ⟨hI, le_antisymm (hmin'.trans (min_le_right _ _)) (hI ▸ hge), ?_⟩
  have := hmin'.trans (min_le_left _ _)
  linarith

set_option linter.unusedFintypeInType false in
/-- Theorem 4(ii): a zero-regret learner exists in `L` iff some learner has `I(K;M) = H(K)`. -/
theorem capacity_iff (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (astar : X → A) (L : A → X → ℝ) (hmin : ∀ x a, a ≠ astar x → L (astar x) x < L a x)
    (κ : ι → X → M → ℝ) (hk0 : ∀ i x m, 0 ≤ κ i x m) (hk1 : ∀ i x, ∑ m, κ i x m = 1) :
    (∃ i, ∃ pol : M → A, regret pX (κ i) L astar pol = 0) ↔
      ∃ i, infoK pX astar (κ i) = entropy (lawK pX astar) := by
  constructor
  · rintro ⟨i, pol, hρ⟩
    exact ⟨i, (capacity_necessity pX hp0 hp1 astar L hmin κ hk0 hk1 i pol hρ).1⟩
  · rintro ⟨i, hI⟩
    have hX : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hp1
    have hA : Nonempty A := ⟨astar (Classical.arbitrary X)⟩
    have hH : condEntropy (jointKY pX astar (κ i)) = 0 := by
      unfold infoK at hI; linarith
    have hsuf := (condEntropy_eq_zero_iff_sufficient pX hp0 (κ i) (hk0 i) astar).1 hH
    exact ⟨i, (minimal_model_kernel pX hp0 (κ i) (hk0 i) L astar hmin).2 hsuf⟩

/-- Theorem 4(iii): every learner in `L` satisfies
`Pr[E] ≥ (H(K) − C_K − 1)/log₂|K| ≥ (H(K) − C − 1)/log₂|K|`. -/
theorem capacity_converse (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (astar : X → A) (κ : ι → X → M → ℝ) (hk0 : ∀ i x m, 0 ≤ κ i x m)
    (hk1 : ∀ i x, ∑ m, κ i x m = 1) (i : ι) (pol : M → A) :
    (entropy (lawK pX astar) - cap pX κ - 1) / logb 2 (univ.image astar).card
        ≤ (entropy (lawK pX astar) - capK pX astar κ - 1) / logb 2 (univ.image astar).card ∧
      (entropy (lawK pX astar) - capK pX astar κ - 1) / logb 2 (univ.image astar).card
        ≤ errProb pX (κ i) astar pol := by
  classical
  have hL : 0 ≤ logb 2 ((univ.image astar).card : ℝ) := by
    rw [Real.logb]
    exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos one_lt_two).le
  have hcc := (capK_le_min pX hp0 astar κ hk0 hk1).trans (min_le_left _ _)
  refine ⟨div_le_div_of_nonneg_right (by linarith) hL, ?_⟩
  -- Fano at `M = Mᵢ`: Theorem 6 with the identity strategy on `Mᵢ`
  set δ : M → M → ℝ := fun y m => if y = m then 1 else 0 with hδ
  have hcomp : compKernel (κ i) δ = κ i := by
    funext x m
    simp [compKernel, hδ]
  have hfano := structure_bound pX hp0 hp1 (κ i) (hk0 i) (hk1 i) δ
    (fun y m => by simp only [hδ]; split_ifs <;> norm_num) (fun y => by simp [hδ]) astar pol
  rw [hcomp] at hfano
  have hle : infoK pX astar (κ i) ≤ capK pX astar κ :=
    Finset.le_sup' (fun i => infoK pX astar (κ i)) (mem_univ i)
  refine le_trans (div_le_div_of_nonneg_right ?_ hL) hfano
  unfold infoK at hle
  linarith

/-- Theorem 4(iv): if `L` is sufficiency-closed, i.e. for every learner `i` some learner `j`
has `I(K;M_j) ≥ min{I(X;M_i), H(K)}`, then `C_K = min{C, H(K)}`. -/
theorem capacity_closure (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (astar : X → A)
    (κ : ι → X → M → ℝ) (hk0 : ∀ i x m, 0 ≤ κ i x m) (hk1 : ∀ i x, ∑ m, κ i x m = 1)
    (hclosed : ∀ i, ∃ j, min (mutualInfo pX (κ i)) (entropy (lawK pX astar))
      ≤ infoK pX astar (κ j)) :
    capK pX astar κ = min (cap pX κ) (entropy (lawK pX astar)) := by
  refine le_antisymm (capK_le_min pX hp0 astar κ hk0 hk1) ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := ι))
    (fun i => mutualInfo pX (κ i))
  obtain ⟨j, hj⟩ := hclosed i
  have hjle : infoK pX astar (κ j) ≤ capK pX astar κ :=
    Finset.le_sup' (fun i => infoK pX astar (κ i)) (mem_univ j)
  unfold cap
  rw [hi]
  exact hj.trans hjle

end AshbyProofs.Info
