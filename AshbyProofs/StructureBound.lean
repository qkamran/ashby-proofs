import AshbyProofs.DataProcessing
import AshbyProofs.Fano

set_option linter.style.header false

/-!
# Backlog item 6: Theorem 6, no strategy outperforms its structure

Chapter Theorem 6; companion Theorem 7. Definition 14: a structure `S` is a kernel
`σ x y = Pr[Y_S = y | X = x]`; a strategy sees `X` only through `Y_S`, through a model kernel
`μ y m = Pr[M = m | Y_S = y]` and a policy `pol : M → A`, so `X − Y_S − M − A` is Markov. The
composite kernel from `X` to `M` is `compKernel σ μ`. The decision-relevant class is
`K = a*(X)`; `jointKY pX astar σ` is the joint law of `(K, Y_S)`.

* `structure_condEntropy_le`: `H(K|Y_S) ≤ H(K|M)`, i.e. `I(K;M) ≤ I(K;Y_S)` (Eq. 33, first part).
* `structure_mutualInfo_le`: `I(X;M) ≤ I(X;Y_S)` (Eq. 33, second part).
* `structure_bound`: `Pr[E] ≥ (H(K|Y_S) − 1)/log₂|K|` (Eq. 34, first part).
* `structure_zero_error`: a strategy with `Pr[E] = 0` forces `H(K|Y_S) = 0`.
* `structure_zero_error_attained`: if `H(K|Y_S) = 0`, the strategy that reads `Y_S` directly
  (`M = Y_S`) with a suitable policy has `Pr[E] = 0`.

Not formalised here: the second part of (34), `ρ ≥ ρ*(I(X;Y_S))`, which needs the
information–regret function (backlog item 14). Zero regret is taken as `Pr[E] = 0`, which is
equivalent under the chapter's unique-minimiser assumption.

Status: proved; definitions and statements approved by Qeis and frozen on 18 December 2026.
(freeze.py locks the theorem statements; the definitions `compKernel` and `jointKY` are not locked by the
script and must not be changed.)
-/

namespace AshbyProofs.Info

open Real Finset

variable {X Y M A : Type*} [Fintype X] [Fintype Y] [Fintype M] [Fintype A] [DecidableEq A]

/-- Composite kernel `X → M` of a structure `σ : X → Y` and a model kernel `μ : Y → M`. -/
noncomputable def compKernel (σ : X → Y → ℝ) (μ : Y → M → ℝ) : X → M → ℝ :=
  fun x m => ∑ y, σ x y * μ y m

/-- Joint law of `(K, Y)`, `K = a*(X)`, for a kernel `σ x y = Pr[Y = y | X = x]`. -/
noncomputable def jointKY (pX : X → ℝ) (astar : X → A) (σ : X → Y → ℝ) : A × Y → ℝ :=
  fun ay => ∑ x ∈ univ.filter (fun x => astar x = ay.1), pX x * σ x ay.2

omit [Fintype M] [Fintype A] in
/-- `(K, M)` is obtained from `(K, Y)` through `μ`: the chain `K − Y − M`. -/
lemma jointKY_comp (pX : X → ℝ) (astar : X → A) (σ : X → Y → ℝ) (μ : Y → M → ℝ) :
    jointKY pX astar (compKernel σ μ) = jointUW (jointKY pX astar σ) μ := by
  funext ⟨a, m⟩
  simp only [jointKY, jointUW, compKernel, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

/-- `Pr[E]` as a sum over the joint law of `(K, M)`. -/
lemma errProb_eq_jointKY (pX : X → ℝ) (κ : X → M → ℝ) (astar : X → A) (pol : M → A) :
    errProb pX κ astar pol
      = ∑ am : A × M, jointKY pX astar κ am * (if pol am.2 = am.1 then 0 else 1) := by
  classical
  rw [Fintype.sum_prod_type_right, errProb, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_fiberwise univ astar
    (fun x => pX x * κ x m * (if pol m = astar x then 0 else 1))]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [jointKY, Finset.sum_mul]
  refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
  rw [(Finset.mem_filter.1 hx).2]

omit [Fintype Y] [Fintype A] in
lemma jointKY_nonneg (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (astar : X → A) (σ : X → Y → ℝ)
    (hs0 : ∀ x y, 0 ≤ σ x y) (ay : A × Y) : 0 ≤ jointKY pX astar σ ay :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hp0 x) (hs0 x ay.2)

omit [Fintype X] [Fintype M] [Fintype A] [DecidableEq A] in
lemma compKernel_nonneg (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y) (μ : Y → M → ℝ)
    (hm0 : ∀ y m, 0 ≤ μ y m) (x : X) (m : M) : 0 ≤ compKernel σ μ x m :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hs0 x y) (hm0 y m)

omit [Fintype X] [Fintype A] [DecidableEq A] in
lemma compKernel_sum (σ : X → Y → ℝ) (hs1 : ∀ x, ∑ y, σ x y = 1) (μ : Y → M → ℝ)
    (hm1 : ∀ y, ∑ m, μ y m = 1) (x : X) : ∑ m, compKernel σ μ x m = 1 := by
  simp only [compKernel]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hm1, hs1]

/-- Theorem 6, Eq. (33), first part: `H(K|Y_S) ≤ H(K|M)`, i.e. `I(K;M) ≤ I(K;Y_S)`. -/
theorem structure_condEntropy_le (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y)
    (μ : Y → M → ℝ) (hm0 : ∀ y m, 0 ≤ μ y m) (hm1 : ∀ y, ∑ m, μ y m = 1) (astar : X → A) :
    condEntropy (jointKY pX astar σ) ≤ condEntropy (jointKY pX astar (compKernel σ μ)) := by
  rw [jointKY_comp]
  exact condEntropy_data_processing _ (jointKY_nonneg pX hp0 astar σ hs0) μ hm0 hm1

/-- `I(X;M) = H(X) − H(X|M)`. -/
lemma mutualInfo_eq_sub_condEntropy {N : Type*} [Fintype N] (pX : X → ℝ) (κ : X → N → ℝ) :
    mutualInfo pX κ = entropy pX - condEntropy (fun xn : X × N => pX xn.1 * κ xn.1 xn.2) := by
  unfold mutualInfo condEntropy
  have : margV (fun xn : X × N => pX xn.1 * κ xn.1 xn.2) = lawM pX κ := rfl
  rw [this]; ring

/-- Theorem 6, Eq. (33), second part: `I(X;M) ≤ I(X;Y_S)`. -/
theorem structure_mutualInfo_le (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y)
    (μ : Y → M → ℝ) (hm0 : ∀ y m, 0 ≤ μ y m) (hm1 : ∀ y, ∑ m, μ y m = 1) :
    mutualInfo pX (compKernel σ μ) ≤ mutualInfo pX σ := by
  have hjoint : (fun xm : X × M => pX xm.1 * compKernel σ μ xm.1 xm.2)
      = jointUW (fun xy : X × Y => pX xy.1 * σ xy.1 xy.2) μ := by
    funext ⟨x, m⟩
    simp only [compKernel, jointUW, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [mutualInfo_eq_sub_condEntropy, mutualInfo_eq_sub_condEntropy, hjoint]
  have := condEntropy_data_processing (fun xy : X × Y => pX xy.1 * σ xy.1 xy.2)
    (fun xy => mul_nonneg (hp0 _) (hs0 _ _)) μ hm0 hm1
  linarith

/-- Theorem 6, Eq. (34), first part: `Pr[E] ≥ (H(K|Y_S) − 1)/log₂|K|` for every strategy. -/
theorem structure_bound (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y) (hs1 : ∀ x, ∑ y, σ x y = 1)
    (μ : Y → M → ℝ) (hm0 : ∀ y m, 0 ≤ μ y m) (hm1 : ∀ y, ∑ m, μ y m = 1)
    (astar : X → A) (pol : M → A) :
    (condEntropy (jointKY pX astar σ) - 1) / logb 2 (univ.image astar).card
      ≤ errProb pX (compKernel σ μ) astar pol := by
  set κ := compKernel σ μ with hκ
  have hk0 := compKernel_nonneg σ hs0 μ hm0
  have hk1 := compKernel_sum σ hs1 μ hm1
  set pKM := jointKY pX astar κ with hpKM
  have h0 : ∀ am, 0 ≤ pKM am := jointKY_nonneg pX hp0 astar κ hk0
  have h1 : ∑ am, pKM am = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hpKM, jointKY]
    have : ∀ a : A, ∑ m, ∑ x ∈ univ.filter (fun x => astar x = a), pX x * κ x m
        = ∑ x ∈ univ.filter (fun x => astar x = a), pX x := fun a => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hk1 x, mul_one]
    simp only [this]
    rw [Finset.sum_fiberwise univ astar pX, hp1]
  have hT : ∀ a m, a ∉ univ.image astar → pKM (a, m) = 0 := fun a m ha => by
    simp only [hpKM, jointKY]
    refine Finset.sum_eq_zero fun x hx => ?_
    exact absurd (Finset.mem_image.2 ⟨x, mem_univ x, (Finset.mem_filter.1 hx).2⟩) ha
  have hfano := condEntropy_fano pKM h0 h1 (univ.image astar) hT pol
  rw [← errProb_eq_jointKY] at hfano
  have hdp := structure_condEntropy_le pX hp0 σ hs0 μ hm0 hm1 astar
  have hPe := errProb_nonneg pX hp0 κ hk0 astar pol
  set L := logb 2 ((univ.image astar).card : ℝ)
  have hL0 : 0 ≤ L := Real.logb_nonneg one_lt_two (by
    have hX : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hp1
    have hne : (univ.image astar).Nonempty := Finset.univ_nonempty.image astar
    exact_mod_cast hne.card_pos)
  rcases hL0.lt_or_eq with hLpos | hLzero
  · rw [div_le_iff₀ hLpos]
    linarith
  · rw [← hLzero, div_zero]; exact hPe

/-- Theorem 6, zero-regret part (only if): a strategy with `Pr[E] = 0` forces `H(K|Y_S) = 0`. -/
theorem structure_zero_error (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y)
    (μ : Y → M → ℝ) (hm0 : ∀ y m, 0 ≤ μ y m) (hm1 : ∀ y, ∑ m, μ y m = 1)
    (astar : X → A) (pol : M → A) (hE : errProb pX (compKernel σ μ) astar pol = 0) :
    condEntropy (jointKY pX astar σ) = 0 := by
  set κ := compKernel σ μ
  have hk0 := compKernel_nonneg σ hs0 μ hm0
  have h0 := jointKY_nonneg pX hp0 astar κ hk0
  rw [errProb_eq_jointKY] at hE
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun am _ =>
    mul_nonneg (h0 am) (by split_ifs <;> norm_num)).1 hE
  have hdet : ∀ a m, a ≠ pol m → jointKY pX astar κ (a, m) = 0 := fun a m ha => by
    have := hz (a, m) (mem_univ _)
    simp only [Ne.symm ha, ite_false, mul_one] at this
    exact this
  have hKM := condEntropy_eq_zero_of_det _ h0 pol hdet
  have hdp := structure_condEntropy_le pX hp0 σ hs0 μ hm0 hm1 astar
  have hnn := condEntropy_nonneg _ (jointKY_nonneg pX hp0 astar σ hs0)
  linarith

/-- Theorem 6, zero-regret part (if): if `H(K|Y_S) = 0`, the strategy `M = Y_S` with a suitable
policy has `Pr[E] = 0`. -/
theorem structure_zero_error_attained (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y) (astar : X → A)
    (hH : condEntropy (jointKY pX astar σ) = 0) :
    ∃ pol : Y → A, errProb pX σ astar pol = 0 := by
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  have hA : Nonempty A := ⟨astar (Classical.arbitrary X)⟩
  obtain ⟨g, hg⟩ := det_of_condEntropy_eq_zero _ (jointKY_nonneg pX hp0 astar σ hs0) hH
  refine ⟨g, ?_⟩
  rw [errProb_eq_jointKY]
  refine Finset.sum_eq_zero fun ay _ => ?_
  by_cases h : g ay.2 = ay.1
  · simp [h]
  · rw [hg ay.1 ay.2 (Ne.symm h), zero_mul]

end AshbyProofs.Info
