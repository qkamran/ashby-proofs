import AshbyProofs.StructureBound
import AshbyProofs.Structure

set_option linter.style.header false

/-!
# Backlog item 7: Theorem 8, hierarchy attenuates; decisions belong low

Chapter Theorem 8; companion Theorem 9. A chain of command passes signals upwards: level 0
sees the environment through a kernel `σ x y = Pr[Y₀ = y | X = x]`, and level `ℓ + 1` sees only
a report of level `ℓ`, through `ρ ℓ y y' = Pr[Y_{ℓ+1} = y' | Y_ℓ = y]`, so
`X − Y₀ − Y₁ − ⋯` is a Markov chain. `levelKernel σ ρ ℓ` is the kernel from `X` to `Y_ℓ`.

* `hierarchy_mutualInfo_antitone`: `I(X;Y_ℓ)` does not rise with `ℓ` (Eq. 36, first chain).
* `hierarchy_condEntropy_monotone`: `H(K|Y_ℓ)` does not fall with `ℓ` (Eq. 36, second chain).
* `hierarchy_bound`: a strategy at level `ℓ` errs with probability at least
  `(H(K|Y_ℓ) − 1)/log₂|K|` (Theorem 6 at level `ℓ`), and
  `hierarchy_bound_monotone`: this bound does not fall as `ℓ` rises.
* `hierarchy_zero_error_below`: if some strategy at level `ℓ` has `Pr[E] = 0`, then at every
  level `ℓ' ≤ ℓ` the strategy that reads `Y_ℓ'` directly, with a suitable policy, has
  `Pr[E] = 0` (the zero-regret levels form an initial segment).

Levels are counted from 0 (the chapter's level 1). All levels share one finite signal type
`Y`; level-specific alphabets embed in a common finite type, so this loses no generality.

Status: proved; definition and statements approved by Qeis and frozen on 18 December 2026.
(freeze.py locks the theorem statements; the definition `levelKernel` is not locked by the
script and must not be changed.)
-/

namespace AshbyProofs.Info

open Real Finset

variable {X Y M A : Type*} [Fintype X] [Fintype Y] [Fintype M] [Fintype A] [DecidableEq A]

/-- Kernel from `X` to level `ℓ` of a chain of command: `σ` to level 0, then the reports `ρ`. -/
noncomputable def levelKernel (σ : X → Y → ℝ) (ρ : ℕ → Y → Y → ℝ) : ℕ → X → Y → ℝ
  | 0 => σ
  | ℓ + 1 => compKernel (levelKernel σ ρ ℓ) (ρ ℓ)

omit [Fintype X] in
lemma levelKernel_nonneg (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y)
    (ρ : ℕ → Y → Y → ℝ) (hr0 : ∀ ℓ y y', 0 ≤ ρ ℓ y y') :
    ∀ ℓ x y, 0 ≤ levelKernel σ ρ ℓ x y := by
  intro ℓ
  induction ℓ with
  | zero => exact hs0
  | succ ℓ ih => exact compKernel_nonneg _ ih _ (hr0 ℓ)

omit [Fintype X] in
lemma levelKernel_sum (σ : X → Y → ℝ) (hs1 : ∀ x, ∑ y, σ x y = 1)
    (ρ : ℕ → Y → Y → ℝ) (hr1 : ∀ ℓ y, ∑ y', ρ ℓ y y' = 1) :
    ∀ ℓ x, ∑ y, levelKernel σ ρ ℓ x y = 1 := by
  intro ℓ
  induction ℓ with
  | zero => exact hs1
  | succ ℓ ih => exact compKernel_sum _ ih _ (hr1 ℓ)

omit [Fintype A] [DecidableEq A] in
/-- Theorem 8, Eq. (36), first chain: `I(X;Y₀) ≥ I(X;Y₁) ≥ ⋯`. -/
theorem hierarchy_mutualInfo_antitone (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y)
    (ρ : ℕ → Y → Y → ℝ) (hr0 : ∀ ℓ y y', 0 ≤ ρ ℓ y y') (hr1 : ∀ ℓ y, ∑ y', ρ ℓ y y' = 1) :
    Antitone (fun ℓ => mutualInfo pX (levelKernel σ ρ ℓ)) := by
  exact antitone_nat_of_succ_le fun ℓ =>
    structure_mutualInfo_le pX hp0 _ (levelKernel_nonneg σ hs0 ρ hr0 ℓ) (ρ ℓ) (hr0 ℓ) (hr1 ℓ)

/-- Theorem 8, Eq. (36), second chain: `H(K|Y₀) ≤ H(K|Y₁) ≤ ⋯`. -/
theorem hierarchy_condEntropy_monotone (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y)
    (ρ : ℕ → Y → Y → ℝ) (hr0 : ∀ ℓ y y', 0 ≤ ρ ℓ y y') (hr1 : ∀ ℓ y, ∑ y', ρ ℓ y y' = 1)
    (astar : X → A) :
    Monotone (fun ℓ => condEntropy (jointKY pX astar (levelKernel σ ρ ℓ))) := by
  exact monotone_nat_of_le_succ fun ℓ =>
    structure_condEntropy_le pX hp0 _ (levelKernel_nonneg σ hs0 ρ hr0 ℓ) (ρ ℓ) (hr0 ℓ) (hr1 ℓ)
      astar

/-- Theorem 8: a strategy at level `ℓ` errs with probability at least `(H(K|Y_ℓ) − 1)/log₂|K|`. -/
theorem hierarchy_bound (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y) (hs1 : ∀ x, ∑ y, σ x y = 1)
    (ρ : ℕ → Y → Y → ℝ) (hr0 : ∀ ℓ y y', 0 ≤ ρ ℓ y y') (hr1 : ∀ ℓ y, ∑ y', ρ ℓ y y' = 1)
    (astar : X → A) (ℓ : ℕ)
    (μ : Y → M → ℝ) (hm0 : ∀ y m, 0 ≤ μ y m) (hm1 : ∀ y, ∑ m, μ y m = 1) (pol : M → A) :
    (condEntropy (jointKY pX astar (levelKernel σ ρ ℓ)) - 1) / logb 2 (univ.image astar).card
      ≤ errProb pX (compKernel (levelKernel σ ρ ℓ) μ) astar pol := by
  exact structure_bound pX hp0 hp1 _ (levelKernel_nonneg σ hs0 ρ hr0 ℓ)
    (levelKernel_sum σ hs1 ρ hr1 ℓ)
    μ hm0 hm1 astar pol

/-- Theorem 8: the error bound at level `ℓ` does not fall as `ℓ` rises. -/
theorem hierarchy_bound_monotone (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y)
    (ρ : ℕ → Y → Y → ℝ) (hr0 : ∀ ℓ y y', 0 ≤ ρ ℓ y y') (hr1 : ∀ ℓ y, ∑ y', ρ ℓ y y' = 1)
    (astar : X → A) :
    Monotone (fun ℓ => (condEntropy (jointKY pX astar (levelKernel σ ρ ℓ)) - 1)
      / logb 2 (univ.image astar).card) := by
  intro a b hab
  have hL : 0 ≤ logb 2 ((univ.image astar).card : ℝ) := by
    rcases Nat.eq_zero_or_pos (univ.image astar).card with h | h
    · simp [h]
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)
  have := hierarchy_condEntropy_monotone pX hp0 σ hs0 ρ hr0 hr1 astar hab
  exact div_le_div_of_nonneg_right (by simpa using this) hL

set_option linter.unusedFintypeInType false in
/-- Theorem 8: if a strategy at level `ℓ` has `Pr[E] = 0`, then at every level `ℓ' ≤ ℓ` the
strategy reading `Y_ℓ'` directly has `Pr[E] = 0` for a suitable policy. -/
theorem hierarchy_zero_error_below (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y)
    (ρ : ℕ → Y → Y → ℝ) (hr0 : ∀ ℓ y y', 0 ≤ ρ ℓ y y') (hr1 : ∀ ℓ y, ∑ y', ρ ℓ y y' = 1)
    (astar : X → A) (ℓ : ℕ)
    (μ : Y → M → ℝ) (hm0 : ∀ y m, 0 ≤ μ y m) (hm1 : ∀ y, ∑ m, μ y m = 1) (pol : M → A)
    (hE : errProb pX (compKernel (levelKernel σ ρ ℓ) μ) astar pol = 0)
    {ℓ' : ℕ} (hle : ℓ' ≤ ℓ) :
    ∃ pol' : Y → A, errProb pX (levelKernel σ ρ ℓ') astar pol' = 0 := by
  have h0 := structure_zero_error pX hp0 _ (levelKernel_nonneg σ hs0 ρ hr0 ℓ) μ hm0 hm1
    astar pol hE
  have hmono := hierarchy_condEntropy_monotone pX hp0 σ hs0 ρ hr0 hr1 astar
  have hnn : ∀ k, 0 ≤ condEntropy (jointKY pX astar (levelKernel σ ρ k)) := fun k =>
    condEntropy_nonneg _ (jointKY_nonneg pX hp0 astar _ (levelKernel_nonneg σ hs0 ρ hr0 k))
  have h0' := Structure.zero_levels_initial_segment _ hmono hnn h0 hle
  exact structure_zero_error_attained pX hp0 hp1 _ (levelKernel_nonneg σ hs0 ρ hr0 ℓ') astar h0'

end AshbyProofs.Info
