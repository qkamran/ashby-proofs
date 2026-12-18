import AshbyProofs.StructureBound

set_option linter.style.header false

/-!
# Backlog item 15: Theorem 7, easy direction (a garbling is never better)

Chapter Theorem 7; companion Theorem 8. Structures are kernels `σ x y = Pr[Y = y | X = x]`
(Definition 14). `S₂` is a garbling of `S₁` when `σ₂ = σ₁ γ` as matrices for a Markov kernel
`γ : Y → Z`, i.e. `σ₂ = compKernel σ₁ γ` (Eq. 35).

A decision problem is a finite nonempty action set `A` and a loss `L : A → X → ℝ`; there is no
uniqueness assumption. A strategy under `σ` is a decision rule `d : Y → A` with expected loss
`expLoss pX σ L d`; a randomised rule `δ y a = Pr[a | y]` has expected loss `rLoss`.
`bayesLoss pX σ L` is the least expected loss over all rules, and `structRegret` subtracts the
full-information loss `∑ₓ pX x · minₐ L a x`, which does not depend on the structure.

* `expLoss_eq_sum`, `bayesLoss_eq_sum_min`: the best rule picks a best action signal by signal.
* `bayesLoss_le_rLoss`: randomising does not help, `bayesLoss ≤ rLoss δ` for every kernel `δ`.
* `garble_expLoss`: running a rule `d` of `S₂` on `S₁` by first drawing `Z` through `γ`
  is the randomised rule `garbleRule γ d`, with the same expected loss.
* `garble_strategy`: every strategy under `S₂` is matched by a strategy under `S₁`.
* `garbling_dominates`: for every action set and every loss, `bayesLoss S₁ ≤ bayesLoss S₂`.
* `garbling_regret`: the same for regret.

Not formalised: the converse (Blackwell's theorem) and the strict-separation statement for
non-comparable structures. The results need no full-support or nonnegativity assumption on
`pX` or `σ₁`.

Status: proved; statements approved by Qeis and frozen on 18 December 2026.
(freeze.py locks the theorem statements; the definitions `expLoss`, `rLoss`, `bayesLoss`,
`structRegret` and `garbleRule` are not locked by the script and must not be changed.)
-/

namespace AshbyProofs.Info

open Real Finset

variable {X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]

/-- Expected loss of a decision rule `d : Y → A` under the structure `σ`. -/
noncomputable def expLoss (pX : X → ℝ) (σ : X → Y → ℝ) (L : A → X → ℝ) (d : Y → A) : ℝ :=
  ∑ x, ∑ y, pX x * σ x y * L (d y) x

/-- Expected loss of a randomised rule `δ y a = Pr[a | y]` under the structure `σ`. -/
noncomputable def rLoss (pX : X → ℝ) (σ : X → Y → ℝ) (L : A → X → ℝ) (δ : Y → A → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ a, pX x * σ x y * δ y a * L a x

/-- Least expected loss under `σ` over all decision rules. -/
noncomputable def bayesLoss [Nonempty A] [DecidableEq Y] (pX : X → ℝ) (σ : X → Y → ℝ)
    (L : A → X → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun d : Y → A => expLoss pX σ L d)

/-- Regret of the best strategy under `σ`, against full information on `X`. -/
noncomputable def structRegret [Nonempty A] [DecidableEq Y] (pX : X → ℝ) (σ : X → Y → ℝ)
    (L : A → X → ℝ) : ℝ :=
  bayesLoss pX σ L - ∑ x, pX x * univ.inf' univ_nonempty (fun a => L a x)

/-- The rule of `S₂` run on `S₁`: draw `z` from `γ y`, then play `d z`. -/
noncomputable def garbleRule [DecidableEq A] (γ : Y → Z → ℝ) (d : Z → A) : Y → A → ℝ :=
  fun y a => ∑ z ∈ univ.filter (fun z => d z = a), γ y z

omit [Fintype A] in
/-- Expected loss signal by signal. -/
theorem expLoss_eq_sum (pX : X → ℝ) (σ : X → Y → ℝ) (L : A → X → ℝ) (d : Y → A) :
    expLoss pX σ L d = ∑ y, ∑ x, pX x * σ x y * L (d y) x := by
  unfold expLoss; rw [Finset.sum_comm]

/-- The best rule picks a best action signal by signal. -/
theorem bayesLoss_eq_sum_min [Nonempty A] [DecidableEq Y] (pX : X → ℝ) (σ : X → Y → ℝ)
    (L : A → X → ℝ) :
    bayesLoss pX σ L =
      ∑ y, univ.inf' univ_nonempty (fun a => ∑ x, pX x * σ x y * L a x) := by
  apply le_antisymm
  · choose d _ hd using fun y => Finset.exists_mem_eq_inf' (univ_nonempty (α := A))
      (fun a => ∑ x, pX x * σ x y * L a x)
    calc bayesLoss pX σ L ≤ expLoss pX σ L d := Finset.inf'_le _ (mem_univ d)
      _ = ∑ y, ∑ x, pX x * σ x y * L (d y) x := expLoss_eq_sum pX σ L d
      _ = _ := Finset.sum_congr rfl fun y _ => (hd y).symm
  · apply Finset.le_inf'
    intro d _
    rw [expLoss_eq_sum]
    exact Finset.sum_le_sum fun y _ => Finset.inf'_le _ (mem_univ (d y))

/-- Randomising does not help: every randomised rule loses at least `bayesLoss`. -/
theorem bayesLoss_le_rLoss [Nonempty A] [DecidableEq Y] (pX : X → ℝ) (σ : X → Y → ℝ)
    (L : A → X → ℝ) (δ : Y → A → ℝ) (hδ0 : ∀ y a, 0 ≤ δ y a) (hδ1 : ∀ y, ∑ a, δ y a = 1) :
    bayesLoss pX σ L ≤ rLoss pX σ L δ := by
  rw [bayesLoss_eq_sum_min]
  have h : rLoss pX σ L δ = ∑ y, ∑ a, δ y a * ∑ x, pX x * σ x y * L a x := by
    unfold rLoss
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h]
  refine Finset.sum_le_sum fun y _ => ?_
  calc univ.inf' univ_nonempty (fun a => ∑ x, pX x * σ x y * L a x)
      = ∑ a, δ y a * univ.inf' univ_nonempty (fun a => ∑ x, pX x * σ x y * L a x) := by
        rw [← Finset.sum_mul, hδ1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (mem_univ a)) (hδ0 y a)

/-- Running a rule of `S₂ = S₁γ` on `S₁` through `γ` gives the same expected loss. -/
theorem garble_expLoss [DecidableEq A] (pX : X → ℝ) (σ : X → Y → ℝ) (γ : Y → Z → ℝ)
    (L : A → X → ℝ) (d : Z → A) :
    expLoss pX (compKernel σ γ) L d = rLoss pX σ L (garbleRule γ d) := by
  unfold expLoss rLoss compKernel garbleRule
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∀ y, ∑ a, pX x * σ x y * (∑ z ∈ univ.filter (fun z => d z = a), γ y z) * L a x
      = ∑ z, pX x * σ x y * γ y z * L (d z) x := by
    intro y
    rw [← Finset.sum_fiberwise univ d (fun z => pX x * σ x y * γ y z * L (d z) x)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [(Finset.mem_filter.1 hz).2]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Every strategy under a garbling `S₂ = S₁γ` is matched by a strategy under `S₁`. -/
theorem garble_strategy (pX : X → ℝ) (σ : X → Y → ℝ) (γ : Y → Z → ℝ)
    (hγ0 : ∀ y z, 0 ≤ γ y z) (hγ1 : ∀ y, ∑ z, γ y z = 1) (L : A → X → ℝ) (d : Z → A) :
    ∃ δ : Y → A → ℝ, (∀ y a, 0 ≤ δ y a) ∧ (∀ y, ∑ a, δ y a = 1) ∧
      rLoss pX σ L δ = expLoss pX (compKernel σ γ) L d := by
  classical
  refine ⟨garbleRule γ d, fun y a => Finset.sum_nonneg fun z _ => hγ0 y z, fun y => ?_,
    (garble_expLoss pX σ γ L d).symm⟩
  unfold garbleRule
  convert (Finset.sum_fiberwise univ d (γ y)).trans (hγ1 y)

/-- Theorem 7, easy direction: a garbling never lowers the least expected loss. -/
theorem garbling_dominates [Nonempty A] [DecidableEq Y] [DecidableEq Z] (pX : X → ℝ)
    (σ : X → Y → ℝ) (γ : Y → Z → ℝ) (hγ0 : ∀ y z, 0 ≤ γ y z) (hγ1 : ∀ y, ∑ z, γ y z = 1)
    (L : A → X → ℝ) :
    bayesLoss pX σ L ≤ bayesLoss pX (compKernel σ γ) L := by
  obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Z → A))
    (fun d => expLoss pX (compKernel σ γ) L d)
  obtain ⟨δ, h0, h1, hδ⟩ := garble_strategy pX σ γ hγ0 hγ1 L d
  calc bayesLoss pX σ L ≤ rLoss pX σ L δ := bayesLoss_le_rLoss pX σ L δ h0 h1
    _ = expLoss pX (compKernel σ γ) L d := hδ
    _ = bayesLoss pX (compKernel σ γ) L := hd.symm

/-- Theorem 7, easy direction, for regret. -/
theorem garbling_regret [Nonempty A] [DecidableEq Y] [DecidableEq Z] (pX : X → ℝ)
    (σ : X → Y → ℝ) (γ : Y → Z → ℝ) (hγ0 : ∀ y z, 0 ≤ γ y z) (hγ1 : ∀ y, ∑ z, γ y z = 1)
    (L : A → X → ℝ) :
    structRegret pX σ L ≤ structRegret pX (compKernel σ γ) L := by
  unfold structRegret
  linarith [garbling_dominates pX σ γ hγ0 hγ1 L]

end AshbyProofs.Info
