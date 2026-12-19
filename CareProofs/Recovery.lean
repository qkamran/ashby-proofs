import Mathlib

set_option linter.style.header false

/-!
# Care-Equilibrium backlog item C5: Theorem R(i) and Corollary 0 (Arrow 1951 recovered)

Status: proved; definitions and statements proposed, awaiting Qeis's approval (not frozen).

Oxford poster (Sept 2026), Theorem R(i), Unconditional: under A1–A4 with `λᵢ ≡ 0`, `T = {0}`,
depth-0 Care is utility of the market bundle, `𝒞ᵢ⁽⁰⁾[ω] = uᵢ(xᵢ)`, so the argmax sets coincide and
`ω^AD = π₀(ω*)`: an identity of variational problems. Corollary 0: with `Fu ≡ 0`, `ε ≡ 0`, the
First Welfare Theorem is the depth-0 instance, and Care-Pareto dominance (Def. 5.2a) is the
classical Pareto order at `n = 0`.

Here:

* `isMaxOn_affine_iff`, `depth0_recovery`: if `C ω = a · u (π₀ ω) + b` with `a > 0`, then `ω`
  maximises `C` on `S` iff `π₀ ω` maximises `u` on `π₀ '' S` (the poster's identity holds up to a
  positive affine map, which leaves argmax sets unchanged);
* `budget_le_of_utility_ge`, `first_welfare`: in a finite exchange economy with locally
  non-satiated utilities, a competitive equilibrium allocation is Pareto optimal;
* `careParetoDominates_iff`, `first_welfare_care`: if each agent's depth-0 Care is a positive
  affine map of utility, Care-Pareto dominance equals Pareto dominance, so the equilibrium is
  Care-Pareto optimal at depth 0.

What the Lean version leaves out: bundles are vectors in `ℝ^L` with no consumption-set constraint
and feasibility with equality (no free disposal); the identification `𝒞ᵢ⁽⁰⁾ = aᵢ uᵢ ∘ π₀ + bᵢ` is a
hypothesis (it is what A1–A4 with `λ ≡ 0`, `T = {0}` deliver in the chapter), not derived from the
Hilbert-space model; existence of equilibrium is not addressed.
-/

open Set

namespace CareProofs

/-! ### Theorem R(i): the depth-0 identity of argmax sets -/

/-- A positive affine change of an objective leaves its maximisers unchanged. -/
theorem isMaxOn_affine_iff {X : Type*} (u : X → ℝ) {a b : ℝ} (ha : 0 < a) (S : Set X) (x : X) :
    IsMaxOn (fun y => a * u y + b) S x ↔ IsMaxOn u S x := by
  simp only [isMaxOn_iff]
  constructor
  · intro h y hy
    have := h y hy
    nlinarith
  · intro h y hy
    nlinarith [h y hy]

/-- Theorem R(i): if depth-0 Care is a positive affine map of utility of the market part
`π₀ ω`, a history is Care-optimal on `S` exactly when its market part is utility-optimal on the
projected set `π₀ '' S`. -/
theorem depth0_recovery {Ω X : Type*} (π₀ : Ω → X) (u : X → ℝ) (C : Ω → ℝ) {a b : ℝ}
    (ha : 0 < a) (hC : ∀ ω, C ω = a * u (π₀ ω) + b) (S : Set Ω) (ω : Ω) :
    IsMaxOn C S ω ↔ IsMaxOn u (π₀ '' S) (π₀ ω) := by
  have hC' : C = fun ω => a * (u ∘ π₀) ω + b := funext hC
  rw [hC', isMaxOn_affine_iff (u ∘ π₀) ha S ω]
  simp only [isMaxOn_iff, Set.forall_mem_image, Function.comp]

/-! ### Corollary 0: the First Welfare Theorem in a finite exchange economy -/

variable {I L : Type*} [Fintype I] [Fintype L]

/-- The value of a bundle at prices `p`. -/
def value (p y : L → ℝ) : ℝ := ∑ l, p l * y l

/-- Local non-satiation: arbitrarily close to any bundle there is a strictly better one. -/
def LocallyNonsatiated (u : (L → ℝ) → ℝ) : Prop :=
  ∀ y : L → ℝ, ∀ ε > 0, ∃ z, dist z y < ε ∧ u y < u z

/-- An allocation is feasible if it redistributes the endowments exactly. -/
def Feasible (e x : I → L → ℝ) : Prop := ∑ i, x i = ∑ i, e i

/-- A competitive equilibrium `(p, x)`: feasible, and each bundle is best in its budget set. -/
def IsEquilibrium (u : I → (L → ℝ) → ℝ) (e : I → L → ℝ) (p : L → ℝ) (x : I → L → ℝ) : Prop :=
  Feasible e x ∧ ∀ i, IsMaxOn (u i) {y | value p y ≤ value p (e i)} (x i)

/-- `x'` Pareto-dominates `x`: nobody worse off, somebody strictly better off. -/
def ParetoDominates (u : I → (L → ℝ) → ℝ) (x' x : I → L → ℝ) : Prop :=
  (∀ i, u i (x i) ≤ u i (x' i)) ∧ ∃ j, u j (x j) < u j (x' j)

lemma continuous_value (p : L → ℝ) : Continuous (value p) :=
  continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)

lemma value_sum (p : L → ℝ) (x : I → L → ℝ) : value p (∑ i, x i) = ∑ i, value p (x i) := by
  simp only [value, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Under local non-satiation, a bundle at least as good as a budget-optimal one costs at least
the budget. -/
theorem budget_le_of_utility_ge {u : (L → ℝ) → ℝ} (hlns : LocallyNonsatiated u) {p x y : L → ℝ}
    {w : ℝ} (hopt : IsMaxOn u {z | value p z ≤ w} x) (hy : u x ≤ u y) : w ≤ value p y := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {z | value p z < w} := isOpen_lt (continuous_value p) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen y hlt
  obtain ⟨z, hz, hbetter⟩ := hlns y ε hε
  have hzU : value p z < w := hball (Metric.mem_ball.mpr hz)
  have := isMaxOn_iff.mp hopt z (le_of_lt hzU)
  linarith

/-- The First Welfare Theorem (chapter Corollary 0): with locally non-satiated utilities, no
feasible allocation Pareto-dominates a competitive equilibrium allocation. -/
theorem first_welfare {u : I → (L → ℝ) → ℝ} (hlns : ∀ i, LocallyNonsatiated (u i))
    {e : I → L → ℝ} {p : L → ℝ} {x : I → L → ℝ} (heq : IsEquilibrium u e p x) :
    ¬ ∃ x', Feasible e x' ∧ ParetoDominates u x' x := by
  rintro ⟨x', hf, hall, j, hj⟩
  have hge : ∀ i, value p (e i) ≤ value p (x' i) := fun i =>
    budget_le_of_utility_ge (hlns i) (heq.2 i) (hall i)
  have hgt : value p (e j) < value p (x' j) := by
    by_contra h
    push Not at h
    have := isMaxOn_iff.mp (heq.2 j) (x' j) h
    linarith
  have hsum : ∑ i, value p (e i) < ∑ i, value p (x' i) :=
    Finset.sum_lt_sum (fun i _ => hge i) ⟨j, Finset.mem_univ j, hgt⟩
  rw [← value_sum, ← value_sum, hf] at hsum
  exact lt_irrefl _ hsum

/-- Care-Pareto dominance at depth 0 (chapter Def. 5.2a with `n = 0`), for Care functionals `C`. -/
def CareParetoDominates (C : I → (L → ℝ) → ℝ) (x' x : I → L → ℝ) : Prop :=
  ParetoDominates C x' x

omit [Fintype I] [Fintype L] in
/-- If each agent's depth-0 Care is a positive affine map of utility, Care-Pareto dominance is
exactly Pareto dominance. -/
theorem careParetoDominates_iff {u C : I → (L → ℝ) → ℝ} {a b : I → ℝ} (ha : ∀ i, 0 < a i)
    (hC : ∀ i y, C i y = a i * u i y + b i) (x' x : I → L → ℝ) :
    CareParetoDominates C x' x ↔ ParetoDominates u x' x := by
  have key : ∀ i y z, C i y ≤ C i z ↔ u i y ≤ u i z := by
    intro i y z
    rw [hC, hC]
    constructor <;> intro h <;> nlinarith [ha i]
  have keylt : ∀ i y z, C i y < C i z ↔ u i y < u i z := by
    intro i y z
    rw [hC, hC]
    constructor <;> intro h <;> nlinarith [ha i]
  simp only [CareParetoDominates, ParetoDominates, key, keylt]

/-- Corollary 0 in Care terms: a competitive equilibrium is Care-Pareto optimal at depth 0. -/
theorem first_welfare_care {u C : I → (L → ℝ) → ℝ} {a b : I → ℝ} (ha : ∀ i, 0 < a i)
    (hC : ∀ i y, C i y = a i * u i y + b i) (hlns : ∀ i, LocallyNonsatiated (u i))
    {e : I → L → ℝ} {p : L → ℝ} {x : I → L → ℝ} (heq : IsEquilibrium u e p x) :
    ¬ ∃ x', Feasible e x' ∧ CareParetoDominates C x' x := by
  rintro ⟨x', hf, hd⟩
  exact first_welfare hlns heq ⟨x', hf, (careParetoDominates_iff ha hC x' x).mp hd⟩

end CareProofs
