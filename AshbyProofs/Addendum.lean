import AshbyProofs.TheoremA

set_option linter.style.header false

/-!
# Addendum A.6, Example 1: capacity without sufficiency

Kamran & Baretto, proofs companion, third edition (December 2026), Section 6, Example 1
(first published as Addendum A.6). Four equally likely
environment states, two actions. The model `M0 = 1{X ∈ {1,3}}` (here `{0,2}`, counting
from 0) carries exactly `H(K) = 1` bit about `X`, yet every policy errs with probability 1/2.
This refutes the "if" direction of the first-edition Theorem 4 (Theorem C), withdrawn in the
second edition and replaced by Theorem 5.
-/

namespace AshbyProofs.Info

open Real Finset

/-- Uniform law on four states. -/
noncomputable def pX4 : Fin 4 → ℝ := fun _ => 1 / 4

/-- Optimal action: `true` for states 2 and 3 (paper: 3 and 4). -/
def astar4 : Fin 4 → Bool := fun x => decide (2 ≤ x.val)

/-- The model `M0`: `true` for states 0 and 2 (paper: 1 and 3). -/
def m0 : Fin 4 → Bool := fun x => decide (x.val % 2 = 0)

/-- Deterministic kernel of `M0`. -/
noncomputable def κ0 : Fin 4 → Bool → ℝ := fun x m => if m = m0 x then 1 else 0

lemma negMulLog_quarter : negMulLog (4⁻¹ : ℝ) = 2⁻¹ * log 2 := by
  rw [negMulLog, log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  push_cast
  ring

lemma negMulLog_half : negMulLog (2⁻¹ : ℝ) = 2⁻¹ * log 2 := by
  rw [negMulLog, log_inv]
  ring

/-- Every policy errs with probability exactly 1/2. -/
theorem example1_error (pol : Bool → Bool) : errProb pX4 κ0 astar4 pol = 1 / 2 := by
  unfold errProb pX4 κ0 astar4 m0
  cases h0 : pol false <;> cases h1 : pol true <;>
    simp [Fin.sum_univ_four, h0, h1] <;> norm_num

/-- `M0` carries exactly one bit about `X`, and `H(K)` is one bit: the capacity condition
`I(X;M0) ≥ H(K)` holds with equality. -/
theorem example1_info : mutualInfo pX4 κ0 = 1 ∧ entropy (lawK pX4 astar4) = 1 := by
  have hl : log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hM : lawM pX4 κ0 = fun _ => 2⁻¹ := by
    funext m
    cases m <;> simp [lawM, pX4, κ0, m0, Fin.sum_univ_four] <;> norm_num
  have hK : lawK pX4 astar4 = fun _ => 2⁻¹ := by
    funext a
    have hc : (univ.filter (fun x : Fin 4 => astar4 x = a)).card = 2 := by
      cases a <;> decide
    simp only [lawK, pX4, Finset.sum_const, hc, nsmul_eq_mul]
    norm_num
  have hB : entropy (fun _ : Bool => (2⁻¹ : ℝ)) = 1 := by
    simp only [entropy, Fintype.sum_bool, negMulLog_half]
    field_simp
    ring
  have hX : entropy pX4 = 2 := by
    simp only [entropy, pX4, one_div, Fin.sum_univ_four, negMulLog_quarter]
    field_simp
    ring
  have hJ : entropy (fun xm : Fin 4 × Bool => pX4 xm.1 * κ0 xm.1 xm.2) = 2 := by
    simp [entropy, Fintype.sum_prod_type, Fin.sum_univ_four, pX4, κ0, m0, negMulLog_quarter]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [mutualInfo, hM, hB, hX, hJ]
    norm_num
  · rw [hK, hB]

/-- Example 1, packaged: the capacity condition holds, yet no policy achieves zero error.
This is the counterexample to the first-edition Theorem C biconditional. -/
theorem example1_capacity_without_sufficiency :
    entropy (lawK pX4 astar4) ≤ mutualInfo pX4 κ0 ∧
      ∀ pol : Bool → Bool, errProb pX4 κ0 astar4 pol = 1 / 2 := by
  obtain ⟨h1, h2⟩ := example1_info
  exact ⟨by rw [h1, h2], example1_error⟩

end AshbyProofs.Info
