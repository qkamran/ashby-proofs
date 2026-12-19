import Mathlib

set_option linter.style.header false

/-!
# Care-Equilibrium backlog item C6: Theorem S, matrix version

Status: proved; statements proposed, awaiting Qeis's approval (not frozen).

Oxford poster (Sept 2026), Theorem S (after repair C4); chapter Thm 2.10. The three generators
`F` (Fürsorge), `P` (market) and `A` (Mitsein) act on the history space; when they commute pairwise
the joint evolution factorises, `e^{F+P+A} = e^F e^P e^A`, conjugation by `e^X` distorts an operator
by at most `e^{2‖X‖}`, and conversely factorisation of the one-parameter evolutions for all `t`
forces the generators to commute.

Here, in any real Banach algebra `𝔸` with `‖1‖ = 1` (so square matrices with an operator norm, and
bounded operators on a Hilbert space):

* `norm_exp_le`: `‖exp X‖ ≤ e^{‖X‖}` (not in this Mathlib; proved from the series);
  this and the bound need no completeness;
* `exp_add_add_of_commute`: pairwise commuting `F, P, A` give `exp(F+P+A) = exp F · exp P · exp A`;
* `norm_conj_exp_le`: `‖e^X A e^{−X}‖ ≤ e^{2‖X‖} ‖A‖`;
* `commute_of_exp_smul_mul`: if `exp(t(F+P)) = exp(tF) · exp(tP)` for all real `t`, then
  `F P = P F` (compare second derivatives at `t = 0`);
* `exp_smul_add_iff_commute`: the two directions together;
* `matrix_exp_add_add_of_commute`, `matrix_commute_of_exp_smul_mul`: the same for real square
  matrices, with no norm in the statement.

What the Lean version leaves out: the generators are bounded (elements of a Banach algebra);
the poster's unbounded generators on `L²` histories and their domains are not covered. The
converse uses all real `t` (it needs only `t` near 0); the bound uses `‖1‖ = 1`.
-/

open NormedSpace

namespace CareProofs

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

omit [CompleteSpace 𝔸] in
/-- `‖exp X‖ ≤ e^{‖X‖}` in a real Banach algebra with `‖1‖ = 1`. -/
theorem norm_exp_le [NormOneClass 𝔸] (X : 𝔸) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  have hterm : ∀ n : ℕ, ‖((n.factorial : ℝ)⁻¹) • X ^ n‖ ≤ ‖X‖ ^ n / n.factorial := by
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le X n) (by positivity)
  have hs : Summable fun n : ℕ => ‖((n.factorial : ℝ)⁻¹) • X ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (Real.summable_pow_div_factorial _)
  rw [congrFun (exp_eq_tsum ℝ) X, Real.exp_eq_exp_ℝ, congrFun exp_eq_tsum_div ‖X‖]
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum hterm (Real.summable_pow_div_factorial _))

/-- Theorem S, factorisation: pairwise commuting generators give `e^{F+P+A} = e^F e^P e^A`. -/
theorem exp_add_add_of_commute {F P A : 𝔸} (hFP : Commute F P) (hFA : Commute F A)
    (hPA : Commute P A) : exp (F + P + A) = exp F * exp P * exp A := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [exp_add_of_commute (hFA.add_left hPA), exp_add_of_commute hFP]

omit [CompleteSpace 𝔸] in
/-- Theorem S, adjoint bound: `‖e^X A e^{−X}‖ ≤ e^{2‖X‖} ‖A‖`. -/
theorem norm_conj_exp_le [NormOneClass 𝔸] (X A : 𝔸) :
    ‖exp X * A * exp (-X)‖ ≤ Real.exp (2 * ‖X‖) * ‖A‖ := by
  have h1 := norm_exp_le X
  have h2 : ‖exp (-X)‖ ≤ Real.exp ‖X‖ := by simpa using norm_exp_le (-X)
  calc ‖exp X * A * exp (-X)‖ ≤ ‖exp X‖ * ‖A‖ * ‖exp (-X)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Real.exp ‖X‖ * ‖A‖ * Real.exp ‖X‖ := by gcongr
    _ = Real.exp (2 * ‖X‖) * ‖A‖ := by rw [two_mul, Real.exp_add]; ring

/-- Theorem S, converse: if the one-parameter evolutions factorise for all `t`, the generators
commute. -/
theorem commute_of_exp_smul_mul {F P : 𝔸}
    (h : ∀ t : ℝ, exp (t • (F + P)) = exp (t • F) * exp (t • P)) : Commute F P := by
  set f : ℝ → 𝔸 := fun t => exp (t • (F + P)) with hf
  set g : ℝ → 𝔸 := fun t => exp (t • F) * exp (t • P) with hg
  have hfg : f = g := funext h
  -- first derivatives
  have df : ∀ t, HasDerivAt f (exp (t • (F + P)) * (F + P)) t :=
    fun t => hasDerivAt_exp_smul_const (F + P) t
  have dg : ∀ t, HasDerivAt g
      (exp (t • F) * F * exp (t • P) + exp (t • F) * (exp (t • P) * P)) t :=
    fun t => (hasDerivAt_exp_smul_const F t).fun_mul (hasDerivAt_exp_smul_const P t)
  have ef : deriv f = fun t => exp (t • (F + P)) * (F + P) := funext fun t => (df t).deriv
  have eg : deriv g = fun t => exp (t • F) * F * exp (t • P) + exp (t • F) * (exp (t • P) * P) :=
    funext fun t => (dg t).deriv
  -- second derivatives at 0
  have ddf : HasDerivAt (deriv f) (exp ((0 : ℝ) • (F + P)) * (F + P) * (F + P)) 0 := by
    rw [ef]; exact (hasDerivAt_exp_smul_const (F + P) 0).mul_const (F + P)
  have ddg : HasDerivAt (deriv g)
      (exp ((0 : ℝ) • F) * F * F * exp ((0 : ℝ) • P) +
          exp ((0 : ℝ) • F) * F * (exp ((0 : ℝ) • P) * P) +
        (exp ((0 : ℝ) • F) * F * (exp ((0 : ℝ) • P) * P) +
          exp ((0 : ℝ) • F) * (exp ((0 : ℝ) • P) * P * P))) 0 := by
    rw [eg]
    exact (((hasDerivAt_exp_smul_const F 0).mul_const F).fun_mul
        (hasDerivAt_exp_smul_const P 0)).add
      ((hasDerivAt_exp_smul_const F 0).fun_mul ((hasDerivAt_exp_smul_const P 0).mul_const P))
  have key := ddf.unique (hfg ▸ ddg)
  simp only [zero_smul, exp_zero, one_mul, mul_one] at key
  have e : (F + P) * (F + P) = F * F + F * P + P * F + P * P := by noncomm_ring
  rw [e, ← add_assoc] at key
  exact (add_left_cancel (add_right_cancel key)).symm

/-- Theorem S, both directions: the evolutions factorise for all `t` iff the generators commute. -/
theorem exp_smul_add_iff_commute (F P : 𝔸) :
    (∀ t : ℝ, exp (t • (F + P)) = exp (t • F) * exp (t • P)) ↔ Commute F P := by
  refine ⟨commute_of_exp_smul_mul, fun hFP t => ?_⟩
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [smul_add, exp_add_of_commute ((hFP.smul_left t).smul_right t)]

/-! ### The matrix version (no norm in the statements) -/

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Theorem S for real square matrices: pairwise commuting `F, P, A` give
`exp(F+P+A) = exp F · exp P · exp A`. -/
theorem matrix_exp_add_add_of_commute {F P A : Matrix m m ℝ} (hFP : Commute F P)
    (hFA : Commute F A) (hPA : Commute P A) : exp (F + P + A) = exp F * exp P * exp A := by
  open scoped Matrix.Norms.Operator in exact exp_add_add_of_commute hFP hFA hPA

/-- Theorem S converse for real square matrices: if `exp(t(F+P)) = exp(tF) · exp(tP)` for all
real `t`, then `F P = P F`. -/
theorem matrix_commute_of_exp_smul_mul {F P : Matrix m m ℝ}
    (h : ∀ t : ℝ, exp (t • (F + P)) = exp (t • F) * exp (t • P)) : Commute F P := by
  open scoped Matrix.Norms.Operator in exact commute_of_exp_smul_mul h

end CareProofs
