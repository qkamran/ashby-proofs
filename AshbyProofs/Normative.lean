import AshbyProofs.TheoremA

set_option linter.style.header false

/-!
# Proposition 2(i): the norm fixes requisite variety

Chapter: §1.2.8, Proposition 2(i), Eq. (30). Companion: Proposition 3(i) and Lemma 7
(4th ed. numbering as cited in the chapter).

A normative frame `P = (A_P, L_P)` has a unique minimiser `a°(x)` of its valuation for every
`x`; `E_P = {A ≠ a°(X)}` is the event of departing from the norm, and `K_P` is the partition
of `X` by `a°`.

The statements below hold for **any** map `a° : X → A`. The proofs of Theorem 1
(`requisite_info_converse`, `requisite_info_exact`, `requisite_info_achievable`) never use
that `astar` is optimal for a loss, so they apply word for word to the norm action, as the
chapter's proof sketch says. The Lean form is therefore stronger than the paper's: it does
not need `A_P`, `L_P` or the uniqueness of the minimiser at all.

Status: proved; statements approved by Qeis and frozen on 18 December 2026.
-/

namespace AshbyProofs.Info

open Real Finset

variable {X M A : Type*} [Fintype X] [Fintype M] [Fintype A] [DecidableEq A]

/-- Proposition 2(i), Eq. (30): for any regulator, the probability of departing from the norm
`a°` is at least `(H(K_P) − I(X;M) − 1) / log₂ |K_P|`. -/
theorem norm_converse (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1)
    (anorm : X → A) (pol : M → A) :
    (entropy (lawK pX anorm) - mutualInfo pX κ - 1) / logb 2 (univ.image anorm).card
      ≤ errProb pX κ anorm pol :=
  requisite_info_converse pX hp0 hp1 κ hk0 hk1 anorm pol

/-- Proposition 2(i), exact compliance: `Pr[E_P] = 0` forces `I(X;M) ≥ H(K_P)`. -/
theorem norm_compliance_requires (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1)
    (anorm : X → A) (pol : M → A) (hE : errProb pX κ anorm pol = 0) :
    entropy (lawK pX anorm) ≤ mutualInfo pX κ :=
  requisite_info_exact pX hp0 hp1 κ hk0 hk1 anorm pol hE

/-- Proposition 2(i), attainment: the model `M = K_P` complies exactly and acquires exactly
`H(K_P)` bits. -/
theorem norm_compliance_attained (pX : X → ℝ) (anorm : X → A) :
    let κ : X → A → ℝ := fun x a => if a = anorm x then 1 else 0
    errProb pX κ anorm id = 0 ∧ mutualInfo pX κ = entropy (lawK pX anorm) :=
  requisite_info_achievable pX anorm

end AshbyProofs.Info
