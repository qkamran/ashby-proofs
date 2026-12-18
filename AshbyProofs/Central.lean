import AshbyProofs.InfoBounds

set_option linter.style.header false

/-!
# Backlog item 3: the central-regulator bound

Chapter: §1.2.9, Proposition 5(ii), Eq. (39). Companion: Proposition 6(v).

A central regulator whose model takes at most `2^C` values errs with probability at least
`(H(K) − C − 1) / log₂ |K|`. Proof as in the chapter: `I(X;M) ≤ H(M) ≤ log₂ |M| ≤ C`
(`mutualInfo_le_logb_card`), then the converse of Theorem 1.

Relation to Eq. (39): for `n` autonomous units with independent parts the chapter substitutes
`H(K) = ∑ᵢ H(Kᵢ)` and `log₂ |K| = ∑ᵢ log₂ |Kᵢ|`. That substitution is backlog item 10
(two units: `Structure.entBits_prod`); the bound here holds for any decision-relevant
partition, with or without the product structure.

Status: proved; statement approved by Qeis and frozen on 18 December 2026.
-/

namespace AshbyProofs.Info

open Real Finset

variable {X M A : Type*} [Fintype X] [Fintype M] [Fintype A] [DecidableEq A]

/-- Proposition 5(ii), general form: a regulator whose model takes at most `2^C` values
satisfies `Pr[E] ≥ (H(K) − C − 1) / log₂ |K|`. -/
theorem central_regulator_bound (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1)
    (astar : X → A) (pol : M → A) (C : ℝ) (hC : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ C) :
    (entropy (lawK pX astar) - C - 1) / logb 2 (univ.image astar).card
      ≤ errProb pX κ astar pol := by
  -- the model has at least one state, since `κ x` is a law and `X` is nonempty
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  obtain ⟨x₀⟩ := hX
  have hM : 0 < Fintype.card M := by
    rw [Fintype.card_pos_iff]
    by_contra h
    rw [not_nonempty_iff] at h
    have := hk1 x₀
    simp at this
  have hMpos : (0 : ℝ) < Fintype.card M := by exact_mod_cast hM
  -- `log₂ |M| ≤ C`
  have hlogM : logb 2 (Fintype.card M) ≤ C := by
    have := Real.logb_le_logb_of_le (b := 2) one_lt_two hMpos hC
    rwa [Real.logb_rpow two_pos (by norm_num)] at this
  have hI : mutualInfo pX κ ≤ C :=
    (mutualInfo_le_logb_card pX hp0 hp1 κ hk0 hk1).trans hlogM
  -- `log₂ |K| ≥ 0`
  have hL : 0 ≤ logb 2 ((univ.image astar).card : ℝ) := by
    rw [Real.logb]
    exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos one_lt_two).le
  calc (entropy (lawK pX astar) - C - 1) / logb 2 (univ.image astar).card
      ≤ (entropy (lawK pX astar) - mutualInfo pX κ - 1) / logb 2 (univ.image astar).card :=
        div_le_div_of_nonneg_right (by linarith) hL
    _ ≤ errProb pX κ astar pol := requisite_info_converse pX hp0 hp1 κ hk0 hk1 astar pol

end AshbyProofs.Info
