import CareProofs.Orders

set_option linter.style.header false

/-!
# Care-Equilibrium backlog item C2: the two regimes of Theorem R(ii)

Status: proved; statements approved by Qeis and frozen on 19 December 2026.

Theorem R(ii) of the Oxford poster (Sept 2026), chapter Thm 5.3(iv), is Conditional: under
`εᵢⱼ ∈ [ε₀, ε₁]`, `0 < ε₀ ≤ ε₁`, and feasible variations (R4) with aggregate `δ̄_N`, the
Care-welfare gap `G_N = W[ω*] − W[ω^AD]` satisfies

  `N log(1 + ε₀ δ̄_N) ≤ G_N ≤ N log(1 + ε₁ δ̄_N) + O(N)`.

This file takes that two-sided bound as a hypothesis and derives the order of the gap:

* Regime I (aggregate variation bounded, `d ≤ δ̄_N ≤ D`): `G_N = Θ(N)`;
* Regime II (per-agent variation bounded, `d·N ≤ δ̄_N ≤ D·N`): `G_N = Θ(N log N)`.

With item C1 (`not_theta_rpow_three_halves`), neither regime gives `Θ(N^{3/2})`.
What the Lean version leaves out: the welfare model itself, and the proof of the two-sided bound
(that is the Conditional content of R(ii)); here `G` and `δ̄` are arbitrary real sequences.
-/

open Asymptotics Filter Real

namespace CareProofs

/-- Theorem R(ii), Regime I: bounded aggregate variation gives a gap of order `N`. -/
theorem gap_theta_regimeI {G δ : ℕ → ℝ} {ε₀ ε₁ d D C : ℝ}
    (hε₀ : 0 < ε₀) (hε : ε₀ ≤ ε₁) (hd : 0 < d)
    (hδ : ∀ᶠ N : ℕ in atTop, d ≤ δ N ∧ δ N ≤ D)
    (hlow : ∀ᶠ N : ℕ in atTop, (N : ℝ) * log (1 + ε₀ * δ N) ≤ G N)
    (hup : ∀ᶠ N : ℕ in atTop, G N ≤ (N : ℝ) * log (1 + ε₁ * δ N) + C * N) :
    G =Θ[atTop] (fun N : ℕ => (N : ℝ)) := by
  have hε₁ : 0 < ε₁ := lt_of_lt_of_le hε₀ hε
  have ha : 0 < log (1 + ε₀ * d) := Real.log_pos (by nlinarith)
  refine ⟨IsBigO.of_bound (log (1 + ε₁ * D) + |C|) ?_,
    IsBigO.of_bound (1 / log (1 + ε₀ * d)) ?_⟩
  · filter_upwards [hδ, hlow, hup] with N ⟨h1, h2⟩ hl hu
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hδp : 0 < δ N := lt_of_lt_of_le hd h1
    have l0 : 0 ≤ log (1 + ε₀ * δ N) := Real.log_nonneg (by nlinarith)
    have G0 : 0 ≤ G N := le_trans (mul_nonneg hN l0) hl
    have mono : log (1 + ε₁ * δ N) ≤ log (1 + ε₁ * D) :=
      Real.log_le_log (by nlinarith) (by nlinarith)
    rw [Real.norm_of_nonneg G0, Real.norm_of_nonneg hN]
    nlinarith [le_abs_self C, mul_le_mul_of_nonneg_left mono hN,
      mul_le_mul_of_nonneg_left (le_abs_self C) hN]
  · filter_upwards [hδ, hlow] with N ⟨h1, _⟩ hl
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have mono : log (1 + ε₀ * d) ≤ log (1 + ε₀ * δ N) :=
      Real.log_le_log (by nlinarith) (by nlinarith)
    have key : (N : ℝ) * log (1 + ε₀ * d) ≤ G N :=
      le_trans (mul_le_mul_of_nonneg_left mono hN) hl
    have G0 : 0 ≤ G N := le_trans (mul_nonneg hN ha.le) key
    rw [Real.norm_of_nonneg G0, Real.norm_of_nonneg hN, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ ha]
    linarith

/-- Theorem R(ii), Regime II: per-agent bounded variation gives a gap of order `N log N`. -/
theorem gap_theta_regimeII {G δ : ℕ → ℝ} {ε₀ ε₁ d D C : ℝ}
    (hε₀ : 0 < ε₀) (hε : ε₀ ≤ ε₁) (hd : 0 < d)
    (hδ : ∀ᶠ N : ℕ in atTop, d * N ≤ δ N ∧ δ N ≤ D * N)
    (hlow : ∀ᶠ N : ℕ in atTop, (N : ℝ) * log (1 + ε₀ * δ N) ≤ G N)
    (hup : ∀ᶠ N : ℕ in atTop, G N ≤ (N : ℝ) * log (1 + ε₁ * δ N) + C * N) :
    G =Θ[atTop] (fun N : ℕ => (N : ℝ) * log N) := by
  have hε₁ : 0 < ε₁ := lt_of_lt_of_le hε₀ hε
  set k0 := log (ε₀ * d)
  set k1 := log (1 + ε₁ * D) + C
  have hL : ∀ᶠ N : ℕ in atTop, 2 * |k0| + 2 * |k1| ≤ log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  -- the two pointwise bounds `N log N / 2 ≤ G N ≤ 2 N log N`
  have hb : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * log N / 2 ≤ G N ∧ G N ≤ 2 * ((N : ℝ) * log N) ∧ 0 ≤ (N : ℝ) * log N := by
    filter_upwards [hδ, hlow, hup, hL, eventually_ge_atTop 1] with N ⟨h1, h2⟩ hl hu hLN hN1
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hN : (0 : ℝ) < N := by linarith
    have hlogN : 0 ≤ log (N : ℝ) := Real.log_nonneg hN1'
    have hδp : 0 < δ N := lt_of_lt_of_le (by positivity) h1
    have hD : 0 < D := by nlinarith
    -- lower: log(1 + ε₀ δ) ≥ log(ε₀ d N) = k0 + log N
    have low1 : k0 + log (N : ℝ) ≤ log (1 + ε₀ * δ N) := by
      have : log (ε₀ * d * N) ≤ log (1 + ε₀ * δ N) :=
        Real.log_le_log (by positivity) (by nlinarith)
      rwa [Real.log_mul (by positivity) hN.ne'] at this
    -- upper: log(1 + ε₁ δ) ≤ log((1 + ε₁ D) N) = log(1 + ε₁ D) + log N
    have up1 : log (1 + ε₁ * δ N) ≤ log (1 + ε₁ * D) + log (N : ℝ) := by
      have : log (1 + ε₁ * δ N) ≤ log ((1 + ε₁ * D) * N) :=
        Real.log_le_log (by positivity) (by nlinarith)
      rwa [Real.log_mul (by positivity) hN.ne'] at this
    have a0 := neg_abs_le k0
    have a1 := le_abs_self k1
    have a1' := abs_nonneg k0
    refine ⟨?_, ?_, mul_nonneg hN.le hlogN⟩
    · have : (N : ℝ) * (k0 + log N) ≤ G N :=
        le_trans (mul_le_mul_of_nonneg_left low1 hN.le) hl
      have hk : log (N : ℝ) / 2 ≤ k0 + log N := by linarith [abs_nonneg k1]
      nlinarith [mul_le_mul_of_nonneg_left hk hN.le]
    · have : G N ≤ (N : ℝ) * (k1 + log N) := by
        have := mul_le_mul_of_nonneg_left up1 hN.le
        simp only [k1]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (show k1 + log (N : ℝ) ≤ 2 * log N by
        nlinarith [abs_nonneg k1]) hN.le]
  refine ⟨IsBigO.of_bound 2 ?_, IsBigO.of_bound 2 ?_⟩
  · filter_upwards [hb] with N ⟨h1, h2, h3⟩
    have G0 : 0 ≤ G N := le_trans (by linarith) h1
    rw [Real.norm_of_nonneg G0, Real.norm_of_nonneg h3]; exact h2
  · filter_upwards [hb] with N ⟨h1, h2, h3⟩
    have G0 : 0 ≤ G N := le_trans (by linarith) h1
    rw [Real.norm_of_nonneg G0, Real.norm_of_nonneg h3]; linarith

/-- Neither regime of Theorem R(ii) yields the `Θ(N^{3/2})` of Conjecture 2.7′. -/
theorem gap_not_theta_rpow_three_halves {G δ : ℕ → ℝ} {ε₀ ε₁ d D C : ℝ}
    (hε₀ : 0 < ε₀) (hε : ε₀ ≤ ε₁) (hd : 0 < d)
    (hδ : (∀ᶠ N : ℕ in atTop, d ≤ δ N ∧ δ N ≤ D) ∨ (∀ᶠ N : ℕ in atTop, d * N ≤ δ N ∧ δ N ≤ D * N))
    (hlow : ∀ᶠ N : ℕ in atTop, (N : ℝ) * log (1 + ε₀ * δ N) ≤ G N)
    (hup : ∀ᶠ N : ℕ in atTop, G N ≤ (N : ℝ) * log (1 + ε₁ * δ N) + C * N) :
    ¬ G =Θ[atTop] (fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 2)) := by
  intro h
  have hpos : ∃ᶠ N : ℕ in atTop, (N : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 :=
    (eventually_gt_atTop 0).frequently.mono fun N hN =>
      (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).ne'
  have hlin : (fun N : ℕ => (N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 2)) :=
    nat_isLittleO_mul_log.trans nat_mul_log_isLittleO_rpow
  rcases hδ with hδ | hδ
  · exact isLittleO_irrefl hpos
      (h.symm.isBigO.trans_isLittleO
        ((gap_theta_regimeI hε₀ hε hd hδ hlow hup).isBigO.trans_isLittleO hlin))
  · exact isLittleO_irrefl hpos
      (h.symm.isBigO.trans_isLittleO
        ((gap_theta_regimeII hε₀ hε hd hδ hlow hup).isBigO.trans_isLittleO
          nat_mul_log_isLittleO_rpow))

end CareProofs
