import CareProofs.Regimes

set_option linter.style.header false

/-!
# Care-Equilibrium backlog item C8: sharpness of Theorem R(ii) by linear coupling

Status: proved; definition and statements proposed, awaiting Qeis's approval (not frozen).

Oxford poster (Sept 2026), Theorem R(ii) and its proof sketch: under linear coupling the
possibility-space ratio is `|P_i| / |P_i^iso| = 1 + Σ_{j≠i} ε_ij δ_j`, so the Mitsein part of the
Care-welfare gap is `G = Σ_i log(1 + Σ_{j≠i} ε_ij δ_j)` (`linearCouplingGap`). With
`ε_ij ∈ [ε₀, ε₁]`, `δ_j ≥ 0` and `δ̄ = Σ_j δ_j`:

* `linearCouplingGap_le`: `G ≤ N log(1 + ε₁ δ̄)` (the poster's upper bound, with no `O(N)` term);
* `linearCouplingGap_ge`: `(N − 1) log(1 + ε₀ δ̄) ≤ G` (one agent's term can vanish);
* `linearCouplingGap_concentrated`: when all variation sits on one agent, `G = N log(1 + ε δ̄)` with
  `N + 1` agents, strictly below the poster's lower bound `(N + 1) log(1 + ε δ̄)`. So the lower
  bound holds with `N − 1` in place of `N` (equivalently, up to `− log(1 + ε₀ δ̄)`), not as printed;
* `linearCouplingGap_uniform`: equal coupling `ε` and equal variation `u` give
  `G = N log(1 + ε u (N − 1))`;
* `sharp_regimeI`, `sharp_regimeII`: the uniform constructions with `u = c / N` and `u = c`
  satisfy the hypotheses of item C2 and have gap `Θ(N)` and `Θ(N log N)`: both regimes are attained.

What the Lean version leaves out: the Fürsorge part of the gap (the poster's `O(N)` term) and the
derivation of the linear-coupling ratio from the possibility-space model; both are taken as given.
-/

open Asymptotics Filter Real Finset

namespace CareProofs

/-- The Mitsein part of the Care-welfare gap under linear coupling:
`Σ_i log(1 + Σ_{j≠i} ε_ij δ_j)`. -/
noncomputable def linearCouplingGap {N : ℕ} (ε : Fin N → Fin N → ℝ) (δ : Fin N → ℝ) : ℝ :=
  ∑ i, log (1 + ∑ j ∈ univ.erase i, ε i j * δ j)

variable {N : ℕ}

/-- Upper bound: `G ≤ N log(1 + ε₁ δ̄)`. -/
theorem linearCouplingGap_le {ε : Fin N → Fin N → ℝ} {δ : Fin N → ℝ} {ε₁ : ℝ}
    (hε0 : ∀ i j, 0 ≤ ε i j) (hε1 : ∀ i j, ε i j ≤ ε₁) (hδ : ∀ j, 0 ≤ δ j) :
    linearCouplingGap ε δ ≤ N * log (1 + ε₁ * ∑ j, δ j) := by
  have hterm : ∀ i, log (1 + ∑ j ∈ univ.erase i, ε i j * δ j) ≤ log (1 + ε₁ * ∑ j, δ j) := by
    intro i
    have h0 : 0 ≤ ∑ j ∈ univ.erase i, ε i j * δ j :=
      sum_nonneg fun j _ => mul_nonneg (hε0 i j) (hδ j)
    have h1 : ∑ j ∈ univ.erase i, ε i j * δ j ≤ ε₁ * ∑ j, δ j := by
      calc ∑ j ∈ univ.erase i, ε i j * δ j ≤ ∑ j ∈ univ.erase i, ε₁ * δ j :=
            sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hε1 i j) (hδ j)
        _ ≤ ∑ j, ε₁ * δ j :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ =>
              mul_nonneg ((hε0 i j).trans (hε1 i j)) (hδ j)
        _ = ε₁ * ∑ j, δ j := (mul_sum _ _ _).symm
    exact Real.log_le_log (by linarith) (by linarith)
  calc linearCouplingGap ε δ ≤ ∑ _i : Fin N, log (1 + ε₁ * ∑ j, δ j) :=
        sum_le_sum fun i _ => hterm i
    _ = N * log (1 + ε₁ * ∑ j, δ j) := by simp

/-- Lower bound: `(N − 1) log(1 + ε₀ δ̄) ≤ G`. -/
theorem linearCouplingGap_ge {ε : Fin N → Fin N → ℝ} {δ : Fin N → ℝ} {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hε : ∀ i j, ε₀ ≤ ε i j) (hδ : ∀ j, 0 ≤ δ j) :
    ((N : ℝ) - 1) * log (1 + ε₀ * ∑ j, δ j) ≤ linearCouplingGap ε δ := by
  set S := ∑ j, δ j with hS
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => hδ j
  -- each term is at least `ε₀ (S − δ_i)` inside the log
  have hin : ∀ i, ε₀ * (S - δ i) ≤ ∑ j ∈ univ.erase i, ε i j * δ j := by
    intro i
    rw [hS, ← add_sum_erase _ _ (mem_univ i), add_sub_cancel_left, mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hε i j) (hδ j)
  rcases hS0.eq_or_lt with h | hpos
  · -- no variation: the bound is `0 ≤ G`
    rw [← h, mul_zero, add_zero, Real.log_one, mul_zero]
    refine sum_nonneg fun i _ => Real.log_nonneg ?_
    have : 0 ≤ ∑ j ∈ univ.erase i, ε i j * δ j :=
      sum_nonneg fun j _ => mul_nonneg (hε₀.trans (hε i j)) (hδ j)
    linarith
  · -- chord: for `0 ≤ x ≤ S`, `(x / S) log(1 + ε₀ S) ≤ log(1 + ε₀ x)`
    have chord : ∀ x, 0 ≤ x → x ≤ S → x / S * log (1 + ε₀ * S) ≤ log (1 + ε₀ * x) := by
      intro x hx hxS
      have ht0 : 0 ≤ x / S := div_nonneg hx hpos.le
      have ht1 : x / S ≤ 1 := (div_le_one hpos).mpr hxS
      have hc := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
        (show 1 + ε₀ * S ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; positivity)
        (show 0 ≤ 1 - x / S by linarith) ht0 (show 1 - x / S + x / S = 1 by ring)
      simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hc
      have harg : (1 - x / S) * 1 + x / S * (1 + ε₀ * S) = 1 + ε₀ * x := by
        field_simp; ring
      rwa [harg] at hc
    have hterm : ∀ i, (S - δ i) / S * log (1 + ε₀ * S) ≤
        log (1 + ∑ j ∈ univ.erase i, ε i j * δ j) := by
      intro i
      have hδS : δ i ≤ S := single_le_sum (fun j _ => hδ j) (mem_univ i)
      refine (chord _ (by linarith) (by linarith [hδ i])).trans ?_
      exact Real.log_le_log (by nlinarith [hδ i]) (by linarith [hin i])
    calc ((N : ℝ) - 1) * log (1 + ε₀ * S)
        = ∑ i, (S - δ i) / S * log (1 + ε₀ * S) := by
          rw [← sum_mul, ← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← hS, show ((N : ℝ) * S - S) / S = N - 1 by field_simp]
      _ ≤ linearCouplingGap ε δ := sum_le_sum fun i _ => hterm i

/-- Equal coupling `ε` and equal variation `u`: `G = N log(1 + ε u (N − 1))`. -/
theorem linearCouplingGap_uniform (ε u : ℝ) :
    linearCouplingGap (fun _ _ : Fin N => ε) (fun _ => u) =
      N * log (1 + ε * u * ((N : ℝ) - 1)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [linearCouplingGap]
  · simp only [linearCouplingGap, sum_const, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
    ring_nf

/-- The poster's lower bound fails as printed: with `N + 1` agents and all variation on one agent,
`G = N log(1 + ε δ̄) < (N + 1) log(1 + ε δ̄)`. -/
theorem linearCouplingGap_concentrated (ε S : ℝ) (hε : 0 < ε) (hS : 0 < S) :
    linearCouplingGap (fun _ _ : Fin (N + 1) => ε) ((Pi.single 0 S : Fin (N + 1) → ℝ)) =
        N * log (1 + ε * S) ∧
      linearCouplingGap (fun _ _ : Fin (N + 1) => ε) ((Pi.single 0 S : Fin (N + 1) → ℝ)) <
        ((N + 1 : ℕ) : ℝ) *
          log (1 + ε * (∑ j, (Pi.single (0 : Fin (N + 1)) S : Fin (N + 1) → ℝ) j)) := by
  have hterm : ∀ i : Fin (N + 1),
      log (1 + ∑ j ∈ univ.erase i, ε * (Pi.single (0 : Fin (N + 1)) S : Fin (N + 1) → ℝ) j)
      = if i = 0 then 0 else log (1 + ε * S) := by
    intro i
    split_ifs with h
    · subst h
      rw [sum_eq_zero fun j hj => by simp [(ne_of_mem_erase hj)], add_zero,
        Real.log_one]
    · rw [sum_eq_single_of_mem 0 (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩)
        fun j _ hj0 => by simp [hj0]]
      simp
  have hG : linearCouplingGap (fun _ _ : Fin (N + 1) => ε) ((Pi.single 0 S : Fin (N + 1) → ℝ)) =
      N * log (1 + ε * S) := by
    simp only [linearCouplingGap, hterm]
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
    congr 1
    have : (univ.filter fun x : Fin (N + 1) => ¬ x = 0) = univ.erase 0 := by
      ext x; simp
    rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    simp
  refine ⟨hG, ?_⟩
  rw [hG, sum_pi_single']
  simp only [mem_univ, ite_true]
  have : 0 < log (1 + ε * S) := Real.log_pos (by nlinarith)
  push_cast
  linarith

/-- Regime I is attained: equal coupling `ε` and variation `c / N` per agent (aggregate `c`)
satisfy the hypotheses of `gap_theta_regimeI` and give a gap of order `N`. -/
theorem sharp_regimeI {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    (fun N : ℕ => linearCouplingGap (fun _ _ : Fin N => ε) (fun _ => c / N))
      =Θ[atTop] (fun N : ℕ => (N : ℝ)) := by
  refine gap_theta_regimeI (δ := fun _ => c) (ε₀ := ε / 2) (ε₁ := ε) (d := c) (D := c) (C := 0)
    (by linarith) (by linarith) hc (Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [linearCouplingGap_uniform]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by linarith)
    have : ε / 2 * c ≤ ε * (c / N) * ((N : ℝ) - 1) := by
      rw [show ε * (c / N) * ((N : ℝ) - 1) = ε * c * (1 - 1 / N) by field_simp]
      have : 1 / (N : ℝ) ≤ 1 / 2 := by gcongr
      nlinarith [mul_pos hε hc]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [linearCouplingGap_uniform, zero_mul, add_zero]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by linarith)
    · have : 0 ≤ ε * (c / N) * ((N : ℝ) - 1) := by
        apply mul_nonneg (by positivity); linarith
      linarith
    · have : ε * (c / N) * ((N : ℝ) - 1) ≤ ε * c := by
        rw [show ε * (c / N) * ((N : ℝ) - 1) = ε * c * (1 - 1 / N) by field_simp]
        have : 0 ≤ 1 / (N : ℝ) := by positivity
        nlinarith [mul_pos hε hc]
      linarith

/-- Regime II is attained: equal coupling `ε` and variation `c` per agent (aggregate `c N`)
satisfy the hypotheses of `gap_theta_regimeII` and give a gap of order `N log N`. -/
theorem sharp_regimeII {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    (fun N : ℕ => linearCouplingGap (fun _ _ : Fin N => ε) (fun _ => c))
      =Θ[atTop] (fun N : ℕ => (N : ℝ) * log N) := by
  refine gap_theta_regimeII (δ := fun N => c * N) (ε₀ := ε / 2) (ε₁ := ε) (d := c) (D := c)
    (C := 0) (by linarith) (by linarith) hc (Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [linearCouplingGap_uniform]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by linarith)
    nlinarith [mul_pos hε hc]
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [linearCouplingGap_uniform, zero_mul, add_zero]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by linarith)
    · nlinarith [mul_pos hε hc]
    · nlinarith [mul_pos hε hc]

end CareProofs
