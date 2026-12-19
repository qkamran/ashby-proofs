import Mathlib

set_option linter.style.header false

/-!
# Care-Equilibrium backlog item C1: the arithmetic of orders (poster repair C2)

Status: proved; statements proposed, awaiting Qeis's approval (not frozen).

The chapter "Sorge, the Invisible Hand, and the Care-Equilibrium Theorem" (Thm 6.3 and the
gap-rate display) reads `Ω(N) + Θ(N log N) = Θ(N^{3/2})`. The Oxford poster (Sept 2026),
repair C2, says this step is arithmetic and false. As statements about real sequences:

* (i)   `N log N = o(N^{3/2})`;
* (ii)  if `f = Θ(N)` and `g = Θ(N log N)` then `f + g = Θ(N log N)`;
* (iii) such an `f + g` is never `Θ(N^{3/2})`.

What the Lean version leaves out: it is about sequences `ℕ → ℝ` only. Which welfare gap is
`Θ(N)` or `Θ(N log N)` is Theorem R(ii), a Conditional result not formalised here.
-/

open Asymptotics Filter Real

namespace CareProofs

/-- `N = o(N log N)` along the naturals. -/
theorem nat_isLittleO_mul_log :
    (fun N : ℕ => (N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) * log N) := by
  have h1 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => log (N : ℝ)) := by
    rw [isLittleO_one_left_iff]
    exact tendsto_norm_atTop_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using (isBigO_refl (fun N : ℕ => (N : ℝ)) atTop).mul_isLittleO h1

/-- Repair C2 (i): `N log N = o(N^{3/2})`. -/
theorem nat_mul_log_isLittleO_rpow :
    (fun N : ℕ => (N : ℝ) * log N) =o[atTop] (fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hlog : (fun N : ℕ => log (N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2)) :=
    (isLittleO_log_rpow_atTop (by norm_num)).comp_tendsto tendsto_natCast_atTop_atTop
  have h := (isBigO_refl (fun N : ℕ => (N : ℝ)) atTop).mul_isLittleO hlog
  refine h.congr' (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hN', Real.rpow_one]

/-- Repair C2 (ii): `Θ(N) + Θ(N log N) = Θ(N log N)`. -/
theorem theta_linear_add_theta_nlogn {f g : ℕ → ℝ}
    (hf : f =Θ[atTop] (fun N : ℕ => (N : ℝ)))
    (hg : g =Θ[atTop] (fun N : ℕ => (N : ℝ) * log N)) :
    (f + g) =Θ[atTop] (fun N : ℕ => (N : ℝ) * log N) := by
  have hfo : f =o[atTop] (fun N : ℕ => (N : ℝ) * log N) :=
    hf.isBigO.trans_isLittleO nat_isLittleO_mul_log
  rw [add_comm]
  exact hg.add_isLittleO hfo

/-- Repair C2 (iii): a `Θ(N) + Θ(N log N)` sum is not `Θ(N^{3/2})`. -/
theorem not_theta_rpow_three_halves {f g : ℕ → ℝ}
    (hf : f =Θ[atTop] (fun N : ℕ => (N : ℝ)))
    (hg : g =Θ[atTop] (fun N : ℕ => (N : ℝ) * log N)) :
    ¬ (f + g) =Θ[atTop] (fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 2)) := by
  intro h
  have ho : (f + g) =o[atTop] (fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 2)) :=
    (theta_linear_add_theta_nlogn hf hg).isBigO.trans_isLittleO nat_mul_log_isLittleO_rpow
  have hself := h.symm.isBigO.trans_isLittleO ho
  refine isLittleO_irrefl ?_ hself
  refine (eventually_gt_atTop 0).frequently.mono fun N hN => ?_
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  exact (Real.rpow_pos_of_pos hN' _).ne'

end CareProofs
