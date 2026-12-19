import Mathlib

set_option linter.style.header false

/-!
# Care-Equilibrium backlog item C3: the log-ratio repair (poster repair C3)

Status: proved; statements approved by Qeis and frozen on 19 December 2026.

Chapter Defs 2.8–2.9 write `Mᵢ = ∫ log |Pᵢ| dβ` and `Ψ^Vor = log |Pⱼ|`, the logarithm of a
dimensioned measure. The Oxford poster (Sept 2026), repair C3, says this is ill-typed: rescaling
the unit of measurement by `c` shifts `log |P|` by `log c`. Every occurrence must read
`log (|Pᵢ| / ρᵢ)` or `log (|Pᵢ| / |Pᵢ^iso|)`; after the repair `Mᵢ > 0` even in solitude
(chapter Thm 2.9).

Here:

* `log_ratio_unit_free`: a log-ratio does not change when both measures are rescaled by `c > 0`;
* `log_scale_shift`, `log_not_unit_free`: `log (c·a) = log a + log c`, so a bare log changes
  whenever `c ≠ 1`;
* `log_ratio_nonneg`, `log_ratio_pos_iff`: for `S ⊆ T` (the possibilities open alone inside those
  open with others), `log (μ T / μ S) ≥ 0`, and it is `> 0` exactly when `T \ S` has positive
  measure. A strictly larger set is not enough: the extra possibilities must carry measure.

What the Lean version leaves out: the integral over beliefs `β` in `Mᵢ`; the statements are about
one pair of sets under one finite measure. Positivity of `Mᵢ` then needs `μ (T \ S) > 0` on a set
of beliefs of positive `β`-measure.
-/

open MeasureTheory Real
open scoped ENNReal

namespace CareProofs

/-- Repair C3: a log-ratio is unit-free. -/
theorem log_ratio_unit_free (a ρ : ℝ) {c : ℝ} (hc : 0 < c) :
    log ((c * a) / (c * ρ)) = log (a / ρ) := by
  rw [mul_div_mul_left _ _ hc.ne']

/-- Rescaling a measure by `c` shifts its logarithm by `log c`. -/
theorem log_scale_shift {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    log (c * a) = log a + log c := by
  rw [Real.log_mul hc.ne' ha.ne', add_comm]

/-- Repair C3: the bare logarithm of a measure is not unit-free. -/
theorem log_not_unit_free {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hc1 : c ≠ 1) :
    log (c * a) ≠ log a := by
  rw [log_scale_shift ha hc]
  intro h
  exact Real.log_ne_zero_of_pos_of_ne_one hc hc1 (by linarith)

/-- `S ⊆ T` with `μ S + μ (T \ S) = μ T`, in real numbers. -/
private lemma toReal_split {α : Type*} [MeasurableSpace α] (μ : Measure α) {S T : Set α}
    (hST : S ⊆ T) (hS : MeasurableSet S) (hT : μ T ≠ ∞) :
    (μ T).toReal = (μ S).toReal + (μ (T \ S)).toReal := by
  have hadd : μ S + μ (T \ S) = μ T := by
    rw [measure_add_sdiff hS.nullMeasurableSet, Set.union_eq_self_of_subset_left hST]
  have hSfin : μ S ≠ ∞ := ne_top_of_le_ne_top hT (measure_mono hST)
  have hDfin : μ (T \ S) ≠ ∞ := ne_top_of_le_ne_top hT (measure_mono Set.sdiff_subset)
  rw [← hadd, ENNReal.toReal_add hSfin hDfin]

/-- Mitsein in solitude, weak form: possibilities with others contain those alone, so the
log-ratio is non-negative. -/
theorem log_ratio_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) {S T : Set α}
    (hST : S ⊆ T) (hS : MeasurableSet S) (hT : μ T ≠ ∞) (hS0 : μ S ≠ 0) :
    0 ≤ log ((μ T).toReal / (μ S).toReal) := by
  have hSfin : μ S ≠ ∞ := ne_top_of_le_ne_top hT (measure_mono hST)
  have hSpos : 0 < (μ S).toReal := ENNReal.toReal_pos hS0 hSfin
  apply Real.log_nonneg
  rw [toReal_split μ hST hS hT, le_div_iff₀ hSpos]
  linarith [ENNReal.toReal_nonneg (a := μ (T \ S))]

/-- Mitsein in solitude (chapter Thm 2.9 after repair C3): the log-ratio is positive exactly
when the possibilities open only with others carry positive measure. -/
theorem log_ratio_pos_iff {α : Type*} [MeasurableSpace α] (μ : Measure α) {S T : Set α}
    (hST : S ⊆ T) (hS : MeasurableSet S) (hT : μ T ≠ ∞) (hS0 : μ S ≠ 0) :
    0 < log ((μ T).toReal / (μ S).toReal) ↔ μ (T \ S) ≠ 0 := by
  have hSfin : μ S ≠ ∞ := ne_top_of_le_ne_top hT (measure_mono hST)
  have hDfin : μ (T \ S) ≠ ∞ := ne_top_of_le_ne_top hT (measure_mono Set.sdiff_subset)
  have hSpos : 0 < (μ S).toReal := ENNReal.toReal_pos hS0 hSfin
  rw [toReal_split μ hST hS hT]
  constructor
  · intro h hD
    rw [hD, ENNReal.toReal_zero, add_zero, div_self hSpos.ne', Real.log_one] at h
    exact lt_irrefl _ h
  · intro hD
    apply Real.log_pos
    rw [lt_div_iff₀ hSpos]
    linarith [ENNReal.toReal_pos hD hDfin]

end CareProofs
