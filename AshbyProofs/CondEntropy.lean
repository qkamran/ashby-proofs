import AshbyProofs.InfoBounds

set_option linter.style.header false

/-!
# Backlog item 4: conditional entropy `H(U|V)`

Companion §1 (notation). For a joint law `pUV` on `U × V` (finite types), with marginal
`p_V(v) = ∑ u, pUV (u, v)`:

* `condEntropy pUV = H(U,V) − H(V)` (definition);
* `entropy_joint_eq`: the chain rule `H(U,V) = H(V) + H(U|V)`;
* `condEntropy_eq_sum`: the averaged form `H(U|V) = ∑ v, p_V(v) · H(U | V = v)`, where
  `H(U | V = v)` is the entropy of the conditional law `u ↦ pUV (u, v) / p_V(v)`;
* `condEntropy_nonneg`: `0 ≤ H(U|V)`;
* `condEntropy_le_logb_card`: `H(U|V) ≤ log₂ |U|`.

Status: proved; definitions and statements approved by Qeis and frozen on 18 December 2026.
(freeze.py locks the theorem statements; the definitions `margV` and `condEntropy` are not
locked by the script and must not be changed.)
-/

namespace AshbyProofs.Info

open Real Finset

variable {U V : Type*} [Fintype U] [Fintype V]

/-- Marginal law of the second coordinate: `p_V(v) = ∑ u, pUV (u, v)`. -/
noncomputable def margV (pUV : U × V → ℝ) : V → ℝ :=
  fun v => ∑ u, pUV (u, v)

/-- Conditional entropy in bits, `H(U|V) = H(U,V) − H(V)`. -/
noncomputable def condEntropy (pUV : U × V → ℝ) : ℝ :=
  entropy pUV - entropy (margV pUV)

/-- Chain rule: `H(U,V) = H(V) + H(U|V)`. -/
theorem entropy_joint_eq (pUV : U × V → ℝ) :
    entropy pUV = entropy (margV pUV) + condEntropy pUV := by
  unfold condEntropy; ring

omit [Fintype V] in
/-- Per-`v` identity behind the averaged form. -/
theorem condEntropy_row (pUV : U × V → ℝ) (h0 : ∀ uv, 0 ≤ pUV uv) (v : V) :
    ∑ u, negMulLog (pUV (u, v)) - negMulLog (margV pUV v)
      = margV pUV v * ∑ u, negMulLog (pUV (u, v) / margV pUV v) := by
  by_cases hv : margV pUV v = 0
  · have hz : ∀ u, pUV (u, v) = 0 := by
      intro u
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => h0 (u, v))).1 hv u (mem_univ u)
      exact this
    simp [hv, hz]
  · have hsplit : ∀ u, pUV (u, v) = pUV (u, v) / margV pUV v * margV pUV v := fun u => by
      field_simp
    have hsum : ∑ u, pUV (u, v) / margV pUV v = 1 := by
      rw [← Finset.sum_div]; exact div_self hv
    have : ∑ u, negMulLog (pUV (u, v))
        = ∑ u, negMulLog (pUV (u, v) / margV pUV v * margV pUV v) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← hsplit u]
    rw [this]
    simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul,
      ← Finset.mul_sum]
    ring

/-- Averaged form: `H(U|V) = ∑ v, p_V(v) · H(U | V = v)`. -/
theorem condEntropy_eq_sum (pUV : U × V → ℝ) (h0 : ∀ uv, 0 ≤ pUV uv) :
    condEntropy pUV
      = ∑ v, margV pUV v * entropy (fun u => pUV (u, v) / margV pUV v) := by
  unfold condEntropy entropy
  rw [Fintype.sum_prod_type_right, ← sub_div, ← Finset.sum_sub_distrib]
  simp only [condEntropy_row pUV h0, mul_div_assoc', ← Finset.sum_div]

/-- `0 ≤ H(U|V)` for any joint law. -/
theorem condEntropy_nonneg (pUV : U × V → ℝ) (h0 : ∀ uv, 0 ≤ pUV uv) :
    0 ≤ condEntropy pUV := by
  rw [condEntropy_eq_sum pUV h0]
  refine Finset.sum_nonneg fun v _ => ?_
  have hV0 : 0 ≤ margV pUV v := Finset.sum_nonneg fun u _ => h0 (u, v)
  refine mul_nonneg hV0 (div_nonneg (Finset.sum_nonneg fun u _ => ?_)
    (Real.log_pos one_lt_two).le)
  have hle : pUV (u, v) ≤ margV pUV v :=
    Finset.single_le_sum (f := fun u => pUV (u, v)) (fun u _ => h0 (u, v)) (mem_univ u)
  exact Real.negMulLog_nonneg (div_nonneg (h0 _) hV0) (div_le_one_of_le₀ hle hV0)

/-- `H(U|V) ≤ log₂ |U|`. -/
theorem condEntropy_le_logb_card (pUV : U × V → ℝ) (h0 : ∀ uv, 0 ≤ pUV uv)
    (h1 : ∑ uv, pUV uv = 1) : condEntropy pUV ≤ logb 2 (Fintype.card U) := by
  rw [condEntropy_eq_sum pUV h0]
  have hV1 : ∑ v, margV pUV v = 1 := by
    rw [← h1, Fintype.sum_prod_type_right]; rfl
  calc ∑ v, margV pUV v * entropy (fun u => pUV (u, v) / margV pUV v)
      ≤ ∑ v, margV pUV v * logb 2 (Fintype.card U) := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hV0 : 0 ≤ margV pUV v := Finset.sum_nonneg fun u _ => h0 (u, v)
        by_cases hv : margV pUV v = 0
        · simp [hv]
        · refine mul_le_mul_of_nonneg_left ?_ hV0
          refine entropy_le_logb_card _ (fun u => div_nonneg (h0 _) hV0) ?_
          rw [← Finset.sum_div]; exact div_self hv
    _ = logb 2 (Fintype.card U) := by rw [← Finset.sum_mul, hV1, one_mul]

end AshbyProofs.Info
