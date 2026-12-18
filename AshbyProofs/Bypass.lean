import AshbyProofs.StructureBound

set_option linter.style.header false

/-!
# Backlog item 8: Proposition 4, filters and bypass channels

Chapter Proposition 4; companion Proposition 5.

General lemmas, for a joint law `q` of `(U, (V, W))` and its `(U, V)` marginal `dropW q`:
* `entropy_equiv`: entropy does not change when the outcomes are relabelled;
* `condEntropy_le_dropW`: `H(U|V,W) ≤ H(U|V)` (conditioning on more does not raise entropy);
* `condEntropy_dropW_sub_le`: `H(U|V) − log₂|W| ≤ H(U|V,W)`.

Proposition 4, with a structure `σ` delivering `Y` and `K = a*(X)`:
* `filter_condEntropy_le` (i): a filter `φ` that reports on `Y` alone gives `H(K|Y′) ≥ H(K|Y)`,
  and `filter_bound_le`: the error bound of Theorem 6 does not fall.
* `bypass_condEntropy` (ii), Eq. (37): a kernel `τ` delivering the pair `(Y, Z)`, with `Y`'s own
  kernel `bypassY τ`, gives `H(K|Y) − log₂|Z| ≤ H(K|Y,Z) ≤ H(K|Y)`.
* `bypass_zero_error`: if a strategy on `(Y, Z)` has `Pr[E] = 0`, then `log₂|Z| ≥ H(K|Y)`.

Zero regret is read as `Pr[E] = 0`, as for Theorem 6.

Status: proved; definitions and statements approved by Qeis and frozen on 18 December 2026.
(freeze.py locks the theorem statements; the definitions `dropW` and `bypassY` are not locked
by the script and must not be changed.)
-/

namespace AshbyProofs.Info

open Real Finset

/-- Entropy does not change when the outcomes are relabelled by a bijection. -/
lemma entropy_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → ℝ) :
    entropy (fun a => p (e a)) = entropy p := by
  unfold entropy
  rw [Equiv.sum_comp e (fun b => negMulLog (p b))]

section General

variable {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]

/-- The `(U, V)` marginal of a joint law of `(U, (V, W))`. -/
noncomputable def dropW (q : U × (V × W) → ℝ) : U × V → ℝ :=
  fun uv => ∑ w, q (uv.1, (uv.2, w))

/-- Conditioning on more does not raise entropy: `H(U|V,W) ≤ H(U|V)`. -/
theorem condEntropy_le_dropW (q : U × (V × W) → ℝ) (h0 : ∀ x, 0 ≤ q x) :
    condEntropy q ≤ condEntropy (dropW q) := by
  classical
  have hq : dropW q = jointUW q (fun vw v => if v = vw.1 then 1 else 0) := by
    funext ⟨u, v⟩
    simp only [dropW, jointUW, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
  rw [hq]
  exact condEntropy_data_processing q h0 _ (fun _ _ => by split_ifs <;> norm_num)
    (fun vw => by simp)

/-- `H(U|V) − log₂|W| ≤ H(U|V,W)`. -/
theorem condEntropy_dropW_sub_le (q : U × (V × W) → ℝ) (h0 : ∀ x, 0 ≤ q x)
    (h1 : ∑ x, q x = 1) :
    condEntropy (dropW q) - logb 2 (Fintype.card W) ≤ condEntropy q := by
  -- `H(U,V) ≤ H(U,V,W)`
  let e1 : (W × (U × V)) ≃ (U × (V × W)) :=
    { toFun := fun x => (x.2.1, (x.2.2, x.1)), invFun := fun y => (y.2.2, (y.1, y.2.1)),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  set r : W × (U × V) → ℝ := fun x => q (e1 x) with hr
  have hrq : entropy r = entropy q := entropy_equiv e1 q
  have hmr : margV r = dropW q := by funext ⟨u, v⟩; rfl
  have hA := condEntropy_nonneg r (fun x => h0 _)
  unfold condEntropy at hA
  rw [hrq, hmr] at hA
  -- `H(V,W) − H(V) ≤ log₂|W|`
  set s : W × V → ℝ := fun x => margV q (Equiv.prodComm W V x) with hs
  have hsq : entropy s = entropy (margV q) := entropy_equiv (Equiv.prodComm W V) (margV q)
  have hms : margV s = margV (dropW q) := by
    funext v
    simp only [hs, margV, dropW, Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact Finset.sum_comm
  have hs0 : ∀ x, 0 ≤ s x := fun x => Finset.sum_nonneg fun u _ => h0 _
  have hs1 : ∑ x, s x = 1 := by
    rw [hs, Equiv.sum_comp (Equiv.prodComm W V) (margV q), ← h1,
      Fintype.sum_prod_type_right q]
    rfl
  have hB := condEntropy_le_logb_card s hs0 hs1
  unfold condEntropy at hB
  rw [hsq, hms] at hB
  unfold condEntropy
  linarith

end General

variable {X Y Z M A : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype M] [Fintype A]
  [DecidableEq A]

/-- Proposition 4(i): a filter `φ` on `Y` gives `H(K|Y′) ≥ H(K|Y)`. -/
theorem filter_condEntropy_le (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y)
    (φ : Y → M → ℝ) (hf0 : ∀ y m, 0 ≤ φ y m) (hf1 : ∀ y, ∑ m, φ y m = 1) (astar : X → A) :
    condEntropy (jointKY pX astar σ) ≤ condEntropy (jointKY pX astar (compKernel σ φ)) := by
  exact structure_condEntropy_le pX hp0 σ hs0 φ hf0 hf1 astar

/-- Proposition 4(i): no filter lowers the error bound of Theorem 6. -/
theorem filter_bound_le (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y)
    (φ : Y → M → ℝ) (hf0 : ∀ y m, 0 ≤ φ y m) (hf1 : ∀ y, ∑ m, φ y m = 1) (astar : X → A) :
    (condEntropy (jointKY pX astar σ) - 1) / logb 2 (univ.image astar).card
      ≤ (condEntropy (jointKY pX astar (compKernel σ φ)) - 1)
        / logb 2 (univ.image astar).card := by
  have hL : 0 ≤ logb 2 ((univ.image astar).card : ℝ) := by
    rcases Nat.eq_zero_or_pos (univ.image astar).card with h | h
    · simp [h]
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)
  have := filter_condEntropy_le pX hp0 σ hs0 φ hf0 hf1 astar
  exact div_le_div_of_nonneg_right (by linarith) hL

/-- The kernel of `Y` alone, when `τ` delivers the pair `(Y, Z)`. -/
noncomputable def bypassY (τ : X → Y × Z → ℝ) : X → Y → ℝ :=
  fun x y => ∑ z, τ x (y, z)

omit [Fintype Y] [Fintype A] in
lemma jointKY_bypassY (pX : X → ℝ) (astar : X → A) (τ : X → Y × Z → ℝ) :
    jointKY pX astar (bypassY τ) = dropW (jointKY pX astar τ) := by
  funext ⟨a, y⟩
  simp only [jointKY, bypassY, dropW, Finset.mul_sum]
  exact Finset.sum_comm

/-- Proposition 4(ii), Eq. (37): `H(K|Y) − log₂|Z| ≤ H(K|Y,Z) ≤ H(K|Y)`. -/
theorem bypass_condEntropy (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (hp1 : ∑ x, pX x = 1) (τ : X → Y × Z → ℝ) (ht0 : ∀ x yz, 0 ≤ τ x yz)
    (ht1 : ∀ x, ∑ yz, τ x yz = 1) (astar : X → A) :
    condEntropy (jointKY pX astar (bypassY τ)) - logb 2 (Fintype.card Z)
        ≤ condEntropy (jointKY pX astar τ) ∧
      condEntropy (jointKY pX astar τ) ≤ condEntropy (jointKY pX astar (bypassY τ)) := by
  classical
  have h0 := jointKY_nonneg pX hp0 astar τ ht0
  have h1 : ∑ x, jointKY pX astar τ x = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [jointKY]
    have : ∀ a : A, ∑ yz, ∑ x ∈ univ.filter (fun x => astar x = a), pX x * τ x yz
        = ∑ x ∈ univ.filter (fun x => astar x = a), pX x := fun a => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, ht1 x, mul_one]
    simp only [this]
    rw [Finset.sum_fiberwise univ astar pX, hp1]
  rw [jointKY_bypassY]
  exact ⟨condEntropy_dropW_sub_le _ h0 h1, condEntropy_le_dropW _ h0⟩

/-- Proposition 4(ii): a bypass `Z` that lets a strategy on `(Y, Z)` decide without error
carries at least `H(K|Y)` bits: `log₂|Z| ≥ H(K|Y)`. -/
theorem bypass_zero_error (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (hp1 : ∑ x, pX x = 1) (τ : X → Y × Z → ℝ) (ht0 : ∀ x yz, 0 ≤ τ x yz)
    (ht1 : ∀ x, ∑ yz, τ x yz = 1) (astar : X → A)
    (μ : Y × Z → M → ℝ) (hm0 : ∀ yz m, 0 ≤ μ yz m) (hm1 : ∀ yz, ∑ m, μ yz m = 1)
    (pol : M → A) (hE : errProb pX (compKernel τ μ) astar pol = 0) :
    condEntropy (jointKY pX astar (bypassY τ)) ≤ logb 2 (Fintype.card Z) := by
  have hz := structure_zero_error pX hp0 τ ht0 μ hm0 hm1 astar pol hE
  have := (bypass_condEntropy pX hp0 hp1 τ ht0 ht1 astar).1
  linarith

end AshbyProofs.Info
