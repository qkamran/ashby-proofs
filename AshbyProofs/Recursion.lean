import AshbyProofs.Central

set_option linter.style.header false

/-!
# Backlog item 10: Proposition 5 for `n` autonomous units

Chapter Proposition 5; companion Proposition 6. The environment has independent parts
`X i` indexed by a finite set `ι` (the chapter's `i = 1, …, n`), with laws `p i`; the joint law of
`X = (X i)ᵢ` is the product `prodLaw p x = ∏ i, p i (x i)`. Unit `i` has decision map
`astar i : X i → A i`; the joint decision map is `piMap astar x = (astar i (x i))ᵢ`.

* `sum_unique_min`: part (i), a separable loss `∑ i, L i (b i)` has `(a i)ᵢ` as its unique
  minimiser when each `L i` has `a i` as its unique minimiser.
* `piMap_eq_iff`: part (ii), `x ∼ x′` iff `xᵢ ∼ᵢ x′ᵢ` for every `i`.
* `card_image_piMap`: part (ii), `|K| = ∏ᵢ |Kᵢ|`.
* `entropy_prodLaw`: entropy adds over independent parts, `H(X) = ∑ᵢ H(Xᵢ)`.
* `entropy_lawK_piMap`: part (iii), `H(K) = ∑ᵢ H(Kᵢ)`.
* `recursion_bound`: part (v), Eq. (39), `Pr[E] ≥ (∑ᵢ H(Kᵢ) − C − 1)/∑ᵢ log₂|Kᵢ|` for every
  regulator whose model takes at most `2^C` values.

Independence is the product form of the joint law. Part (iv) (each unit reading its own class
decides without error) is `requisite_info_achievable` applied to the joint decision map.

Status: proved; statements approved by Qeis and frozen on 18 December 2026.
(freeze.py locks the theorem statements; the definitions `prodLaw` and `piMap` are not
locked by the script and must not be changed.)
-/

namespace AshbyProofs.Info

open Real Finset

variable {ι : Type*} [Fintype ι]

/-- Part (i): with a separable loss, the tuple of unit minimisers is the unique minimiser. -/
theorem sum_unique_min {B : ι → Type*} (L : ∀ i, B i → ℝ) (a : ∀ i, B i)
    (hmin : ∀ i b, L i (a i) ≤ L i b) (huniq : ∀ i b, L i b = L i (a i) → b = a i) :
    (∀ b : ∀ i, B i, ∑ i, L i (a i) ≤ ∑ i, L i (b i)) ∧
    (∀ b : ∀ i, B i, ∑ i, L i (b i) = ∑ i, L i (a i) → b = a) := by
  refine ⟨fun b => Finset.sum_le_sum fun i _ => hmin i (b i), fun b hb => ?_⟩
  have := (Finset.sum_eq_sum_iff_of_le fun i _ => hmin i (b i)).1 hb.symm
  funext i
  exact huniq i (b i) (this i (mem_univ i)).symm

variable {X A : ι → Type*}

variable [DecidableEq ι]

/-- The product law of independent parts. -/
noncomputable def prodLaw (p : ∀ i, X i → ℝ) : (∀ i, X i) → ℝ :=
  fun x => ∏ i, p i (x i)

/-- The joint decision map of the units. -/
def piMap (astar : ∀ i, X i → A i) : (∀ i, X i) → (∀ i, A i) :=
  fun x i => astar i (x i)

omit [Fintype ι] [DecidableEq ι] in
/-- Part (ii): two environments demand the same joint action iff they do so unit by unit. -/
theorem piMap_eq_iff (astar : ∀ i, X i → A i) (x y : ∀ i, X i) :
    piMap astar x = piMap astar y ↔ ∀ i, astar i (x i) = astar i (y i) := by
  simp [piMap, funext_iff]

/-- Part (ii): `|K| = ∏ᵢ |Kᵢ|`. -/
theorem card_image_piMap [∀ i, Fintype (X i)] [∀ i, DecidableEq (A i)] (astar : ∀ i, X i → A i) :
    (univ.image (piMap astar)).card = ∏ i, (univ.image (astar i)).card := by
  classical
  have : univ.image (piMap astar) = Fintype.piFinset fun i => univ.image (astar i) := by
    ext k
    simp only [mem_image, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨x, rfl⟩ i; exact ⟨x i, rfl⟩
    · intro h
      exact ⟨fun i => (h i).choose, funext fun i => (h i).choose_spec⟩
  rw [this, Fintype.card_piFinset]

/-- `∑ₓ (∏ⱼ pⱼ(xⱼ)) · g(xᵢ) = ∑_y pᵢ(y) · g(y)` when every `pⱼ` sums to one. -/
lemma sum_prodLaw_mul_apply [∀ i, Fintype (X i)] (p : ∀ i, X i → ℝ) (hp1 : ∀ i, ∑ y, p i y = 1)
    (i : ι) (g : X i → ℝ) :
    ∑ x : (∀ j, X j), prodLaw p x * g (x i) = ∑ y, p i y * g y := by
  set q : ∀ j, X j → ℝ := Function.update p i (fun y => p i y * g y) with hq
  have hterm : ∀ x : (∀ j, X j), prodLaw p x * g (x i) = ∏ j, q j (x j) := fun x => by
    have : ∀ j, q j (x j) = p j (x j) * (if j = i then g (x i) else 1) := fun j => by
      by_cases h : j = i
      · subst h; simp [hq]
      · simp [hq, h]
    simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true,
      prodLaw]
  simp only [hterm]
  rw [← Fintype.prod_sum]
  have : ∀ j, ∑ y, q j y = if j = i then ∑ y, p i y * g y else 1 := fun j => by
    by_cases h : j = i
    · subst h; simp [hq]
    · simp [hq, h, hp1 j]
  simp only [this, Finset.prod_ite_eq', mem_univ, ite_true]

omit [DecidableEq ι] in
lemma prodLaw_nonneg (p : ∀ i, X i → ℝ) (hp0 : ∀ i y, 0 ≤ p i y) (x : ∀ i, X i) :
    0 ≤ prodLaw p x :=
  Finset.prod_nonneg fun i _ => hp0 i (x i)

lemma prodLaw_sum [∀ i, Fintype (X i)] (p : ∀ i, X i → ℝ) (hp1 : ∀ i, ∑ y, p i y = 1) :
    ∑ x, prodLaw p x = 1 := by
  simp only [prodLaw]
  rw [← Fintype.prod_sum]
  simp [hp1]

/-- Entropy adds over independent parts: `H(X) = ∑ᵢ H(Xᵢ)`. -/
theorem entropy_prodLaw [∀ i, Fintype (X i)] (p : ∀ i, X i → ℝ)
    (hp1 : ∀ i, ∑ y, p i y = 1) :
    entropy (prodLaw p) = ∑ i, entropy (p i) := by
  unfold entropy
  rw [← Finset.sum_div]
  congr 1
  have hpt : ∀ x : (∀ j, X j),
      negMulLog (prodLaw p x) = ∑ i, prodLaw p x * (-log (p i (x i))) := fun x => by
    by_cases h0 : prodLaw p x = 0
    · simp [h0]
    · have hne : ∀ i ∈ univ, p i (x i) ≠ 0 := fun i hi =>
        (Finset.prod_ne_zero_iff.1 h0) i hi
      rw [Real.negMulLog, ← Finset.mul_sum, Finset.sum_neg_distrib]
      unfold prodLaw
      rw [Real.log_prod hne]
      ring
  simp only [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_prodLaw_mul_apply p hp1 i (fun y => -log (p i y))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Real.negMulLog]; ring

lemma lawK_piMap [∀ i, Fintype (X i)] [∀ i, DecidableEq (A i)] (p : ∀ i, X i → ℝ)
    (astar : ∀ i, X i → A i) :
    lawK (prodLaw p) (piMap astar) = fun k => ∏ i, lawK (p i) (astar i) (k i) := by
  classical
  funext k
  simp only [lawK, Finset.sum_filter]
  unfold prodLaw
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : piMap astar x = k
  · simp only [h, ite_true]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : astar i (x i) = k i := by rw [← h]; rfl
    simp [hi]
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, astar i (x i) ≠ k i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact (Finset.prod_eq_zero (mem_univ i) (by simp [hi])).symm

lemma lawK_sum {Y B : Type*} [Fintype Y] [Fintype B] [DecidableEq B] (q : Y → ℝ)
    (hq1 : ∑ y, q y = 1) (a : Y → B) : ∑ b, lawK q a b = 1 := by
  unfold lawK
  rw [Finset.sum_fiberwise univ a q, hq1]

/-- Part (iii): `H(K) = ∑ᵢ H(Kᵢ)`. -/
theorem entropy_lawK_piMap [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)]
    (p : ∀ i, X i → ℝ) (hp1 : ∀ i, ∑ y, p i y = 1) (astar : ∀ i, X i → A i) :
    entropy (lawK (prodLaw p) (piMap astar)) = ∑ i, entropy (lawK (p i) (astar i)) := by
  classical
  rw [lawK_piMap]
  exact entropy_prodLaw (fun i => lawK (p i) (astar i))
    (fun i => lawK_sum (p i) (hp1 i) (astar i))

/-- Part (v), Eq. (39): a regulator whose model takes at most `2^C` values satisfies
`Pr[E] ≥ (∑ᵢ H(Kᵢ) − C − 1)/∑ᵢ log₂|Kᵢ|`. -/
theorem recursion_bound [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {M : Type*} [Fintype M] (p : ∀ i, X i → ℝ) (hp0 : ∀ i y, 0 ≤ p i y)
    (hp1 : ∀ i, ∑ y, p i y = 1) (astar : ∀ i, X i → A i)
    (κ : (∀ i, X i) → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1)
    (pol : M → (∀ i, A i)) (C : ℝ) (hC : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ C) :
    (∑ i, entropy (lawK (p i) (astar i)) - C - 1)
        / ∑ i, logb 2 (univ.image (astar i)).card
      ≤ errProb (prodLaw p) κ (piMap astar) pol := by
  have h := central_regulator_bound (prodLaw p) (prodLaw_nonneg p hp0) (prodLaw_sum p hp1)
    κ hk0 hk1 (piMap astar) pol C hC
  rw [entropy_lawK_piMap p hp1 astar, card_image_piMap astar] at h
  have hpos : ∀ i ∈ univ, ((univ.image (astar i)).card : ℝ) ≠ 0 := fun i _ => by
    have hX : Nonempty (X i) := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      have := hp1 i
      simp at this
    have := (Finset.univ_nonempty (α := X i)).image (astar i)
    exact_mod_cast this.card_pos.ne'
  rwa [Nat.cast_prod, Real.logb_prod _ _ hpos] at h

end AshbyProofs.Info
