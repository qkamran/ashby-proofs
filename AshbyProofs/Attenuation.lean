import AshbyProofs.MinimalModel
import AshbyProofs.Normative

set_option linter.style.header false

/-!
# Backlog item 12: Proposition 3, normative attenuation (bits against regret)

Chapter Proposition 3; companion Proposition 4. The decision-relevant class is `K = a*(X)`,
its classes indexed by the optimal action. A policy treats classes alike through a map
`c : A → J`, with `J = c(K)`; `atil : J → A` gives the action chosen for each `J`-class, and the
norm is `ã(x) = atil (c (a*(x)))`, with class variable `K̃ = ã(X)`. `normRegret` is
`ρ_J = E[L(ã(X), X)] − E[L(a*(X), X)]`. The chapter's assumption that `atil j` is the unique
minimiser of `a ↦ E[L(a, X) | J = j]` is stated per state `x`, over the `J`-class of `x`.

* `negMulLog_sum_le`, `entropy_lawK_comp_le`: `H(g(U)) ≤ H(U)`.
* `attenuation_entropy`: part (i), Eq. (31), `H(K̃) ≤ H(J) ≤ H(K)`.
* Part (ii) is Proposition 2(i) for the norm `ã`: `norm_compliance_requires` and
  `norm_compliance_attained` with `anorm := ã`.
* `regret_ge_gap_mul_errProb`: `ρ ≥ Δ_min · Pr[E]` for any regulator.
* `attenuation_regret_bound`: part (iii), Eq. (32) without its middle term,
  `ρ_J ≥ Δ_min · (H(K) − H(K̃) − 1)/log₂|K|`.
* `attenuation_regret_eq_zero_iff`: part (iv), under (H1) and (H2), `ρ_J = 0 ⇔ ã = a*`.
* `attenuation_eq_iff_partition`: part (iv), with the unique `J`-class minimisers,
  `ã = a* ⇔ K̃ = K` (equality of partitions).

Not formalised here: the middle term `ρ_J ≥ ρ*(H(K̃))` of (32), which needs the
information–regret function (backlog item 14).

Status: proved; statements approved by Qeis and frozen on 18 December 2026.
(freeze.py locks the theorem statements; the definition `normRegret` is not locked by the
script and must not be changed.)
-/

namespace AshbyProofs.Info

open Real Finset

/-- `negMulLog` is subadditive on nonnegative terms: `η(∑ qᵢ) ≤ ∑ η(qᵢ)`. -/
lemma negMulLog_sum_le {α : Type*} (s : Finset α) (q : α → ℝ) (hq0 : ∀ a ∈ s, 0 ≤ q a) :
    negMulLog (∑ a ∈ s, q a) ≤ ∑ a ∈ s, negMulLog (q a) := by
  set S := ∑ a ∈ s, q a with hS
  rw [Real.negMulLog, neg_mul, hS, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [Real.negMulLog, neg_mul, neg_le_neg_iff]
  rcases (hq0 a ha).lt_or_eq with hpos | hzero
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos (Finset.single_le_sum hq0 ha)) (hq0 a ha)
  · rw [← hzero, zero_mul, zero_mul]

variable {X A J : Type*} [Fintype X] [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]

omit [Fintype J] in
lemma lawK_comp (pX : X → ℝ) (f : X → A) (g : A → J) (j : J) :
    lawK pX (fun x => g (f x)) j = ∑ a ∈ univ.filter (fun a => g a = j), lawK pX f a := by
  unfold lawK
  rw [Finset.sum_comm' (t' := univ.filter (fun x => g (f x) = j))
    (s' := fun x => univ.filter (fun a => a = f x))]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_filter, Finset.sum_ite_eq']
    simp
  · intro a x
    simp only [mem_filter, mem_univ, true_and]
    constructor <;> rintro ⟨h1, h2⟩ <;> subst_vars <;> simp_all

/-- `H(g(U)) ≤ H(U)` for `U = f(X)`. -/
theorem entropy_lawK_comp_le (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (f : X → A) (g : A → J) :
    entropy (lawK pX (fun x => g (f x))) ≤ entropy (lawK pX f) := by
  unfold entropy
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  simp only [lawK_comp]
  calc ∑ j, negMulLog (∑ a ∈ univ.filter (fun a => g a = j), lawK pX f a)
      ≤ ∑ j, ∑ a ∈ univ.filter (fun a => g a = j), negMulLog (lawK pX f a) :=
        Finset.sum_le_sum fun j _ => negMulLog_sum_le _ _ fun a _ =>
          Finset.sum_nonneg fun x _ => hp0 x
    _ = ∑ a, negMulLog (lawK pX f a) := Finset.sum_fiberwise univ g _

/-- Proposition 3(i), Eq. (31): `H(K̃) ≤ H(J) ≤ H(K)`. -/
theorem attenuation_entropy (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (astar : X → A)
    (c : A → J) (atil : J → A) :
    entropy (lawK pX (fun x => atil (c (astar x)))) ≤ entropy (lawK pX (fun x => c (astar x))) ∧
      entropy (lawK pX (fun x => c (astar x))) ≤ entropy (lawK pX astar) :=
  ⟨entropy_lawK_comp_le pX hp0 (fun x => c (astar x)) atil,
    entropy_lawK_comp_le pX hp0 astar c⟩

/-- The regret of a norm `anorm`: `ρ = E[L(anorm(X), X)] − E[L(a*(X), X)]`. -/
noncomputable def normRegret (pX : X → ℝ) (L : A → X → ℝ) (astar anorm : X → A) : ℝ :=
  ∑ x, pX x * (L (anorm x) x - L (astar x) x)

omit [Fintype A] [Fintype J] [DecidableEq J] in
/-- `ρ ≥ Δ_min · Pr[E]` for any regulator, where `Δ_min` bounds every suboptimality gap. -/
theorem regret_ge_gap_mul_errProb {M : Type*} [Fintype M] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (L : A → X → ℝ) (astar : X → A) (Δ : ℝ)
    (hgap : ∀ x a, a ≠ astar x → Δ ≤ L a x - L (astar x) x) (pol : M → A) :
    Δ * errProb pX κ astar pol ≤ regret pX κ L astar pol := by
  unfold errProb regret
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have hw := mul_nonneg (hp0 x) (hk0 x m)
  by_cases h : pol m = astar x
  · simp [h]
  · simp only [h, ite_false, mul_one]
    nlinarith [hgap x (pol m) h]

omit [Fintype J] [DecidableEq J] in
/-- Proposition 3(iii), Eq. (32) without its middle term:
`ρ_J ≥ Δ_min · (H(K) − H(K̃) − 1)/log₂|K|`. -/
theorem attenuation_regret_bound (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (L : A → X → ℝ) (astar : X → A) (c : A → J) (atil : J → A) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hgap : ∀ x a, a ≠ astar x → Δ ≤ L a x - L (astar x) x) :
    Δ * ((entropy (lawK pX astar) - entropy (lawK pX (fun x => atil (c (astar x)))) - 1)
        / logb 2 (univ.image astar).card)
      ≤ normRegret pX L astar (fun x => atil (c (astar x))) := by
  set anorm : X → A := fun x => atil (c (astar x)) with hanorm
  set κ : X → A → ℝ := fun x a => if a = anorm x then 1 else 0 with hκ
  have hk0 : ∀ x a, 0 ≤ κ x a := fun x a => by simp only [hκ]; split_ifs <;> norm_num
  have hk1 : ∀ x, ∑ a, κ x a = 1 := fun x => by simp [hκ]
  have hI : mutualInfo pX κ = entropy (lawK pX anorm) :=
    (norm_compliance_attained pX anorm).2
  have hconv := requisite_info_converse pX hp0 hp1 κ hk0 hk1 astar id
  rw [hI] at hconv
  have hreg : regret pX κ L astar id = normRegret pX L astar anorm := by
    unfold regret normRegret
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (anorm x)]
    · simp [hκ]
    · intro b _ hb; simp [hκ, hb]
    · simp
  rw [← hreg]
  calc Δ * ((entropy (lawK pX astar) - entropy (lawK pX anorm) - 1)
          / logb 2 (univ.image astar).card)
      ≤ Δ * errProb pX κ astar id := mul_le_mul_of_nonneg_left hconv hΔ
    _ ≤ regret pX κ L astar id :=
        regret_ge_gap_mul_errProb pX hp0 κ hk0 L astar Δ hgap id

omit [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] in
/-- Proposition 3(iv): under (H1) and (H2), `ρ = 0` for a norm iff the norm is `a*`. -/
theorem attenuation_regret_eq_zero_iff (pX : X → ℝ) (hpos : ∀ x, 0 < pX x)
    (L : A → X → ℝ) (astar : X → A) (hmin : ∀ x a, a ≠ astar x → L (astar x) x < L a x)
    (anorm : X → A) :
    normRegret pX L astar anorm = 0 ↔ ∀ x, anorm x = astar x := by
  have hnn : ∀ x, 0 ≤ pX x * (L (anorm x) x - L (astar x) x) := fun x => by
    by_cases h : anorm x = astar x
    · rw [h, sub_self, mul_zero]
    · exact mul_nonneg (hpos x).le (by linarith [hmin x (anorm x) h])
  unfold normRegret
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => hnn x]
  constructor
  · intro h x
    by_contra hne
    have := h x (mem_univ x)
    have := mul_pos (hpos x) (sub_pos.2 (hmin x (anorm x) hne))
    linarith
  · intro h x _
    rw [h x, sub_self, mul_zero]

omit [Fintype A] [DecidableEq A] [Fintype J] in
/-- Proposition 3(iv): with full support and `atil` the unique minimiser of the expected loss
on each `J`-class, `ã = a*` iff `K̃ = K`, i.e. iff `ã` and `a*` induce the same partition. -/
theorem attenuation_eq_iff_partition (pX : X → ℝ) (hpos : ∀ x, 0 < pX x)
    (L : A → X → ℝ) (astar : X → A) (hmin : ∀ x a, a ≠ astar x → L (astar x) x < L a x)
    (c : A → J) (atil : J → A)
    (htil : ∀ x a, a ≠ atil (c (astar x)) →
      ∑ y ∈ univ.filter (fun y => c (astar y) = c (astar x)), pX y * L (atil (c (astar x))) y
        < ∑ y ∈ univ.filter (fun y => c (astar y) = c (astar x)), pX y * L a y) :
    (∀ x, atil (c (astar x)) = astar x) ↔
      ∀ x y, (atil (c (astar x)) = atil (c (astar y)) ↔ astar x = astar y) := by
  constructor
  · intro h x y
    rw [h x, h y]
  · intro hpart x
    by_contra hne
    set j := c (astar x)
    -- each `J`-class is a single `K`-class
    have hclass : ∀ y ∈ univ.filter (fun y => c (astar y) = j), astar y = astar x := fun y hy =>
      (hpart y x).1 (by rw [(mem_filter.1 hy).2])
    -- `astar x` minimises every term of the class sum, strictly at `x`
    have hle : ∑ y ∈ univ.filter (fun y => c (astar y) = j), pX y * L (astar x) y
        < ∑ y ∈ univ.filter (fun y => c (astar y) = j), pX y * L (atil j) y := by
      refine Finset.sum_lt_sum (fun y hy => ?_) ⟨x, by simp [j], ?_⟩
      · rw [← hclass y hy]
        by_cases hyy : atil j = astar y
        · rw [hyy]
        · exact mul_le_mul_of_nonneg_left (hmin y (atil j) hyy).le (hpos y).le
      · exact mul_lt_mul_of_pos_left (hmin x (atil j) hne) (hpos x)
    have := htil x (astar x) (Ne.symm hne)
    linarith

end AshbyProofs.Info
