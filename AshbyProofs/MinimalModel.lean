import AshbyProofs.StructureBound

set_option linter.style.header false

/-!
# Backlog item 11: Theorem 2, the minimal internal model, stochastic form

Chapter Theorem 2; companion Theorem 3. A regulator is a model kernel
`κ x m = Pr[M = m | X = x]` and a policy `pol : M → A`. The loss is `L a x`; `astar x` is the
unique minimiser of `L · x` (H2). The regret is
`ρ = E[L(pol M, X)] − E[L(a*(X), X)] = ∑ₓ ∑ₘ pX(x) κ(x,m) (L(pol m, x) − L(a*(x), x))`.
The decision-relevant class is `K = a*(X)`, its classes indexed by the optimal action. A model
is a sufficient statistic for `K` when `h(M) = K` almost surely for some `h : M → A`, i.e.
`h m = a*(x)` whenever `pX(x) κ(x,m) > 0`.

* `regret_eq_zero_iff_errProb`: under (H2), `ρ = 0 ⇔ Pr[E] = 0`.
* `errProb_eq_zero_iff`: `Pr[E] = 0 ⇔ pol(M) = a*(X)` almost surely.
* `minimal_model_kernel`: Theorem 2, a policy with `ρ = 0` exists iff `M` is sufficient for `K`.
* `sufficient_card`, `minimal_model_kernel_card`: under (H1), a sufficient model, hence any
  zero-regret model, has `|M| ≥ |K|` (Eq. 18).
* `minimal_model_kernel_attained`: `M = K` read directly has `ρ = 0` and `|M| = |K|`.
* `condEntropy_eq_zero_iff_sufficient`: `M` is sufficient for `K` iff `H(K|M) = 0`.

Status: proved; statements approved by Qeis and frozen on 18 December 2026.
(freeze.py locks the theorem statements; the definition `regret` is not locked by the
script and must not be changed.)
-/

namespace AshbyProofs.Info

open Real Finset

variable {X M A : Type*} [Fintype X] [Fintype M] [Fintype A] [DecidableEq A]

/-- Regret `ρ = E[L(pol M, X)] − E[L(a*(X), X)]` of a model kernel `κ` and policy `pol`. -/
noncomputable def regret (pX : X → ℝ) (κ : X → M → ℝ) (L : A → X → ℝ) (astar : X → A)
    (pol : M → A) : ℝ :=
  ∑ x, ∑ m, pX x * κ x m * (L (pol m) x - L (astar x) x)

omit [Fintype A] in
/-- `Pr[E] = 0` iff `pol(M) = a*(X)` almost surely. -/
theorem errProb_eq_zero_iff (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (κ : X → M → ℝ)
    (hk0 : ∀ x m, 0 ≤ κ x m) (astar : X → A) (pol : M → A) :
    errProb pX κ astar pol = 0 ↔ ∀ x m, 0 < pX x * κ x m → pol m = astar x := by
  have hnn : ∀ x m, 0 ≤ pX x * κ x m * (if pol m = astar x then 0 else 1) := fun x m =>
    mul_nonneg (mul_nonneg (hp0 x) (hk0 x m)) (by split_ifs <;> norm_num)
  unfold errProb
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun m _ => hnn x m]
  simp only [Finset.sum_eq_zero_iff_of_nonneg fun m _ => hnn _ m, mem_univ, true_implies]
  constructor
  · intro h x m hpos
    by_contra hne
    have := h x m
    simp only [hne, ite_false, mul_one] at this
    linarith
  · intro h x m
    by_cases hpm : 0 < pX x * κ x m
    · simp [h x m hpm]
    · have : pX x * κ x m = 0 :=
        le_antisymm (not_lt.1 hpm) (mul_nonneg (hp0 x) (hk0 x m))
      rw [this, zero_mul]

omit [Fintype A] in
/-- Under (H2), zero regret is zero error probability: `ρ = 0 ⇔ Pr[E] = 0`. -/
theorem regret_eq_zero_iff_errProb (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (κ : X → M → ℝ)
    (hk0 : ∀ x m, 0 ≤ κ x m) (L : A → X → ℝ) (astar : X → A)
    (hmin : ∀ x a, a ≠ astar x → L (astar x) x < L a x) (pol : M → A) :
    regret pX κ L astar pol = 0 ↔ errProb pX κ astar pol = 0 := by
  have hgap : ∀ x m, 0 ≤ L (pol m) x - L (astar x) x := fun x m => by
    by_cases h : pol m = astar x
    · rw [h, sub_self]
    · linarith [hmin x (pol m) h]
  have hnn : ∀ x m, 0 ≤ pX x * κ x m * (L (pol m) x - L (astar x) x) := fun x m =>
    mul_nonneg (mul_nonneg (hp0 x) (hk0 x m)) (hgap x m)
  rw [errProb_eq_zero_iff pX hp0 κ hk0 astar pol]
  unfold regret
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun m _ => hnn x m]
  simp only [Finset.sum_eq_zero_iff_of_nonneg fun m _ => hnn _ m, mem_univ, true_implies]
  constructor
  · intro h x m hpos
    by_contra hne
    have := h x m
    have hg : 0 < L (pol m) x - L (astar x) x := by linarith [hmin x (pol m) hne]
    have := mul_pos hpos hg
    linarith
  · intro h x m
    by_cases hpm : 0 < pX x * κ x m
    · rw [h x m hpm, sub_self, mul_zero]
    · have : pX x * κ x m = 0 :=
        le_antisymm (not_lt.1 hpm) (mul_nonneg (hp0 x) (hk0 x m))
      rw [this, zero_mul]

omit [Fintype A] [DecidableEq A] in
/-- Theorem 2: a policy with zero regret exists iff the model is a sufficient statistic for the
decision-relevant partition, `h(M) = K` almost surely. -/
theorem minimal_model_kernel (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (κ : X → M → ℝ)
    (hk0 : ∀ x m, 0 ≤ κ x m) (L : A → X → ℝ) (astar : X → A)
    (hmin : ∀ x a, a ≠ astar x → L (astar x) x < L a x) :
    (∃ pol : M → A, regret pX κ L astar pol = 0) ↔
      ∃ h : M → A, ∀ x m, 0 < pX x * κ x m → h m = astar x := by
  classical
  constructor
  · rintro ⟨pol, hpol⟩
    rw [regret_eq_zero_iff_errProb pX hp0 κ hk0 L astar hmin,
      errProb_eq_zero_iff pX hp0 κ hk0] at hpol
    exact ⟨pol, hpol⟩
  · rintro ⟨h, hh⟩
    refine ⟨h, ?_⟩
    rw [regret_eq_zero_iff_errProb pX hp0 κ hk0 L astar hmin,
      errProb_eq_zero_iff pX hp0 κ hk0]
    exact hh

omit [Fintype A] [DecidableEq A] in
/-- Eq. (18): under full support, a sufficient model has at least as many states as there are
decision-relevant classes, `|M| ≥ |K|`. -/
theorem sufficient_card [DecidableEq A] (pX : X → ℝ) (hpos : ∀ x, 0 < pX x)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1)
    (astar : X → A) (h : M → A) (hh : ∀ x m, 0 < pX x * κ x m → h m = astar x) :
    (univ.image astar).card ≤ Fintype.card M := by
  calc (univ.image astar).card ≤ (univ.image h).card := by
        apply Finset.card_le_card
        intro a ha
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨m, -, hm⟩ : ∃ m ∈ univ, κ x m ≠ 0 := by
          by_contra hc
          push Not at hc
          have := hk1 x
          rw [Finset.sum_eq_zero hc] at this
          norm_num at this
        have hpm : 0 < pX x * κ x m :=
          mul_pos (hpos x) (lt_of_le_of_ne (hk0 x m) (Ne.symm hm))
        exact Finset.mem_image.2 ⟨m, mem_univ m, hh x m hpm⟩
    _ ≤ (univ : Finset M).card := Finset.card_image_le
    _ = Fintype.card M := Finset.card_univ

omit [Fintype A] in
/-- Theorem 2 with Eq. (18): under (H1) and (H2), a zero-regret regulator has `|M| ≥ |K|`. -/
theorem minimal_model_kernel_card (pX : X → ℝ) (hpos : ∀ x, 0 < pX x)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1)
    (L : A → X → ℝ) (astar : X → A) (hmin : ∀ x a, a ≠ astar x → L (astar x) x < L a x)
    (pol : M → A) (hρ : regret pX κ L astar pol = 0) :
    (univ.image astar).card ≤ Fintype.card M := by
  obtain ⟨h, hh⟩ := (minimal_model_kernel pX (fun x => (hpos x).le) κ hk0 L astar hmin).1
    ⟨pol, hρ⟩
  exact sufficient_card pX hpos κ hk0 hk1 astar h hh

/-- Theorem 2, attainment: the model `M = K`, read directly, has zero regret and `|M| = |K|`. -/
theorem minimal_model_kernel_attained (pX : X → ℝ) (L : A → X → ℝ) (astar : X → A) :
    ∃ κ : X → {a // a ∈ univ.image astar} → ℝ, (∀ x m, 0 ≤ κ x m) ∧ (∀ x, ∑ m, κ x m = 1) ∧
      regret pX κ L astar Subtype.val = 0 ∧
      Fintype.card {a // a ∈ univ.image astar} = (univ.image astar).card := by
  refine ⟨fun x m => if (m : A) = astar x then 1 else 0,
    fun x m => by dsimp only; split_ifs <;> norm_num, fun x => ?_, ?_,
    by convert Fintype.card_coe (univ.image astar)⟩
  · rw [Finset.sum_eq_single ⟨astar x, by simp⟩]
    · simp
    · intro b _ hb
      have : (b : A) ≠ astar x := fun he => hb (Subtype.ext he)
      simp [this]
    · simp
  · unfold regret
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases h : (m : A) = astar x
    · rw [h, sub_self, mul_zero]
    · simp [h]

/-- The model is a sufficient statistic for `K` iff `H(K|M) = 0`. -/
theorem condEntropy_eq_zero_iff_sufficient [Nonempty A] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (astar : X → A) :
    condEntropy (jointKY pX astar κ) = 0 ↔
      ∃ h : M → A, ∀ x m, 0 < pX x * κ x m → h m = astar x := by
  have h0 := jointKY_nonneg pX hp0 astar κ hk0
  have hle : ∀ x m, pX x * κ x m ≤ jointKY pX astar κ (astar x, m) := fun x m => by
    unfold jointKY
    have hmem : x ∈ univ.filter (fun x' => astar x' = astar x) := by simp
    exact Finset.single_le_sum (f := fun x' => pX x' * κ x' m)
      (fun x' _ => mul_nonneg (hp0 x') (hk0 x' m)) hmem
  constructor
  · intro hH
    obtain ⟨g, hg⟩ := det_of_condEntropy_eq_zero _ h0 hH
    refine ⟨g, fun x m hpos => ?_⟩
    by_contra hne
    have := hg (astar x) m (Ne.symm hne)
    linarith [hle x m]
  · rintro ⟨h, hh⟩
    refine condEntropy_eq_zero_of_det _ h0 h fun a m ha => ?_
    unfold jointKY
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxa : astar x = a := (Finset.mem_filter.1 hx).2
    by_contra hne
    have hpos : 0 < pX x * κ x m :=
      lt_of_le_of_ne (mul_nonneg (hp0 x) (hk0 x m)) (Ne.symm hne)
    exact ha (hxa ▸ (hh x m hpos).symm)

end AshbyProofs.Info
