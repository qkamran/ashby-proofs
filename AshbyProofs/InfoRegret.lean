import AshbyProofs.Garbling
import AshbyProofs.Attenuation
import AshbyProofs.Normative
import AshbyProofs.Bypass
import AshbyProofs.Capacity

set_option linter.style.header false

/-!
# Backlog item 14: the information–regret function ρ* and the gap function Φ

Companion (4th ed.) §3: Definition 4 (class gaps), Proposition 1 (cheapest-classes-first bound),
Definition 5 (information–regret function), Theorem 2 (structure of ρ*); chapter Remark 1, and the
bounds through ρ* in chapter Theorem 6 (Eq. 34) and Proposition 3(iii) (Eq. 32).

`rhoStar pX L astar R` is the least regret over all regulators `(κ, pol)` on a finite model set
with `I(X;M) ≤ R`. The model sets are taken to be `Fin n`, `n : ℕ`; every finite model set is in
bijection with one of them, and `rhoStar_le_regret` accepts regulators on any finite type.
`phiGap pX astar Δ p` is `Φ(p) = inf {∑ₖ qₖ Δ(k) : 0 ≤ qₖ ≤ Pr[K = k], ∑ₖ qₖ ≥ p}`.

Not formalised here: the lower half of Theorem 2(ii) at R = 0 (now in RhoZero.lean, item 16),
the sharp converse through φ̄⁻¹ in Theorem 2(iii), and the cheapest-first formula and convexity
of Φ in Proposition 1 (only the bound, monotonicity and Φ(p) ≥ Δ_min·p are checked).

Status: proved; statements approved by Qeis and frozen on 18 December 2026.
(freeze.py locks the theorem statements; the definitions `regretSet`, `rhoStar`, `mixKernel`,
`phiSet` and `phiGap` are not locked by the script and must not be changed.)
-/

namespace AshbyProofs.Info

open Real Finset
open scoped Pointwise

variable {X A : Type*} [Fintype X] [Fintype A]

/-- Regrets attainable at rate `R`: regulators on `Fin n` with `I(X;M) ≤ R`. -/
def regretSet (pX : X → ℝ) (L : A → X → ℝ) (astar : X → A) (R : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (κ : X → Fin n → ℝ) (pol : Fin n → A), (∀ x m, 0 ≤ κ x m) ∧
    (∀ x, ∑ m, κ x m = 1) ∧ mutualInfo pX κ ≤ R ∧ regret pX κ L astar pol = r}

/-- The information–regret function `ρ*(R)` (companion, Definition 5). -/
noncomputable def rhoStar (pX : X → ℝ) (L : A → X → ℝ) (astar : X → A) (R : ℝ) : ℝ :=
  sInf (regretSet pX L astar R)

/-! ## Moving a regulator to a model set `Fin n` -/

omit [Fintype A] in
lemma regretSet_mem {M : Type*} [Fintype M] (pX : X → ℝ) (L : A → X → ℝ) (astar : X → A)
    (R : ℝ) (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1)
    (pol : M → A) (hI : mutualInfo pX κ ≤ R) :
    regret pX κ L astar pol ∈ regretSet pX L astar R := by
  set e := Fintype.equivFin M
  refine ⟨Fintype.card M, fun x i => κ x (e.symm i), fun i => pol (e.symm i),
    fun x i => hk0 x _, fun x => ?_, ?_, ?_⟩
  · rw [Equiv.sum_comp e.symm (fun m => κ x m)]; exact hk1 x
  · have hM : lawM pX (fun x i => κ x (e.symm i)) = fun i => lawM pX κ (e.symm i) := rfl
    have h1 : entropy (lawM pX (fun x i => κ x (e.symm i))) = entropy (lawM pX κ) := by
      rw [hM]; exact entropy_equiv e.symm _
    have h2 : entropy (fun xi : X × Fin (Fintype.card M) => pX xi.1 * κ xi.1 (e.symm xi.2))
        = entropy (fun xm : X × M => pX xm.1 * κ xm.1 xm.2) :=
      entropy_equiv ((Equiv.refl X).prodCongr e.symm) (fun xm : X × M => pX xm.1 * κ xm.1 xm.2)
    unfold mutualInfo at hI ⊢
    rw [h1, h2]; exact hI
  · unfold regret
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Equiv.sum_comp e.symm (fun m => pX x * κ x m * (L (pol m) x - L (astar x) x))

omit [Fintype A] in
lemma regret_nonneg {M : Type*} [Fintype M] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (L : A → X → ℝ) (astar : X → A)
    (hmin : ∀ x a, L (astar x) x ≤ L a x) (pol : M → A) : 0 ≤ regret pX κ L astar pol :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (hp0 x) (hk0 x m)) (sub_nonneg.2 (hmin x (pol m)))

omit [Fintype A] in
lemma regretSet_bddBelow (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (L : A → X → ℝ) (astar : X → A)
    (hmin : ∀ x a, L (astar x) x ≤ L a x) (R : ℝ) : BddBelow (regretSet pX L astar R) :=
  ⟨0, fun _ ⟨_, κ, pol, hk0, _, _, hr⟩ => hr ▸ regret_nonneg pX hp0 κ hk0 L astar hmin pol⟩

omit [Fintype A] in
/-- A constant regulator on one model state carries no information. -/
lemma mutualInfo_const (pX : X → ℝ) (hp1 : ∑ x, pX x = 1) :
    mutualInfo pX (fun (_ : X) (_ : Fin 1) => (1 : ℝ)) = 0 := by
  have hM : lawM pX (fun (_ : X) (_ : Fin 1) => (1 : ℝ)) = fun _ => 1 := by
    funext i; simp [lawM, hp1]
  have hJ : entropy (fun xm : X × Fin 1 => pX xm.1 * 1) = entropy pX := by
    simpa using entropy_equiv (Equiv.prodUnique X (Fin 1)) pX
  unfold mutualInfo
  rw [hM, hJ]
  simp [entropy]

omit [Fintype A] in
/-- The regret of the constant action `a`. -/
lemma regret_const (pX : X → ℝ) (L : A → X → ℝ) (astar : X → A) (a : A) :
    regret pX (fun (_ : X) (_ : Fin 1) => (1 : ℝ)) L astar (fun _ => a)
      = ∑ x, pX x * (L a x - L (astar x) x) := by
  simp [regret]

omit [Fintype A] in
lemma regretSet_nonempty (pX : X → ℝ) (hp1 : ∑ x, pX x = 1) (L : A → X → ℝ)
    (astar : X → A) {R : ℝ} (hR : 0 ≤ R) : (regretSet pX L astar R).Nonempty := by
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  obtain ⟨x⟩ := hX
  exact ⟨_, regretSet_mem pX L astar R (fun (_ : X) (_ : Fin 1) => (1 : ℝ))
    (fun _ _ => zero_le_one) (fun _ => by simp) (fun _ => astar x)
    (by rw [mutualInfo_const pX hp1]; exact hR)⟩

/-! ## Theorem 2 of the companion -/

omit [Fintype A] in
/-- Every regulator with `I(X;M) ≤ R`, on any finite model set, has regret at least `ρ*(R)`. -/
theorem rhoStar_le_regret {M : Type*} [Fintype M] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (L : A → X → ℝ) (astar : X → A) (hmin : ∀ x a, L (astar x) x ≤ L a x) (R : ℝ)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1) (pol : M → A)
    (hI : mutualInfo pX κ ≤ R) :
    rhoStar pX L astar R ≤ regret pX κ L astar pol :=
  csInf_le (regretSet_bddBelow pX hp0 L astar hmin R)
    (regretSet_mem pX L astar R κ hk0 hk1 pol hI)

omit [Fintype A] in
/-- `ρ* ≥ 0`. -/
theorem rhoStar_nonneg (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (L : A → X → ℝ) (astar : X → A)
    (hmin : ∀ x a, L (astar x) x ≤ L a x) (R : ℝ) : 0 ≤ rhoStar pX L astar R :=
  Real.sInf_nonneg fun _ ⟨_, κ, pol, hk0, _, _, hr⟩ =>
    hr ▸ regret_nonneg pX hp0 κ hk0 L astar hmin pol

omit [Fintype A] in
/-- Theorem 2(i): `ρ*` is non-increasing on `[0, ∞)`. -/
theorem rhoStar_antitone (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (L : A → X → ℝ) (astar : X → A) (hmin : ∀ x a, L (astar x) x ≤ L a x) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (h : R₁ ≤ R₂) : rhoStar pX L astar R₂ ≤ rhoStar pX L astar R₁ :=
  csInf_le_csInf (regretSet_bddBelow pX hp0 L astar hmin R₂)
    (regretSet_nonempty pX hp1 L astar hR₁)
    fun _ ⟨n, κ, pol, hk0, hk1, hI, hr⟩ => ⟨n, κ, pol, hk0, hk1, hI.trans h, hr⟩

/-- Theorem 2(ii), first part: `ρ*(R) = 0` for every `R ≥ H(K)`. -/
theorem rhoStar_eq_zero [DecidableEq A] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (L : A → X → ℝ)
    (astar : X → A) (hmin : ∀ x a, L (astar x) x ≤ L a x) {R : ℝ}
    (hR : entropy (lawK pX astar) ≤ R) :
    rhoStar pX L astar R = 0 := by
  set κ : X → A → ℝ := fun x a => if a = astar x then 1 else 0 with hκ
  have hI : mutualInfo pX κ = entropy (lawK pX astar) := (requisite_info_achievable pX astar).2
  have hreg : regret pX κ L astar id = 0 := by
    unfold regret
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases h : a = astar x <;> simp [hκ, h]
  refine le_antisymm ?_ (rhoStar_nonneg pX hp0 L astar hmin R)
  rw [← hreg]
  exact rhoStar_le_regret pX hp0 L astar hmin R κ
    (fun x a => by simp only [hκ]; split_ifs <;> norm_num) (fun x => by simp [hκ]) id
    (hI ▸ hR)

omit [Fintype A] in
/-- Theorem 2(ii), second part, upper half: `ρ*(0) ≤ E[L(a, X)] − E[L(a*(X), X)]` for every
action `a`, hence `ρ*(0) ≤ minₐ E[L(a, X)] − R*`. -/
theorem rhoStar_zero_le (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (L : A → X → ℝ) (astar : X → A) (hmin : ∀ x a, L (astar x) x ≤ L a x) (a : A) :
    rhoStar pX L astar 0 ≤ ∑ x, pX x * (L a x - L (astar x) x) := by
  rw [← regret_const pX L astar a]
  exact rhoStar_le_regret pX hp0 L astar hmin 0 _ (fun _ _ => zero_le_one) (fun _ => by simp)
    _ (mutualInfo_const pX hp1).le

lemma logb_card_nonneg (n : ℕ) : 0 ≤ logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

/-- Theorem 2(iii), readable form: `ρ*(R) ≥ Δ_min · (H(K) − R − 1)/log₂|K|` for `R ≥ 0`. -/
theorem rhoStar_converse [DecidableEq A] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (hp1 : ∑ x, pX x = 1) (L : A → X → ℝ) (astar : X → A) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hgap : ∀ x a, a ≠ astar x → Δ ≤ L a x - L (astar x) x) {R : ℝ} (hR : 0 ≤ R) :
    Δ * ((entropy (lawK pX astar) - R - 1) / logb 2 (univ.image astar).card)
      ≤ rhoStar pX L astar R := by
  refine le_csInf (regretSet_nonempty pX hp1 L astar hR) ?_
  rintro _ ⟨n, κ, pol, hk0, hk1, hI, rfl⟩
  have hc := requisite_info_converse pX hp0 hp1 κ hk0 hk1 astar pol
  have hg := regret_ge_gap_mul_errProb pX hp0 κ hk0 L astar Δ hgap pol
  have hq : (entropy (lawK pX astar) - R - 1) / logb 2 (univ.image astar).card
      ≤ (entropy (lawK pX astar) - mutualInfo pX κ - 1) / logb 2 (univ.image astar).card :=
    div_le_div_of_nonneg_right (by linarith) (logb_card_nonneg _)
  calc Δ * ((entropy (lawK pX astar) - R - 1) / logb 2 (univ.image astar).card)
      ≤ Δ * errProb pX κ astar pol := mul_le_mul_of_nonneg_left (hq.trans hc) hΔ
    _ ≤ regret pX κ L astar pol := hg

/-! ## Time sharing and convexity -/

/-- Time sharing: with probability `a` run `κ₁`, with probability `b` run `κ₂`; the model
state records which (`M = M₁ ⊕ M₂`). -/
noncomputable def mixKernel {M₁ M₂ : Type*} (a b : ℝ) (κ₁ : X → M₁ → ℝ) (κ₂ : X → M₂ → ℝ) :
    X → M₁ ⊕ M₂ → ℝ :=
  fun x m => Sum.elim (fun m₁ => a * κ₁ x m₁) (fun m₂ => b * κ₂ x m₂) m

omit [Fintype X] in
lemma sum_negMulLog_mul {α : Type*} [Fintype α] (t : ℝ) (f : α → ℝ) :
    ∑ i, negMulLog (t * f i) = t * ∑ i, negMulLog (f i) + (∑ i, f i) * negMulLog t := by
  simp only [negMulLog_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [add_comm]

omit [Fintype A] in
/-- `I(X;M) = a·I(X;M₁) + b·I(X;M₂)` for the time-shared regulator. -/
theorem mutualInfo_mix {M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂] (pX : X → ℝ)
    (hp1 : ∑ x, pX x = 1) (a b : ℝ) (hab : a + b = 1) (κ₁ : X → M₁ → ℝ)
    (hk₁ : ∀ x, ∑ m, κ₁ x m = 1) (κ₂ : X → M₂ → ℝ) (hk₂ : ∀ x, ∑ m, κ₂ x m = 1) :
    mutualInfo pX (mixKernel a b κ₁ κ₂) = a * mutualInfo pX κ₁ + b * mutualInfo pX κ₂ := by
  have hJ1 : ∑ xm : X × M₁, pX xm.1 * κ₁ xm.1 xm.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum, hk₁, hp1]
  have hJ2 : ∑ xm : X × M₂, pX xm.1 * κ₂ xm.1 xm.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum, hk₂, hp1]
  have hM : ∑ m, negMulLog (lawM pX (mixKernel a b κ₁ κ₂) m)
      = a * ∑ m, negMulLog (lawM pX κ₁ m) + negMulLog a
        + (b * ∑ m, negMulLog (lawM pX κ₂ m) + negMulLog b) := by
    rw [Fintype.sum_sum_type]
    have e1 : ∀ m, lawM pX (mixKernel a b κ₁ κ₂) (Sum.inl m) = a * lawM pX κ₁ m := fun m => by
      simp only [lawM, mixKernel, Sum.elim_inl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∀ m, lawM pX (mixKernel a b κ₁ κ₂) (Sum.inr m) = b * lawM pX κ₂ m := fun m => by
      simp only [lawM, mixKernel, Sum.elim_inr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [e1, e2, sum_negMulLog_mul, lawM_sum pX hp1 κ₁ hk₁, lawM_sum pX hp1 κ₂ hk₂, one_mul]
  have hJ : ∑ xm : X × (M₁ ⊕ M₂), negMulLog (pX xm.1 * mixKernel a b κ₁ κ₂ xm.1 xm.2)
      = a * ∑ xm : X × M₁, negMulLog (pX xm.1 * κ₁ xm.1 xm.2) + negMulLog a
        + (b * ∑ xm : X × M₂, negMulLog (pX xm.1 * κ₂ xm.1 xm.2) + negMulLog b) := by
    have hsplit := Equiv.sum_comp (Equiv.prodSumDistrib X M₁ M₂).symm
      (fun xm : X × (M₁ ⊕ M₂) => negMulLog (pX xm.1 * mixKernel a b κ₁ κ₂ xm.1 xm.2))
    rw [← hsplit, Fintype.sum_sum_type]
    have e1 : ∀ xm : X × M₁, pX xm.1 * mixKernel a b κ₁ κ₂ xm.1 (Sum.inl xm.2)
        = a * (pX xm.1 * κ₁ xm.1 xm.2) := fun xm => by simp only [mixKernel, Sum.elim_inl]; ring
    have e2 : ∀ xm : X × M₂, pX xm.1 * mixKernel a b κ₁ κ₂ xm.1 (Sum.inr xm.2)
        = b * (pX xm.1 * κ₂ xm.1 xm.2) := fun xm => by simp only [mixKernel, Sum.elim_inr]; ring
    simp only [Equiv.prodSumDistrib_symm_apply_left, Equiv.prodSumDistrib_symm_apply_right, e1, e2,
      sum_negMulLog_mul, hJ1, hJ2, one_mul]
  unfold mutualInfo entropy
  rw [hM, hJ]
  have hb : b = 1 - a := by linarith
  subst hb
  field_simp
  ring

omit [Fintype A] in
/-- The regret of the time-shared regulator is `a·ρ₁ + b·ρ₂`. -/
theorem regret_mix {M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂] (pX : X → ℝ) (L : A → X → ℝ)
    (astar : X → A) (a b : ℝ) (κ₁ : X → M₁ → ℝ) (κ₂ : X → M₂ → ℝ) (pol₁ : M₁ → A)
    (pol₂ : M₂ → A) :
    regret pX (mixKernel a b κ₁ κ₂) L astar (Sum.elim pol₁ pol₂)
      = a * regret pX κ₁ L astar pol₁ + b * regret pX κ₂ L astar pol₂ := by
  unfold regret
  simp only [Fintype.sum_sum_type, mixKernel, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

omit [Fintype A] in
/-- Theorem 2(iv): `ρ*` is convex on `[0, ∞)`. -/
theorem rhoStar_convex (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (L : A → X → ℝ) (astar : X → A) (hmin : ∀ x a, L (astar x) x ≤ L a x) :
    ConvexOn ℝ (Set.Ici 0) (rhoStar pX L astar) := by
  refine ⟨convex_Ici 0, fun R₁ hR₁ R₂ hR₂ a b ha hb hab => ?_⟩
  rw [Set.mem_Ici] at hR₁ hR₂
  simp only [smul_eq_mul]
  set c := rhoStar pX L astar (a * R₁ + b * R₂)
  have key : ∀ r₁ ∈ regretSet pX L astar R₁, ∀ r₂ ∈ regretSet pX L astar R₂,
      c ≤ a * r₁ + b * r₂ := by
    rintro _ ⟨n₁, κ₁, pol₁, h01, h11, hI1, rfl⟩ _ ⟨n₂, κ₂, pol₂, h02, h12, hI2, rfl⟩
    rw [← regret_mix pX L astar a b κ₁ κ₂ pol₁ pol₂]
    refine rhoStar_le_regret pX hp0 L astar hmin _ (mixKernel a b κ₁ κ₂) ?_ ?_ _ ?_
    · rintro x (m | m)
      · exact mul_nonneg ha (h01 x m)
      · exact mul_nonneg hb (h02 x m)
    · intro x
      simp only [Fintype.sum_sum_type, mixKernel, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
        h11, h12, mul_one, hab]
    · rw [mutualInfo_mix pX hp1 a b hab κ₁ h11 κ₂ h12]
      exact add_le_add (mul_le_mul_of_nonneg_left hI1 ha) (mul_le_mul_of_nonneg_left hI2 hb)
  have h1 : ∀ r₂ ∈ regretSet pX L astar R₂, c - b * r₂ ≤ a * rhoStar pX L astar R₁ := by
    intro r₂ hr₂
    have e : a * rhoStar pX L astar R₁ = sInf (a • regretSet pX L astar R₁) := by
      rw [Real.sInf_smul_of_nonneg ha, smul_eq_mul, rhoStar]
    rw [e]
    refine le_csInf ((regretSet_nonempty pX hp1 L astar hR₁).smul_set) ?_
    rintro _ ⟨r₁, hr₁, rfl⟩
    simp only [smul_eq_mul]
    linarith [key r₁ hr₁ r₂ hr₂]
  have h2 : c - a * rhoStar pX L astar R₁ ≤ b * rhoStar pX L astar R₂ := by
    have e : b * rhoStar pX L astar R₂ = sInf (b • regretSet pX L astar R₂) := by
      rw [Real.sInf_smul_of_nonneg hb, smul_eq_mul, rhoStar]
    rw [e]
    refine le_csInf ((regretSet_nonempty pX hp1 L astar hR₂).smul_set) ?_
    rintro _ ⟨r₂, hr₂, rfl⟩
    simp only [smul_eq_mul]
    linarith [h1 r₂ hr₂]
  linarith

/-- Theorem 2(v), the chord: `ρ*(R) ≤ (1 − R/H(K)) · ρ*(0)` for `0 ≤ R ≤ H(K)`. -/
theorem rhoStar_chord [DecidableEq A] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (hp1 : ∑ x, pX x = 1) (L : A → X → ℝ) (astar : X → A)
    (hmin : ∀ x a, L (astar x) x ≤ L a x) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R ≤ entropy (lawK pX astar)) :
    rhoStar pX L astar R ≤ (1 - R / entropy (lawK pX astar)) * rhoStar pX L astar 0 := by
  set H := entropy (lawK pX astar) with hHdef
  rcases eq_or_lt_of_le (hR0.trans hR) with hH | hH
  · have h0 : R = 0 := by linarith
    subst h0
    simp
  · have hc := (rhoStar_convex pX hp0 hp1 L astar hmin).2 (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 hH.le) (sub_nonneg.2 ((div_le_one hH).2 hR)) (div_nonneg hR0 hH.le)
      (by ring : 1 - R / H + R / H = 1)
    simp only [smul_eq_mul] at hc
    have e : (1 - R / H) * 0 + R / H * H = R := by
      rw [mul_zero, zero_add, div_mul_cancel₀ R hH.ne']
    rw [e, rhoStar_eq_zero pX hp0 L astar hmin (le_refl H)] at hc
    linarith

/-! ## The gap function Φ: Proposition 1 of the companion -/

section Phi

variable [DecidableEq A]

/-- Values of `∑ₖ qₖ Δ(k)` over `0 ≤ qₖ ≤ Pr[K = k]`, `∑ₖ qₖ ≥ p`. -/
def phiSet (pX : X → ℝ) (astar : X → A) (Δ : A → ℝ) (p : ℝ) : Set ℝ :=
  {v | ∃ q : A → ℝ, (∀ k, 0 ≤ q k) ∧ (∀ k, q k ≤ lawK pX astar k) ∧ p ≤ ∑ k, q k ∧
    ∑ k, q k * Δ k = v}

/-- `Φ(p) = min {∑ₖ qₖ Δ(k) : 0 ≤ qₖ ≤ Pr[K = k], ∑ₖ qₖ ≥ p}` (companion, Proposition 1). -/
noncomputable def phiGap (pX : X → ℝ) (astar : X → A) (Δ : A → ℝ) (p : ℝ) : ℝ :=
  sInf (phiSet pX astar Δ p)

lemma phiSet_bddBelow (pX : X → ℝ) (astar : X → A) (Δ : A → ℝ) (hΔ0 : ∀ k, 0 ≤ Δ k) (p : ℝ) :
    BddBelow (phiSet pX astar Δ p) :=
  ⟨0, fun _ ⟨_, hq0, _, _, hv⟩ => hv ▸ Finset.sum_nonneg fun k _ => mul_nonneg (hq0 k) (hΔ0 k)⟩

lemma sum_lawK (pX : X → ℝ) (astar : X → A) : ∑ k, lawK pX astar k = ∑ x, pX x := by
  unfold lawK
  convert Finset.sum_fiberwise univ astar pX

lemma phiSet_nonempty (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (astar : X → A) (Δ : A → ℝ) {p : ℝ}
    (hp : p ≤ ∑ x, pX x) : (phiSet pX astar Δ p).Nonempty :=
  ⟨_, lawK pX astar, fun _ => Finset.sum_nonneg fun x _ => hp0 x, fun _ => le_rfl,
    (sum_lawK pX astar).symm ▸ hp, rfl⟩

omit [Fintype A] in
lemma errProb_le_one {M : Type*} [Fintype M] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1) (astar : X → A)
    (pol : M → A) : errProb pX κ astar pol ≤ ∑ x, pX x := by
  unfold errProb
  refine Finset.sum_le_sum fun x _ => ?_
  calc ∑ m, pX x * κ x m * (if pol m = astar x then 0 else 1)
      ≤ ∑ m, pX x * κ x m := Finset.sum_le_sum fun m _ => by
        have := mul_nonneg (hp0 x) (hk0 x m)
        split_ifs <;> linarith
    _ = pX x := by rw [← Finset.mul_sum, hk1, mul_one]

/-- Proposition 1, first step: `ρ ≥ Φ(Pr[E])`, with class gaps
`Δ(k) ≤ L(a, x) − L(a*(x), x)` for every `x` in class `k` and `a ≠ k`. -/
theorem regret_ge_phiGap {M : Type*} [Fintype M] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m) (hk1 : ∀ x, ∑ m, κ x m = 1) (L : A → X → ℝ)
    (astar : X → A) (Δ : A → ℝ) (hΔ0 : ∀ k, 0 ≤ Δ k)
    (hgap : ∀ x a, a ≠ astar x → Δ (astar x) ≤ L a x - L (astar x) x) (pol : M → A) :
    phiGap pX astar Δ (errProb pX κ astar pol) ≤ regret pX κ L astar pol := by
  set e : X → ℝ := fun x => ∑ m, pX x * κ x m * (if pol m = astar x then 0 else 1) with he
  set q : A → ℝ := fun k => ∑ x ∈ univ.filter (fun x => astar x = k), e x with hq
  have he0 : ∀ x, 0 ≤ e x := fun x => Finset.sum_nonneg fun m _ => by
    have := mul_nonneg (hp0 x) (hk0 x m); split_ifs <;> simp [this]
  have hele : ∀ x, e x ≤ pX x := fun x => by
    calc e x ≤ ∑ m, pX x * κ x m := Finset.sum_le_sum fun m _ => by
          have := mul_nonneg (hp0 x) (hk0 x m)
          split_ifs <;> linarith
      _ = pX x := by rw [← Finset.mul_sum, hk1, mul_one]
  have hsum : ∑ k, q k = errProb pX κ astar pol := by
    simp only [hq, errProb]
    convert Finset.sum_fiberwise univ astar e
  have hqΔ : ∑ k, q k * Δ k = ∑ x, e x * Δ (astar x) := by
    simp only [hq, Finset.sum_mul]
    rw [← Finset.sum_fiberwise univ astar (fun x => e x * Δ (astar x))]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun x hx => ?_
    · rfl
    · rw [(Finset.mem_filter.1 hx).2]
  have hmem : ∑ k, q k * Δ k ∈ phiSet pX astar Δ (errProb pX κ astar pol) :=
    ⟨q, fun k => Finset.sum_nonneg fun x _ => he0 x,
      fun k => Finset.sum_le_sum fun x _ => hele x, hsum.symm.le, rfl⟩
  refine (csInf_le (phiSet_bddBelow pX astar Δ hΔ0 _) hmem).trans ?_
  rw [hqΔ]
  unfold regret
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [he, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  have hw := mul_nonneg (hp0 x) (hk0 x m)
  by_cases h : pol m = astar x
  · simp [h]
  · simp only [h, ite_false, mul_one]
    exact mul_le_mul_of_nonneg_left (hgap x (pol m) h) hw

/-- `Φ` is non-decreasing (where it is finite). -/
theorem phiGap_mono (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (astar : X → A) (Δ : A → ℝ)
    (hΔ0 : ∀ k, 0 ≤ Δ k) {p p' : ℝ} (h : p ≤ p') (hp' : p' ≤ ∑ x, pX x) :
    phiGap pX astar Δ p ≤ phiGap pX astar Δ p' :=
  csInf_le_csInf (phiSet_bddBelow pX astar Δ hΔ0 p) (phiSet_nonempty pX hp0 astar Δ hp')
    fun _ ⟨q, hq0, hqle, hs, hv⟩ => ⟨q, hq0, hqle, h.trans hs, hv⟩

/-- `Φ(p) ≥ Δ_min · p`. -/
theorem gap_mul_le_phiGap (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (astar : X → A) (Δ : A → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hΔ : ∀ k, δ ≤ Δ k) {p : ℝ} (hp : p ≤ ∑ x, pX x) :
    δ * p ≤ phiGap pX astar Δ p := by
  refine le_csInf (phiSet_nonempty pX hp0 astar Δ hp) ?_
  rintro _ ⟨q, hq0, _, hs, rfl⟩
  calc δ * p ≤ δ * ∑ k, q k := mul_le_mul_of_nonneg_left hs hδ
    _ = ∑ k, q k * δ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ ≤ ∑ k, q k * Δ k := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hΔ k) (hq0 k)

/-- Proposition 1: `ρ ≥ Φ(p₀)` with `p₀ = (H(K) − I(K;M) − 1)/log₂|K|`. -/
theorem regret_ge_phiGap_converse {M : Type*} [Fintype M] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (hp1 : ∑ x, pX x = 1) (κ : X → M → ℝ) (hk0 : ∀ x m, 0 ≤ κ x m)
    (hk1 : ∀ x, ∑ m, κ x m = 1) (L : A → X → ℝ) (astar : X → A) (Δ : A → ℝ)
    (hΔ0 : ∀ k, 0 ≤ Δ k) (hgap : ∀ x a, a ≠ astar x → Δ (astar x) ≤ L a x - L (astar x) x)
    (pol : M → A) :
    phiGap pX astar Δ
        ((entropy (lawK pX astar) - infoK pX astar κ - 1) / logb 2 (univ.image astar).card)
      ≤ regret pX κ L astar pol := by
  have hc := (capacity_converse pX hp0 hp1 astar (fun (_ : Unit) => κ) (fun _ => hk0)
    (fun _ => hk1) () pol).2
  have hK : capK pX astar (fun (_ : Unit) => κ) = infoK pX astar κ := by
    simp [capK]
  rw [hK] at hc
  exact (phiGap_mono pX hp0 astar Δ hΔ0 hc (errProb_le_one pX hp0 κ hk0 hk1 astar pol)).trans
    (regret_ge_phiGap pX hp0 κ hk0 hk1 L astar Δ hΔ0 hgap pol)

/-- Theorem 2(iii), Φ form: `ρ*(R) ≥ Φ((H(K) − R − 1)/log₂|K|)` for `R ≥ 0`. -/
theorem rhoStar_ge_phiGap (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (L : A → X → ℝ) (astar : X → A) (Δ : A → ℝ) (hΔ0 : ∀ k, 0 ≤ Δ k)
    (hgap : ∀ x a, a ≠ astar x → Δ (astar x) ≤ L a x - L (astar x) x) {R : ℝ} (hR : 0 ≤ R) :
    phiGap pX astar Δ ((entropy (lawK pX astar) - R - 1) / logb 2 (univ.image astar).card)
      ≤ rhoStar pX L astar R := by
  refine le_csInf (regretSet_nonempty pX hp1 L astar hR) ?_
  rintro _ ⟨n, κ, pol, hk0, hk1, hI, rfl⟩
  have hc := (capacity_converse pX hp0 hp1 astar (fun (_ : Unit) => κ) (fun _ => hk0)
    (fun _ => hk1) () pol).2
  have hK : capK pX astar (fun (_ : Unit) => κ) = infoK pX astar κ := by
    simp [capK]
  rw [hK] at hc
  have hIK := infoK_le_mutualInfo pX hp0 astar κ hk0 hk1
  have hq : (entropy (lawK pX astar) - R - 1) / logb 2 (univ.image astar).card
      ≤ (entropy (lawK pX astar) - infoK pX astar κ - 1) / logb 2 (univ.image astar).card :=
    div_le_div_of_nonneg_right (by linarith) (logb_card_nonneg _)
  exact (phiGap_mono pX hp0 astar Δ hΔ0 hq
    (hc.trans (errProb_le_one pX hp0 κ hk0 hk1 astar pol))).trans
    (regret_ge_phiGap_converse pX hp0 hp1 κ hk0 hk1 L astar Δ hΔ0 hgap pol)

end Phi

/-! ## The bounds through ρ* in the chapter -/

omit [Fintype A] in
/-- Theorem 6 (Eq. 34) through ρ*: a strategy that reads a structure `σ` has regret at least
`ρ*(I(X; Y_S))`. -/
theorem structure_regret_ge_rhoStar {Y M : Type*} [Fintype Y] [Fintype M] (pX : X → ℝ)
    (hp0 : ∀ x, 0 ≤ pX x) (L : A → X → ℝ) (astar : X → A)
    (hmin : ∀ x a, L (astar x) x ≤ L a x) (σ : X → Y → ℝ) (hs0 : ∀ x y, 0 ≤ σ x y)
    (hs1 : ∀ x, ∑ y, σ x y = 1) (μ : Y → M → ℝ) (hm0 : ∀ y m, 0 ≤ μ y m)
    (hm1 : ∀ y, ∑ m, μ y m = 1) (pol : M → A) :
    rhoStar pX L astar (mutualInfo pX σ) ≤ regret pX (compKernel σ μ) L astar pol :=
  rhoStar_le_regret pX hp0 L astar hmin _ (compKernel σ μ) (compKernel_nonneg σ hs0 μ hm0)
    (compKernel_sum σ hs1 μ hm1) pol (structure_mutualInfo_le pX hp0 σ hs0 μ hm0 hm1)

/-- Proposition 3(iii) (Eq. 32) through ρ*: a norm `anorm` has regret at least `ρ*(H(K̃))`,
`K̃ = anorm(X)`. -/
theorem normRegret_ge_rhoStar [DecidableEq A] (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x)
    (L : A → X → ℝ) (astar : X → A) (hmin : ∀ x a, L (astar x) x ≤ L a x) (anorm : X → A) :
    rhoStar pX L astar (entropy (lawK pX anorm)) ≤ normRegret pX L astar anorm := by
  set κ : X → A → ℝ := fun x a => if a = anorm x then 1 else 0 with hκ
  have hI : mutualInfo pX κ = entropy (lawK pX anorm) := (norm_compliance_attained pX anorm).2
  have hreg : regret pX κ L astar id = normRegret pX L astar anorm := by
    unfold regret normRegret
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (anorm x)]
    · simp [hκ]
    · intro b _ hb; simp [hκ, hb]
    · simp
  rw [← hreg]
  exact rhoStar_le_regret pX hp0 L astar hmin _ κ
    (fun x a => by simp only [hκ]; split_ifs <;> norm_num) (fun x => by simp [hκ]) id hI.le

end AshbyProofs.Info
