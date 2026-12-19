import Mathlib

set_option linter.style.header false

/-!
# Care-Equilibrium backlog item C4: habit as the KL-nearest policy (chapter Thm 2.4, Eq. (12))

Status: proved; definitions and statements approved by Qeis and frozen on 19 December 2026.

Chapter Theorem 2.4 solves `π* = argmin KL(π ‖ π^hab)` subject to `E_π[V] ≥ V*` (Eq. (12)) by a
Lagrange multiplier `λ`, giving the Gibbs policy `π*(a) = π^hab(a)·e^{λ V(a)} / Z(λ)`, and says
`π* → π^hab` as the constraint slackens (`λ → 0`). The poster lists this as Unconditional.

On a finite action set `A`, with a full-support habit `h` (a probability vector with `h a > 0`):

* `gibbs_pos`, `sum_gibbs`: the Gibbs policy is a full-support probability vector;
* `kl_nonneg`, `kl_eq_zero_iff`: Gibbs' inequality, with its equality case;
* `careLagrangian_le_gibbs`, `careLagrangian_eq_gibbs_iff`: for `λ > 0` the Gibbs policy is the
  unique maximiser of `E_π[V] − (1/λ)·KL(π ‖ h)` over the simplex;
* `gibbs_kl_nearest`, `gibbs_kl_nearest_unique`: Eq. (12) — among policies with
  `E_π[V] ≥ E_{gibbs λ}[V]` the Gibbs policy has the least `KL(π ‖ h)`, and is the only one;
* `gibbs_zero`, `tendsto_gibbs_zero`: at `λ = 0` it is the habit, and `gibbs λ → h` as `λ → 0`.

Conventions: `KL(π ‖ h) = ∑ π a · log (π a / h a)`, with `0 · log 0 = 0` (Lean's `log 0 = 0`).
What the Lean version leaves out: actions are finite (the chapter allows `𝒜` a locally compact
space); the value target is parametrised by `λ` (`V* = E_{gibbs λ}[V]`), so that the map from a
given `V*` to its multiplier `λ` and the claim "`V* → E_h[V]` forces `λ → 0`" are not proved here.
The chapter's form `e^{λV − 1}` differs only by the normalising constant.
-/

open Real Filter Topology

namespace CareProofs

variable {A : Type*} [Fintype A]

/-- The Kullback–Leibler divergence `KL(p ‖ q)` on a finite set. -/
noncomputable def kl (p q : A → ℝ) : ℝ := ∑ a, p a * log (p a / q a)

/-- The partition function `Z(λ) = ∑ h a · e^{λ V a}`. -/
noncomputable def partition (h V : A → ℝ) (lam : ℝ) : ℝ := ∑ a, h a * exp (lam * V a)

/-- The Gibbs (exponentially tilted) policy `h a · e^{λ V a} / Z(λ)`. -/
noncomputable def gibbs (h V : A → ℝ) (lam : ℝ) (a : A) : ℝ :=
  h a * exp (lam * V a) / partition h V lam

/-- The Lagrangian objective `E_π[V] − (1/λ)·KL(π ‖ h)` of chapter Eq. (12)–(13). -/
noncomputable def careLagrangian (h V : A → ℝ) (lam : ℝ) (pol : A → ℝ) : ℝ :=
  ∑ a, pol a * V a - (1 / lam) * kl pol h

/-- A probability vector on `A`. -/
def IsProb (p : A → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

section
variable {h V : A → ℝ} {lam : ℝ}

lemma partition_pos [Nonempty A] (hh : ∀ a, 0 < h a) : 0 < partition h V lam :=
  Finset.sum_pos (fun a _ => mul_pos (hh a) (exp_pos _)) Finset.univ_nonempty

theorem gibbs_pos [Nonempty A] (hh : ∀ a, 0 < h a) (a : A) : 0 < gibbs h V lam a :=
  div_pos (mul_pos (hh a) (exp_pos _)) (partition_pos hh)

theorem sum_gibbs [Nonempty A] (hh : ∀ a, 0 < h a) : ∑ a, gibbs h V lam a = 1 := by
  simp only [gibbs, ← Finset.sum_div]
  exact div_self (partition_pos hh).ne'

/-- One term of Gibbs' inequality: `p − q ≤ p log (p/q)`, strictly unless `p = q`. -/
lemma term_ge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) : p - q ≤ p * log (p / q) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp; linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have h2 : log (p / q) = - log (q / p) := by rw [← Real.log_inv, inv_div]
  rw [h2]
  have : p * (q / p - 1) = q - p := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]

lemma term_gt {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hne : p ≠ q) : p - q < p * log (p / q) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp; linarith
  have hx : q / p ≠ 1 := by
    intro h; apply hne; field_simp at h; linarith
  have h1 := Real.log_lt_sub_one_of_pos (div_pos hq hp) hx
  have h2 : log (p / q) = - log (q / p) := by rw [← Real.log_inv, inv_div]
  rw [h2]
  have : p * (q / p - 1) = q - p := by field_simp
  nlinarith [mul_lt_mul_of_pos_left h1 hp]

/-- Gibbs' inequality. -/
theorem kl_nonneg {p q : A → ℝ} (hp : IsProb p) (hq0 : ∀ a, 0 < q a) (hq1 : ∑ a, q a = 1) :
    0 ≤ kl p q := by
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => term_ge (hp.1 a) (hq0 a)
  rw [Finset.sum_sub_distrib, hp.2, hq1, sub_self] at this
  exact this

/-- Equality in Gibbs' inequality holds only for `p = q`. -/
theorem kl_eq_zero_iff {p q : A → ℝ} (hp : IsProb p) (hq0 : ∀ a, 0 < q a)
    (hq1 : ∑ a, q a = 1) : kl p q = 0 ↔ p = q := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
    have := Finset.sum_lt_sum (fun b (_ : b ∈ Finset.univ) => term_ge (hp.1 b) (hq0 b))
      ⟨a, Finset.mem_univ a, term_gt (hp.1 a) (hq0 a) ha⟩
    rw [Finset.sum_sub_distrib, hp.2, hq1, sub_self] at this
    exact absurd h (ne_of_gt this)
  · rintro rfl
    simp [kl, div_self (hq0 _).ne']

/-- The tilting identity: `KL(π ‖ h) = KL(π ‖ gibbs λ) + λ E_π[V] − log Z(λ)`. -/
lemma kl_habit_eq [Nonempty A] (hh : ∀ a, 0 < h a) {pol : A → ℝ} (hpol : IsProb pol) :
    kl pol h = kl pol (gibbs h V lam) + lam * ∑ a, pol a * V a - log (partition h V lam) := by
  have hZ := partition_pos (V := V) (lam := lam) hh
  have hterm : ∀ a, pol a * log (pol a / h a) = pol a * log (pol a / gibbs h V lam a)
      + lam * (pol a * V a) - pol a * log (partition h V lam) := by
    intro a
    rcases (hpol.1 a).eq_or_lt with h0 | hpos
    · rw [← h0]; ring
    have hg := gibbs_pos (V := V) (lam := lam) hh a
    have hsplit : pol a / h a =
        (pol a / gibbs h V lam a) * (exp (lam * V a) / partition h V lam) := by
      simp only [gibbs]; field_simp
    rw [hsplit, Real.log_mul (div_pos hpos hg).ne' (div_pos (exp_pos _) hZ).ne',
      Real.log_div (exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  simp only [kl, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hpol.2, one_mul]

/-- The Lagrangian in closed form: `(log Z(λ) − KL(π ‖ gibbs λ)) / λ`. -/
lemma careLagrangian_eq [Nonempty A] (hh : ∀ a, 0 < h a) (hlam : 0 < lam) {pol : A → ℝ}
    (hpol : IsProb pol) :
    careLagrangian h V lam pol = (log (partition h V lam) - kl pol (gibbs h V lam)) / lam := by
  rw [careLagrangian, kl_habit_eq (V := V) (lam := lam) hh hpol]
  field_simp
  ring

lemma isProb_gibbs [Nonempty A] (hh : ∀ a, 0 < h a) : IsProb (gibbs h V lam) :=
  ⟨fun a => (gibbs_pos hh a).le, sum_gibbs hh⟩

/-- Chapter Thm 2.4, Lagrangian form: the Gibbs policy maximises `E_π[V] − KL(π ‖ h)/λ`. -/
theorem careLagrangian_le_gibbs [Nonempty A] (hh : ∀ a, 0 < h a) (hlam : 0 < lam)
    {pol : A → ℝ} (hpol : IsProb pol) :
    careLagrangian h V lam pol ≤ careLagrangian h V lam (gibbs h V lam) := by
  rw [careLagrangian_eq hh hlam hpol, careLagrangian_eq hh hlam (isProb_gibbs hh)]
  have h0 : kl (gibbs h V lam) (gibbs h V lam) = 0 :=
    (kl_eq_zero_iff (isProb_gibbs hh) (gibbs_pos hh) (sum_gibbs hh)).mpr rfl
  rw [h0, sub_zero]
  apply div_le_div_of_nonneg_right _ hlam.le
  linarith [kl_nonneg hpol (gibbs_pos (V := V) (lam := lam) hh) (sum_gibbs hh)]

/-- …and it is the only maximiser. -/
theorem careLagrangian_eq_gibbs_iff [Nonempty A] (hh : ∀ a, 0 < h a) (hlam : 0 < lam)
    {pol : A → ℝ} (hpol : IsProb pol) :
    careLagrangian h V lam pol = careLagrangian h V lam (gibbs h V lam) ↔ pol = gibbs h V lam := by
  constructor
  · intro heq
    rw [careLagrangian_eq hh hlam hpol, careLagrangian_eq hh hlam (isProb_gibbs hh),
      (kl_eq_zero_iff (isProb_gibbs hh) (gibbs_pos hh) (sum_gibbs hh)).mpr rfl, sub_zero,
      div_left_inj₀ hlam.ne'] at heq
    exact (kl_eq_zero_iff hpol (gibbs_pos hh) (sum_gibbs hh)).mp (by linarith)
  · rintro rfl; rfl

/-- Chapter Eq. (12): among policies meeting the value target `V* = E_{gibbs λ}[V]`, the Gibbs
policy is the nearest to habit in KL divergence. -/
theorem gibbs_kl_nearest [Nonempty A] (hh : ∀ a, 0 < h a) (hlam : 0 < lam) {pol : A → ℝ}
    (hpol : IsProb pol) (hV : ∑ a, gibbs h V lam a * V a ≤ ∑ a, pol a * V a) :
    kl (gibbs h V lam) h ≤ kl pol h := by
  have hle := careLagrangian_le_gibbs (V := V) hh hlam hpol
  simp only [careLagrangian] at hle
  have : (1 / lam) * kl (gibbs h V lam) h ≤ (1 / lam) * kl pol h := by linarith
  exact le_of_mul_le_mul_left this (by positivity)

/-- …and it is the only policy meeting the target with that divergence. -/
theorem gibbs_kl_nearest_unique [Nonempty A] (hh : ∀ a, 0 < h a) (hlam : 0 < lam)
    {pol : A → ℝ} (hpol : IsProb pol) (hV : ∑ a, gibbs h V lam a * V a ≤ ∑ a, pol a * V a)
    (hkl : kl pol h ≤ kl (gibbs h V lam) h) : pol = gibbs h V lam := by
  apply (careLagrangian_eq_gibbs_iff hh hlam hpol).mp
  apply le_antisymm (careLagrangian_le_gibbs hh hlam hpol)
  simp only [careLagrangian]
  have : (1 / lam) * kl pol h ≤ (1 / lam) * kl (gibbs h V lam) h :=
    mul_le_mul_of_nonneg_left hkl (by positivity)
  linarith

/-- At `λ = 0` the Gibbs policy is the habit. -/
theorem gibbs_zero (hh1 : ∑ a, h a = 1) : gibbs h V 0 = h := by
  funext a
  simp [gibbs, partition, hh1]

/-- Chapter Thm 2.4, last clause: as the multiplier `λ → 0`, the optimal policy tends to habit. -/
theorem tendsto_gibbs_zero [Nonempty A] (hh : ∀ a, 0 < h a) (hh1 : ∑ a, h a = 1) (a : A) :
    Tendsto (fun lam => gibbs h V lam a) (𝓝 0) (𝓝 (h a)) := by
  have hc : ContinuousAt (fun lam => gibbs h V lam a) 0 := by
    have hnum : Continuous fun lam : ℝ => h a * exp (lam * V a) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    have hden : Continuous fun lam : ℝ => partition h V lam :=
      continuous_finsetSum _ fun b _ =>
        continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    exact hnum.continuousAt.div hden.continuousAt (partition_pos (V := V) (lam := 0) hh).ne'
  have := hc.tendsto
  rwa [show gibbs h V 0 a = h a by rw [gibbs_zero hh1]] at this

end

end CareProofs
