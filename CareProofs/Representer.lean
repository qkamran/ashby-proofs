import Mathlib

set_option linter.style.header false

/-!
# Care-Equilibrium backlog item C7: Representer theorem and variational inequality

Status: proved; definitions and statements proposed, awaiting Qeis's approval (not frozen).

Chapter Thm 7.4 (Eq. 62, Representer theorem for Care, after Kimeldorf–Wahba 1971) and Thm 7.5
(Eq. 63, Care-equilibrium as a variational inequality, after Stampacchia 1964); poster ledger,
Unconditional.

Representer part. `H` is any real inner-product space (an RKHS `H_K` in the chapter). The data
enter only through finitely many kernel sections `k j = K(·, ω_j)`: by the reproducing property
(K3), `f(ω_j) = ⟪k j, f⟫`. The Care objective is `L(f(ω_1), …, f(ω_N)) − g(‖f‖)` with `g`
monotone. Then:

* `representer_project`: every `f` has a kernel expansion `Σ β_j k j` with the same data values and
  no larger norm;
* `representer_exists`: if a maximiser exists, one of the form `Σ β_j k j` exists (Eq. 62);
* `representer_mem_span`: if `g` is strictly increasing, every maximiser has that form.

Variational-inequality part. Finitely many agents `i`, each choosing `ω_i` in a convex set
`X_i` of a real normed space, with Care `C_i` of the whole profile. `IsCareEquilibrium` is the Nash
condition. With `D_i` the derivative of `C_i` in the agent's own history at `ω*` (within `X_i`):

* `le_add_fderiv_of_concaveOn`: a concave function lies below its tangent plane (vector form,
  not in this Mathlib);
* `isCareEquilibrium_iff_vi` (Eq. 63): if each own-payoff is concave on `X_i`, `ω*` is a
  Care-equilibrium iff `Σ_i D_i (ω_i − ω*_i) ≤ 0` for all feasible `ω`;
* `vi_of_isCareEquilibrium`: the necessity direction, which needs no concavity.

What the Lean version leaves out: the RKHS is not built from the kernel (Moore–Aronszajn); the
data are taken as inner products, which is what the reproducing property gives. The Sobolev-norm
approximation claim of Definition 7.1 is not covered. Existence of a maximiser or of an equilibrium
is not addressed, nor is Korpelevich's extragradient method or its `O(1/k)` rate.
-/

open Set Function

namespace CareProofs

/-! ### Theorem 7.4: the Representer theorem -/

section Representer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- Every `f` has a kernel expansion with the same data values and no larger norm; if `f` is not
itself a kernel expansion, the norm is strictly smaller. -/
theorem representer_project (k : Fin N → H) (f : H) :
    ∃ β : Fin N → ℝ, (∀ j, ⟪k j, ∑ i, β i • k i⟫ = ⟪k j, f⟫) ∧ ‖∑ i, β i • k i‖ ≤ ‖f‖ ∧
      (f ∉ Submodule.span ℝ (range k) → ‖∑ i, β i • k i‖ < ‖f‖) := by
  set K := Submodule.span ℝ (range k)
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (finite_range k)
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (K.starProjection_apply_mem f)
  refine ⟨β, fun j => ?_, ?_, fun hf => ?_⟩
  · have h0 := K.starProjection_inner_eq_zero f (k j) (Submodule.subset_span (mem_range_self j))
    rw [hβ, real_inner_comm _ (k j), real_inner_comm _ (k j)]
    rw [inner_sub_left] at h0
    linarith
  · rw [hβ]; exact K.norm_starProjection_apply_le f
  · rw [hβ]
    refine lt_of_le_of_ne (K.norm_starProjection_apply_le f) fun h => hf ?_
    exact (K.mem_iff_norm_starProjection f).mpr h

/-- Theorem 7.4 (Eq. 62): if the Care objective `L(data) − g(‖f‖)` with `g` monotone has a
maximiser, it has one that is a finite kernel expansion `Σ β_j k j`. -/
theorem representer_exists (k : Fin N → H) (L : (Fin N → ℝ) → ℝ) {g : ℝ → ℝ} (hg : Monotone g)
    {f : H} (hf : ∀ h : H, L (fun j => ⟪k j, h⟫) - g ‖h‖ ≤ L (fun j => ⟪k j, f⟫) - g ‖f‖) :
    ∃ β : Fin N → ℝ, ∀ h : H,
      L (fun j => ⟪k j, h⟫) - g ‖h‖ ≤
        L (fun j => ⟪k j, ∑ i, β i • k i⟫) - g ‖∑ i, β i • k i‖ := by
  obtain ⟨β, hdata, hnorm, -⟩ := representer_project k f
  refine ⟨β, fun h => (hf h).trans ?_⟩
  have : (fun j => ⟪k j, ∑ i, β i • k i⟫) = fun j => ⟪k j, f⟫ := funext hdata
  rw [this]
  linarith [hg hnorm]

/-- Theorem 7.4, strict form: if `g` is strictly increasing, every maximiser of the Care
objective is a finite kernel expansion. -/
theorem representer_mem_span (k : Fin N → H) (L : (Fin N → ℝ) → ℝ) {g : ℝ → ℝ}
    (hg : StrictMono g) {f : H}
    (hf : ∀ h : H, L (fun j => ⟪k j, h⟫) - g ‖h‖ ≤ L (fun j => ⟪k j, f⟫) - g ‖f‖) :
    ∃ β : Fin N → ℝ, f = ∑ i, β i • k i := by
  by_contra hne
  have hf' : f ∉ Submodule.span ℝ (range k) := by
    intro hm
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
    exact hne ⟨β, hβ.symm⟩
  obtain ⟨β, hdata, -, hlt⟩ := representer_project k f
  have := hf (∑ i, β i • k i)
  have hd : (fun j => ⟪k j, ∑ i, β i • k i⟫) = fun j => ⟪k j, f⟫ := funext hdata
  rw [hd] at this
  linarith [hg (hlt hf')]

end Representer

/-! ### Theorem 7.5: Care-equilibrium as a variational inequality -/

section VI

/-- A concave function lies below its tangent plane: `f y ≤ f x + f' (y − x)`. -/
theorem le_add_fderiv_of_concaveOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x y : E} (hf : ConcaveOn ℝ s f) (hx : x ∈ s)
    (hy : y ∈ s) (hd : HasFDerivWithinAt f f' s x) : f y ≤ f x + f' (y - x) := by
  set v := y - x
  set γ : ℝ → E := fun t => x + t • v with hγdef
  have hγ : HasDerivWithinAt γ v (Icc 0 1) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).hasDerivWithinAt
      (s := Icc 0 1)
    convert this using 1 <;> simp [hγdef]
  have hcomb : ∀ t : ℝ, (1 - t) • x + t • y = γ t := by
    intro t; simp only [hγdef, v]; module
  have hmaps : MapsTo γ (Icc 0 1) s := by
    intro t ht
    rw [← hcomb]
    exact hf.1 hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hγ0 : γ 0 = x := by simp [hγdef]
  have hd' : HasFDerivWithinAt f f' s (γ 0) := hγ0 ▸ hd
  have hcomp : HasDerivWithinAt (f ∘ γ) (f' v) (Ioc 0 1) 0 :=
    (hd'.comp_hasDerivWithinAt (0 : ℝ) hγ hmaps).mono Ioc_subset_Icc_self
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hcomp
  have : (nhdsWithin (0 : ℝ) (Ioc 0 1)).NeBot := left_nhdsWithin_Ioc_neBot zero_lt_one
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioc 0 1), f y - f x ≤ slope (f ∘ γ) 0 t := by
    refine eventually_nhdsWithin_of_forall fun t ht => ?_
    have hconc := hf.2 hx hy (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1.le
      (show (1 - t) + t = 1 by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
    rw [slope_def_field, comp_apply, comp_apply, hγ0, sub_zero, le_div_iff₀ ht.1]
    linarith
  linarith [ge_of_tendsto hlim hev]

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- A Care-equilibrium: every agent's history is feasible, and no agent can raise their own Care
by a feasible change of their own history. -/
def IsCareEquilibrium (C : I → (∀ i, E i) → ℝ) (X : ∀ i, Set (E i)) (ω : ∀ i, E i) : Prop :=
  (∀ i, ω i ∈ X i) ∧ ∀ i, ∀ y ∈ X i, C i (update ω i y) ≤ C i ω

/-- Theorem 7.5, necessity (first-order conditions): at a Care-equilibrium the variational
inequality holds. No concavity is needed. -/
theorem vi_of_isCareEquilibrium {C : I → (∀ i, E i) → ℝ} {X : ∀ i, Set (E i)}
    (hX : ∀ i, Convex ℝ (X i)) {ω : ∀ i, E i} {D : ∀ i, E i →L[ℝ] ℝ}
    (hD : ∀ i, HasFDerivWithinAt (fun y => C i (update ω i y)) (D i) (X i) (ω i))
    (heq : IsCareEquilibrium C X ω) :
    ∀ ω' ∈ Set.pi univ X, ∑ i, D i (ω' i - ω i) ≤ 0 := by
  intro ω' hω'
  refine Finset.sum_nonpos fun i _ => ?_
  have hmax : IsMaxOn (fun y => C i (update ω i y)) (X i) (ω i) := by
    intro y hy
    simpa [update_eq_self] using heq.2 i y hy
  exact hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos (hD i)
    (sub_mem_posTangentConeAt_of_segment_subset
      ((hX i).segment_subset (heq.1 i) (hω' i (mem_univ i))))

/-- Theorem 7.5 (Eq. 63): if each agent's Care is concave in their own history on `X_i`, a
feasible profile is a Care-equilibrium iff `Σ_i D_i (ω_i − ω*_i) ≤ 0` for every feasible `ω`. -/
theorem isCareEquilibrium_iff_vi {C : I → (∀ i, E i) → ℝ} {X : ∀ i, Set (E i)}
    (hX : ∀ i, Convex ℝ (X i)) {ω : ∀ i, E i} (hω : ∀ i, ω i ∈ X i) {D : ∀ i, E i →L[ℝ] ℝ}
    (hD : ∀ i, HasFDerivWithinAt (fun y => C i (update ω i y)) (D i) (X i) (ω i))
    (hconc : ∀ i, ConcaveOn ℝ (X i) (fun y => C i (update ω i y))) :
    IsCareEquilibrium C X ω ↔ ∀ ω' ∈ Set.pi univ X, ∑ i, D i (ω' i - ω i) ≤ 0 := by
  refine ⟨vi_of_isCareEquilibrium hX hD, fun hvi => ⟨hω, fun i y hy => ?_⟩⟩
  have hmem : update ω i y ∈ Set.pi univ X := by
    intro j _
    rcases eq_or_ne j i with rfl | hji
    · simpa using hy
    · simpa [update_of_ne hji] using hω j
  have hsum := hvi _ hmem
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [update_of_ne hji])
    (by simp)] at hsum
  simp only [update_self] at hsum
  have htan := le_add_fderiv_of_concaveOn (hconc i) (hω i) hy (hD i)
  simp only [update_eq_self] at htan
  linarith

end VI

end CareProofs
