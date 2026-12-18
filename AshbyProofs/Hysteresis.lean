import AshbyProofs.Bypass

set_option linter.style.header false

/-!
# Backlog item 9: Proposition 6, hysteresis

Chapter Proposition 6; companion Proposition 7. Two decision problems on the same environment
`X`: the old one with decision-relevant class `K_old = aold(X)`, the new one with
`K_new = anew(X)`. A model formed under the old problem depends on `X` only through `K_old`:
its kernel is `x ↦ ν (aold x)` for a kernel `ν : K_old → M`, which is the Markov chain
`X − K_old − M`. `classKernel aold` is the deterministic kernel of `K_old` itself, so
`jointKY pX anew (classKernel aold)` is the joint law of `(K_new, K_old)` and its conditional
entropy is `H(K_new|K_old)`.

* `hysteresis_condEntropy_le`: `H(K_new|K_old) ≤ H(K_new|M)` (the Markov step of the proof).
* `hysteresis_bound`: `Pr[E_new] ≥ (H(K_new|K_old) − 1)/log₂|K_new|` for every model formed
  under the old problem and every policy (Eq. 40, part (i)).
* `hysteresis_zero_error`: under full support, a policy with `Pr[E_new] = 0` exists only if
  `K_new = f(K_old)` for some map `f` (part (ii)).
* `hysteresis_correction`: a correction channel `Z`, delivered jointly with `M` by one kernel,
  that allows a strategy on `(M, Z)` with `Pr[E_new] = 0` has `log₂|Z| ≥ H(K_new|K_old)`
  (part (iii)).

Zero regret is taken as `Pr[E_new] = 0`, as in Theorem 6. Strategies may be randomised: a model
kernel followed by a deterministic policy.

Status: proved; statements approved by Qeis and frozen on 18 December 2026.
(freeze.py locks the theorem statements; the definition `classKernel` is not locked by the
script and must not be changed.)
-/

namespace AshbyProofs.Info

open Real Finset

variable {X B M N Z A : Type*} [Fintype X] [Fintype B] [Fintype M] [Fintype N] [Fintype Z]
  [Fintype A] [DecidableEq A] [DecidableEq B]

/-- The deterministic kernel of the class map `aold`: `Pr[K_old = b | X = x] = 1` iff
`aold x = b`. -/
def classKernel (aold : X → B) : X → B → ℝ :=
  fun x b => if aold x = b then 1 else 0

omit [Fintype X] [Fintype M] in
lemma compKernel_classKernel (aold : X → B) (ν : B → M → ℝ) :
    compKernel (classKernel aold) ν = fun x => ν (aold x) := by
  funext x m
  simp [compKernel, classKernel]

omit [Fintype X] [Fintype B] [DecidableEq B] in
lemma classKernel_nonneg [DecidableEq B] (aold : X → B) (x : X) (b : B) :
    0 ≤ classKernel aold x b := by
  unfold classKernel; split_ifs <;> norm_num

omit [Fintype X] in
lemma classKernel_sum (aold : X → B) (x : X) : ∑ b, classKernel aold x b = 1 := by
  simp [classKernel]

omit [Fintype N] [Fintype Z] in
/-- Proposition 6, Markov step: `H(K_new|K_old) ≤ H(K_new|M)` for a model formed under the old
problem. -/
theorem hysteresis_condEntropy_le (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (aold : X → B)
    (ν : B → M → ℝ) (hn0 : ∀ b m, 0 ≤ ν b m) (hn1 : ∀ b, ∑ m, ν b m = 1) (anew : X → A) :
    condEntropy (jointKY pX anew (classKernel aold))
      ≤ condEntropy (jointKY pX anew (fun x => ν (aold x))) := by
  rw [← compKernel_classKernel aold ν]
  exact structure_condEntropy_le pX hp0 _ (classKernel_nonneg aold) ν hn0 hn1 anew

omit [Fintype N] [Fintype Z] in
/-- Proposition 6(i), Eq. (40): `Pr[E_new] ≥ (H(K_new|K_old) − 1)/log₂|K_new|` for every model
formed under the old problem and every policy. -/
theorem hysteresis_bound (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (aold : X → B) (ν : B → M → ℝ) (hn0 : ∀ b m, 0 ≤ ν b m) (hn1 : ∀ b, ∑ m, ν b m = 1)
    (anew : X → A) (pol : M → A) :
    (condEntropy (jointKY pX anew (classKernel aold)) - 1) / logb 2 (univ.image anew).card
      ≤ errProb pX (fun x => ν (aold x)) anew pol := by
  rw [← compKernel_classKernel aold ν]
  exact structure_bound pX hp0 hp1 _ (classKernel_nonneg aold) (classKernel_sum aold)
    ν hn0 hn1 anew pol

set_option linter.unusedFintypeInType false in
omit [Fintype N] [Fintype Z] [DecidableEq B] in
/-- Proposition 6(ii): under full support, a model formed under the old problem admits a
zero-error policy under the new problem only if `K_new = f(K_old)` for some map `f`. -/
theorem hysteresis_zero_error (pX : X → ℝ) (hpos : ∀ x, 0 < pX x) (hp1 : ∑ x, pX x = 1)
    (aold : X → B) (ν : B → M → ℝ) (hn0 : ∀ b m, 0 ≤ ν b m) (hn1 : ∀ b, ∑ m, ν b m = 1)
    (anew : X → A) (pol : M → A) (hE : errProb pX (fun x => ν (aold x)) anew pol = 0) :
    ∃ f : B → A, ∀ x, anew x = f (aold x) := by
  classical
  have hp0 : ∀ x, 0 ≤ pX x := fun x => (hpos x).le
  rw [← compKernel_classKernel aold ν] at hE
  have hH := structure_zero_error pX hp0 _ (classKernel_nonneg aold) ν hn0 hn1 anew pol hE
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  have hA : Nonempty A := ⟨anew (Classical.arbitrary X)⟩
  · obtain ⟨g, hg⟩ := det_of_condEntropy_eq_zero _
      (jointKY_nonneg pX hp0 anew _ (classKernel_nonneg aold)) hH
    refine ⟨g, fun x => ?_⟩
    by_contra hne
    have h0 := hg (anew x) (aold x) hne
    have hle : pX x ≤ jointKY pX anew (classKernel aold) (anew x, aold x) := by
      unfold jointKY
      have hmem : x ∈ univ.filter (fun x' => anew x' = anew x) := by simp
      have := Finset.single_le_sum (f := fun x' => pX x' * classKernel aold x' (aold x))
        (fun x' _ => mul_nonneg (hp0 x') (classKernel_nonneg aold x' _)) hmem
      simpa [classKernel] using this
    linarith [hpos x]

/-- Proposition 6(iii): a correction channel `Z`, delivered with the model `M` by one kernel
`τ : X → M × Z` whose `M`-part depends on `X` only through `K_old`, that lets a strategy on
`(M, Z)` decide without error under the new problem carries `log₂|Z| ≥ H(K_new|K_old)` bits. -/
theorem hysteresis_correction (pX : X → ℝ) (hp0 : ∀ x, 0 ≤ pX x) (hp1 : ∑ x, pX x = 1)
    (aold : X → B) (ν : B → M → ℝ) (hn0 : ∀ b m, 0 ≤ ν b m) (hn1 : ∀ b, ∑ m, ν b m = 1)
    (τ : X → M × Z → ℝ) (ht0 : ∀ x mz, 0 ≤ τ x mz) (ht1 : ∀ x, ∑ mz, τ x mz = 1)
    (hτ : ∀ x m, ∑ z, τ x (m, z) = ν (aold x) m) (anew : X → A)
    (μ : M × Z → N → ℝ) (hm0 : ∀ mz n, 0 ≤ μ mz n) (hm1 : ∀ mz, ∑ n, μ mz n = 1)
    (pol : N → A) (hE : errProb pX (compKernel τ μ) anew pol = 0) :
    condEntropy (jointKY pX anew (classKernel aold)) ≤ logb 2 (Fintype.card Z) := by
  have hb := bypass_zero_error pX hp0 hp1 τ ht0 ht1 anew μ hm0 hm1 pol hE
  have hY : bypassY τ = fun x => ν (aold x) := by
    funext x m; exact hτ x m
  rw [hY] at hb
  have := hysteresis_condEntropy_le pX hp0 aold ν hn0 hn1 anew
  linarith

end AshbyProofs.Info
