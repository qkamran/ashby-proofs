/-
Ashby's Law of Requisite Variety — classical counting form.

Source: W. R. Ashby, *An Introduction to Cybernetics* (1956), ch. 11
("Requisite Variety"), §11/7–11/9. Ashby's setting: a table φ gives the
outcome of every disturbance `d` met by every response `r` of the regulator R,
and in each column no two disturbances give the same outcome (§11/7). A
regulator chooses one response per disturbance (`ρ : D → R`).

Ashby's claim: the variety of outcomes is at least V(D)/V(R), or in logs
log V(O) ≥ log V(D) − log V(R): "only variety in R can force down the
variety in the outcomes".

This file is NOT companion Theorem 1 / Theorem A of Kamran & Baretto
("Rigorous Proofs of the Corrected Theorem Set (A–E)"); that result lives in
the main AshbyProofs project. What this version leaves out:
* deterministic regulator (a function `D → R`), not a Markov kernel;
* variety as a count of distinct values, not Shannon entropy;
* no probability distribution on disturbances.
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace AshbyClassical

open Finset

variable {D R O : Type*} [Fintype D] [Fintype R] [DecidableEq O]

/-- The set of outcomes that occur when regulator `ρ` answers every disturbance. -/
def outcomes (φ : D → R → O) (ρ : D → R) : Finset O :=
  univ.image fun d => φ d (ρ d)

/-- **Law of Requisite Variety (counting form).**
If every response `r` maps distinct disturbances to distinct outcomes, then for
every regulator `ρ`, `V(D) ≤ V(R) · V(O)`, i.e. `V(O) ≥ V(D) / V(R)`. -/
theorem requisite_variety (φ : D → R → O)
    (hφ : ∀ r, Function.Injective fun d => φ d r) (ρ : D → R) :
    Fintype.card D ≤ Fintype.card R * (outcomes φ ρ).card := by
  -- send each disturbance to (the response used, the outcome reached)
  let f : D → R × (outcomes φ ρ) := fun d =>
    (ρ d, ⟨φ d (ρ d), mem_image_of_mem _ (mem_univ d)⟩)
  have hf : Function.Injective f := by
    intro d₁ d₂ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨hr, ho⟩ := h
    have ho' : φ d₁ (ρ d₁) = φ d₂ (ρ d₂) := congrArg Subtype.val ho
    apply hφ (ρ d₁)
    show φ d₁ (ρ d₁) = φ d₂ (ρ d₁)
    rw [ho', hr]
  simpa [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- Logarithmic form, as Ashby states it in bits:
`log V(O) ≥ log V(D) − log V(R)` (for nonempty `D`). -/
theorem requisite_variety_log [Nonempty D] (φ : D → R → O)
    (hφ : ∀ r, Function.Injective fun d => φ d r) (ρ : D → R) :
    Real.log (Fintype.card D) - Real.log (Fintype.card R)
      ≤ Real.log (outcomes φ ρ).card := by
  have hD : 0 < Fintype.card D := Fintype.card_pos
  have hR : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨ρ (Classical.arbitrary D)⟩
  have hO : 0 < (outcomes φ ρ).card :=
    card_pos.mpr ⟨_, mem_image_of_mem _ (mem_univ (Classical.arbitrary D))⟩
  have key := requisite_variety φ hφ ρ
  have key' : (Fintype.card D : ℝ) ≤ Fintype.card R * (outcomes φ ρ).card := by
    exact_mod_cast key
  rw [sub_le_iff_le_add, ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by exact_mod_cast hD) (by linarith [key'])

/-- **The bound is attained.** With `D = R × O`-style tables the inequality can be
an equality: take `D = Fin (n * k)` … here the simplest witness, one response
(`R = Unit`) and the identity table, gives `V(O) = V(D)`. -/
theorem requisite_variety_tight (n : ℕ) :
    ∃ (φ : Fin n → Unit → Fin n) (ρ : Fin n → Unit),
      (∀ r, Function.Injective fun d => φ d r) ∧
      Fintype.card (Fin n) = Fintype.card Unit * (outcomes φ ρ).card := by
  refine ⟨fun d _ => d, fun _ => (), fun _ => fun _ _ h => h, ?_⟩
  simp [outcomes]

end AshbyClassical

#print axioms AshbyClassical.requisite_variety
#print axioms AshbyClassical.requisite_variety_log
#print axioms AshbyClassical.requisite_variety_tight
