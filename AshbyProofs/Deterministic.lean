import Mathlib

set_option linter.style.header false

/-!
# Ashby theorem set: deterministic (counting) layer

Kamran & Baretto, "Rigorous Proofs of the Corrected Theorem Set (A-E)", third edition
(December 2026), formalised in Lean 4 with Mathlib. Numbering (unchanged since the second edition):
Theorem E = Theorem 3, Theorem B = Theorem 4, Corollary 2 (exact part), Theorem D(i) = Theorem 6(i).

Covered: Theorem E (minimal internal model) for deterministic regulators, Corollary 1
(Ashby 1956, `V(R) ≥ V(D)`) in counting form, Theorem B(a), B(b), Corollary 2 and Theorem D(i).
Not covered yet: Theorem A (needs Shannon entropy and Fano's inequality), Theorem C,
Theorem D(ii)-(iv), the Holevo bound.
-/
namespace AshbyProofs

open Finset

variable {X A M : Type*} [Fintype X] [Fintype M] [DecidableEq A]

/-- Theorem E, deterministic form. A regulator with model map `m` and policy `π`
that always picks the Bayes action `astar` needs at least as many model states as
there are decision-relevant classes (the distinct optimal actions). -/
theorem minimal_model (astar : X → A) (m : X → M) (π : M → A)
    (hopt : ∀ x, π (m x) = astar x) :
    (univ.image astar).card ≤ Fintype.card M := by
  calc (univ.image astar).card
      ≤ (univ.image π).card := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha ⊢
        obtain ⟨x, rfl⟩ := ha
        exact ⟨m x, hopt x⟩
    _ ≤ (univ : Finset M).card := Finset.card_image_le
    _ = Fintype.card M := Finset.card_univ

/-- Theorem E, attainment: the model whose states are exactly the decision-relevant
classes is optimal and has exactly as many states as there are classes. -/
theorem minimal_model_attained (astar : X → A) :
    ∃ m : X → {a // a ∈ univ.image astar}, (∀ x, (m x : A) = astar x) ∧
      (univ.image astar).attach.card = (univ.image astar).card :=
  ⟨fun x => ⟨astar x, by simp⟩, fun _ => rfl, Finset.card_attach⟩

omit [DecidableEq A] in
/-- Corollary 1 (Ashby's law of requisite variety, 1956), counting form. If every
disturbance demands a distinct optimal response, an always-optimal regulator has at
least as many states as there are disturbances: |M| ≥ |D|, i.e. V(R) ≥ V(D). -/
theorem ashby_requisite_variety (astar : X → A) (hinj : Function.Injective astar)
    (m : X → M) (π : M → A) (hopt : ∀ x, π (m x) = astar x) :
    Fintype.card X ≤ Fintype.card M := by
  classical
  have h := minimal_model astar m π hopt
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h

/-- Theorem B(a): the joint state space of `m` subsystems has the product of their sizes. -/
theorem org_card_pi {m : ℕ} (k : Fin m → ℕ) :
    Fintype.card ((i : Fin m) → Fin (k i)) = ∏ i, k i := by
  simp

/-- Theorem B(a), binary case: `m` binary subsystems give `2 ^ m` joint states. -/
theorem org_card_binary (m : ℕ) : Fintype.card (Fin m → Bool) = 2 ^ m := by
  simp

/-- Theorem B(b): with all pairwise interactions, variety is m + C(m,2) = C(m+1,2) bits. -/
theorem dense_variety (m : ℕ) : m + m.choose 2 = (m + 1).choose 2 := by
  have h := Nat.choose_succ_succ' m 1
  simpa [Nat.choose_one_right] using h.symm

/-- Corollary 2: for m = 1000 binary subsystems under dense interaction, V(O) = 500,500 bits. -/
theorem variety_gap_1000 : 1000 + (1000 : ℕ).choose 2 = 500500 := by
  norm_num [Nat.choose_two_right]

/-- Theorem D(i): enlarging the policy class cannot lower its variety. -/
theorem policy_class_mono {P : Type*} {cl aug : Finset P} (h : cl ⊆ aug) :
    cl.card ≤ aug.card :=
  Finset.card_le_card h

end AshbyProofs
