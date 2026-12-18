import Mathlib

set_option linter.style.header false

/-!
# Normative management and "structure is the strategy": Lean cores

Chapter: §1.2.8 (Proposition 2, Example 2) and §1.2.9 (Theorem 8, Proposition 5).
Companion, 3rd ed.: §8 (Proposition 3, Example 2) and §9 (Theorem 9, Proposition 6).

The combinatorial and entropy-algebra core of each result. The information-theoretic steps
(data processing, Fano) are in `AshbyProofs.Fano`.
-/

open Finset

namespace AshbyProofs.Structure

/-! ## Proposition 2(ii): a coarser norm has no more decision classes -/

theorem norm_coarsening_fibres {X A B : Type*} (aQ : X → A) (g : A → B) {x y : X}
    (h : aQ x = aQ y) : (g ∘ aQ) x = (g ∘ aQ) y := by
  simp only [Function.comp, h]

theorem norm_coarsening_card {X A B : Type*} [Fintype X] [DecidableEq A] [DecidableEq B]
    (aQ : X → A) (g : A → B) :
    (univ.image (g ∘ aQ)).card ≤ (univ.image aQ).card := by
  rw [← Finset.image_image]
  exact Finset.card_image_le

/-! ## Example 2: a prohibition that raises requisite variety -/

inductive Act
  | a | b | c
  deriving DecidableEq, Fintype, Repr

def lossEx2 (act : Act) (x : Fin 2) : ℕ :=
  match act with
  | .a => 0
  | .b => if x = 0 then 1 else 2
  | .c => if x = 0 then 2 else 1

theorem ex2_unrestricted :
    ∀ x : Fin 2, ∀ a' : Act, lossEx2 .a x ≤ lossEx2 a' x ∧
      (lossEx2 a' x = lossEx2 .a x → a' = .a) := by
  decide

def normEx2 (x : Fin 2) : Act := if x = 0 then .b else .c

theorem ex2_restricted_optimal :
    ∀ x : Fin 2, ∀ a' : Act, a' ≠ .a →
      lossEx2 (normEx2 x) x ≤ lossEx2 a' x ∧
      (lossEx2 a' x = lossEx2 (normEx2 x) x → a' = normEx2 x) := by
  decide

theorem ex2_two_classes : (univ.image normEx2).card = 2 := by
  decide

theorem ex2_one_class : (univ.image (fun _ : Fin 2 => Act.a)).card = 1 := by
  decide

/-! ## Theorem 8(iii): zero-error levels form an initial segment -/

theorem zero_levels_initial_segment (h : ℕ → ℝ) (hmono : Monotone h)
    (hnn : ∀ l, 0 ≤ h l) {l l' : ℕ} (hl : h l = 0) (hle : l' ≤ l) : h l' = 0 := by
  have h1 := hmono hle
  rw [hl] at h1
  exact le_antisymm h1 (hnn l')

/-! ## Proposition 5: recursion -/

theorem separable_unique_min {A₁ A₂ : Type*} (L₁ : A₁ → ℝ) (L₂ : A₂ → ℝ)
    (a₁ : A₁) (a₂ : A₂)
    (h₁ : ∀ b, L₁ a₁ ≤ L₁ b) (h₂ : ∀ b, L₂ a₂ ≤ L₂ b)
    (u₁ : ∀ b, L₁ b = L₁ a₁ → b = a₁) (u₂ : ∀ b, L₂ b = L₂ a₂ → b = a₂) :
    (∀ b₁ b₂, L₁ a₁ + L₂ a₂ ≤ L₁ b₁ + L₂ b₂) ∧
    (∀ b₁ b₂, L₁ b₁ + L₂ b₂ = L₁ a₁ + L₂ a₂ → b₁ = a₁ ∧ b₂ = a₂) := by
  refine ⟨fun b₁ b₂ => add_le_add (h₁ b₁) (h₂ b₂), fun b₁ b₂ h => ?_⟩
  have e₁ : L₁ b₁ = L₁ a₁ := by linarith [h₁ b₁, h₂ b₂]
  have e₂ : L₂ b₂ = L₂ a₂ := by linarith [h₁ b₁, h₂ b₂]
  exact ⟨u₁ b₁ e₁, u₂ b₂ e₂⟩

theorem joint_class_iff {X₁ X₂ A₁ A₂ : Type*} (a₁ : X₁ → A₁) (a₂ : X₂ → A₂)
    (x y : X₁ × X₂) :
    (a₁ x.1, a₂ x.2) = (a₁ y.1, a₂ y.2) ↔ a₁ x.1 = a₁ y.1 ∧ a₂ x.2 = a₂ y.2 := by
  simp

noncomputable def entBits {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (p a) / Real.log 2

theorem entBits_prod {α β : Type*} [Fintype α] [Fintype β] (p : α → ℝ) (q : β → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ b, q b = 1) :
    entBits (fun ab : α × β => p ab.1 * q ab.2) = entBits p + entBits q := by
  unfold entBits
  have key : ∀ a b, Real.negMulLog (p a * q b) / Real.log 2
      = q b * (Real.negMulLog (p a) / Real.log 2)
        + p a * (Real.negMulLog (q b) / Real.log 2) := by
    intro a b
    rw [Real.negMulLog_mul]
    ring
  rw [Fintype.sum_prod_type]
  simp only [key, Finset.sum_add_distrib]
  have s1 : ∀ a, ∑ b, q b * (Real.negMulLog (p a) / Real.log 2)
      = Real.negMulLog (p a) / Real.log 2 := by
    intro a
    rw [← Finset.sum_mul, hq, one_mul]
  have s2 : ∀ a, ∑ b, p a * (Real.negMulLog (q b) / Real.log 2)
      = p a * ∑ b, Real.negMulLog (q b) / Real.log 2 := by
    intro a
    rw [Finset.mul_sum]
  simp only [s1, s2]
  rw [← Finset.sum_mul, hp, one_mul]

end AshbyProofs.Structure
