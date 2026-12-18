# AshbyProofs: Lean 4 + Mathlib formalisation

Kamran, Q. & Baretto, P. Formal companion to "Rigorous Proofs of the Corrected Theorem Set (A–E)",
third edition (December 2026; theorem numbering unchanged from the second), for the chapter "Fathoming Ashby's Law of Requisite Variety".

Toolchain: see `lean-toolchain` (leanprover/lean4:v4.37.0-rc1); Mathlib as pinned in `lake-manifest.json`.
Build: `lake exe cache get && lake build`. Check: `zsh check-proofs.sh`.

Verified 2 December 2026: `lake build` passes; no `sorry` in any proof listed as proved;
`#print axioms` shows only propext, Classical.choice, Quot.sound.

| Lean theorem | Companion (3rd ed.) | Status |
| --- | --- | --- |
| `minimal_model` | Theorem 3 (E), counting form: zero error ⇒ |M| ≥ |K| | Proved |
| `minimal_model_attained` | Theorem 3 (E), attainment by M = K | Proved |
| `ashby_requisite_variety` | Corollary 1: V(R) ≥ V(D), counting form | Proved |
| `org_card_pi`, `org_card_binary` | Theorem 4(a) (B) | Proved |
| `dense_variety` | Theorem 4(b) (B): m + C(m,2) = C(m+1,2) | Proved |
| `variety_gap_1000` | Corollary 2, exact part: 500,500 bits | Proved |
| `policy_class_mono` | Theorem 6(i) (D) | Proved |
| `Info.requisite_info_achievable` | Theorem 1(ii) (A), achievability, in bits | Proved |
| `Info.example1_capacity_without_sufficiency` | §6, Example 1: I(X;M0) = H(K) = 1 bit, yet every policy errs with probability 1/2 | Proved |
| `Info.requisite_info_converse` | Theorem 1(i), converse in I(X;M) form: Pr[E] ≥ (H(K) − I(X;M) − 1)/log₂|K| | Proved |
| `Info.requisite_info_exact` | Theorem 1(i), exact case: Pr[E] = 0 ⇒ I(X;M) ≥ H(K) | Proved |
| `Structure.norm_coarsening_card` (+ `_fibres`) | Proposition 3(ii), counting form | Proved |
| `Structure.ex2_*` | Example 2: a prohibition raises requisite variety from 0 to 1 bit | Proved |
| `Structure.zero_levels_initial_segment` | Theorem 9(iii), step from (i) | Proved |
| `Structure.separable_unique_min`, `joint_class_iff`, `entBits_prod` | Proposition 6(i)–(iii), two units | Proved |

The converse and exact case are proved by Gibbs' inequality (log t ≤ t − 1) applied to comparison
weights (`deficit_ge` in TheoremA.lean); this gives the data-processing step and the Fano bound in one
inequality, without a separate formal Fano lemma.

Scope: the counting results treat deterministic regulators; the information-theoretic results
use finite alphabets and explicit probability weights. Not formalised: the general data-processing inequality for
conditional entropy (needed for Theorems 7–9 and Propositions 5–7 in full), Proposition 1, Theorem 2 (information–regret function), Theorem 5 (C), Theorem 6(ii)–(iv),
Lemmas 5–6 (Holevo, Nayak).

## Also in this repository

`classical-ashby/` is a separate Lean project (its own toolchain, v4.38.0-rc1) with Ashby's classical counting law (1956): V(D) ≤ V(R)·V(O), its log form, and tightness. It is not part of Table A1.
