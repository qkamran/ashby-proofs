# Ashby's Law of Requisite Variety — classical counting form

Standalone Lean 4 + Mathlib project (`lake build`), separate from the main
AshbyProofs formalisation of Kamran & Baretto's corrected theorem set.

`AshbyClassical/RequisiteVariety.lean` proves Ashby (1956, ch. 11):

| Lean name | Statement | Status |
|---|---|---|
| `requisite_variety` | V(D) ≤ V(R) · V(O) | checked |
| `requisite_variety_log` | log V(O) ≥ log V(D) − log V(R) | checked |
| `requisite_variety_tight` | the bound is attained | checked |

Checked = `lake build` passes, no `sorry`/`admit`/`axiom`, and `#print axioms`
lists only `propext`, `Classical.choice`, `Quot.sound`
(Lean v4.38.0-rc1, Mathlib 66a94f0, 18 December 2026).

Scope: deterministic regulator (a function, not a Markov kernel), variety as a
count of distinct values (not entropy), no probability distribution.
