# Care-Equilibrium backlog (dependency order). Status: todo · proposed · in progress · checked · blocked · not planned
# Paper refs: chapter "Sorge, the Invisible Hand, and the Care-Equilibrium Theorem" (ch), Oxford poster Sept 2026 (P).
# Library: CareProofs/ (same Lake project as AshbyProofs). Rules as for AshbyProofs: statements stay
# proposed until Qeis approves; then `freeze.py lock NAME`. Only the poster's Unconditional results are
# candidates; Conditional results need their hypotheses stated as Lean hypotheses.

| # | Item | Paper | Deps | Status | Next step |
|---|---|---|---|---|---|
| C1 | Arithmetic of orders: N log N = o(N^{3/2}); Θ(N) + Θ(N log N) = Θ(N log N); never Θ(N^{3/2}) | P repair C2; ch Thm 6.3, gap rates | — | checked | 2026-12-19 in Orders.lean, all three checks pass. Statements approved by Qeis and frozen 2026-12-19. Unblocks C2. |
| C2 | Regime arithmetic of R(ii): the two-sided bound N log(1+ε₀δ̄_N) ≤ G_N ≤ N log(1+ε₁δ̄_N) + O(N) gives Θ(N) when δ̄_N is bounded above and below, Θ(N log N) when δ̄_N = Θ(N) | P Theorem R(ii); ch Thm 5.3(iv) | C1 | checked | 2026-12-19 in Regimes.lean, all three checks pass: `gap_theta_regimeI` (Θ(N)), `gap_theta_regimeII` (Θ(N log N)), `gap_not_theta_rpow_three_halves` (neither regime gives Θ(N^{3/2})). The two-sided bound is a hypothesis. Statements approved by Qeis and frozen 2026-12-19. |
| C3 | Log-ratio repair: log(c·a / (c·ρ)) = log(a/ρ) (unit-free) while log(c·a) shifts by log c; strict inclusion of finite-measure sets ⇒ log-ratio > 0 (Mitsein in solitude) | P repair C3; ch Defs 2.8–2.9, Thm 2.9 | — | checked | 2026-12-19 in LogRatio.lean, all three checks pass: `log_ratio_unit_free`, `log_scale_shift`, `log_not_unit_free`, `log_ratio_nonneg`, `log_ratio_pos_iff` (any measure, S ⊆ T, μ T < ∞). Strict inclusion is not enough: positive iff μ(T \ S) > 0. Integral over beliefs β not covered. Statements approved by Qeis and frozen 2026-12-19. |
| C4 | Habit as KL-nearest policy (Gibbs): on a finite action set, the maximiser of E_π[V] − (1/β)·KL(π‖π_hab) is π ∝ π_hab·e^{βV}, unique | P ledger (Unconditional); ch Thm 2.4, Eq. (12) | — | todo | Reuse the Gibbs-inequality pattern of AshbyProofs (`log t ≤ t − 1`). |
| C5 | Theorem R(i) and Corollary 0 in a finite exchange economy: argmax sets are invariant under positive affine maps; First Welfare Theorem under local non-satiation | P Theorem R(i), Corollary 0; ch Thm 5.3(i) | — | todo | Finite agents and goods, ℝ^L bundles; state the depth-0 identity 𝒞⁽⁰⁾ = u ∘ π₀ as a hypothesis. |
| C6 | Theorem S, matrix version: pairwise commuting F, P, A ⇒ exp(F+P+A) = exp F·exp P·exp A; adjoint bound ‖e^X A e^{−X}‖ ≤ e^{2‖X‖}‖A‖; converse: exp(t(F+P)) = exp(tF)·exp(tP) for all t ⇒ [F,P] = 0 | P Theorem S, repair C4; ch Thm 2.10 | — | todo | Mathlib `NormedSpace.exp_add_of_commute`; converse via second derivative at t = 0. |
| C7 | Representer theorem; variational-inequality form | P ledger; ch Thms 7.4, 7.5 | — | todo (later) | Needs RKHS API that Mathlib lacks; finite-dimensional version possible. |
| C8 | Sharpness of R(ii) by linear coupling | P Theorem R(ii) | C2 | todo (later) | Explicit construction attaining both regimes. |
| — | Existence at depth ∞, Conjecture 2.7′, Π⁰₂-hardness | P open problems | — | not planned | Open mathematics, not formalisation. |
