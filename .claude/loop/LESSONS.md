# Lessons (error → fix). Newest at the bottom. Toolchain v4.37.0-rc1, Mathlib as pinned.

## Names and API
- `Prod.mk.inj_iff` does not exist here. For `(a, b) = (c, d) ↔ a = c ∧ b = d` use `by simp`.
- `div_add_div_same`, `div_sub_div_same` are gone. Use `← add_div`, `← sub_div`.
- `if_neg`, `if_true`, `if_false` are deprecated. Use `ite_false`, `ite_true`, or `simp only [h, ite_false]`.
- `Finset.sum_fiberwise s g f : ∑ j, ∑ i ∈ s with g i = j, f i = ∑ i ∈ s, f i` regroups a sum by fibres.
- `Real.log_natCast_nonneg` gives `0 ≤ log (n : ℝ)` for natural casts, including 0.
- `Real.logb 2 N` unfolds by `rfl` to `log N / log 2`.
- `div_le_div_iff_of_pos_right`, `div_le_iff₀`, `div_self_le_one` all exist and are the right tools for /log 2.

## Tactics
- `Fin 2` literal patterns in `def` (`| .b, 0 => ...`) are risky; write `if x = 0 then ... else ...` and `decide` works.
- `rw [mul_div_cancel₀]` after `mul_sub` failed on `w * (q / w - 1)`; prove `w * (q / w - 1) = q - w` by `field_simp` first.
- `1 / (2 * N) * N = 1 / 2` by `field_simp` once `N ≠ 0` is in context; split on `N = 0` beforehand.
- `deriving DecidableEq, Fintype` on a small inductive works, and `decide` then settles finite ∀-statements.
- Unused section instance (e.g. `[Fintype A]`) triggers a linter warning: prefix the lemma with `omit [Fintype A] in`.

## Strategy
- Fano and data processing were not needed as separate lemmas for Theorem 1: Gibbs' inequality
  `log t ≤ t - 1` on comparison weights `q = pX·pM·c/pK` gives both at once (`deficit_ge`). Try this
  pattern before building a general conditional-entropy API.
- Prove in a `.dev` scratch file importing the library, then move the proof into place.
- The shell on the Mac has no `lake`; use the lean-lsp tools (`lean_diagnostic_messages`, `lean_build`,
  `lean_run_code` with `#print axioms`) for all checks.
- A result whose proof is "the same argument with a different map" becomes a one-line term-mode
  corollary when the original Lean theorem already takes the map as an arbitrary argument
  (`norm_converse := requisite_info_converse … anorm pol`). Check this before restating.
- Entropy bounds: Mathlib has `Real.negMulLog_mul` (chain rule termwise), `Real.negMulLog_nonneg`
  on `[0,1]`, and `Real.concaveOn_negMulLog`; Jensen is `ConcaveOn.le_map_sum`. With uniform
  weights `1/n` it gives `∑ negMulLog p ≤ log n` directly, so no Gibbs argument is needed.
- `omit [Fintype V] in` must come before the docstring, not between docstring and `theorem`.
- Conditional entropy by rows: split `p(u,v) = (p(u,v)/p_V(v))·p_V(v)` and use `Real.negMulLog_mul`; the `p_V(v) = 0` rows vanish by `Finset.sum_eq_zero_iff_of_nonneg`. `Fintype.sum_prod_type_right` sums a `U × V` function by `v` first.
- Data processing for conditional entropy is Jensen, not Gibbs: for each `w`, `p(u|w) = ∑ v λ_v p(u|v)` with `λ_v = p_V(v)κ(v,w)/q(w)`; apply `concaveOn_negMulLog.le_map_sum` per `u`, sum, multiply by `q(w)`, then swap sums and use `∑ w κ v w = 1`. Handle `q(w) = 0` and `p_V(v) = 0` by `sum_eq_zero_iff_of_nonneg`; Lean's `x/0 = 0` makes both sides vanish.
- A `have … := lt_of_le_of_ne (by …; exact … fun v _ =>` broken across lines fails to parse; give the `≤` its own `have`.
- The converse `requisite_info_converse` (with `I(X;M)`) is too weak once a structure sits in between: `H(K) − I(X;Y) ≤ H(K|Y)`. Prove Fano in the conditional form `H(K|M) ≤ 1 + Pe·log₂|K|` (Fano.lean) and combine with data processing.
- A local `have h : ∀ {N : Type _} …` fixes one universe; for use at two types in different universes make it a top-level lemma.
- `condEntropy` and `errProb` need `[Fintype A]`; an `omit [Fintype A] in` on a lemma that mentions them fails with "cannot omit referenced section variable".
- freeze.py finds a statement by its `:= by` (or `:=` then newline). A declaration by pattern matching (`| 0 => …`) has neither, and the regex then runs on into the next declaration. Write every theorem or lemma as `:= by …` (use `induction … with` instead of equation compilation).
- A `[Fintype A]` used only in the proof, not the statement, triggers `linter.unusedFintypeInType`; `set_option linter.unusedFintypeInType false in` before the theorem silences it.
- Chains along ℕ: prove the one-step inequality, then `monotone_nat_of_le_succ` / `antitone_nat_of_succ_le`.
- `H(U|V) − log₂|W| ≤ H(U|V,W)` needs no new inequality: relabel the joint law (`entropy_equiv`) so that `condEntropy_nonneg` gives `H(U,V) ≤ H(U,V,W)` and `condEntropy_le_logb_card` gives `H(V,W) − H(V) ≤ log₂|W|`.
- A `[DecidableEq V]` needed only inside a proof: drop it from the statement and start the proof with `classical` (otherwise `linter.unusedDecidableInType`-style warnings).
- A model that depends on `X` only through a class map `aold` is `compKernel (classKernel aold) ν`: every structure theorem then applies with `K_old` as the structure, with no new inequality.
- `∃ f : B → A, …` needs `Nonempty A` when `B` may be nonempty and `X` empty: take `∑ pX = 1` to get `Nonempty X`, then `A` is inhabited by `anew`.
- `set_option … in` must come before `omit … in`, not after.
- Entropy of a product law needs no induction: `negMulLog (∏ pᵢ) = ∑ᵢ (∏ pⱼ)·(−log pᵢ)` (case on `∏ = 0`, else `Real.log_prod`), then `Fintype.prod_sum` with `Function.update` at `i` factorises the sum. Nonnegativity is not needed.
- `Fintype (∀ i, X i)` needs `[DecidableEq ι]` in the statement; a `classical` in the proof gives a different instance and `rw [← Fintype.prod_sum]` then fails to match.
- `if_pos`/`if_neg` are deprecated in this Mathlib; use `simp only [h, ite_true]` / `simp [hi]`. `push_neg` → `push Not`.
- A sum of nonnegative terms is zero iff each term is: `Finset.sum_eq_zero_iff_of_nonneg` twice (outer, then inner via `simp only`) turns `ρ = 0` or `Pr[E] = 0` into a pointwise statement.
- `Fintype.card {a // a ∈ s} = s.card`: `Fintype.card_coe` has a different instance than the one elaborated; use `by convert Fintype.card_coe s`.
- `H(g(U)) ≤ H(U)` needs no conditional entropy: `negMulLog (∑ q) ≤ ∑ negMulLog q` termwise from `log qᵢ ≤ log ∑ q`, then `Finset.sum_fiberwise`.
- Bounds that the paper routes through ρ* can often be proved with `ρ ≥ Δ_min · Pr[E]` and the Fano converse at the compliant regulator, leaving only the ρ* step for item 14.
- Reindexing a double filter sum with `Finset.sum_comm'`: close the membership side goal with `constructor <;> rintro ⟨h1, h2⟩ <;> subst_vars <;> simp_all`.
- `I(K;M) ≤ I(X;M)` for `K = a*(X)`: write both as `H(M) − H(M|·)`, get `H(M|X) ≤ H(M|K)` from `condEntropy_data_processing` with `classKernel astar`, and swap pair orders with `entropy_equiv (Equiv.prodComm _ _)` (its first argument is the swap *from* the shape on the left).
- Fano for a plain kernel `κ` without restating it: `structure_bound` with the identity strategy `δ y m = [y = m]` and `compKernel κ δ = κ` by `simp`.
- Finite classes: `Finset.sup'` with `univ_nonempty`, `Finset.le_sup'`, `Finset.exists_mem_eq_sup'`.
- `Finset.sum_fiberwise` after `classical` may fail to `rw` because the filter's `DecidableEq` instance differs; `convert (Finset.sum_fiberwise univ d f).trans h` closes it.
- Least expected loss over rules `d : Y → A`: `univ.inf'` over the function type (needs `[DecidableEq Y]`, `[Nonempty A]`); `choose d _ hd using fun y => Finset.exists_mem_eq_inf' …` builds the signal-by-signal minimiser.
- An infimum over regulators on *any* finite model set: quantify over `n : ℕ` and `Fin n` (no universe issues), and prove one transport lemma with `Fintype.equivFin`, `Equiv.sum_comp` and `entropy_equiv ((Equiv.refl X).prodCongr e.symm)`.
- `sInf` on ℝ: `csInf_le` needs `BddBelow` (regret ≥ 0 from the minimiser hypothesis), `le_csInf` and `csInf_le_csInf` need `Nonempty` (the constant regulator, I = 0, for R ≥ 0); `Real.sInf_nonneg` needs neither.
- Convexity of an infimum: from `c ≤ a r₁ + b r₂` for all feasible pairs, pass to the infima one at a time with `Real.sInf_smul_of_nonneg` (`a * sInf S = sInf (a • S)`, needs `open scoped Pointwise`) and `le_csInf` on `a • S`.
- Time sharing is a kernel on `M₁ ⊕ M₂`; split the joint sum with `Equiv.prodSumDistrib` and `Fintype.sum_sum_type`, and `negMulLog_mul` gives the `η(a) + η(b)` terms that cancel between H(M) and H(X,M).
- A converse with I(K;M) instead of I(X;M) is `capacity_converse` with `ι = Unit`; `capK` then reduces by `simp [capK]`.
- Equality in Gibbs: write the quantity as a sum of gaps `w(log w − log q) − (w − q) ≥ 0`; a sum ≤ 0 of non-negative terms makes each zero (`sum_eq_zero_iff_of_nonneg` twice), and `Real.log_lt_sub_one_of_pos` (t ≠ 1) turns a zero gap into `w = q`.
- `I(X;M)·ln 2` as `∑ p(x,m)(log p(x,m) − log p(x)p(m))`: split `log(p(x)·p(m))` only where `p(x,m) ≠ 0` (then both factors are positive); elsewhere the term is 0.
- `linter.unusedFintypeInType` also fires for `[Fintype M]` on a lemma about `lawM` alone (only `Fintype X` is used); drop it.
- Asymptotics on ℕ: transfer real-variable facts with `.comp_tendsto tendsto_natCast_atTop_atTop`;
  `IsTheta.add_isLittleO` absorbs a smaller term; `isLittleO_irrefl` (needs `∃ᶠ x, f x ≠ 0`) refutes
  a claimed Θ against a strictly larger order.
- In `∀ᶠ N in atTop, (N : ℝ) * …` Lean infers `N : ℝ`; write `∀ᶠ N : ℕ in atTop` when the sequence is on ℕ.
- Two-sided log bounds: `log(εdN) = log(εd) + log N` by `Real.log_mul`, then absorb constants once `log N ≥ 2|k|` (`tendsto_log_atTop … eventually_ge_atTop`).
- This Mathlib renames `measure_add_diff` → `measure_add_sdiff`, `Set.diff_subset` → `Set.sdiff_subset`. `freeze.py` skips `private lemma` (regex anchors on `theorem|lemma` at line start).
- `π` is notation for `Real.pi` under `open Real`: never use it as a variable name (use `pol`).
- `continuous_finset_sum` is `continuous_finsetSum` here; `div_left_inj'` → `div_left_inj₀`.
- `rw [lemma hh hpol]` with an implicit parameter absent from the rewritten LHS can unify it wrongly later; pass it explicitly `(lam := lam)`.
- Avoid `unfold` on defs over ℝ before `fun_prop`: it can expose `Real.ofCauchy`; build continuity from `Continuous.mul`, `Real.continuous_exp.comp`, `continuous_finsetSum`.
- `push_neg` is deprecated in this Mathlib: write `push Not at h`.
- `omit [Fintype I] [Fintype L] in` must come before the doc comment, not between the doc comment and `theorem` ("unexpected token 'omit'; expected 'lemma'").
- `exp_add_of_commute` needs `[NormedAlgebra ℚ 𝔸]`; from a real Banach algebra use `let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸`.
- Matrices: get the normed instances for one step with `open scoped Matrix.Norms.Operator in exact …`, so the statement carries no norm.
- `exp` is now `NormedSpace.exp` with no field argument; the product rule for noncommutative algebras is `HasDerivAt.fun_mul` (derivative `c' * d x + c x * d'`).
- `Submodule.mem_span_range_iff_exists_fun` takes the ring explicitly: `(Submodule.mem_span_range_iff_exists_fun ℝ).mp`.
- `real_inner_comm x y : ⟪y, x⟫ = ⟪x, y⟫`: to flip `⟪k j, z⟫` write `real_inner_comm _ (k j)`.
- `IsMaxOn.localize` is deprecated: use `IsMaxOn.isLocalMaxOn`. Linter rejects `show` for goal changes; use `simpa using`.
- `ConcaveOn.2` takes the weights' facts positionally: `hf.2 hx hy (show 0 ≤ 1 - t by …) ht.le (show 1 - t + t = 1 by ring)`.
- `concaveOn_log_Ioi` does not exist here: use `strictConcaveOn_log_Ioi.concaveOn`. `if_true` is deprecated: `ite_true`.
- `Pi.single 0 S` needs a type ascription `(Pi.single 0 S : Fin (N + 1) → ℝ)` when used as a real-valued family.
- `Finset.filter (¬ · = 0) univ`: rewrite to `univ.erase 0` with `ext x; simp`, then `card_erase_of_mem`.
