import AshbyProofs.CondEntropy

set_option linter.style.header false

/-!
# Fano's inequality for conditional entropy, and the zero-entropy case

Helpers for Theorem 6 (companion Theorem 7). For a joint law `pUV` on `U × V`, a guess
`g : V → U`, and a finite set `T` that carries all the mass of `U`:

* `condEntropy_fano`: `H(U|V) ≤ 1 + Pr[g(V) ≠ U] · log₂ |T|` (Fano, in the form the chapter
  uses: `h(Pe) ≤ 1` and `log₂(|T| − 1) ≤ log₂ |T|`). Proof: Gibbs' inequality `log t ≤ t − 1`
  with comparison weights `p_V(v) · c(u, v)`, `c = 1/2` on the guess and `1/(2|T|)` elsewhere,
  as in `deficit_ge`.
* `condEntropy_eq_zero_of_det`: if `U = g(V)` almost surely, `H(U|V) = 0`.
* `det_of_condEntropy_eq_zero`: conversely, `H(U|V) = 0` gives a `g` with `U = g(V)` almost
  surely.

Status: proved; statements approved by Qeis and frozen on 18 December 2026.
-/

namespace AshbyProofs.Info

open Real Finset

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]

omit [Fintype V] [DecidableEq U] in
/-- `p(u, v) ≤ p_V(v)`. -/
lemma le_margV (pUV : U × V → ℝ) (h0 : ∀ uv, 0 ≤ pUV uv) (u : U) (v : V) :
    pUV (u, v) ≤ margV pUV v :=
  Finset.single_le_sum (f := fun u => pUV (u, v)) (fun u _ => h0 (u, v)) (mem_univ u)

/-- Fano's inequality: `H(U|V) ≤ 1 + Pr[g(V) ≠ U] · log₂ |T|` when `U ∈ T` almost surely. -/
theorem condEntropy_fano (pUV : U × V → ℝ) (h0 : ∀ uv, 0 ≤ pUV uv) (h1 : ∑ uv, pUV uv = 1)
    (T : Finset U) (hT : ∀ u v, u ∉ T → pUV (u, v) = 0) (g : V → U) :
    condEntropy pUV
      ≤ 1 + (∑ uv, pUV uv * (if g uv.2 = uv.1 then 0 else 1)) * logb 2 T.card := by
  have hTne : T.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : ∑ uv, pUV uv = 0 := Finset.sum_eq_zero fun uv _ => hT uv.1 uv.2 (by simp [hne])
    linarith
  set N : ℝ := (T.card : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast hTne.card_pos
  set pV := margV pUV with hpV
  have hV0 : ∀ v, 0 ≤ pV v := fun v => Finset.sum_nonneg fun u _ => h0 (u, v)
  have hV1 : ∑ v, pV v = 1 := by rw [← h1, Fintype.sum_prod_type_right]; rfl
  set e : U × V → ℝ := fun uv => if g uv.2 = uv.1 then 0 else 1 with he
  set c : U × V → ℝ := fun uv => if g uv.2 = uv.1 then 1 / 2 else 1 / (2 * N) with hc
  have hcpos : ∀ uv, 0 < c uv := fun uv => by
    simp only [hc]; split_ifs <;> positivity
  have hlogc : ∀ uv, log (c uv) = -log 2 - e uv * log N := fun uv => by
    simp only [hc, he]
    split_ifs
    · rw [one_div, Real.log_inv]; ring
    · rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hN.ne']; ring
  -- Gibbs, term by term
  have hterm : ∀ uv : U × V,
      pUV uv * (log (pV uv.2) + log (c uv) - log (pUV uv))
        ≤ pV uv.2 * c uv * (if uv.1 ∈ T then 1 else 0) - pUV uv := by
    rintro ⟨u, v⟩
    by_cases hp : pUV (u, v) = 0
    · simp only [hp, zero_mul, sub_zero]
      split_ifs
      · simpa using mul_nonneg (hV0 v) (hcpos (u, v)).le
      · simp
    have hppos : 0 < pUV (u, v) := lt_of_le_of_ne (h0 _) (Ne.symm hp)
    have huT : u ∈ T := by by_contra h; exact hp (hT u v h)
    have hVpos : 0 < pV v := lt_of_lt_of_le hppos (le_margV pUV h0 u v)
    have hq : 0 < pV v * c (u, v) := mul_pos hVpos (hcpos _)
    have := gibbs_term hppos hq
    rw [Real.log_mul hVpos.ne' (hcpos _).ne'] at this
    simp only [huT, ite_true, mul_one]
    linarith
  have hsumR : ∑ uv : U × V, (pV uv.2 * c uv * (if uv.1 ∈ T then 1 else 0) - pUV uv) ≤ 0 := by
    rw [Finset.sum_sub_distrib, h1, Fintype.sum_prod_type_right]
    have hrow : ∀ v, ∑ u, pV v * c (u, v) * (if u ∈ T then 1 else 0) ≤ pV v := by
      intro v
      have hcT : ∑ u, c (u, v) * (if u ∈ T then 1 else 0) ≤ 1 := by
        have hle : ∀ u, c (u, v) * (if u ∈ T then 1 else 0)
            ≤ (if u ∈ T then 1 / (2 * N) else 0) + (if u = g v then 1 / 2 else 0) := by
          intro u
          simp only [hc]
          by_cases hu : u ∈ T <;> by_cases hg : u = g v
          · subst hg
            simp only [hu, ite_true, mul_one]
            have : (0 : ℝ) ≤ 1 / (2 * N) := by positivity
            linarith
          · have hg' : ¬ g v = u := fun h => hg h.symm
            simp [hu, hg, hg']
          · subst hg; simp [hu]
          · have hg' : ¬ g v = u := fun h => hg h.symm
            simp [hu, hg, hg']
        calc ∑ u, c (u, v) * (if u ∈ T then 1 else 0)
            ≤ ∑ u, ((if u ∈ T then 1 / (2 * N) else 0) + (if u = g v then 1 / 2 else 0)) :=
              Finset.sum_le_sum fun u _ => hle u
          _ = N * (1 / (2 * N)) + 1 / 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
              simp [hNdef]
          _ = 1 := by field_simp; ring
      calc ∑ u, pV v * c (u, v) * (if u ∈ T then 1 else 0)
          = pV v * ∑ u, c (u, v) * (if u ∈ T then 1 else 0) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
        _ ≤ pV v * 1 := mul_le_mul_of_nonneg_left hcT (hV0 v)
        _ = pV v := mul_one _
    have := Finset.sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => hrow v
    rw [hV1] at this
    linarith
  have hgibbs := (Finset.sum_le_sum fun uv (_ : uv ∈ (univ : Finset (U × V))) => hterm uv).trans
    hsumR
  -- the left side, in nats
  have hA : ∑ uv : U × V, pUV uv * log (pV uv.2) = -∑ v, negMulLog (pV v) := by
    rw [Fintype.sum_prod_type_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only
    rw [← Finset.sum_mul, Real.negMulLog]
    change margV pUV v * log (pV v) = _
    rw [← hpV]; ring
  have hB : ∑ uv : U × V, pUV uv * log (c uv)
      = -log 2 - (∑ uv, pUV uv * e uv) * log N := by
    simp only [hlogc, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, h1]
    rw [Finset.sum_mul]
    have : ∑ x, pUV x * (e x * log N) = ∑ x, pUV x * e x * log N :=
      Finset.sum_congr rfl fun uv _ => by ring
    rw [this]; ring
  have hC : ∑ uv : U × V, pUV uv * log (pUV uv) = -∑ uv, negMulLog (pUV uv) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun uv _ => by rw [Real.negMulLog]; ring
  have hexp : ∑ uv : U × V, pUV uv * (log (pV uv.2) + log (c uv) - log (pUV uv))
      = ∑ uv : U × V, pUV uv * log (pV uv.2) + ∑ uv : U × V, pUV uv * log (c uv)
        - ∑ uv : U × V, pUV uv * log (pUV uv) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun uv _ => by ring
  rw [hexp, hA, hB, hC] at hgibbs
  -- back to bits
  have hl : 0 < log 2 := Real.log_pos one_lt_two
  have hH : condEntropy pUV * log 2 = ∑ uv, negMulLog (pUV uv) - ∑ v, negMulLog (pV v) := by
    unfold condEntropy entropy
    field_simp
    rfl
  have hgoal : condEntropy pUV * log 2 ≤ (1 + (∑ uv, pUV uv * e uv) * logb 2 N) * log 2 := by
    rw [hH, add_mul, one_mul, mul_assoc, Real.logb, div_mul_cancel₀ _ hl.ne']
    linarith
  exact le_of_mul_le_mul_right hgoal hl

omit [DecidableEq U] in
/-- If `U = g(V)` almost surely, then `H(U|V) = 0`. -/
theorem condEntropy_eq_zero_of_det (pUV : U × V → ℝ) (h0 : ∀ uv, 0 ≤ pUV uv) (g : V → U)
    (hg : ∀ u v, u ≠ g v → pUV (u, v) = 0) : condEntropy pUV = 0 := by
  rw [condEntropy_eq_sum pUV h0]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv : margV pUV v = 0
  · simp [hv]
  have hVg : margV pUV v = pUV (g v, v) := by
    unfold margV
    exact Finset.sum_eq_single (g v) (fun u _ hu => hg u v hu) (by simp)
  have hterm : ∀ u, negMulLog (pUV (u, v) / margV pUV v) = 0 := fun u => by
    by_cases hu : u = g v
    · rw [hu, ← hVg, div_self hv, Real.negMulLog_one]
    · rw [hg u v hu, zero_div, Real.negMulLog_zero]
  unfold entropy
  simp [hterm]

omit [DecidableEq U] in
/-- If `H(U|V) = 0`, then `U = g(V)` almost surely for some `g`. -/
theorem det_of_condEntropy_eq_zero [Nonempty U] (pUV : U × V → ℝ) (h0 : ∀ uv, 0 ≤ pUV uv)
    (hH : condEntropy pUV = 0) : ∃ g : V → U, ∀ u v, u ≠ g v → pUV (u, v) = 0 := by
  classical
  rw [condEntropy_eq_sum pUV h0] at hH
  have hV0 : ∀ v, 0 ≤ margV pUV v := fun v => Finset.sum_nonneg fun u _ => h0 (u, v)
  have hl : 0 < log 2 := Real.log_pos one_lt_two
  have hnml : ∀ v u, 0 ≤ negMulLog (pUV (u, v) / margV pUV v) := fun v u =>
    Real.negMulLog_nonneg (div_nonneg (h0 _) (hV0 v))
      (div_le_one_of_le₀ (le_margV pUV h0 u v) (hV0 v))
  have hent0 : ∀ v, 0 ≤ entropy (fun u => pUV (u, v) / margV pUV v) := fun v =>
    div_nonneg (Finset.sum_nonneg fun u _ => hnml v u) hl.le
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (hV0 v) (hent0 v)).1 hH
  have hrow : ∀ v, ∃ u0, ∀ u, u ≠ u0 → pUV (u, v) = 0 := by
    intro v
    by_cases hv : margV pUV v = 0
    · exact ⟨Classical.arbitrary U, fun u _ =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => h0 (u, v))).1 hv u (mem_univ u)⟩
    have hVpos : 0 < margV pUV v := lt_of_le_of_ne (hV0 v) (Ne.symm hv)
    set r : U → ℝ := fun u => pUV (u, v) / margV pUV v with hr
    have hr0 : ∀ u, 0 ≤ r u := fun u => div_nonneg (h0 _) (hV0 v)
    have hr1 : ∑ u, r u = 1 := by rw [hr, ← Finset.sum_div]; exact div_self hv
    have hE : entropy r = 0 := by
      have := hterms v (mem_univ v)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hv
      · exact h
    have hsum0 : ∑ u, negMulLog (r u) = 0 := by
      unfold entropy at hE
      rcases div_eq_zero_iff.1 hE with h | h
      · exact h
      · exact absurd h hl.ne'
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hnml v u).1 hsum0
    obtain ⟨u0, hu0⟩ : ∃ u0, 0 < r u0 := by
      by_contra hcon
      push Not at hcon
      have : ∑ u, r u = 0 := Finset.sum_eq_zero fun u _ => le_antisymm (hcon u) (hr0 u)
      linarith
    have hone : r u0 = 1 := by
      have h := hz u0 (mem_univ u0)
      rw [Real.negMulLog, neg_mul, neg_eq_zero, mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h hu0.ne'
      · rcases Real.log_eq_zero.1 h with h' | h' | h'
        · exact absurd h' hu0.ne'
        · exact h'
        · linarith
    refine ⟨u0, fun u hu => ?_⟩
    have hrest : ∑ x ∈ univ.erase u0, r x = 0 := by
      have := Finset.add_sum_erase univ r (mem_univ u0)
      rw [hr1, hone] at this
      linarith
    have hru : r u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hr0 x).1 hrest u (mem_erase.2 ⟨hu, mem_univ u⟩)
    have : pUV (u, v) = r u * margV pUV v := by rw [hr]; field_simp
    rw [this, hru, zero_mul]
  choose g hg using hrow
  exact ⟨g, fun u v hu => hg v u hu⟩

end AshbyProofs.Info
