# Run log

- 2026-12-02 22:20–22:45 (interactive): Theorem 1 converse and exact case proved via deficit_ge; Structure module built; 24 declarations checked, standard axioms only.
- 2026-12-02 22:55: loop set up; nightly scheduled task created (01:47 Berlin).
- 2026-12-18 (cloud session, no code changes): re-checked the 2 Dec snapshot from Drive (AshbyProofs_Lean_final_2026-12-02.zip) with Lean and Mathlib v4.37.0-rc1. lake build passed (18,303 jobs); no sorry/admit/axiom; all 24 declarations in check-proofs.sh use only standard axioms (four use propext alone); freeze.py check: 33 frozen, 0 drifted. Pushed to github.com/qkamran/ashby-proofs.
- 2026-12-18 (cloud session): backlog item 1 done. New file AshbyProofs/Normative.lean with norm_converse, norm_compliance_requires, norm_compliance_attained (chapter Prop 2(i); companion Prop 3(i)), each a direct corollary of Theorem 1. lake build passed (18,305 jobs); no sorry; standard axioms only. Status checked-pending-approval; statements not frozen.
- 2026-12-18 (cloud session): Qeis approved the three Normative.lean statements; frozen with freeze.py lock; status set to checked.
- 2026-12-18 (cloud session): backlog item 2 done. New file AshbyProofs/InfoBounds.lean: entropy_le_logb_card, mutualInfo_le_entropy_lawM, mutualInfo_le_logb_card (Jensen + negMulLog chain rule). lake build passed (18,307 jobs); no sorry; standard axioms only. Status checked-pending-approval; not frozen.
- 2026-12-18 (cloud session): Qeis approved the three InfoBounds.lean statements; frozen with freeze.py lock; status set to checked.
- 2026-12-18 (cloud session): backlog item 3 done. New file AshbyProofs/Central.lean: central_regulator_bound (Prop 5(ii) general form; hypothesis |M| ≤ 2^C). lake build passed (18,309 jobs); no sorry; standard axioms only. Status checked-pending-approval; not frozen.
- 2026-12-18 (cloud session): Qeis approved central_regulator_bound; frozen with freeze.py lock; status set to checked.
- 2026-12-18 (cloud session): backlog item 4 done. New file AshbyProofs/CondEntropy.lean: margV, condEntropy (defs), entropy_joint_eq, condEntropy_row, condEntropy_eq_sum, condEntropy_nonneg, condEntropy_le_logb_card. lake build passed (18,311 jobs); no sorry; standard axioms only. Status checked-pending-approval; not frozen. Note: freeze.py locks theorems only, not the two definitions.
- 2026-12-18 (cloud session): status.py render now escapes '|' inside Table A1 cells (the central_regulator_bound label broke the Markdown table). Chapter updated from TableA1.md: Fathoming_Ashby_Law_revised_2026-12-18.docx (+ _tracked, + PDF) on Drive, two new Table A1 rows (Prop 2(i), Prop 5(ii)), Lean-status sentences in §1.2, Remark 6, §1.5.1 and the Appendix brought in line; check date 18 Dec 2026.
- 2026-12-18 (cloud session): Qeis approved the item-4 definitions and statements; theorems frozen with freeze.py lock; status set to checked.
- 2026-12-18 (cloud session): backlog item 5 done. New file AshbyProofs/DataProcessing.lean: jointUW (def), margV_jointUW, condEntropy_data_processing. lake build passed (18,313 jobs, no warnings in the new file); no sorry; standard axioms only. Status checked-pending-approval; not frozen.
- 2026-12-18 (cloud session): Qeis approved the item-5 definition and statements; theorems frozen with freeze.py lock; status set to checked.
- 2026-12-18 (cloud session): backlog item 6 done. New files AshbyProofs/Fano.lean (conditional Fano; zero entropy ⇔ determined) and AshbyProofs/StructureBound.lean (Theorem 6: Eq. 33 both parts, Eq. 34 error bound, zero-regret iff). lake build passed (18,317 jobs, no warnings); no sorry; standard axioms only. ρ* part not done (item 14). Status checked-pending-approval; not frozen.
- 2026-12-18 (cloud session): Qeis approved the item-6 definitions and statements (Fano.lean, StructureBound.lean); frozen with freeze.py lock; status set to checked.
- 2026-12-18 (cloud session): chapter re-issued from TableA1.md with the Theorem 6 row (18 rows): Fathoming_Ashby_Law_revised_2026-12-18.docx, _tracked.docx and .pdf on Drive (tracked changes relative to 8 Dec). Text: 'Twelve of the results'; Theorem 6 status in §1.2.9 and §1.5.1; Appendix scope notes data processing for conditional entropy as formalised. The earlier 18 Dec uploads renamed SUPERSEDED_…_before-Thm6.
- 2026-12-18 (cloud session): backlog item 7 done. New file AshbyProofs/Hierarchy.lean: levelKernel (def), Eq. (36), error bound by level and its monotonicity, zero-error levels initial segment. lake build passed (18,319 jobs, no warnings); no sorry; standard axioms only. Checked that freeze.py captures all 69 statements cleanly (none runs into a neighbouring declaration). Status checked-pending-approval; not frozen.
- 2026-12-18 (cloud session): Qeis approved the item-7 definition and statements; frozen with freeze.py lock; status set to checked.
- 2026-12-18 (cloud session): chapter re-issued with the Theorem 8 row (19 rows); status passage and §1.5.1 now name Theorem 8 as checked; Appendix drops 'information part of Theorem 8' from the not-yet list. Previous Drive copies renamed SUPERSEDED_…_before-Thm8.
- 2026-12-18 (cloud session): backlog item 8 done. New file AshbyProofs/Bypass.lean: entropy_equiv, dropW (def) and its two bounds, filter_condEntropy_le, filter_bound_le, bypassY (def), jointKY_bypassY, bypass_condEntropy (Eq. 37), bypass_zero_error. lake build passed (18,321 jobs, no warnings); no sorry; standard axioms only; freeze.py captures all 77 statements cleanly. Status checked-pending-approval; not frozen.
- 2026-12-18 (cloud session): Qeis approved the item-8 definitions and statements; frozen with freeze.py lock; status set to checked.

## 2026-12-18 — chapter update for Proposition 4
- Chapter re-issued on Drive with Table A1 row 20 (Proposition 4, Checked); "Thirteen of the results"; Proposition 4 added to the Lean-checked lists and removed from "Not yet formalised"; note that it holds for any structure, a level of Theorem 8 included.
- New files: docx 1bstu5IIBmxEIq024SIiuG-E-8oSYL91n, tracked 1qCY4s2o-Prg_PVcY19owb7sofWGdgzw5, pdf 1rSoNx22e70Eg05XoxtZwhysidpjwmght. Previous copies renamed SUPERSEDED_…_before-Prop4.

## 2026-12-18 — backlog 9, Proposition 6 (hysteresis)
- New Hysteresis.lean: classKernel, compKernel_classKernel, classKernel_nonneg, classKernel_sum, hysteresis_condEntropy_le, hysteresis_bound, hysteresis_zero_error, hysteresis_correction.
- lake build 18,323 jobs, no errors or warnings; no sorry/admit/axiom; all #print axioms within propext, Classical.choice, Quot.sound.
- Status checked-pending-approval; Table A1 row 21 rendered. Not frozen.
- Approved by Qeis; 7 statements locked with freeze.py and set to checked.

## 2026-12-18 — chapter update for Proposition 6
- Chapter re-issued on Drive with Table A1 row 21 (Proposition 6, Checked; the table now runs onto page 40); "Fourteen of the results"; Proposition 6 added to the Lean-checked lists and removed from "Not yet formalised"; scope note on how Proposition 6 is modelled.
- New files: docx 1XMotn6yViCbP7bqGMyejx-iNFyTULxRM, tracked 1eRDKjPhjKfAvS4t0GvdummS32T_7m07D, pdf 1CZOFK60fzS49o44H7Nq6qy5o2ZO2bIfB. Previous copies renamed SUPERSEDED_…_before-Prop6.

## 2026-12-18 — backlog 10, Proposition 5 for n units
- New Recursion.lean (11 statements + defs prodLaw, piMap). lake build 18,325 jobs, no errors or warnings; no sorry/admit/axiom; all #print axioms within propext, Classical.choice, Quot.sound.
- Status checked-pending-approval; Table A1 row 22 rendered. Not frozen.
- Approved by Qeis; 11 statements locked with freeze.py and set to checked.

## 2026-12-18 — chapter update for Proposition 5 (n units)
- Chapter re-issued on Drive with Table A1 row 22 (Proposition 5 for n units, Checked); Proposition 5 now listed as checked in full; "the sum form (39)" removed from "Not yet formalised" and "the information part of Proposition 2(ii)" listed there instead; scope note on the n-unit model.
- New files: docx 1sRbSi5cBaiAMvOw_ssVDn8peEaWn1psl, tracked 1Z3FXizLHo6lnHbm7Bw06oOYET--8wdAK, pdf 1asEQhp0nvM1vkiCwIl0SgkCAqUnPcNwT. Previous copies renamed SUPERSEDED_…_before-Prop5n.

## 2026-12-18 — backlog 11, Theorem 2 stochastic form
- New MinimalModel.lean (def regret + 7 statements). lake build 18,327 jobs, no errors or warnings; no sorry/admit/axiom; all #print axioms within propext, Classical.choice, Quot.sound.
- Status checked-pending-approval; Table A1 row 23 rendered. Not frozen.
- Approved by Qeis; 7 statements locked with freeze.py and set to checked.

## 2026-12-18 — chapter update for Theorem 2 (stochastic form)
- Chapter re-issued on Drive with Table A1 row 23 (Theorem 2 stochastic form, Checked); Remark 2 now states the full stochastic statement is checked; §1.5.1 says Theorem 2 is checked in deterministic and stochastic form; scope note says zero regret ⇔ Pr[E] = 0 is now itself checked.
- New files: docx 1GDg_OJih50YgkgN6NH1YzbSPmDCfknxS, tracked 1a_B9cJR0YKod0aWKdab1-geKAxEZvM12, pdf 1z_yEl2t7buFF78UcsgiAs_eB3-fmPt7d. Previous copies renamed SUPERSEDED_…_before-Thm2s.

## 2026-12-18 — backlog 12, Proposition 3 (normative attenuation)
- New Attenuation.lean (def normRegret + 8 statements). lake build 18,329 jobs, no errors or warnings; no sorry/admit/axiom; all #print axioms within propext, Classical.choice, Quot.sound.
- Status checked-pending-approval; Table A1 row 24 rendered. Not frozen.
- Approved by Qeis; 8 statements locked with freeze.py and set to checked.

## 2026-12-18 — chapter update for Proposition 3
- Chapter re-issued on Drive with Table A1 row 24 (Proposition 3, Checked); "Fifteen of the results"; Remark 6 and §1.5.1 list Proposition 3 apart from its ρ* bound as checked; "Not yet formalised" now names only the ρ* bound of Proposition 3; scope note on how (32) and the uniqueness assumption are stated.
- New files: docx 1zZ4CA3BFSzaI3JE-02e5iC09v75r9c5h, tracked 1F2DgAOXi7JEMqXYsFwXBpoHaPC27aFek, pdf 1pqcYwHRwFfLsqkia7kNMoXaRkSGtP3Yw. Previous copies renamed SUPERSEDED_…_before-Prop3.

## 2026-12-18 — backlog 13, Theorem 4 (capacity-limited regulation)
- New Capacity.lean (defs infoK, capK, cap + 8 statements). lake build 18,331 jobs, no errors or warnings; no sorry/admit/axiom; all #print axioms within propext, Classical.choice, Quot.sound.
- Status checked-pending-approval; Table A1 row 25 rendered. Not frozen.
- Approved by Qeis; 8 statements locked with freeze.py and set to checked.
- Chapter updated for Theorem 4 (Remark 4, the Lean summary, the scope note; Theorem 4 removed from the not-yet list; "Sixteen" results). Old Drive copies renamed SUPERSEDED_…_before-Thm4; new docx 1jl2DFKN4WV40nO1AsZKrsn2u1AbWkKtB, tracked 1VwFm2rN0qGWZBY_soc1p7emdCMLQTJDJ, pdf 1xubF9Z4hxQx13YfszCL6q5QJ29keKNSN (50 pages).

## 2026-12-18 — backlog 15, Theorem 7 easy direction (garbling)
- New Garbling.lean (defs expLoss, rLoss, bayesLoss, structRegret, garbleRule + 7 statements). lake build 18,333 jobs, no errors or warnings; no sorry/admit/axiom; all #print axioms within propext, Classical.choice, Quot.sound.
- Status checked-pending-approval; Table A1 row 26 rendered. Not frozen.
- Approved by Qeis; 7 statements locked with freeze.py and set to checked.
- Documents updated for Theorem 7's easy direction (all 125 statements frozen). Chapter: "Seventeen" results; Theorem 7 status remark, Section on structure, formalisation paragraph, summary paragraph (was "eleven ... four more") and Appendix scope note; Table A1 row added. Teaching notes, slides (265) and the 479-page package rebuilt. Old Drive copies renamed SUPERSEDED_…_before-Thm7. New chapter docx 1rELOUniNmZTIy6-DlsFbB1HCtfvTzVAd, tracked 14u60eHmM-2_4wt-emMkdwHnrz_5Lygnn, pdf 1VgRAENEVone3ZwjEQEV2YkxhvfECoy1f; package folder 1J21p5AEUn-ZLp3BLO7YmsXYfHYxv3NnD.

## 2026-12-18 — backlog 14, information–regret function ρ* and Φ
- New InfoRegret.lean (defs regretSet, rhoStar, mixKernel, phiSet, phiGap; 17 statements registered in status.json, plus 12 helper lemmas). lake build 18,335 jobs, no errors or warnings; no sorry/admit/axiom; all #print axioms within propext, Classical.choice, Quot.sound.
- Status checked-pending-approval; Table A1 rows 27–29 rendered. Not frozen. Not formalised: ρ*(0) lower half, sharp φ̄⁻¹ converse, cheapest-first formula and convexity of Φ.
- Approved by Qeis; 29 statements locked with freeze.py and set to checked.
- 18 Dec 2026, documents updated for item 14: chapter (Remark 1, Proposition 3, Theorem 6, scope note, 3 new Table A1 rows), teaching notes (154 statements; ρ* steps checked), 265 slides (19 slides edited), complete package rebuilt (486 pages, 5.8 MB, Lean appendix at commit 4c1fb53). Old Drive copies renamed SUPERSEDED_…_before-rhostar; new copies uploaded.
- 18 Dec 2026, item 16 (ρ*(0) lower half): new RhoZero.lean, 5 statements registered (mutualInfo_nonneg, indep_of_mutualInfo_le_zero, regret_ge_of_mutualInfo_le_zero, rhoStar_zero_ge, rhoStar_zero_eq) plus 6 helpers. lake build 18,337 jobs, no errors or warnings in the file; no sorry/admit/axiom; axioms within propext, Classical.choice, Quot.sound. Status checked-pending-approval; Table A1 row 30. Not frozen.
- Approved by Qeis; 11 statements of item 16 locked with freeze.py (165 frozen) and the 5 registered ones set to checked.
- 18 Dec 2026, documents updated for item 16: chapter (Remark 1 and scope note: ρ*(0) value checked; not-yet list drops it; Table A1 row 30), teaching notes (165 statements, 47 pages), slides (counts 165; ρ*(0) removed from not-formalised lists; sharp φ̄⁻¹ converse named on the not-yet table), package rebuilt (489 pages, 5.8 MB, Lean appendix at commit cfa9eeb). Old Drive copies renamed SUPERSEDED_…_before-rhozero; new copies uploaded.
- 2026-12-19: Care-Equilibrium formalisation started as library `CareProofs` (lakefile, freeze.py, check-proofs.sh extended). Item C1 (poster repair C2, arithmetic of orders) proved in Orders.lean: build OK (18,343 jobs), no sorry/admit/axiom, axioms propext/Classical.choice/Quot.sound. Four statements proposed, not frozen. Ashby freeze unchanged (165 frozen, 0 drifted).
- 2026-12-19: Item C1 statements approved by Qeis and frozen (4 statements). Freeze now 169.
- 2026-12-19: Item C2 (regimes of Theorem R(ii)) proved in Regimes.lean: build OK (18,345 jobs), no sorry/admit/axiom, axioms propext/Classical.choice/Quot.sound. Three statements proposed, not frozen.
- 2026-12-19: Item C2 statements approved by Qeis and frozen (3 statements). Freeze now 172.
- 2026-12-19: Item C3 (log-ratio repair, Mitsein in solitude) proved in LogRatio.lean: build OK (18,347 jobs), no sorry/admit/axiom, axioms propext/Classical.choice/Quot.sound. Five statements proposed, not frozen. Finding: positivity needs μ(T \ S) > 0, not just strict inclusion.
- 2026-12-19: Item C3 statements approved by Qeis and frozen (5 statements). Freeze now 177.
- 2026-12-19: Item C4 (habit as KL-nearest Gibbs policy, chapter Thm 2.4/Eq. (12)) proved in Habit.lean: build OK (18,349 jobs), no sorry/admit/axiom, axioms propext/Classical.choice/Quot.sound. 16 statements and 5 definitions proposed, not frozen.
- 2026-12-19: Item C4 definitions and statements approved by Qeis; 16 statements frozen. Freeze now 193.
- 2026-12-19: Item C5 (Theorem R(i), Corollary 0: First Welfare Theorem at depth 0) proved in Recovery.lean: build OK (18,351 jobs), no sorry/admit/axiom, axioms propext/Classical.choice/Quot.sound. 8 statements and 6 definitions proposed, not frozen.
- 2026-12-19: Item C5 definitions and statements approved by Qeis; 8 statements frozen. Freeze now 201.
- 2026-12-19: Item C6 (Theorem S, matrix version; chapter Thm 2.10) proved in TheoremS.lean: build OK (18,353 jobs), no sorry/admit/axiom, axioms propext/Classical.choice/Quot.sound. 7 statements proposed, not frozen.
- 2026-12-19: Item C6 statements approved by Qeis; 7 statements frozen. Freeze now 208.
- 2026-12-19: Item C7 (Representer theorem Thm 7.4 and variational inequality Thm 7.5) proved in Representer.lean: build OK (18,355 jobs), no sorry/admit/axiom, axioms propext/Classical.choice/Quot.sound. 6 statements and 1 definition proposed, not frozen.
- 2026-12-19: Item C7 definition and statements approved by Qeis; 6 statements frozen. Freeze now 214.
- 2026-12-19: Item C8 (sharpness of R(ii) by linear coupling) proved in Sharpness.lean: build OK (18,357 jobs), no sorry/admit/axiom, axioms propext/Classical.choice/Quot.sound. 6 statements and 1 definition proposed, not frozen. Finding: the printed lower bound N log(1+ε₀δ̄) needs N−1.
- 2026-12-19: Item C8 definition and statements approved by Qeis; 6 statements frozen. Freeze now 220. Care backlog C1–C8 complete.
