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
