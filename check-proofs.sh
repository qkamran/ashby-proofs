#!/bin/zsh
# Checks the Ashby proofs: build, no sorry, and which axioms each theorem uses.
# Run:  zsh ~/Claude/lean/ashby_proofs/check-proofs.sh
cd "$(dirname "$0")"
source "$HOME/.elan/env" 2>/dev/null
echo "== 1. lake build =="
lake build 2>&1 | tail -40
echo "== 2. sorry / admit / axiom in AshbyProofs =="
grep -rnE '\bsorry\b|\badmit\b|^axiom ' AshbyProofs || echo "none found"
echo "== 3. axioms used =="
cat > /tmp/ashby_axioms.lean <<'LEAN'
import AshbyProofs
open AshbyProofs
#print axioms minimal_model
#print axioms minimal_model_attained
#print axioms ashby_requisite_variety
#print axioms org_card_pi
#print axioms org_card_binary
#print axioms dense_variety
#print axioms variety_gap_1000
#print axioms policy_class_mono
#print axioms Info.requisite_info_achievable
#print axioms Info.requisite_info_converse
#print axioms Info.requisite_info_exact
#print axioms Info.example1_error
#print axioms Info.example1_info
#print axioms Info.example1_capacity_without_sufficiency
#print axioms Structure.norm_coarsening_fibres
#print axioms Structure.norm_coarsening_card
#print axioms Structure.ex2_unrestricted
#print axioms Structure.ex2_restricted_optimal
#print axioms Structure.ex2_two_classes
#print axioms Structure.ex2_one_class
#print axioms Structure.zero_levels_initial_segment
#print axioms Structure.separable_unique_min
#print axioms Structure.joint_class_iff
#print axioms Structure.entBits_prod
#print axioms Info.norm_converse
#print axioms Info.norm_compliance_requires
#print axioms Info.norm_compliance_attained
#print axioms Info.entropy_le_logb_card
#print axioms Info.mutualInfo_le_entropy_lawM
#print axioms Info.mutualInfo_le_logb_card
#print axioms Info.central_regulator_bound
#print axioms Info.entropy_joint_eq
#print axioms Info.condEntropy_row
#print axioms Info.condEntropy_eq_sum
#print axioms Info.condEntropy_nonneg
#print axioms Info.condEntropy_le_logb_card
#print axioms Info.margV_jointUW
#print axioms Info.condEntropy_data_processing
#print axioms Info.condEntropy_fano
#print axioms Info.condEntropy_eq_zero_of_det
#print axioms Info.det_of_condEntropy_eq_zero
#print axioms Info.jointKY_comp
#print axioms Info.errProb_eq_jointKY
#print axioms Info.mutualInfo_eq_sub_condEntropy
#print axioms Info.structure_condEntropy_le
#print axioms Info.structure_mutualInfo_le
#print axioms Info.structure_bound
#print axioms Info.structure_zero_error
#print axioms Info.structure_zero_error_attained
#print axioms Info.levelKernel_nonneg
#print axioms Info.levelKernel_sum
#print axioms Info.hierarchy_mutualInfo_antitone
#print axioms Info.hierarchy_condEntropy_monotone
#print axioms Info.hierarchy_bound
#print axioms Info.hierarchy_bound_monotone
#print axioms Info.hierarchy_zero_error_below
#print axioms Info.entropy_equiv
#print axioms Info.condEntropy_le_dropW
#print axioms Info.condEntropy_dropW_sub_le
#print axioms Info.filter_condEntropy_le
#print axioms Info.filter_bound_le
#print axioms Info.jointKY_bypassY
#print axioms Info.bypass_condEntropy
#print axioms Info.bypass_zero_error
#print axioms Info.classKernel
#print axioms Info.compKernel_classKernel
#print axioms Info.classKernel_nonneg
#print axioms Info.classKernel_sum
#print axioms Info.hysteresis_condEntropy_le
#print axioms Info.hysteresis_bound
#print axioms Info.hysteresis_zero_error
#print axioms Info.hysteresis_correction
#print axioms Info.prodLaw
#print axioms Info.piMap
#print axioms Info.sum_unique_min
#print axioms Info.piMap_eq_iff
#print axioms Info.card_image_piMap
#print axioms Info.sum_prodLaw_mul_apply
#print axioms Info.prodLaw_nonneg
#print axioms Info.prodLaw_sum
#print axioms Info.entropy_prodLaw
#print axioms Info.lawK_piMap
#print axioms Info.lawK_sum
#print axioms Info.entropy_lawK_piMap
#print axioms Info.recursion_bound
#print axioms Info.regret
#print axioms Info.errProb_eq_zero_iff
#print axioms Info.regret_eq_zero_iff_errProb
#print axioms Info.minimal_model_kernel
#print axioms Info.sufficient_card
#print axioms Info.minimal_model_kernel_card
#print axioms Info.minimal_model_kernel_attained
#print axioms Info.condEntropy_eq_zero_iff_sufficient
#print axioms Info.negMulLog_sum_le
#print axioms Info.lawK_comp
#print axioms Info.entropy_lawK_comp_le
#print axioms Info.attenuation_entropy
#print axioms Info.normRegret
#print axioms Info.regret_ge_gap_mul_errProb
#print axioms Info.attenuation_regret_bound
#print axioms Info.attenuation_regret_eq_zero_iff
#print axioms Info.attenuation_eq_iff_partition
#print axioms Info.infoK
#print axioms Info.infoK_le_entropy
#print axioms Info.margV_jointKY
#print axioms Info.infoK_le_mutualInfo
#print axioms Info.capK
#print axioms Info.cap
#print axioms Info.capK_le_min
#print axioms Info.capacity_necessity
#print axioms Info.capacity_iff
#print axioms Info.capacity_converse
#print axioms Info.capacity_closure
#print axioms Info.expLoss_eq_sum
#print axioms Info.bayesLoss_eq_sum_min
#print axioms Info.bayesLoss_le_rLoss
#print axioms Info.garble_expLoss
#print axioms Info.garble_strategy
#print axioms Info.garbling_dominates
#print axioms Info.garbling_regret
#print axioms Info.rhoStar_le_regret
#print axioms Info.rhoStar_nonneg
#print axioms Info.rhoStar_antitone
#print axioms Info.rhoStar_eq_zero
#print axioms Info.rhoStar_zero_le
#print axioms Info.rhoStar_converse
#print axioms Info.mutualInfo_mix
#print axioms Info.regret_mix
#print axioms Info.rhoStar_convex
#print axioms Info.rhoStar_chord
#print axioms Info.regret_ge_phiGap
#print axioms Info.phiGap_mono
#print axioms Info.gap_mul_le_phiGap
#print axioms Info.regret_ge_phiGap_converse
#print axioms Info.rhoStar_ge_phiGap
#print axioms Info.structure_regret_ge_rhoStar
#print axioms Info.normRegret_ge_rhoStar
#print axioms Info.mutualInfo_nonneg
#print axioms Info.indep_of_mutualInfo_le_zero
#print axioms Info.regret_ge_of_mutualInfo_le_zero
#print axioms Info.rhoStar_zero_ge
#print axioms Info.rhoStar_zero_eq
LEAN
lake env lean /tmp/ashby_axioms.lean 2>&1
echo "== 4. CareProofs: sorry / admit / axiom =="
grep -rnE '\bsorry\b|\badmit\b|^axiom ' CareProofs || echo "none found"
cat > /tmp/care_axioms.lean <<'LEAN'
import CareProofs
open CareProofs
#print axioms nat_isLittleO_mul_log
#print axioms nat_mul_log_isLittleO_rpow
#print axioms theta_linear_add_theta_nlogn
#print axioms not_theta_rpow_three_halves
#print axioms gap_theta_regimeI
#print axioms gap_theta_regimeII
#print axioms gap_not_theta_rpow_three_halves
#print axioms log_ratio_unit_free
#print axioms log_scale_shift
#print axioms log_not_unit_free
#print axioms log_ratio_nonneg
#print axioms log_ratio_pos_iff
#print axioms gibbs_pos
#print axioms sum_gibbs
#print axioms kl_nonneg
#print axioms kl_eq_zero_iff
#print axioms careLagrangian_le_gibbs
#print axioms careLagrangian_eq_gibbs_iff
#print axioms gibbs_kl_nearest
#print axioms gibbs_kl_nearest_unique
#print axioms gibbs_zero
#print axioms tendsto_gibbs_zero
#print axioms isMaxOn_affine_iff
#print axioms depth0_recovery
#print axioms continuous_value
#print axioms value_sum
#print axioms budget_le_of_utility_ge
#print axioms first_welfare
#print axioms careParetoDominates_iff
#print axioms first_welfare_care
#print axioms norm_exp_le
#print axioms exp_add_add_of_commute
#print axioms norm_conj_exp_le
#print axioms commute_of_exp_smul_mul
#print axioms exp_smul_add_iff_commute
#print axioms matrix_exp_add_add_of_commute
#print axioms matrix_commute_of_exp_smul_mul
#print axioms representer_project
#print axioms representer_exists
#print axioms representer_mem_span
#print axioms le_add_fderiv_of_concaveOn
#print axioms vi_of_isCareEquilibrium
#print axioms isCareEquilibrium_iff_vi
#print axioms linearCouplingGap_le
#print axioms linearCouplingGap_ge
#print axioms linearCouplingGap_uniform
#print axioms linearCouplingGap_concentrated
#print axioms sharp_regimeI
#print axioms sharp_regimeII
LEAN
lake env lean /tmp/care_axioms.lean 2>&1
echo "== done: paste everything above into the chat =="
