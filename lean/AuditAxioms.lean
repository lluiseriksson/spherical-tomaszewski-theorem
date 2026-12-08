/-
AuditAxioms.lean
Prints axiom dependencies for all 42 constructive theorems in `SphericalTomaszewski`.
Verifies ZERO `sorryAx`, ZERO `Classical.choice`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`.
-/
import SphericalTomaszewski

open SphericalTomaszewski

#print axioms thm_00a_pi_bracket_valid
#print axioms thm_00b_sq3_hi_valid
#print axioms thm_01_n3_denom_ordering
#print axioms thm_02_n3_discriminant_pos
#print axioms thm_03_n3_ratio_strict_dominance
#print axioms thm_04_n3_antithetic_pairing
#print axioms thm_05_kappa3_gt_kappa2
#print axioms thm_06_kappa3_gt_kappa4
#print axioms thm_07_kappa4_gt_kappa5
#print axioms thm_08_kappa5_gt_kappa6
#print axioms thm_09_kappa_chain_strict_decrease
#print axioms thm_10_kappa_strict_peak_d3
#print axioms thm_11_rayleigh_n4_cdf_exact
#print axioms thm_12_rayleigh_n4_pdf_exact
#print axioms thm_13_rayleigh_n4_prob_exact
#print axioms thm_14_rayleigh_n3_bracket
#print axioms thm_15_rayleigh_n5_exact_formula
#print axioms thm_15b_rayleigh_n5_bracket
#print axioms thm_16_edgeworth_universal_constant
#print axioms thm_17_mercedes_frame_counterexample
#print axioms thm_18_hq_monotone_in_q
#print axioms thm_19_linear_tangent_y_identity
#print axioms thm_20_d2_concavity_endpoint
#print axioms thm_21_d2_slope_admissible
#print axioms thm_22_d2_a0_identity
#print axioms thm_23_d3_1line_linear_tangent
#print axioms thm_24_d3_a0_identity
#print axioms thm_25_d4_3line_rational_core
#print axioms thm_26_d4_slope_admissible
#print axioms thm_27_d4_a0_identity
#print axioms thm_28_d5_4line_polynomial_core
#print axioms thm_29_d5_a0_identity
#print axioms thm_30_crossover_d2
#print axioms thm_31_crossover_d3
#print axioms thm_32_crossover_d4
#print axioms thm_33_crossover_d5
#print axioms thm_34_sonine_polya_sign_nu0
#print axioms thm_35_sonine_polya_sign_nuge1
#print axioms thm_36_d2_sp_constant
#print axioms thm_37_d5_cauchy_schwarz_constant
#print axioms thm_38_keith_ball_thresholds
#print axioms thm_39_tail_exponents_admissible
#print axioms thm_40_master_closure_disjunction
