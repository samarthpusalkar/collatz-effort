import CollatzResearch

/-!
# Formal Kernel Axiom Audit

Verifies via `#print axioms` that EVERY major theorem in `CollatzResearch` (Theorems 1.1–8.3)
depends ONLY on Lean's core logic (no `sorryAx`, no `Lean.ofReduceBool`, no custom axioms).
-/

open CollatzResearch

#print axioms theorem_1_1_lattice_coverage
#print axioms theorem_1_2_lattice_step
#print axioms theorem_1_3_collapse_std
#print axioms theorem_2_1_multibit
#print axioms parallel_second_order_synthesis
#print axioms theorem_3_1_right_k_countdown
#print axioms theorem_3_5_repunit_equivalence
#print axioms theorem_3_6_repunit_odd_even_pairing
#print axioms theorem_3_7_odd_repunit_preimage
#print axioms theorem_3_8_even_s
#print axioms theorem_4_1_unshifted_equivalence
#print axioms theorem_4_2_block_decomposition
#print axioms theorem_4_4_no_collision_during_countdown
#print axioms theorem_4_5_countdown_popcount
#print axioms binomial_wave_three_pow
#print axioms theorem_5_1_repunit_decay
#print axioms theorem_5_2_diophantine_encoding
#print axioms theorem_5_3_exact_order
#print axioms theorem_5_4_rk_carry_annihilation
#print axioms theorem_6_1_lattice_phase_laws
#print axioms theorem_6_2_parityVec_injective
#print axioms theorem_6_2_parityVec_surjective
#print axioms theorem_6_3_generic_markov_decay
#print axioms theorem_6_4_terras_explicit_decay
#print axioms theorem_6_4_terras_density_one
#print axioms theorem_6_5_korec_explicit_bounds
#print axioms theorem_6_5_korec_4_5_density_one
#print axioms theorem_6_6_operator_half_shift_duality
#print axioms theorem_6_6_S1_iter_matches_lattice_collapse
#print axioms theorem_7_1_dual_lattice_m_cycle
#print axioms theorem_7_2_no_even_repunit_on_cycle
#print axioms theorem_7_2_no_repunit_1cycle
#print axioms theorem_7_2_no_repunit_2cycle
#print axioms theorem_7_3_no_1cycle_up_to_15600
#print axioms theorem_7_4_steiner_global_1cycle
#print axioms theorem_7_5_lattice_phase_height
#print axioms theorem_8_1_quadratic_recurrence
#print axioms theorem_8_1_2adic_cauchy
#print axioms theorem_8_1_post_decay_mod4
#print axioms theorem_8_1_mersenne_power_mod16_lock
#print axioms gersonides_three_pow_ne_pow2_add_one
#print axioms theorem_8_2_omega_3s_ge3
#print axioms theorem_8_2_omega_3s_odd_ge4
#print axioms theorem_8_3_dual_recurrence
#print axioms theorem_8_3_delta_gt_one
#print axioms theorem_8_3_peak_amplification
