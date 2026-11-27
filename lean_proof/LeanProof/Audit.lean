import LeanProof.AlgebraicRigidity
import LeanProof.PolynomialPropagation
import LeanProof.SpectralGap

/-!
# Formal Axiom Audit

Prints the exact axioms used by every main theorem in the formalization.
Expected output: ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with ZERO `sorryAx` or custom axioms.
-/

#print axioms AlmostPerfect.int_dvd_of_pow_dvd_pow_succ
#print axioms AlmostPerfect.discrete_parseval_int_poly
#print axioms AlmostPerfect.exists_unit_circle_point_large
#print axioms AlmostPerfect.exists_rigidity_threshold
#print axioms AlmostPerfect.exists_uniform_horizon_rigidity
#print axioms AlmostPerfect.global_uniqueness_from_rigidity
#print axioms AlmostPerfect.modular_factorization_from_rigidity

#print axioms AlmostPerfect.congruence_step
#print axioms AlmostPerfect.step_advance
#print axioms AlmostPerfect.switch_margin_bound
#print axioms AlmostPerfect.zero_defect_strong_induction

#print axioms AlmostPerfect.mixed_radix_perfect
#print axioms AlmostPerfect.ratio_eq_block
#print axioms AlmostPerfect.limsup_ratio_le_two
#print axioms AlmostPerfect.cSeq_recurrence
#print axioms AlmostPerfect.ratio_at_xk
#print axioms AlmostPerfect.chen_lower_bound
#print axioms AlmostPerfect.F_bound_eventually_two
#print axioms AlmostPerfect.limsup_eq_three_halves_of_lt_eight_fifths
#print axioms AlmostPerfect.spectral_gap_perfect
