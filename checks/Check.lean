import ParabolicKS
import Lean.Util.CollectAxioms

open ParabolicKS

-- Expand both statements, then check their proofs against the expanded interfaces.
#print Theorem11Target
#print PaperStatement
#check (theorem11 : Theorem11Target)
#check (theorem11_paper : PaperStatement)
#print axioms theorem11
#print axioms theorem11_paper
#print axioms theorem11Target_iff_paper
#print MomentClaim
#print TailClaim
#print AllSystems
#print Coupling
#print Drivers
#print Continuum
#print source
#print average
#print particleDrift
#print initialDrift
#print cutoff
#print rate
#print trajectoryError
#print MomentBound
#print TailBound

-- Independent readings using all real observation times and the non-strict threshold.
#check momentBound_iff_paper
#check tailBound_iff_paper
#print axioms momentBound_iff_paper
#print axioms tailBound_iff_paper
#print axioms theorem11Target_iff_uniform_moments
#print axioms two_exclusive
#print axioms two_inclusive
#print axioms source_eq_zero_of_le
#print axioms diagonal_identity
#print axioms synchronous_difference
#print axioms centered_initial_subgaussian
#print axioms initial_sqrtN_moment
#print axioms frequency_integrand_energy
#print axioms projected_increment_subgaussian
#print axioms mesh_increment_indep_past
#print axioms predictable_exponential_step
#print axioms fourier_mesh_step
#print axioms dampedSum_max_le
#print axioms heat_damping_mem_Icc
#print axioms gradHeat_integrable_norm_bound
#print axioms gradHeat_slope_power
#print axioms source_size
#print axioms source_lipschitz
#print axioms initialDrift_bounds
#print axioms residual_injective
#print axioms particle_past_representation
#print axioms physical_fourier_mesh_step
#print axioms physical_phaseSum_tail
#print axioms physical_mesh_moment
#print axioms projectedIncrement_law
#print axioms quadraticMeshSum_L2
#print axioms cosineResidual_mesh_limit
#print axioms continuous_frequency_max_moment
#print axioms damped_residual_identity
#print axioms dampedPhase_le
#print axioms gradHeat_inversion
#print axioms heatWeightedNoise_moment
#print axioms spatialNoise_le
#print axioms physical_initial_field_le
#print axioms empirical_mild_identity
#print axioms continuum_mild_smoothed
#print axioms continuous_densityError
#print axioms commonDrift_stability
#print axioms field_flux_bound
#print axioms good_field_stability
#print axioms trajectory_good
#print axioms fluctuation_moment
#print axioms exceptional_path_bound

-- Construct the coupled paths from their physical drivers, before applying the estimates.
#check theorem11_from_drivers
#print axioms theorem11_from_drivers
#print axioms particle_path_solver
#print axioms reference_path_solver
#print axioms exists_coupling
#print axioms coupled_pathwise_uniqueness
#print axioms particle_exchangeable
#print axioms balanced_cutoff
#print axioms gradHeat_mass_scaling
#print axioms abel_convolution
#print axioms continuous_spatial_noise

-- Read off the product laws, the common-time conclusion and the general cutoff condition.
#check corollary12
#check tagged_weak_convergence
#check general_cutoff_convergence
#print axioms reference_iid_law
#print axioms reference_marginal
#print axioms corollary12
#print axioms tagged_weak_convergence
#print axioms general_cutoff_convergence
#print axioms empirical_test_bound
#print axioms coupled_conventions

-- The unsigned integral is an extended nonnegative real number; the statement
-- that it equals infinity retains the paper's order of almost-everywhere quantifiers.
#check diagonal_time_singularity
#check off_diagonal_integrable
#print axioms diagonal_time_singularity
#print axioms off_diagonal_integrable

-- Turn the dependency audit into a failing check if a new axiom is introduced.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (decl, _) in env.constants.toList do
    if `ParabolicKS |>.isPrefixOf decl then
      let unexpected := (← collectAxioms decl).filter fun a => !allowed.contains a
      unless unexpected.isEmpty do
        throwError "Unexpected axiom dependencies of {decl}: {unexpected}"
      count := count + 1
  unless count > 0 do
    throwError "No ParabolicKS declarations found"
  logInfo m!"Verified the axiom dependencies of {count} ParabolicKS declarations."
