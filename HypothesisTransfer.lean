import Lean
import Verify
import DiscreteTwist






namespace BUFM.StageTransfer
open PositiveBG PositiveBG.Published
open PositiveBG.SinglePlace PositiveBG.SinglePlace.Induction
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
universe u
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 650000

theorem depth (E : Arithmetic.{u}) : Geometry.DepthCriteria.{u} := (E.charts 2).depth
theorem series (E : Arithmetic.{u}) : Series.CommutativeAlgebra.{u} := (E.charts 2).series
theorem powers (E : Arithmetic.{u}) : Patch.RestrictedBurnside.{u} := (E.charts 2).burnside
theorem dimension (E : Arithmetic.{u}) : Incidence.LocalDimensions.{u} := (E.charts 2).dimensions
theorem borel (E : Arithmetic.{u}) : SingleBlock.BorelLaws.{u} := (E.charts 2).borel

theorem embedded : EmbeddedPrimes := CompletionPrime.embedded
theorem prescribe (h : ReciprocityLaws.{u}) : Specializations.{u} :=
  specializations_from_ideles h embedded

theorem source (A : SinglePlace.Spectra.{u}) : Nonempty InitialSource.{u} :=
  ⟨A.polarized.models⟩

theorem induction (W : DiscreteCusps.{u}) (h : W.core.withPrimeTests) :
    LocalTheorems.{u} := by
  obtain ⟨b,_⟩ := h.2.2
  exact W.core.inductionFromParameters b

theorem correspondence (W : DiscreteCusps.{u}) (h : W.core.withPrimeTests) :
    Nonempty LocalFactors.Correspondence.{u} :=
  ⟨W.core.correspondence.inverse.all (induction W h)⟩

theorem models (W : DiscreteCusps.{u}) (h : W.core.withPrimeTests) :
    Nonempty LocalFactors.Models.{u} :=
  ⟨(W.core.correspondence.inverse.all (induction W h)).models⟩
end BUFM.StageTransfer


namespace BUFM.StageTransfer
open PositiveBG PositiveBG.Published PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
universe u

theorem withSymbols (W : DiscreteCusps.{u}) (hL : W.core.withPrimeTests)
    (B : ∀ (K : Type u) [Field K] [NumberField K], LocalWD.Infinity.Global.NormSubgroups K) :
    ∀ (K : Type u) [Field K] [NumberField K], WithArtin.{u} fun P ↦
      LocalWD.Infinity.Global.NormTheorem P K := by
  intro K _ _
  have hN : W.core.symbols.FiniteNorm := hL.1.norm
  exact ⟨W.core.symbols,hN,(B K).fixed hN⟩

theorem frobenius (E : PerPlaceArithmetic.{u}) :
    ∀ (K : Type u) [Field K] [NumberField K], Primes.IntegralLevels.InfiniteFrobenius K :=
  E.split

end BUFM.StageTransfer

namespace BUFM.StageTransfer
open PositiveBG PositiveBG.Published
open PositiveBG.SinglePlace PositiveBG.SinglePlace.Induction
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
universe u
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 650000


noncomputable def actualSource (A : SinglePlace.Spectra.{u}) : InitialSource.{u} :=
  A.polarized.models

noncomputable def actualCorrespondence (W : DiscreteCusps.{u}) (h : W.core.withPrimeTests) :
    LocalFactors.Correspondence.{u} :=
  W.core.correspondence.inverse.all (induction W h)

noncomputable def actualModels (W : DiscreteCusps.{u}) (h : W.core.withPrimeTests) :
    LocalFactors.Models.{u} := (actualCorrespondence W h).models

end BUFM.StageTransfer

namespace BUFM.StageTransfer
open PositiveBG PositiveBG.Published
open PositiveBG.SinglePlace PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
universe u
theorem oneLift (W : CuspidalData.{u}) (Φ : Crystalline.Rational.Logarithm.Change.Shared.Family.{u})
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family) :
    LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.AttachmentsAtOneLift Φ.base.rings.periods W.packets.spectrum W.symbols.family :=
  ⟨hr.1,hr.2.one⟩

theorem oneAt (W : CuspidalData.{u}) (Φ : Crystalline.Rational.Logarithm.Change.Shared.Family.{u})
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family) :
    LocalWD.Polar.AttachmentsAtOneLift Φ.base.rings.periods W.packets.spectrum W.symbols.family :=
  hr.2.one

theorem allAt (W : CuspidalData.{u}) (Φ : Crystalline.Rational.Logarithm.Change.Shared.Family.{u})
    (hr : LocalWD.Polar.FinitePairs.Attachment W.packets.spectrum W.symbols.family.weilSystem ∧
      LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family) :
    LocalWD.Polar.GaloisAttachments Φ.base.rings.periods W.packets.spectrum W.symbols.family :=
  hr.2

noncomputable def firstLocal (W : CuspidalData.{u}) := W.correspondence
noncomputable def firstSymbols (W : CuspidalData.{u}) := W.symbols.family
noncomputable def firstSpectrum (W : CuspidalData.{u}) := W.packets.spectrum
noncomputable def firstPeriod (Φ : Crystalline.Rational.Logarithm.Change.Shared.Family.{u}) := Φ.base.rings.periods

theorem atResidue (W : CuspidalData.{u}) (Φ : Crystalline.Rational.Logarithm.Change.Shared.Family.{u})
    (hP : Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithColmezFontaineMonodromy W.symbols Φ) :
    Crystalline.Rational.Logarithm.Change.Shared.ResidueTests Φ :=
  hP.2.1

end BUFM.StageTransfer

namespace BUFM.StageTransfer
open PositiveBG PositiveBG.Published
open PositiveBG.SinglePlace PositiveBG.SinglePlace.BaseChange
open PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open LocalWD LocalWD.SatakeChoice
open Matrix Module IsLocalRing Reduction Primes SingleBlock AtCoefficient Polar Pattern CyclicTower
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 480000

noncomputable def firstReciprocity (W : CuspidalData.{u}) := W.symbols.family.inertiaSystem
noncomputable def firstWeil (W : CuspidalData.{u}) := W.symbols.family.weilSystem

theorem recoverProducts (W : System.{u}) (h : Independence W) :
    isobaricUniqueness W.packets.spectrum.catalogue := by
  intro K _ _ a b _ _ he
  exact Independence.products h a b he

theorem primeChanges (A₀ : SinglePlace.Spectra.{u}) (D : Packets.{u}) (h : D.strongChange) :
    (D.projections A₀).primeChange := by
  intro p _ L N A K _ _ _ _ _ _ _ _ _ _ _ _ ι _ _ _ V _ Q W Z κ r hQ hW hd hx
  change D.collection.models.realizes Q κ r at hx
  obtain ⟨E,f,t,a₁,a₂,a₃,j,s,⟨hE,hss,C,P,hP,hs⟩,B,hb⟩ := hx
  by_cases b : Vanishing Z r
  · exact Or.inr b
  have he : finrank N K = 1 ∨ ((finrank N K).Prime ∧
      ∃ χ : GK N →* ℂˣ, χ.ker = Z.emb.range ∧ ¬ FixedBy P χ) := by
    rcases hd with hd|hd
    · exact Or.inl hd
    obtain ⟨χ,hn,hχ⟩ := character Z hd
    obtain ⟨c,hc⟩ := hs.matches_lattice hb
    exact Or.inr ⟨hd,χ,hχ,fun ha ↦ b (hc.vanishing hn hχ ha)⟩
  obtain ⟨T,hT,ht⟩ := h Q W Z hQ hW (Fintype.card_pos (α := ι)) hP he
  haveI : Z.emb.range.Normal := Completions.normal_range Z
  refine Or.inl ⟨E,f,t,a₁,a₂,a₃,j,s.comp Z.emb,?_,B,fun g ↦ hb (Z.emb g)⟩
  exact ⟨hE,NormalBaseChange.restrict_ss Z.emb hss,C,T,hT,hs.restrict ht⟩

end BUFM.StageTransfer

/-! # Checking the transfer of hypotheses between stages
For each implication `Γᵢ → Goal`, the last application of the following
implication is replaced by an arbitrary proof continuation. Each certificate
supplies its target context for any proposition, with the original binder
order, binder types and dependencies. No finiteness conclusion is used.
-/
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
set_option autoImplicit false
namespace HypothesisTransfer

def stages : Array Name := #[
  `BUFM.PositiveBG.torsion_from_the_discrete_flag_quotient,
  `BUFM.PositiveBG.torsion_from_the_crystalline_ratio_test,
  `BUFM.PositiveBG.torsion_from_the_filtered_fundamental_sequence,
  `BUFM.PositiveBG.torsion_from_the_rational_fermat_fibres,
  `BUFM.PositiveBG.torsion_from_cyclic_descent_by_places,
  `BUFM.PositiveBG.torsion_from_the_separate_local_comparisons,
  `BUFM.PositiveBG.torsion_from_the_shared_polarized_initial_data,
  `BUFM.PositiveBG.torsion_from_inert_subquotients_on_one_spectrum,
  `BUFM.PositiveBG.torsion_from_the_two_nodal_formulas_before_projection,
  `BUFM.PositiveBG.torsion_from_the_boundary_on_the_original_pencil,
  `BUFM.PositiveBG.torsion_from_the_fixed_parabolics_and_the_discrete_twist_formula,
  `BUFM.PositiveBG.torsion_from_the_ordered_inductions,
  `BUFM.PositiveBG.torsion_from_the_crystalline_solution_map,
  `BUFM.PositiveBG.torsion_from_the_parameter_traces_for_the_cuspidal_blocks,
  `BUFM.PositiveBG.torsion_from_cyclic_descent_before_the_norm_character,
  `BUFM.PositiveBG.torsion_from_one_forward_local_correspondence,
  `BUFM.PositiveBG.torsion_from_the_local_picard_lefschetz_formula,
  `BUFM.PositiveBG.torsion_from_vanishing_cycles,
  `BUFM.PositiveBG.torsion_from_the_smooth_central_character,
  `BUFM.PositiveBG.torsion_from_the_shared_local_correspondence,
  `BUFM.PositiveBG.torsion_from_colmez_fontaine,
  `BUFM.PositiveBG.torsion_from_relative_lubin_tate,
  `BUFM.PositiveBG.torsion_from_one_component_period,
  `BUFM.PositiveBG.torsion_from_ordinary_on_open_units,
  `BUFM.PositiveBG.torsion_from_unitary_base_change,
  `BUFM.PositiveBG.torsion_from_one_reciprocity,
  `BUFM.PositiveBG.torsion_from_the_power_cover,
  `BUFM.PositiveBG.torsion_from_one_fixed_circuit,
  `BUFM.PositiveBG.torsion_from_lifted_circles,
  `BUFM.PositiveBG.torsion_from_small_connections,
  `BUFM.PositiveBG.torsion_from_independent_branches,
  `BUFM.PositiveBG.torsion_from_zeros_at_the_pole,
  `BUFM.PositiveBG.torsion_from_one_geometric_inertia,
  `BUFM.PositiveBG.torsion_from_smooth_orbit,
  `BUFM.PositiveBG.torsion_from_one_normalized_induction,
  `BUFM.PositiveBG.torsion_from_one_upper_place,
  `BUFM.PositiveBG.torsion_from_prime_cyclic_descent,
  `BUFM.PositiveBG.torsion_from_prime_degree_base_change,
  `BUFM.PositiveBG.torsion_from_transport_on_smooth_factors,
  `BUFM.PositiveBG.torsion_from_finite_parameters_of_smooth_factors,
  `BUFM.PositiveBG.torsion_from_the_actual_local_components,
  `BUFM.PositiveBG.torsion_from_operators_on_inert_fixed_vectors,
  `BUFM.PositiveBG.torsion_from_a_deck_transformation_at_a_point,
  `BUFM.PositiveBG.torsion_from_an_arbitrary_local_parameter,
  `BUFM.PositiveBG.torsion_from_the_local_action_at_the_pole,
  `BUFM.PositiveBG.torsion_from_the_power_multiplier,
  `BUFM.PositiveBG.torsion_from_intrinsic_spectrum,
  `BUFM.PositiveBG.torsion_from_transverse_comparison,
  `BUFM.PositiveBG.torsion_from_local_factor_tests,
  `BUFM.PositiveBG.torsion_from_finite_vector_models,
  `BUFM.PositiveBG.torsion_from_smooth_fibres,
  `BUFM.PositiveBG.torsion_from_lisse_models,
  `BUFM.PositiveBG.torsion_from_single_geometric_loop,
  `BUFM.PositiveBG.torsion_from_formal_disc,
  `BUFM.PositiveBG.torsion_from_de_rham_field,
  `BUFM.PositiveBG.torsion_from_semistable_residues,
  `BUFM.PositiveBG.torsion_from_semistable_dimensions,
  `BUFM.PositiveBG.torsion_from_semistable_descent,
  `BUFM.PositiveBG.torsion_from_prime_crystal,
  `BUFM.PositiveBG.torsion_from_ground_comparison,
  `BUFM.PositiveBG.torsion_from_unprojected_stalk,
  `BUFM.PositiveBG.torsion_from_untwisted_comparison,
  `BUFM.PositiveBG.torsion_from_canonical_admissibility,
  `BUFM.PositiveBG.torsion_from_whole_module,
  `BUFM.PositiveBG.torsion_from_filtered_comparisons,
  `BUFM.PositiveBG.torsion_from_crystalline_subobjects,
  `BUFM.PositiveBG.torsion_from_restricted_twists,
  `BUFM.PositiveBG.torsion_from_fixed_local_models,
  `BUFM.PositiveBG.torsion_from_conjugate_filtrations,
  `BUFM.PositiveBG.torsion_from_projector_images,
  `BUFM.PositiveBG.torsion_from_tensor_crystal,
  `BUFM.PositiveBG.torsion_from_finite_poles,
  `BUFM.PositiveBG.torsion_from_standard_basis,
  `BUFM.PositiveBG.torsion_from_definite_periods,
  `BUFM.PositiveBG.torsion_from_constructed_paths,
  `BUFM.PositiveBG.torsion_from_geometric_fibres,
  `BUFM.PositiveBG.torsion_from_attached_parameter,
  `BUFM.PositiveBG.torsion_from_rational_filtration,
  `BUFM.PositiveBG.torsion_from_rational_semistability,
  `BUFM.PositiveBG.torsion_from_finite_polarization,
  `BUFM.PositiveBG.torsion_from_paired_attachments,
  `BUFM.PositiveBG.torsion_from_real_local_operator,
  `BUFM.PositiveBG.torsion_from_rational_origin,
  `BUFM.PositiveBG.torsion_from_successive_quotients,
  `BUFM.PositiveBG.torsion_from_reference_hodge,
  `BUFM.PositiveBG.torsion_from_graded_hodge_tate,
  `BUFM.PositiveBG.torsion_from_all_fermat_degrees,
  `BUFM.PositiveBG.torsion_from_discrete_blocks,
  `BUFM.PositiveBG.torsion_from_witt_constants,
  `BUFM.PositiveBG.torsion_from_euler_products,
  `BUFM.PositiveBG.torsion_from_cochain_duality,
  `BUFM.PositiveBG.torsion_from_framed_tensor,
  `BUFM.PositiveBG.torsion_from_one_prolongation,
  `BUFM.PositiveBG.torsion_from_projective_fixed_points,
  `BUFM.PositiveBG.torsion_from_local_comparisons_on_the_real_summand,
  `BUFM.PositiveBG.torsion_from_comparison_on_both_images,
  `BUFM.PositiveBG.torsion_from_finite_etale_equivalence,
  `BUFM.PositiveBG.torsion_from_separate_normal_covers,
  `BUFM.PositiveBG.torsion_from_separate_finite_realizations,
  `BUFM.PositiveBG.torsion_from_polarized_isomorphisms,
  `BUFM.PositiveBG.torsion_from_unit_trace_descent,
  `BUFM.PositiveBG.torsion_from_rational_period_invariants,
  `BUFM.PositiveBG.torsion_from_independent_local_reciprocity,
  `BUFM.PositiveBG.torsion_from_three_common_objects,
  `BUFM.PositiveBG.torsion_from_four_common_objects,
  `BUFM.PositiveBG.torsion_from_the_witt_deformation_corollary,
  `BUFM.PositiveBG.torsion_from_the_crystalline_line_and_its_two_graded_comparisons,
  `BUFM.PositiveBG.torsion_from_the_published_monodromy_of_the_odd_character_space,
  `BUFM.PositiveBG.torsion_from_one_partition_of_the_discrete_transfer,
  `BUFM.PositiveBG.torsion_from_the_highest_weights_of_the_compact_factors,
  `BUFM.PositiveBG.torsion_from_automorphic_classes_at_trivial_infinity,
  `BUFM.PositiveBG.torsion_from_kummer_separation_on_the_punctured_disc,
  `BUFM.PositiveBG.torsion_from_both_pencils_with_finite_coefficients,
  `BUFM.PositiveBG.torsion_from_finite_monodromy_of_the_odd_pencil,
  `BUFM.PositiveBG.torsion_from_paths_between_the_geometric_fibre_functors,
  `BUFM.PositiveBG.torsion_from_weak_admissibility_of_the_full_fermat_crystal,
  `BUFM.PositiveBG.torsion_from_the_sum_of_the_split_weil_deligne_parameters,
  `BUFM.PositiveBG.torsion_from_ordinary_lifting_at_the_comparison_valuation,
  `BUFM.PositiveBG.torsion_from_crystallinity_of_the_underlying_rational_representation,
  `BUFM.PositiveBG.torsion_from_geometric_integrality_over_every_finite_extension,
  `BUFM.PositiveBG.torsion_from_the_tame_lifting_theorem_for_characters_of_local_units,
  `BUFM.PositiveBG.torsion_from_one_representing_ring_for_each_tame_lifting_problem,
  `BUFM.PositiveBG.torsion_from_the_standard_models_of_the_transvection_groups,
  `BUFM.PositiveBG.torsion_from_the_actual_torsion_of_the_curve_of_conductor_thirty_seven,
  `BUFM.PositiveBG.torsion_from_the_divisible_trace_module_in_compact_duality,
  `BUFM.PositiveBG.torsion_from_affine_approximation_over_the_actual_completions,
  `BUFM.PositiveBG.torsion_from_soluble_prescription_at_the_actual_completions,
  `BUFM.PositiveBG.torsion_from_the_tame_exact_sequence_over_finite_local_extensions,
  `BUFM.PositiveBG.torsion_from_infinitely_many_primes_in_finite_galois_extensions,
  `BUFM.PositiveBG.torsion_from_finite_normal_covers_at_infinity,
  `BUFM.PositiveBG.torsion_from_two_local_bounds_on_the_betti_character_space,
  `BUFM.PositiveBG.torsion_from_finite_coefficient_comparison_at_the_fermat_fibre,
  `BUFM.PositiveBG.torsion_from_the_two_local_moduli_problems,
  `BUFM.PositiveBG.torsion_from_natural_fixed_residue_lifts,
  `BUFM.PositiveBG.torsion_from_the_weil_blocks,
  `BUFM.PositiveBG.torsion_from_labelled_invariant_tensors,
  `BUFM.PositiveBG.torsion_from_one_tame_coordinate,
  `BUFM.PositiveBG.torsion_from_the_comparison_over_the_local_field,
  `BUFM.PositiveBG.torsion_from_rational_unramified_descent,
  `BUFM.PositiveBG.torsion_from_the_computed_monodromy_operator,
  `BUFM.PositiveBG.torsion_from_semisimplified_local_compatibility,
  `BUFM.PositiveBG.torsion_from_ordinarity_on_an_open_subgroup,
  `BUFM.PositiveBG.application_from_the_two_comparisons,
  `BUFM.PositiveBG.torsion_from_the_lifted_circles_of_the_real_pencil,
  `BUFM.PositiveBG.torsion_from_symmetric_forms_at_the_real_places,
  `BUFM.PositiveBG.torsion_from_the_polarizing_forms_over_the_cm_field,
  `BUFM.PositiveBG.torsion_from_the_order_in_the_local_presentation,
  `BUFM.PositiveBG.torsion_from_the_local_fields_at_the_tame_places,
  `BUFM.PositiveBG.torsion_from_the_crystalline_degrees_at_the_fermat_reduction,
  `BUFM.PositiveBG.torsion_from_the_original_period_degrees,
  `BUFM.PositiveBG.torsion_from_sections_with_their_cm_constants,
  `BUFM.PositiveBG.torsion_from_auxiliary_cyclic_characters,
  `BUFM.PositiveBG.torsion_from_ordinarity_on_the_spherical_class,
  `BUFM.PositiveBG.torsion_from_the_split_projections_of_induction,
  `BUFM.PositiveBG.torsion_from_the_satake_roots_of_induction,
  `BUFM.PositiveBG.torsion_from_transfer_at_one_projection,
  `BUFM.PositiveBG.torsion_from_cofinite_spherical_descent,
  `BUFM.PositiveBG.torsion_from_one_place_excluding_the_cyclic_twist,
  `BUFM.PositiveBG.torsion_from_the_sylow_constituent_bounds,
  `BUFM.PositiveBG.torsion_from_the_generating_periods_over_finite_coefficients,
  `BUFM.PositiveBG.torsion_from_the_character_form_of_local_lifting,
  `BUFM.PositiveBG.torsion_from_the_arithmetic_reciprocity_pairing,
  `BUFM.PositiveBG.torsion_from_the_computed_real_brauer_invariant,
  `BUFM.PositiveBG.torsion_from_intrinsic_local_brauer_invariants,
  `BUFM.PositiveBG.torsion_from_euler_on_the_completed_field,
  `BUFM.PositiveBG.torsion_from_normalized_euler_characteristics,
  `BUFM.PositiveBG.torsion_from_one_period_algebra_for_all_places,
  `BUFM.PositiveBG.torsion_from_the_induced_satake_classes,
  `BUFM.PositiveBG.torsion_from_power_traces_of_cyclic_induction,
  `BUFM.PositiveBG.torsion_from_the_semisimple_local_classes,
  `BUFM.PositiveBG.torsion_from_one_local_correspondence,
  `BUFM.PositiveBG.torsion_from_one_parameter_at_a_split_prime,
  `BUFM.PositiveBG.torsion_from_the_list_of_norm_twists,
  `BUFM.PositiveBG.torsion_from_the_definite_and_cuspidal_spectra,
  `BUFM.PositiveBG.torsion_from_sen_lines_and_finite_orbits,
  `BUFM.PositiveBG.torsion_from_minuscule_hecke_operators,
  `BUFM.PositiveBG.torsion_from_iwahori_fixed_vectors,
  `BUFM.PositiveBG.torsion_from_prescribed_completions,
  `BUFM.PositiveBG.torsion_from_prime_images_of_the_pencil,
  `BUFM.PositiveBG.torsion_from_one_character_vector,
  `BUFM.PositiveBG.torsion_from_potential_automorphy_in_the_fixed_closure,
  `BUFM.PositiveBG.torsion_from_ordinary_galois_isomorphism,
  `BUFM.PositiveBG.torsion_from_individual_line_periods,
  `BUFM.PositiveBG.torsion_from_labelled_hodge_tate_periods,
  `BUFM.PositiveBG.torsion_from_semistable_period_bases,
  `BUFM.PositiveBG.torsion_from_finite_type_dimensions,
  `BUFM.PositiveBG.torsion_from_closed_point_dimensions,
  `BUFM.PositiveBG.torsion_from_top_local_cohomology,
  `BUFM.PositiveBG.torsion_from_rational_local_generators,
  `BUFM.PositiveBG.torsion_from_symplectic_quotient,
  `BUFM.PositiveBG.torsion_from_puncture_comparisons,
  `BUFM.PositiveBG.torsion_from_minimal_levi,
  `BUFM.PositiveBG.torsion_from_individual_spectral_labels,
  `BUFM.PositiveBG.torsion_from_one_crystalline_ring,
  `BUFM.PositiveBG.torsion_from_finite_attachments,
  `BUFM.PositiveBG.torsion_from_rational_inertia,
  `BUFM.PositiveBG.torsion_from_finite_period_functors,
  `BUFM.PositiveBG.torsion_from_local_prescriptions,
  `BUFM.PositiveBG.torsion_from_finite_coefficients,
  `BUFM.PositiveBG.torsion_from_crystal_comparison,
  `BUFM.PositiveBG.torsion_from_weil_characters,
  `BUFM.PositiveBG.torsion_from_spherical_polynomial,
  `BUFM.PositiveBG.torsion_from_cm_isomorphism,
  `BUFM.PositiveBG.torsion_from_residual_pair,
  `BUFM.PositiveBG.torsion_from_ordinary_attachment,
  `BUFM.PositiveBG.torsion_from_raw_periods,
  `BUFM.PositiveBG.torsion_from_filtered_lines,
  `BUFM.PositiveBG.torsion_from_geometric_units,
  `BUFM.PositiveBG.torsion_from_weil_traces,
  `BUFM.PositiveBG.torsion_from_upper_types,
  `BUFM.PositiveBG.torsion_from_principal_support,
  `BUFM.PositiveBG.torsion_from_local_support,
  `BUFM.PositiveBG.torsion_from_trace_independence,
  `BUFM.PositiveBG.torsion_from_etale_fibres,
  `BUFM.PositiveBG.torsion_from_katz_at_fibre,
  `BUFM.PositiveBG.torsion_from_fermat_ranks,
  `BUFM.PositiveBG.torsion_from_upper_lines,
  `BUFM.PositiveBG.torsion_from_weil_blocks,
  `BUFM.PositiveBG.torsion_from_shifted_cone,
  `BUFM.PositiveBG.torsion_from_spanning_spectrum,
  `BUFM.PositiveBG.torsion_from_single_occurrence,
  `BUFM.PositiveBG.torsion_from_transferred_models,
  `BUFM.PositiveBG.torsion_from_normalized_induction,
  `BUFM.PositiveBG.torsion_from_matrix_parabolics,
  `BUFM.PositiveBG.torsion_from_inducing_tensor,
  `BUFM.PositiveBG.torsion_from_parabolic_subquotients,
  `BUFM.PositiveBG.torsion_from_cuspidal_strings,
  `BUFM.PositiveBG.torsion_from_unmarked_spectrum,
  `BUFM.PositiveBG.torsion_from_reference_class_number,
  `BUFM.PositiveBG.torsion_from_one_split_place,
  `BUFM.PositiveBG.torsion_from_tate_from_reciprocity,
  `BUFM.PositiveBG.torsion_from_unordered_comparison,
  `BUFM.PositiveBG.torsion_from_prime_field_periods,
  `BUFM.PositiveBG.torsion_from_rational_dyadic,
  `BUFM.PositiveBG.torsion_from_individual_real_primes,
  `BUFM.PositiveBG.torsion_from_artin_characters,
  `BUFM.PositiveBG.torsion_from_norm_on_completions,
  `BUFM.PositiveBG.torsion_from_completed_symbols,
  `BUFM.PositiveBG.torsion_from_full_tame,
  `BUFM.PositiveBG.torsion_from_local_groups,
  `BUFM.PositiveBG.torsion_from_local_weil_characters,
  `BUFM.PositiveBG.torsion_from_integral_stalks,
  `BUFM.PositiveBG.torsion_from_finite_ramification,
  `BUFM.PositiveBG.torsion_from_compact_duality,
  `BUFM.PositiveBG.torsion_from_split_attachment,
  `BUFM.PositiveBG.torsion_from_ordinary_pair,
  `BUFM.PositiveBG.torsion_from_projective_pencil,
  `BUFM.PositiveBG.torsion_from_integral_monodromy,
  `BUFM.PositiveBG.torsion_from_square_free_level,
  `BUFM.PositiveBG.torsion_from_complex_fermat,
  `BUFM.PositiveBG.torsion_from_real_fermat,
  `BUFM.PositiveBG.torsion_from_betti_dimension,
  `BUFM.PositiveBG.torsion_from_betti_pencil,
  `BUFM.PositiveBG.torsion_from_inertial_weights,
  `BUFM.PositiveBG.torsion_from_period_polynomials,
  `BUFM.PositiveBG.torsion_from_one_frobenius,
  `BUFM.PositiveBG.torsion_from_tame_coordinate,
  `BUFM.PositiveBG.torsion_from_explicit_polarization,
  `BUFM.PositiveBG.torsion_from_unitary_induction,
  `BUFM.PositiveBG.torsion_from_relative_induction,
  `BUFM.PositiveBG.torsion_from_induction_shift,
  `BUFM.PositiveBG.torsion_from_trivial_character,
  `BUFM.PositiveBG.torsion_from_unshifted_lift,
  `BUFM.PositiveBG.torsion_from_character_uniqueness,
  `BUFM.PositiveBG.torsion_from_complex_characters,
  `BUFM.PositiveBG.torsion_from_raw_parameters,
  `BUFM.PositiveBG.torsion_from_direct_reciprocity,
  `BUFM.PositiveBG.torsion_from_cm_reciprocity,
  `BUFM.PositiveBG.torsion_from_pencil_places,
  `BUFM.PositiveBG.torsion_from_untwisted_pencil,
  `BUFM.PositiveBG.torsion_from_norm_on_inertia,
  `BUFM.PositiveBG.torsion_from_rational_rays,
  `BUFM.PositiveBG.torsion_from_artin_symbols,
  `BUFM.PositiveBG.torsion_from_exact_periods,
  `BUFM.PositiveBG.torsion_from_period_filtration,
  `BUFM.PositiveBG.torsion_from_single_period_component,
  `BUFM.PositiveBG.torsion_from_local_identification,
  `BUFM.PositiveBG.torsion_from_inertia_periods,
  `BUFM.PositiveBG.torsion_from_hypergeometric,
  `BUFM.PositiveBG.torsion_from_graded_cohomology,
  `BUFM.PositiveBG.torsion_from_split_classification,
  `BUFM.PositiveBG.torsion_from_local_segments,
  `BUFM.PositiveBG.torsion_from_discrete_classification,
  `BUFM.PositiveBG.torsion_from_strong_transfer,
  `BUFM.PositiveBG.torsion_from_parabolic_expansion,
  `BUFM.PositiveBG.torsion_from_complex_expansion,
  `BUFM.PositiveBG.torsion_from_discrete_expansion,
  `BUFM.PositiveBG.torsion_from_untwisted_factors,
  `BUFM.PositiveBG.torsion_from_polarized_attachment,
  `BUFM.PositiveBG.torsion_from_hodge_multiplicities,
  `BUFM.PositiveBG.torsion_from_upper_weil,
  `BUFM.PositiveBG.torsion_from_primitive_characters,
  `BUFM.PositiveBG.torsion_from_split_idele_coordinates,
  `BUFM.PositiveBG.torsion_from_individual_places,
  `BUFM.PositiveBG.torsion_from_local_character_lines,
  `BUFM.PositiveBG.torsion_from_quadratic_reciprocity,
  `BUFM.PositiveBG.torsion_from_canonical_ideles,
  `BUFM.PositiveBG.torsion_from_real_moduli,
  `BUFM.PositiveBG.torsion_from_cm_modulus,
  `BUFM.PositiveBG.torsion_from_ordinary_classes,
  `BUFM.PositiveBG.torsion_from_separate_comparisons,
  `BUFM.PositiveBG.torsion_from_one_attachment,
  `BUFM.PositiveBG.torsion_from_potential_cm,
  `BUFM.PositiveBG.torsion_from_global_reciprocity,
  `BUFM.PositiveBG.torsion_from_local_norm,
  `BUFM.PositiveBG.torsion_from_arithmetic_duality,
  `BUFM.PositiveBG.torsion_from_cyclotomy_by_density,
  `BUFM.PositiveBG.torsion_from_split_coordinates,
  `BUFM.PositiveBG.torsion_from_field_symbols,
  `BUFM.PositiveBG.torsion_from_completed_units,
  `BUFM.PositiveBG.torsion_from_crystalline_ordinary,
  `BUFM.PositiveBG.torsion_from_geometric_lemma,
  `BUFM.PositiveBG.torsion_from_graded_ordinarity,
  `BUFM.PositiveBG.torsion_from_rational_crystalline,
  `BUFM.PositiveBG.torsion_from_open_approximation,
  `BUFM.PositiveBG.torsion_from_local_tate,
  `BUFM.PositiveBG.torsion_from_regular_classes,
  `BUFM.PositiveBG.torsion_from_weil_on_classes,
  `BUFM.PositiveBG.torsion_from_geometric_artin,
  `BUFM.PositiveBG.torsion_from_artin_map,
  `BUFM.PositiveBG.torsion_from_idelic_characters,
  `BUFM.PositiveBG.torsion_from_local_characters,
  `BUFM.PositiveBG.torsion_from_field_induction,
  `BUFM.PositiveBG.torsion_from_prime_lift,
  `BUFM.PositiveBG.torsion_from_class_tower,
  `BUFM.PositiveBG.torsion_from_common_classes,
  `BUFM.PositiveBG.torsion_from_ambient_periods,
  `BUFM.PositiveBG.torsion_from_weak_cyclic,
  `BUFM.PositiveBG.torsion_from_punctured_base,
  `BUFM.PositiveBG.torsion_from_normality,
  `BUFM.PositiveBG.torsion_from_ordered_height,
  `BUFM.PositiveBG.torsion_from_regular_drops,
  `BUFM.PositiveBG.torsion_from_flat_cuts,
  `BUFM.PositiveBG.torsion_from_cm_good_places,
  `BUFM.PositiveBG.torsion_from_ordinary_theorems,
  `BUFM.PositiveBG.torsion_from_good_trace_lift,
  `BUFM.PositiveBG.torsion_from_cuspidal_classes,
  `BUFM.PositiveBG.torsion_from_adic_products,
  `BUFM.PositiveBG.torsion_from_flag_atlas,
  `BUFM.PositiveBG.torsion_from_idelic_factors,
  `BUFM.PositiveBG.torsion_from_real_correspondences,
  `BUFM.PositiveBG.torsion_from_equivariant_fibres,
  `BUFM.PositiveBG.torsion_from_integral_stalk,
  `BUFM.PositiveBG.torsion_from_common_realizations,
  `BUFM.PositiveBG.torsion_from_normalized_components,
  `BUFM.PositiveBG.torsion_from_complex_induction,
  `BUFM.PositiveBG.torsion_from_good_polynomials,
  `BUFM.PositiveBG.torsion_from_satake_systems,
  `BUFM.PositiveBG.torsion_from_packet_realization,
  `BUFM.PositiveBG.torsion_from_classical_inputs,
  `BUFM.PositiveBG.torsion_from_finite_reciprocity,
  `BUFM.PositiveBG.torsion_from_residual_companion,
  `BUFM.PositiveBG.torsion_from_ordinary_forms,
  `BUFM.PositiveBG.torsion_from_complex_forms,
  `BUFM.PositiveBG.torsion_from_pencil,
  `BUFM.PositiveBG.torsion_from_smooth_sections,
  `BUFM.PositiveBG.torsion_from_periods,
  `BUFM.PositiveBG.torsion_from_graded,
  `BUFM.PositiveBG.torsion_from_middle,
  `BUFM.PositiveBG.torsion_from_regularity,
  `BUFM.PositiveBG.torsion_from_bounds,
  `BUFM.PositiveBG.torsion_from_criteria,
  `BUFM.PositiveBG.torsion_from_factor_inputs,
  `BUFM.PositiveBG.torsion_from_local_inputs,
  `BUFM.PositiveBG.torsion_from_projectors,
  `BUFM.PositiveBG.torsion_from_individual,
  `BUFM.PositiveBG.torsion_from_spectral,
  `BUFM.PositiveBG.torsion_from_constituents,
  `BUFM.PositiveBG.torsion_from_cuspidal_places,
  `BUFM.PositiveBG.torsion_from_comparisons,
  `BUFM.PositiveBG.torsion_from_definite,
  `BUFM.PositiveBG.torsion_from_restricted_product,
  `BUFM.PositiveBG.torsion_from_hyperspecial,
  `BUFM.PositiveBG.torsion_from_local_global,
  `BUFM.PositiveBG.torsion_from_torsion_index,
  `BUFM.PositiveBG.torsion_from_local_relator,
  `BUFM.PositiveBG.torsion_from_filtered_parameters,
  `BUFM.PositiveBG.torsion_from_cyclic_induction,
  `BUFM.PositiveBG.torsion_from_packets,
  `BUFM.PositiveBG.torsion_from_integral_families,
  `BUFM.PositiveBG.torsion_from_actions,
  `BUFM.PositiveBG.torsion_from_catalogue,
  `BUFM.PositiveBG.torsion_from_pencils,
  `BUFM.PositiveBG.torsion_from_systems,
  `BUFM.PositiveBG.torsion_from_matrices,
  `BUFM.PositiveBG.torsion_of_construction,
  `BUFM.PositiveBG.torsion_from_specializations,
  `BUFM.PositiveBG.torsion_of_centered,
  `BUFM.PositiveBG.torsion_of_systems,
  `BUFM.PositiveBG.torsion_of_points,
  `BUFM.PositiveBG.torsion_of_cm,
  `BUFM.PositiveBG.torsion_of_launch,
  `BUFM.PositiveBG.of_isolator,
  `BUFM.PositiveBG.of_generic,
  `BUFM.PositiveBG.of_least]

def Q := mkFVar ⟨`__Q⟩
def K := mkFVar ⟨`__K⟩

def tail (t p : Expr) : Expr :=
  match t with
  | .forallE n d b bi => .forallE n d (tail b p) bi
  | _ => p

def statement (a b : Expr) : Expr :=
  let ka := (tail b Q).abstract #[Q]
  let body := (tail a Q).abstract #[Q,K]
  mkForall `Q .default (mkSort .zero) (mkForall `supply .default ka body)

def bindProof (b v : Expr) : Expr :=
  let ka := (tail b Q).abstract #[Q]
  mkLambda `Q .default (mkSort .zero)
    (mkLambda `supply .default ka (v.abstract #[Q,K]))

def transform (t : Expr) (dst : Name) : Expr :=
  let e := t.replace fun x =>
    if x.isAppOfArity `BUFM.PositiveBG.Boston.quotient_torsion 1 then
      some x.appArg! else none
  e.replace fun x =>
    if x.isConstOf dst then some K
    else if x.isConstOf `BUFM.PositiveBG.Boston.Inertial ||
         x.isConstOf `BUFM.PositiveBG.Torsion then some Q
    else none

def fresh (s : String) (i : Nat) : Name := Name.str `BUFM.StageTransfer (s ++ toString i)

def makeUniform (ci : TheoremVal) : TheoremVal :=
  let ls := ci.levelParams.map (fun _ => Level.param `u)
  { ci with
    levelParams := [`u]
    type := ci.type.instantiateLevelParams ci.levelParams ls
    value := ci.value.instantiateLevelParams ci.levelParams ls }

def theoremAt (e : Environment) (n : Name) : CoreM TheoremVal := do
  let some (.thmInfo ci) := e.toKernelEnv.find? n | throwError "expected theorem {n}"
  return makeUniform ci

def normalize (ci : TheoremVal) (ls : List Level) : Expr :=
  ci.type.instantiateLevelParams ci.levelParams ls

def step (i : Nat) (a b : TheoremVal) : TheoremVal :=
  let t := normalize b (a.levelParams.map Level.param)
  let v := transform a.value b.name
  { name := fresh "toNext" i, levelParams := a.levelParams,
    type := statement a.type t, value := bindProof t v }

def compose (i : Nat) (a b : TheoremVal) : TheoremVal :=
  let ls := a.levelParams.map Level.param
  let t := normalize b ls
  let u := mkApp2 (mkConst (fresh "toNext" (i-1)) ls) Q K
  let v := if i == 1 then u else mkApp2 (mkConst (fresh "fromStart" (i-1)) ls) Q u
  { name := fresh "fromStart" i, levelParams := a.levelParams,
    type := statement a.type t, value := bindProof t v }


def objectives : Array (Name × Bool) := #[
  (`BUFM.Incidence.LocalDimensions, true),
  (`BUFM.Geometry.DepthCriteria, true),
  (`BUFM.Series.CommutativeAlgebra, true),
  (`BUFM.Patch.RestrictedBurnside, true),
  (`BUFM.PositiveBG.SinglePlace.Spectra, false),
  (`BUFM.PositiveBG.Arithmetic, true),
  (`BUFM.PositiveBG.Crystalline.Rational.PeriodRings, false),
  (`BUFM.PositiveBG.PlaceRing.DirectArtin.LocalSymbols, false),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar.Spectra, false),
  (`BUFM.PositiveBG.PlaceRing.ReciprocitySystem, false),
  (`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue, false),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.Models, false),
  (`BUFM.SingleBlock.BorelLaws, true),
  (`BUFM.PositiveBG.Completions.SolubleCompletions, true),
  (`BUFM.PositiveBG.ArtinInputs, true),
  (`BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.AllPoints, true),
  (`BUFM.PositiveBG.Crystalline.RationalTheory, false),
  (`BUFM.PositiveBG.Completions.SolubleLaws, true),
  (`BUFM.PositiveBG.SinglePlace.InitialSource, false),
  (`BUFM.PositiveBG.Published.CuspidalData, false),
  (`BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Shared.Family, false),
  (`BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.RationalSen.tensorCriterion, true),
  (`BUFM.Dwork.Binary.Elliptic.Curve.Serre, true),
  (`BUFM.Dwork.Transvections.Alternatives.Published, true),
  (`BUFM.PositiveBG.SinglePlace.LargeResidual.WithMaximum, true),
  (`BUFM.PositiveBG.Specialization.CompletedPoints.Prescribed, true),
  (`BUFM.PositiveBG.Published.ClassNumbers, true),
  (`BUFM.PositiveBG.PlaceRing.ComplexOrder, true),
  (`BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.AffineSites, true),
  (`BUFM.PositiveBG.Published.CochainArithmetic, true),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.SatakeChoice.System, false),
  (`BUFM.PositiveBG.Published.PerPlaceArithmetic, true),
  (`BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Rings, false),
  (`BUFM.Reduction.RationalInertia, true),
  (`BUFM.PositiveBG.Specialization.Approximation, true),
  (`BUFM.PositiveBG.PlaceRing.DirectArtin.Family, false),
  (`BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.senRational, true),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Catalogue, false),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalTheorems, true),
  (`BUFM.Dwork.Binary.LargeEllipticImages, true),
  (`BUFM.Dwork.TransvectionLaws, true),
  (`BUFM.PositiveBG.SinglePlace.Induction.ReciprocityLaws, true),
  (`BUFM.PositiveBG.SinglePlace.Induction.EmbeddedPrimes, true),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.Intrinsic, false),
  (`BUFM.PositiveBG.DualityInputs, true),
  (`BUFM.PositiveBG.SinglePlace.Induction.CMNorm.QuadraticReciprocity, true),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.Intrinsic.TameChoices, false),
  (`BUFM.Dwork.Binary.Elliptic.BoundedIndex, true),
  (`BUFM.Dwork.Transvections.Classification, true),
  (`BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.LocalTate, true),
  (`BUFM.PositiveBG.SinglePlace.RayAvatar.ClassFieldTheorem, true),
  (`BUFM.PositiveBG.SinglePlace.LargeResidual.LargePrimeTheorem, true),
  (`BUFM.PositiveBG.Specialization.MoretBailly, true),
  (`BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial.Tate, true),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.SplitPair.DefiniteLabels, false),
  (`BUFM.PositiveBG.Crystalline.Rational.Models, false),
  (`BUFM.PositiveBG.Specialization.CompletedPoints.Theorem, true),
  (`BUFM.PositiveBG.Published.IndependentArithmetic, true),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.SplitPair.WeightedLabels, false),
  (`BUFM.PositiveBG.Crystalline.Rational.OverUnramified.Constants.System, false),
  (`BUFM.PositiveBG.AtCoefficient.LocalLaws, true),
  (`BUFM.PositiveBG.ClassicalInputs, true),
  (`BUFM.Incidence.FlagFamily.FlagSpace.Affine.Projectivity, true),
  (`BUFM.PositiveBG.Crystalline.Rings, false),
  (`BUFM.PositiveBG.SinglePlace.Form.Catalogue, false),
  (`BUFM.PositiveBG.SinglePlace.Hodge.TateVanishing, true),
  (`BUFM.PositiveBG.SinglePlace.RayAvatar.Reciprocity, true),
  (`BUFM.PositiveBG.RealCohomology.OrdinaryFamilies, true),
  (`BUFM.PositiveBG.GenericLaws, true),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.Correspondence, false),
  (`BUFM.PositiveBG.SinglePlace.Induction.Specializations, true),
  (`BUFM.PositiveBG.Published.DiscreteCusps, false)]

def columns (t : Expr) : Array (Name × Expr) :=
  match t with
  | .forallE n d b _ => #[(n,d)] ++ columns b
  | _ => #[]


def route (n : Name) : Name × Name × Bool :=
  match n with
  | `BUFM.Incidence.LocalDimensions =>
    (`BUFM.StageTransfer.dimension, `BUFM.PositiveBG.Arithmetic, false)
  | `BUFM.Geometry.DepthCriteria =>
    (`BUFM.StageTransfer.depth, `BUFM.PositiveBG.Arithmetic, false)
  | `BUFM.Series.CommutativeAlgebra =>
    (`BUFM.StageTransfer.series, `BUFM.PositiveBG.Arithmetic, false)
  | `BUFM.Patch.RestrictedBurnside =>
    (`BUFM.StageTransfer.powers, `BUFM.PositiveBG.Arithmetic, false)
  | `BUFM.SingleBlock.BorelLaws =>
    (`BUFM.StageTransfer.borel, `BUFM.PositiveBG.Arithmetic, false)
  | `BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.Models =>
    (`BUFM.StageTransfer.models, `BUFM.PositiveBG.Published.DiscreteCusps, true)
  | `BUFM.PositiveBG.SinglePlace.InitialSource =>
    (`BUFM.StageTransfer.source, `BUFM.PositiveBG.SinglePlace.Spectra, false)
  | `BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalTheorems =>
    (`BUFM.StageTransfer.induction, `BUFM.PositiveBG.Published.DiscreteCusps, true)
  | `BUFM.PositiveBG.SinglePlace.Induction.EmbeddedPrimes =>
    (`BUFM.StageTransfer.embedded, .anonymous, false)
  | `BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.Correspondence =>
    (`BUFM.StageTransfer.correspondence, `BUFM.PositiveBG.Published.DiscreteCusps, true)
  | `BUFM.PositiveBG.SinglePlace.Induction.Specializations =>
    (`BUFM.StageTransfer.prescribe, `BUFM.PositiveBG.SinglePlace.Induction.ReciprocityLaws, false)
  | n => (.anonymous,n,false)

def wrap (t x : Expr) : Expr :=
  match t with
  | .forallE n d b bi => .lam n d (wrap b x) bi
  | _ => x

def specialized (e : Environment) (n : Name) : CoreM (Expr × Expr) := do
  let some c := e.toKernelEnv.find? n | throwError "unknown constant {n}"
  let ls := c.levelParams.map fun _ => Level.param `u
  return (mkConst n ls,c.type.instantiateLevelParams c.levelParams ls)

def derive (e : Environment) (contexts : Array TheoremVal)
    (j : Nat) (n : Name) (isProof : Bool) : CoreM (TheoremVal × Nat) := do
  let (elem,sort) ← specialized e n
  unless sort.isSort && (sort.isProp == isProof) do throwError "incorrect kind {n}"
  let level := sort.sortLevel!
  let target := if isProof then elem else mkApp (mkConst `Nonempty [level]) elem
  let (helper,dep,needL) := route n
  let some idx := contexts.findIdx? (fun ci =>
      dep.isAnonymous || (columns ci.type).any fun (_,t) => t.isConstOf dep) |
    throwError "missing input for {n}"
  let ctx := contexts[idx]!
  let cols := columns ctx.type
  let arg := mkBVar (cols.size - 1 - cols.findIdx fun (_,t) => t.isConstOf dep)
  let mut v := arg
  if helper.isAnonymous then
    if !isProof then v := mkApp2 (mkConst `Nonempty.intro [level]) elem arg
  else
    let (h,_) ← specialized e helper
    v := if dep.isAnonymous then h else mkApp h arg
    if needL then
      let some k := cols.findIdx? (fun (l,_) => l == `hL) | throwError "missing local comparison {n}"
      v := mkApp v (mkBVar (cols.size-1-k))
  let proof := wrap ctx.type v
  let term := if idx == 0 then proof else
    mkApp2 (mkConst (fresh "fromStart" idx) [Level.param `u]) target proof
  let th : TheoremVal :=
    { name := fresh "input" j, levelParams := [`u], type := tail contexts[0]!.type target,
      value := term }
  return (th,idx)

def bindings : Array (Name × Array (Nat × Nat)) := #[
  (`BUFM.Ordinary.varying_flag, #[(25,4), (26,5)]),
  (`BUFM.Primes.Marking.Ambient.Projection.TestPoint.through, #[(64,5)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.centered_with_avoidance, #[(30,8)]),
  (`BUFM.Patch.System.Traces.one_precision, #[(26,6)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.Identified.Compatible.integral_nilpotence, #[(14,8)]),
  (`BUFM.PositiveBG.SameSpectrum.keep_all_comparisons, #[(5,8)]),
  (`BUFM.PositiveBG.SinglePlace.absolute_on_kernel, #[(15,8)]),
  (`BUFM.PositiveBG.Completions.SolubleCompletions.simultaneous, #[(7,16), (8,17), (9,8)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Operators.Galois.full_from_lattice, #[(21,8)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.StartAt.on_class, #[(29,8)]),
  (`BUFM.TameGeometry.JordanLabel.labelled_components_at_every_extension, #[(20,5), (21,3)]),
  (`BUFM.PositiveBG.Specialization.AtInfinity.blocks, #[(16,8)]),
  (`BUFM.PositiveBG.Completions.SolubleLaws.simultaneous, #[(7,20), (8,8)]),
  (`BUFM.PositiveBG.SinglePlace.hit_cyclotomic_coset, #[(14,8)]),
  (`BUFM.PositiveBG.SinglePlace.hit_lattice, #[(14,8)]),
  (`BUFM.SingleBlock.common_block_flag, #[(14,15)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.common_precision, #[(37,8)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.prescribed_start, #[(32,8)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.dyadic_prescribed, #[(26,8)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.odd_prescribed, #[(23,8)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.SmoothStart.with_cosets, #[(29,8)]),
  (`BUFM.PositiveBG.SameSpectrum.both_initial_cusps_with_full_polarization, #[(9,24), (13,25), (14,26), (17,27), (20,28)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_cusps_with_the_smooth_steinberg_twists, #[(9,24), (13,25), (14,26), (17,27), (20,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_colmez_fontaine, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_cyclic_descent_before_the_norm_character, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_inert_subquotients_on_one_spectrum, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_one_forward_local_correspondence, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_one_reciprocity, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_ordinary_on_open_units, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_boundary_on_the_original_pencil, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_crystalline_solution_map, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_fixed_parabolics_and_the_discrete_twist_formula, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_local_picard_lefschetz_formula, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_normalized_bruhat_filtration, #[(9,24), (13,25), (14,26), (17,27), (20,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_ordered_inductions, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_parameter_traces_for_the_cuspidal_blocks, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_shared_local_correspondence, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_smooth_central_character, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_two_nodal_formulas_before_projection, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_unitary_base_change, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_vanishing_cycles, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_monodromy_of_the_odd_pencil, #[(0,32), (5,0), (6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_one_reciprocity, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_the_common_pair_of_operators, #[(0,32), (5,0), (6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_the_period_rings_and_the_power_multiplier, #[(0,32), (5,0), (6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.class_starts_from_cyclic_descent_before_the_norm_character, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.class_starts_from_ordinary_on_open_units, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_crystalline_ratio_test, #[(1,34), (5,1), (9,24), (13,25), (14,26), (17,27), (20,28)]),
  (`BUFM.TameGeometry.JordanLabel.partition_comparison_from_unlabelled_components, #[(16,5), (17,3)]),
  (`BUFM.PositiveBG.class_starts_from_cyclic_descent_by_places, #[(1,34), (5,1), (9,24), (13,25), (14,26), (17,27), (20,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_filtered_fundamental_sequence, #[(1,34), (5,1), (9,24), (13,25), (14,26), (17,27), (20,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_discrete_flag_quotient, #[(1,34), (5,1), (9,24), (13,25), (14,26), (17,27), (20,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_rational_fermat_fibres, #[(1,34), (5,1), (9,24), (13,25), (14,26), (17,27), (20,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_separate_local_comparisons, #[(1,34), (5,1), (9,24), (13,25), (14,26), (17,27), (20,28)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.odd_with_blocks, #[(14,8), (17,37)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.closed_commutators, #[(3,17)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.closed_test, #[(3,17)]),
  (`BUFM.PositiveBG.attachments_of_residues, #[(5,39)]),
  (`BUFM.Series.change_ring, #[(11,5)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Common.FromGood.from_cm_to_cm, #[(37,8), (39,17)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Common.FromGood.from_real_to_cm, #[(32,8), (34,17)]),
  (`BUFM.SectionNine.finite_stable_fibre, #[(80,5)]),
  (`BUFM.Primes.Catalogue.FullSpace.Realization.normalized_roots, #[(26,4), (27,5)]),
  (`BUFM.Primes.Catalogue.FullSpace.Slice.triangular_roots, #[(24,4), (25,5)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.discrete_twist, #[(6,17)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.dyadic_supply, #[(74,8)]),
  (`BUFM.Series.minimize_presentation, #[(14,5)]),
  (`BUFM.SingleBlock.single_block_extension, #[(16,15)]),
  (`BUFM.SingleBlock.single_monodromy_cosets, #[(17,15)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.DyadicTraceFibre.initial, #[(21,8)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.dyadic_initial, #[(74,8)]),
  (`BUFM.PositiveBG.class_starts_from_the_shared_polarized_initial_data, #[(9,24), (13,25), (14,26), (17,27), (20,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_crystalline_solution_map, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_parameter_traces_for_the_cuspidal_blocks, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_fixed_parabolics_and_the_discrete_twist_formula, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.Identified.unipotent_for_packet, #[(22,8)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_local_components, #[(0,47), (10,48), (16,50), (17,51), (18,52), (19,53), (25,54), (30,55)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_period_comparisons, #[(15,50), (16,51), (17,56), (20,54), (25,55)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_the_two_pencils, #[(13,39), (14,30), (17,50), (18,51), (21,27), (24,59)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_independent_symbols, #[(0,60), (5,0), (6,29), (10,39), (11,30), (15,25), (16,26), (19,27), (22,28)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_normalized_symbols, #[(12,39), (13,30), (16,25), (17,26), (20,27), (23,28)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_the_comparisons, #[(12,39), (13,30), (16,50), (17,51), (20,27), (23,59)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_the_intrinsic_cuspidal_data, #[(0,32), (5,0), (6,29), (10,39), (11,30), (15,25), (16,26), (17,18), (20,27), (23,28)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_the_label_comparison, #[(7,29), (12,39), (13,30), (17,25), (18,26), (21,27), (24,28)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_the_reference_class_number, #[(12,39), (13,30), (16,25), (17,26), (20,27), (23,28)]),
  (`BUFM.Series.transported_equations, #[(11,5)]),
  (`BUFM.Incidence.CompletedChart.normal_generization, #[(11,3)]),
  (`BUFM.Incidence.normal_on_spanning, #[(11,3)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.after_tower, #[(69,8)]),
  (`BUFM.Patch.System.Traces.two_limits, #[(28,6)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsOnConstants.iff, #[(1,39)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Prescriptions.quantified, #[(36,8), (37,20)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.dyadic_at_all_places, #[(74,8)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.Identified.integral_at_clean, #[(14,8)]),
  (`BUFM.PositiveBG.SinglePlace.for_twisted_model, #[(9,8)]),
  (`BUFM.PositiveBG.SinglePlace.regular_after_twisting, #[(17,8)]),
  (`BUFM.PositiveBG.Specialization.RegularAt.blocks, #[(19,8)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.LocalData.cuspidal, #[(58,8)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.flags, #[(57,8), (62,63)]),
  (`BUFM.SingleBlock.open_kernel_cosets, #[(20,15)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.from_marked_geometry, #[(44,8), (67,37)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.from_marked_section, #[(44,8), (64,37)]),
  (`BUFM.PositiveBG.Completions.Outcome.residue_congruence, #[(18,8)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.SatakeChoice.independence_of_isobaric_uniqueness, #[(2,2)]),
  (`BUFM.PositiveBG.SinglePlace.OrdinaryFibre.at_every_place, #[(23,8)]),
  (`BUFM.Primes.Marking.Ambient.Projection.every_label, #[(44,5)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.tower_from_initial_points, #[(33,8), (34,20)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.simultaneous, #[(75,8)]),
  (`BUFM.SectionTen.involutive_dimension_bound, #[(81,5)]),
  (`BUFM.Polar.Presentation.stable_presentation, #[(50,5)]),
  (`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.centerSum.transported, #[(7,17)]),
  (`BUFM.PositiveBG.SinglePlace.SymplecticConstruction.specialize_blocks, #[(17,8), (18,37)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.global_character, #[(6,17)]),
  (`BUFM.PositiveBG.SinglePlace.GoodTraces.every_block, #[(20,8)]),
  (`BUFM.PositiveBG.initial_from_normalized_components, #[(0,64), (1,65), (10,50), (11,51), (12,68), (15,69), (23,44), (24,70), (25,37)]),
  (`BUFM.PositiveBG.class_starts_from_one_reciprocity, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_normalized_bruhat_filtration, #[(9,24), (13,25), (14,26), (17,27), (20,28)]),
  (`BUFM.PositiveBG.class_starts_from_compact_first_duality_over_prime_power_rings, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.class_starts_from_transfer_once_per_scalar_class, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_integral_lattice_class_number_theorem, #[(9,24), (13,25), (14,26), (17,27), (20,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_geometric_fibre_functor_on_the_open_line, #[(6,29), (10,24), (14,25), (15,26), (18,27), (21,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_common_cuspidal_realization, #[(9,24), (13,25), (14,26), (17,27), (20,28)]),
  (`BUFM.PositiveBG.class_starts_from_reference_periods_at_the_coefficient_places, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.attached_cusp, #[(39,8)]),
  (`BUFM.PositiveBG.class_starts_from_a_single_frobenius_lift_for_the_period_traces, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_twists_of_the_discrete_parameters, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_ordered_inductions, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.class_starts_from_the_boundary_on_the_original_pencil, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.initial_from_one_reciprocity, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.counterexample_on_a_disc, #[(3,71)]),
  (`BUFM.PositiveBG.disc_of_failure, #[(0,71)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.artin_kernel, #[(5,17)]),
  (`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.away_from_cusps, #[(8,17)]),
  (`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.period_from_cusps, #[(8,17)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.local_character, #[(6,17)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.Families.marked, #[(22,8), (30,42), (31,43), (32,37)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.start_at, #[(33,8)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.old_from_packet, #[(59,8)]),
  (`BUFM.Series.presentation_from_counts, #[(8,5)]),
  (`BUFM.Polar.Presentation.exact_presentation, #[(50,5)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Prescriptions.field_and_cusp, #[(46,8), (47,20)]),
  (`BUFM.Series.relative_inverse, #[(10,5)]),
  (`BUFM.Polar.Presentation.presentation_before_and_after_change, #[(50,5)]),
  (`BUFM.PositiveBG.class_starts_from_unitary_base_change, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.StartAt.packet, #[(28,8)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Common.FromGood.at_place_together, #[(13,8), (17,17)]),
  (`BUFM.PositiveBG.SinglePlace.Seed.all_real_extensions, #[(10,8), (11,36), (12,44), (13,45)]),
  (`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.centerSum.read_at_ranks, #[(9,17)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Prescriptions.quantified_clean, #[(36,8), (37,20)]),
  (`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.period_of_transfer, #[(8,17)]),
  (`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.restriction_of_transfer, #[(8,17)]),
  (`BUFM.PositiveBG.SameSpectrum.original_detection, #[(1,17)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.forward_steinberg, #[(6,17), (8,41)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.model_steinberg, #[(6,17)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.Identified.Compatible.integral_inertia, #[(14,8)]),
  (`BUFM.PositiveBG.class_starts_from_inert_subquotients_on_one_spectrum, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.packet_starts_from_one_reciprocity, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.PositiveBG.SameSpectrum.both_initial_cusps_with_all_comparisons, #[(9,24), (13,25), (14,26), (17,27), (20,28)]),
  (`BUFM.PositiveBG.class_starts_from_one_forward_local_correspondence, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.PositiveBG.prescribed_starts, #[(0,8)]),
  (`BUFM.PositiveBG.SinglePlace.FermatComparison.both_places, #[(34,8)]),
  (`BUFM.PositiveBG.class_starts_from_the_two_nodal_formulas_before_projection, #[(6,29), (10,24), (14,25), (15,26), (16,31), (19,27), (22,28)]),
  (`BUFM.Primes.Catalogue.FullSpace.Slice.triangular_dimension, #[(26,4), (27,5)]),
  (`BUFM.Primes.Catalogue.FullSpace.normalized_dimension, #[(26,4), (27,5)]),
  (`BUFM.PositiveBG.SinglePlace.Induction.universal_induced_witness, #[(7,36), (8,73)]),
  (`BUFM.PositiveBG.both_marked_from_one_reciprocity, #[(6,29), (10,24), (11,30), (15,25), (16,26), (17,31), (20,27), (23,28)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.through_observed_companions, #[(58,8)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Parameter.trace_after_transport, #[(6,17)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.at_the_observed_fibre, #[(62,8)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.at_the_observed_section, #[(59,8)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.match_twisted_cusp, #[(8,17)])
]


def supply (cols : Array (Name × Expr)) (code depth : Nat) : CoreM Expr := do
  let args := (Array.range cols.size).map fun i => mkBVar (cols.size+depth-1-i)
  let get (n : Name) : CoreM Expr := do
    let some i := cols.findIdx? (fun (x,_) => x == n) | throwError "missing binder {n}"
    return args[i]!
  let ls := [Level.param `u]
  if code == 0 then
    return mkApp3 (mkConst `BUFM.StageTransfer.withSymbols ls) (← get `W) (← get `hL) (← get `B)
  if code == 1 then return ← get `B
  if code == 2 then return mkApp (mkConst `BUFM.StageTransfer.frobenius ls) (← get `E₁)
  let some (_,true) := objectives[code-3]? | throwError "not a proposition at {code}"
  return mkAppN (mkConst (fresh "input" (code-2)) ls) args

partial def specialize (cols : Array (Name × Expr)) (bs : Array (Nat × Nat))
    (i depth : Nat) (t v : Expr) : CoreM (Expr × Expr) := do
  if bs.isEmpty then return (t,v)
  let .forallE n d b bi := t | throwError "missing original binder {i}"
  if bs[0]!.1 == i then
    unless !d.hasLooseBVars do throwError "open type at {i}"
    let h ← supply cols bs[0]!.2 depth
    return ← specialize cols (bs.extract 1 bs.size) (i+1) depth (b.instantiate1 h) (mkApp v h)
  let (s,w) ← specialize cols bs (i+1) (depth+1) b (mkApp (v.liftLooseBVars 0 1) (mkBVar 0))
  return (.forallE n d s bi,.lam n d w bi)

def onSupplement (e : Environment) (base : TheoremVal) (j : Nat)
    (n : Name) (bs : Array (Nat × Nat)) : CoreM TheoremVal := do
  let (v,t) ← specialized e n
  let (s,w) ← specialize (columns base.type) bs 0 0 t v
  return {
    name := fresh "applyTo" j, levelParams := [`u],
    type := tail base.type s, value := wrap base.type w }


structure Arg where
  x : Expr
  n : Name
  bi : BinderInfo
  d : Expr
  deriving Inhabited

def expose (t : Expr) (base : Name) : Array Arg × Expr := Id.run do
  let mut args := #[]
  let mut t := t
  for i in [:(columns t).size] do
    if let .forallE n d b bi := t then
      let x := mkFVar ⟨.num base i⟩
      args := args.push (⟨x,n,bi,d⟩ : Arg)
      t := b.instantiate1 x
  return (args,t)

def bind (args : Array Arg) (t : Expr) (lam := false) : Expr :=
  args.foldr (fun a b =>
    let e := b.abstract #[a.x]
    if lam then mkLambda a.n a.bi a.d e else mkForall a.n a.bi a.d e) t

def specializeAt (v t : Expr) (args : Array Arg) (localArgs : Array Arg) (fixed vals : Array Expr) :
    Expr × Expr :=
  let a := bind localArgs t
  let b := bind localArgs (mkAppN v (args.map (·.x))) true
  ((a.abstract fixed).instantiateRev vals, (b.abstract fixed).instantiateRev vals)


partial def stripFront (v : Expr) : Expr :=
  match v.consumeMData.headBeta with
  | .mdata _ b => stripFront b
  | .letE _ _ a b _ => stripFront (b.instantiate1 a)
  | x =>
    if x.isAppOfArity `Exists.casesOn 5 || x.isAppOfArity `Exists.elim 5 then
      let a := x.getAppArgs
      let ls := x.getAppFn.constLevels!
      let one := mkApp3 (mkConst `Classical.choose ls) a[0]! a[1]! a[3]!
      let spec := mkApp3 (mkConst `Classical.choose_spec ls) a[0]! a[1]! a[3]!
      stripFront (mkApp2 a[4]! one spec)
    else if x.isAppOfArity `And.casesOn 5 || x.isAppOfArity `And.elim 5 then
      let a := x.getAppArgs
      let left := mkApp3 (mkConst `And.left) a[0]! a[1]! a[3]!
      let right := mkApp3 (mkConst `And.right) a[0]! a[1]! a[3]!
      stripFront (mkApp2 a[4]! left right)
    else if x.isAppOfArity `letFun 4 then
      let a := x.getAppArgs
      stripFront (mkApp a[3]! a[2]!)
    else if x.isAppOfArity `BUFM.PositiveBG.Boston.quotient_torsion 1 then
      stripFront x.appArg!
    else x

def propMask : Array String := #[
  "dpppppppdpppppppppppppp",
  "dpppppppdpppppppppppppp",
  "dpppppppdpppppppppppppp",
  "dpppppppdpppppppppppppp",
  "dpppppppdpppppppppppppp",
  "dpppppppdpppppppppppppp",
  "dpppppppdpppppppppppppp",
  "dpppppppppdppppppppppppppp",
  "dpppppppppdppppppppppppppp",
  "dpppppppppdppppppppppppppp",
  "dpppppppppdppppppppppppppp",
  "dpppppppppdppppppppppppppp",
  "dpppppppppdppppppppppppppp",
  "dpppppppppdppppppppppppppp",
  "dpppppppppdppppppppppppppp",
  "dpppppppppdppppppppppppppp",
  "dpppppppppdpppppppppppppppp",
  "dpppppppppdpppppppppppppppp",
  "dpppppppppdpppppppppppppppp",
  "dpppppppppdpppppppppppppppp",
  "dpppppppppdpppppppppppppppp",
  "dpppppppppdpppppppppppppppp",
  "dpppppppppdpppppppppppppppp",
  "dpppppppppdpppppppppppppppp",
  "dpppppppppdpppppppppppppppp",
  "dpppppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdpppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "pppdppppppdppppppppppppppp",
  "dpppdpppppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppdpppdppppdppppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdppppppppppppp",
  "dpppddppdppppddpdpppppppppppppp",
  "dpppddppdppppddpdppppppppppppppp",
  "dpppddppdppppddpdppppppppppppppp",
  "dpppddppdppppddpdppppppppppppppp",
  "dpppddppdppppddpdppppppppppppppp",
  "dpppddppdppppddpdppppppppppppppp",
  "dpppddppdppppddpdppppppppppppppp",
  "dpppddppdppppddpdppppppppppppppp",
  "dpppddppdppppddpdppppppppppppppp",
  "dpppddppdppppddpdppppppppppppppp",
  "dpppddppdppppddpdpppppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppdppppddppppdpppppppppppp",
  "dpppddppddpppddppppdpppppppppppp",
  "dpppddppddpppddppppdpppppppppppp",
  "dpppddppddpppddppppdpppppppppppp",
  "dpppddppddpppddppppdpppppppppppp",
  "dpppddppddpppddppppdpppppppppppp",
  "dpppddppddpppddppppdpppppppppppp",
  "dpppddppddpppddppppdpppppppppppp",
  "dpppddppddpppddppppdpppppppppppp",
  "dpppddppddpppddppppdpppppppppppp",
  "dpppddppddpppdpppppdpppppppppppp",
  "dpppddppddpppdpppppdpppppppppppp",
  "dpppddppddpppdpppppdpppppppppppp",
  "dpppddppddpppdpppppdpppppppppppp",
  "dpppddppddpppdpppppdpppppppppppp",
  "dpppddppddpppdpppppdpppppppppppp",
  "dpppddppddpppdpppppdpppppppppppp",
  "dpppddppddpppdpppppdpppppppppppp",
  "dpppddppddpppdpppppdpppppppppppp",
  "pppddppdddpppdpppppdppppppdpppppp",
  "pppddppdddpppdpppppdppppppdpppppp",
  "pppddppdddpppdpppppdppppppdpppppp",
  "pppddppdddpppdpppdppdppppppdpppppp",
  "pppddppdddpppdpppdppdppppppdpppppp",
  "pppdppdddpppdpppdppdpppppppdpppppp",
  "pppdppdddpppdpppdppdpppppppdpppppp",
  "pppdppdddpppdpppdppdppppppdpppppp",
  "pppdppdddpppdpppdppdpppppppdpppppp",
  "pppdppdddpppdpppdppdpppppppdpppppp",
  "pppdppdddpppdpppdppdpppppppdpppppp",
  "pppdpppdddpppdpppdppdpppppppdpppppp",
  "pppdpppdddppdpdppppdppdpppppppdpppppp",
  "pppdpppddddppdpdppppdppdpppppppdpppppp",
  "pppdpppddddppdppdppppdppdpppppppdpppppp",
  "pppdpppddddppdppdppppdppdpppppppdpppppp",
  "pppdpppddddppdppdppppdppdpppppppdpppppp",
  "pppdpppddddppdppdppppdppdpppppppdppppppp",
  "pppdpppddddppdppdppppdppdppppppppdppppppp",
  "pppdpppddpdpddppdppppdppdppppppppdppppppp",
  "pppdpppddpdpddppdppppdppdppppppppdppppppp",
  "pppdpppddpdpddppdppppdppdppppppppdppppppp",
  "pppdpppddpdpddppdppppdppdppppppppdppppppp",
  "pppdpppddpdpddppdppppppdppppppppdppppppp",
  "pppdpppddpdpddppdppppppdppppppppdppppppp",
  "pppdpppddpdpddppdppppppdppppppppdppppppp",
  "pppdpppddpdpddppdppppppdppppppppdppppppp",
  "pppdpppddpdpddppdpppppdppppppppdppppppp",
  "pppdpppddpdpddppdpppppdppppppppdppppppp",
  "pppdpppddpdpddppdppppppdppppppppdppppppp",
  "pppdpppddpdpddppdppppppdppppppppdppppppp",
  "pppdpppddpdpddppdpppppdppppppppdppppppp",
  "pppdpppddpdpddppppppdppppppppdppppppp",
  "pppdpppddpdpddppppppdppppppppdppppppp",
  "pppdpppddpdpddppppppdppppppppdppppppp",
  "pppdpppddpdpddppppppdppppppppdppppppp",
  "pppdpppddpdpddppppppdppppppppdppppppp",
  "pppdpppddpdpddppppppdppppppppdppppppp",
  "pppdpppddpdpddppppppdppppppppdppppppp",
  "pppdpppddpdpddppppdppppppppdpppppppp",
  "pppdpppddpdpddppppdppppppppdpppppppp",
  "pppdpppddpdpdppppdppppppdppdpppppppp",
  "pppdpppddpdpdppppdppppppdppdpppppppp",
  "pppdpppddpdpdppppdppppppdppdpppppppp",
  "pppdpppddpdpdppppdppppppdppdpppppppp",
  "pppdpppddpdpdppppdppppppdppdpppppppp",
  "pppdpppddpdpdppppdppppppdppdpppppppp",
  "pppdpppddpdpdppppdppppppdppdpppppppp",
  "pppdpppddpdpdppppdpppppppdppdpppppppp",
  "pppdpppddpdpdppppdpppppppdppdpppppppp",
  "pppdpppddpdpdppppdpppppppdpppdpppppppp",
  "pppdpppddpdpdppppdpppppppdpppdpppppppp",
  "pppdpppddpdpdppppdpppppppdpppdpppppppp",
  "pppdpppddpdpdppppdpppppppdpppdpppppppp",
  "pppdpppddpdpdppppdpppppppdpppdpppppppp",
  "pppdpppddpdpdppppdpppppppppdpppppppp",
  "pppdpppddpdpdppppdppppppppppdpppppppp",
  "pppdpppddpdpdppppdppppppppppdppppppp",
  "pppdpppddpdpdppppdppppppppppdppppppp",
  "pppdpppddpdpdppppdppppppppppdpppppp",
  "pppdpppddpdpdppppdppppppppppdpppppp",
  "pppdpppddpdpdppppdppppppppppdpppppp",
  "pppdpppddpdpdppppdppppppppppdpppppp",
  "pppdpppddpdpppdppdppppppppppdpppppp",
  "pppdpppddpdppppdppppppppppdpppppp",
  "pppdpppddpdppppdpppppppppdpppppp",
  "pppdpppddpdppppdpppppppppdpppppp",
  "pppdpppddpdppppdpppppppppdpppppp",
  "pppdpppddpdppppdpppppppppdpppppp",
  "pppdpppddpdppppdpppppppppdpppppp",
  "pppdpppddpdppppdpppppppppdpppppp",
  "pppdpppddpdppppdpppppppdpppdpppppp",
  "pppdpdppddpdppppddpppppppppdpppdpppppp",
  "pppdpdppddpdppppddpppppppppdpppdpppppp",
  "pppdpdppddpdppppddpppppppppdpppdpppppp",
  "pppdpdppddpdppppddpppppppppdpppdpppppp",
  "pppdpdppddpdppppddpppppppppdpppdpppppp",
  "pppdpdppddpdppppddpppppppppdpppdpppppp",
  "pppdpdppddpdppppddpppppppppdpppdpppppp",
  "pppdpdppddpdppppddpppppppppdpppdpppppp",
  "pppdpdppddpdppppddppppppppdpppdpppppp",
  "pppdpdppddpdppppddppppppppdppppppp",
  "pppdpdppddpdppppddppppppppdppppppp",
  "pppdppddpdppppddppppppppdppppppp",
  "pppdppddpdppppddppppppppdppppppp",
  "ppppdppddpdppppddppppppppdppppppp",
  "ppppdppddpdppppddppppppppdppppppp",
  "ppppdppddpdppppddppppppppdppppppp",
  "ppppdppddpdppppddppppppppdppppppp",
  "ppppdppddpdppppddppppppppdppppppp",
  "ppppdppddpdppppddppppppppdpppppppp",
  "ppppddpppppddpdppppddppppppppdpppppppp",
  "ppppddpppppddpdppppddppppppppdpdppppppp",
  "ppppddpppppddpdppppddppppppppdpdppppppp",
  "ppppddpppppddpdppppddppppppppdpdppppppp",
  "ppppddppppppddpdppppddppppppppdpdppppppp",
  "ppppddppppppddpdppppddppppppppdpdppppppp",
  "ppppddppppppddpdppppddppppppppdpdppppppp",
  "ppppddppppppddpdppppddppppppppdpppppp",
  "ppppddppppppddpdppppddppppppppddpppppp",
  "ppppddppppppddpdppppddpppdpppddpppppp",
  "ppppddppppppddpdppppddpppdpppddpppppp",
  "ppppddppppppddpdppppddpppdpppddpppppp",
  "ppppddppppppddpdppppdpppdpppddpppppp",
  "ppppddppppppddpdppppdpppdpppddpppppp",
  "ppppddppppppddpdppppdpppdpppddpppppp",
  "ppppddppppppddpdppppdpppdpppddpppppp",
  "pppppddppppppddpdppppdpppdpppddpppppp",
  "pppppddppppppddpdppppdpppdpppddpppppp",
  "pppppddppppppddpdppppdpppdpppddpppppp",
  "pppddppppppddpdppppdpppdpppddpppppp",
  "pppddppppppddpdppppdpppdpppddpppppp",
  "pppddppppppddpdppppdpppdpppddpppppp",
  "pppddppppppddpdppppdpppdpppddpppppp",
  "pppddppppppddpdppppdpppdpppddpppppp",
  "pppddppppppddpdppppdpppdpppddpppppp",
  "pppddppppppddppppdpppdpppddpppppp",
  "pppddppppppddpppdpppdpppddpppppp",
  "pppddppppppdpppdpppdpppddpppppp",
  "pppddppppppdpppdpppdpppddpppppp",
  "pppddppppppdpppdpppdpppddpppppp",
  "pppddppppppdpppdpppdpppddpppppp",
  "pppddppppppdpppdpppdpppddpppppp",
  "pppddppdpppdpppdppppddpppppp",
  "pppddppdpppdpppdppppdppppp",
  "pppdpdppdpppdpppdppppdppppp",
  "pppdpdppdpppdpppdppppdppppp",
  "pppdpdppdpppdpppdpppdppppp",
  "pppdpppdpppdpppdppp",
  "pppdpppdppppdpppp",
  "pppdpppdpppppp",
  "pppdpppdpppppp",
  "pppdppppp",
  "pppdppppp",
  "pppdppppp",
  "ppppp",
  "ppp",
  "ppp",
  "ppp",
  "pp",
  "ppp"
]

def splitPath (cs : Array TheoremVal) (start : Array Arg)
    (record : Declaration → CoreM Unit) : CoreM (Array (Array Expr) × Array String × Array Name) := do
  let actual := start.map (·.x)
  let mut vals := #[actual]
  let mut rows : Array String := #[]
  let mut names := #[]
  let mut change := 0
  let mut data := 0
  for i in [:cs.size-1] do
    let f := cs[i]!
    let g := cs[i+1]!
    let term := stripFront (mkAppN f.value vals.back!)
    unless term.isAppOfArity g.name (columns g.type).size do
      throwError "cannot recover arguments at {i}"
    let input := term.getAppArgs.map (·.consumeMData)
    let mut gs := #[]
    let mut t := g.type
    let mask := propMask[i+1]!.toList.toArray
    unless input.size == mask.size do throwError "binder count at {i}"
    for x in input, j in [:input.size] do
      let .forallE b d body _ := t | throwError "bad telescope at {i}"
      let mut y := x
      if !(vals.back!.contains x) then
        change := change+1
        let key := fresh s!"arg{i+1}_" (j+1)
        let ty := bind start d
        let proof := bind start x true
        unless !ty.hasFVar && !proof.hasFVar do throwError "unbound input {key}"
        if mask[j]! == 'p' then
          record (.thmDecl {name := key, levelParams := [`u], type := ty, value := proof})
        else
          data := data+1
          record (.defnDecl {name := key, levelParams := [`u], type := ty, value := proof, hints := .abbrev, safety := .safe})
        names := names.push key
        y := mkAppN (mkConst key [Level.param `u]) actual
      t := body.instantiate1 y
      gs := gs.push y
      let used := if y.isFVar then toString (actual.idxOf y + 1) else toString y.getAppFn.constName!
      rows := rows.push s!"{i+1}\t{g.name}\t{j+1}\t{b.eraseMacroScopes}\t{mask[j]!}\t{used}"
    let stmt := statement cs[0]!.type g.type
    let key := fresh "together" (i+1)
    let proof := bindProof g.type (bind start (mkAppN K gs) true)
    record (.thmDecl {name := key, levelParams := [`u], type := stmt, value := proof})
    names := names.push key
    vals := vals.push gs
    if (i+1)%100 == 0 then logInfo m!"constructed {i+1}"
  logInfo m!"Registered {change} changed inputs of which {data} data over {rows.size} positions"
  return (vals,rows,names)
def mixedPlan : Array (Name × Array (Nat × Nat × Nat)) := #[
  (`BUFM.Ordinary.varying_flag, #[(25,395,2), (26,395,3)]),
  (`BUFM.Primes.Marking.Ambient.Projection.TestPoint.through, #[(64,395,3)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.centered_with_avoidance, #[(21,379,3), (29,379,4), (30,379,0)]),
  (`BUFM.Patch.System.Traces.one_precision, #[(26,395,4)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.Identified.Compatible.integral_nilpotence, #[(14,364,0)]),
  (`BUFM.PositiveBG.SinglePlace.absolute_on_kernel, #[(15,364,0)]),
  (`BUFM.PositiveBG.Completions.SolubleCompletions.simultaneous, #[(7,0,3), (8,254,0), (9,364,0)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Operators.Galois.full_from_lattice, #[(21,364,0)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.StartAt.on_class, #[(21,303,7), (25,303,3), (26,303,12), (29,364,0), (30,303,5), (31,303,15), (32,303,16)]),
  (`BUFM.TameGeometry.JordanLabel.labelled_components_at_every_extension, #[(20,395,3), (21,395,1)]),
  (`BUFM.PositiveBG.Specialization.AtInfinity.blocks, #[(16,364,0)]),
  (`BUFM.PositiveBG.Completions.SolubleLaws.simultaneous, #[(7,364,2), (8,364,0)]),
  (`BUFM.PositiveBG.SinglePlace.hit_cyclotomic_coset, #[(14,364,0)]),
  (`BUFM.PositiveBG.SinglePlace.hit_lattice, #[(14,364,0)]),
  (`BUFM.SingleBlock.common_block_flag, #[(14,395,13)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.common_precision, #[(34,377,3), (36,377,4), (37,377,0), (39,379,6)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.prescribed_start, #[(21,377,3), (22,377,4), (23,377,7), (31,379,4), (32,377,0), (33,345,18), (34,379,6)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.dyadic_prescribed, #[(12,377,3), (13,377,4), (14,377,7), (26,377,0), (27,379,4), (28,386,6), (29,345,18), (30,379,6)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.odd_prescribed, #[(12,377,3), (13,377,4), (14,377,7), (23,377,0), (24,379,4), (25,386,5), (26,345,18), (27,379,6)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.SmoothStart.with_cosets, #[(21,303,7), (24,303,3), (25,303,12), (26,397,6), (29,364,0)]),
  (`BUFM.PositiveBG.SameSpectrum.both_initial_cusps_with_full_polarization, #[(0,6,0), (1,6,1), (2,6,4), (3,6,5), (4,6,6), (5,6,7), (6,6,8), (7,6,9), (8,6,10), (9,6,11), (10,6,12), (11,6,13), (12,6,14), (13,6,15), (14,6,16), (15,6,17), (16,6,18), (17,6,19), (18,6,20), (19,6,21), (20,6,22)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_cusps_with_the_smooth_steinberg_twists, #[(0,6,0), (1,6,1), (2,6,4), (3,6,5), (4,6,6), (5,6,7), (6,6,8), (7,6,9), (8,6,10), (9,6,11), (10,6,12), (11,6,13), (12,6,14), (13,6,15), (14,6,16), (15,6,17), (16,6,18), (17,6,19), (18,6,20), (19,6,21), (20,6,22)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_colmez_fontaine, #[(0,20,0), (1,20,1), (2,20,4), (3,20,5), (4,20,6), (5,20,7), (6,20,8), (7,20,10), (8,20,11), (9,20,12), (10,20,13), (11,20,14), (12,20,15), (13,20,16), (14,20,17), (15,20,18), (16,20,19), (17,20,20), (18,20,21), (19,20,22), (20,20,23), (21,20,24), (22,20,25), (23,20,26)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_cyclic_descent_before_the_norm_character, #[(0,14,0), (1,14,1), (2,14,4), (3,14,5), (4,14,6), (5,14,7), (6,14,8), (7,14,10), (8,14,11), (9,14,12), (10,14,13), (11,14,14), (12,14,15), (13,14,16), (14,14,17), (15,14,18), (16,14,19), (17,14,20), (18,14,21), (19,14,22), (20,14,23), (21,14,24), (22,14,25)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_inert_subquotients_on_one_spectrum, #[(0,7,0), (1,7,1), (2,7,4), (3,7,5), (4,7,6), (5,7,7), (6,7,8), (7,7,10), (8,7,11), (9,7,12), (10,7,13), (11,7,14), (12,7,15), (13,7,16), (14,7,17), (15,7,18), (16,7,19), (17,7,20), (18,7,21), (19,7,22), (20,7,23), (21,7,24), (22,7,25)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_one_forward_local_correspondence, #[(0,15,0), (1,15,1), (2,15,4), (3,15,5), (4,15,6), (5,15,7), (6,15,8), (7,15,10), (8,15,11), (9,15,12), (10,15,13), (11,15,14), (12,15,15), (13,15,16), (14,15,17), (15,15,18), (16,15,19), (17,15,20), (18,15,21), (19,15,22), (20,15,23), (21,15,24), (22,15,25)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_one_reciprocity, #[(0,25,0), (1,25,1), (2,25,4), (3,25,5), (4,25,6), (5,25,7), (6,25,8), (7,25,10), (8,25,11), (9,25,12), (10,25,13), (11,25,14), (12,25,15), (13,25,16), (14,25,17), (15,25,18), (16,25,19), (17,25,20), (18,25,21), (19,25,22), (20,25,23), (21,25,24), (22,25,25), (23,25,26)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_ordinary_on_open_units, #[(0,23,0), (1,23,1), (2,23,4), (3,23,5), (4,23,6), (5,23,7), (6,23,8), (7,23,10), (8,23,11), (9,23,12), (10,23,13), (11,23,14), (12,23,15), (13,23,16), (14,23,17), (15,23,18), (16,23,19), (17,23,20), (18,23,21), (19,23,22), (20,23,23), (21,23,24), (22,23,25), (23,23,26)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_boundary_on_the_original_pencil, #[(0,9,0), (1,9,1), (2,9,4), (3,9,5), (4,9,6), (5,9,7), (6,9,8), (7,9,10), (8,9,11), (9,9,12), (10,9,13), (11,9,14), (12,9,15), (13,9,16), (14,9,17), (15,9,18), (16,9,19), (17,9,20), (18,9,21), (19,9,22), (20,9,23), (21,9,24), (22,9,25)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_crystalline_solution_map, #[(0,12,0), (1,12,1), (2,12,4), (3,12,5), (4,12,6), (5,12,7), (6,12,8), (7,12,10), (8,12,11), (9,12,12), (10,12,13), (11,12,14), (12,12,15), (13,12,16), (14,12,17), (15,12,18), (16,12,19), (17,12,20), (18,12,21), (19,12,22), (20,12,23), (21,12,24), (22,12,25)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_fixed_parabolics_and_the_discrete_twist_formula, #[(0,10,0), (1,10,1), (2,10,4), (3,10,5), (4,10,6), (5,10,7), (6,10,8), (7,10,10), (8,10,11), (9,10,12), (10,10,13), (11,10,14), (12,10,15), (13,10,16), (14,10,17), (15,10,18), (16,10,19), (17,10,20), (18,10,21), (19,10,22), (20,10,23), (21,10,24), (22,10,25)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_local_picard_lefschetz_formula, #[(0,16,0), (1,16,1), (2,16,4), (3,16,5), (4,16,6), (5,16,7), (6,16,8), (7,16,10), (8,16,11), (9,16,12), (10,16,13), (11,16,14), (12,16,15), (13,16,16), (14,16,17), (15,16,18), (16,16,19), (17,16,20), (18,16,21), (19,16,22), (20,16,23), (21,16,24), (22,16,25), (23,16,26)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_normalized_bruhat_filtration, #[(0,6,0), (1,6,1), (2,6,4), (3,6,5), (4,6,6), (5,6,7), (6,6,8), (7,6,9), (8,6,10), (9,6,11), (10,6,12), (11,6,13), (12,6,14), (13,6,15), (14,6,16), (15,6,17), (16,6,18), (17,6,19), (18,6,20), (19,6,21), (20,6,22)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_ordered_inductions, #[(0,11,0), (1,11,1), (2,11,4), (3,11,5), (4,11,6), (5,11,7), (6,11,8), (7,11,10), (8,11,11), (9,11,12), (10,11,13), (11,11,14), (12,11,15), (13,11,16), (14,11,17), (15,11,18), (16,11,19), (17,11,20), (18,11,21), (19,11,22), (20,11,23), (21,11,24), (22,11,25)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_parameter_traces_for_the_cuspidal_blocks, #[(0,13,0), (1,13,1), (2,13,4), (3,13,5), (4,13,6), (5,13,7), (6,13,8), (7,13,10), (8,13,11), (9,13,12), (10,13,13), (11,13,14), (12,13,15), (13,13,16), (14,13,17), (15,13,18), (16,13,19), (17,13,20), (18,13,21), (19,13,22), (20,13,23), (21,13,24), (22,13,25)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_shared_local_correspondence, #[(0,19,0), (1,19,1), (2,19,4), (3,19,5), (4,19,6), (5,19,7), (6,19,8), (7,19,10), (8,19,11), (9,19,12), (10,19,13), (11,19,14), (12,19,15), (13,19,16), (14,19,17), (15,19,18), (16,19,19), (17,19,20), (18,19,21), (19,19,22), (20,19,23), (21,19,24), (22,19,25), (23,19,26)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_smooth_central_character, #[(0,18,0), (1,18,1), (2,18,4), (3,18,5), (4,18,6), (5,18,7), (6,18,8), (7,18,10), (8,18,11), (9,18,12), (10,18,13), (11,18,14), (12,18,15), (13,18,16), (14,18,17), (15,18,18), (16,18,19), (17,18,20), (18,18,21), (19,18,22), (20,18,23), (21,18,24), (22,18,25), (23,18,26)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_the_two_nodal_formulas_before_projection, #[(0,8,0), (1,8,1), (2,8,4), (3,8,5), (4,8,6), (5,8,7), (6,8,8), (7,8,10), (8,8,11), (9,8,12), (10,8,13), (11,8,14), (12,8,15), (13,8,16), (14,8,17), (15,8,18), (16,8,19), (17,8,20), (18,8,21), (19,8,22), (20,8,23), (21,8,24), (22,8,25)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_unitary_base_change, #[(0,24,0), (1,24,1), (2,24,4), (3,24,5), (4,24,6), (5,24,7), (6,24,8), (7,24,10), (8,24,11), (9,24,12), (10,24,13), (11,24,14), (12,24,15), (13,24,16), (14,24,17), (15,24,18), (16,24,19), (17,24,20), (18,24,21), (19,24,22), (20,24,23), (21,24,24), (22,24,25), (23,24,26)]),
  (`BUFM.PositiveBG.SameSpectrum.class_starts_from_vanishing_cycles, #[(0,17,0), (1,17,1), (2,17,4), (3,17,5), (4,17,6), (5,17,7), (6,17,8), (7,17,10), (8,17,11), (9,17,12), (10,17,13), (11,17,14), (12,17,15), (13,17,16), (14,17,17), (15,17,18), (16,17,19), (17,17,20), (18,17,21), (19,17,22), (20,17,23), (21,17,24), (22,17,25), (23,17,26)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_monodromy_of_the_odd_pencil, #[(0,41,0), (1,41,3), (2,41,4), (3,41,5), (4,41,6), (5,41,7), (6,41,8), (7,41,10), (8,41,11), (9,41,12), (10,41,13), (11,41,14), (12,41,15), (13,41,16), (14,41,17), (15,41,18), (16,41,19), (17,41,20), (18,41,21), (19,41,22), (20,41,23), (21,41,24), (22,41,25), (23,41,26)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_one_reciprocity, #[(0,25,0), (1,25,1), (2,25,4), (3,25,5), (4,25,6), (5,25,7), (6,25,8), (7,25,10), (8,25,11), (9,25,12), (10,25,13), (11,25,14), (12,25,15), (13,25,16), (14,25,17), (15,25,18), (16,25,19), (17,25,20), (18,25,21), (19,25,22), (20,25,23), (21,25,24), (22,25,25), (23,25,26)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_the_common_pair_of_operators, #[(0,40,0), (1,40,3), (2,40,4), (3,40,5), (4,40,6), (5,40,7), (6,40,8), (7,40,10), (8,40,11), (9,40,12), (10,40,13), (11,40,14), (12,40,15), (13,40,16), (14,40,17), (15,40,18), (16,40,19), (17,40,20), (18,40,21), (19,40,22), (20,40,23), (21,40,24), (22,40,25), (23,40,26)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_the_period_rings_and_the_power_multiplier, #[(0,45,0), (1,45,3), (2,45,4), (3,45,5), (4,45,6), (5,45,7), (6,45,8), (7,45,10), (8,45,11), (9,45,12), (10,45,13), (11,45,14), (12,45,15), (13,45,16), (14,45,17), (15,45,18), (16,45,19), (17,45,20), (18,45,21), (19,45,22), (20,45,23), (21,45,24), (22,45,25), (23,45,26)]),
  (`BUFM.PositiveBG.class_starts_from_cyclic_descent_before_the_norm_character, #[(0,14,0), (1,14,1), (2,14,4), (3,14,5), (4,14,6), (5,14,7), (6,14,8), (7,14,10), (8,14,11), (9,14,12), (10,14,13), (11,14,14), (12,14,15), (13,14,16), (14,14,17), (15,14,18), (16,14,19), (17,14,20), (18,14,21), (19,14,22), (20,14,23), (21,14,24), (22,14,25)]),
  (`BUFM.PositiveBG.class_starts_from_ordinary_on_open_units, #[(0,23,0), (1,23,1), (2,23,4), (3,23,5), (4,23,6), (5,23,7), (6,23,8), (7,23,10), (8,23,11), (9,23,12), (10,23,13), (11,23,14), (12,23,15), (13,23,16), (14,23,17), (15,23,18), (16,23,19), (17,23,20), (18,23,21), (19,23,22), (20,23,23), (21,23,24), (22,23,25), (23,23,26)]),
  (`BUFM.PositiveBG.class_starts_from_the_crystalline_ratio_test, #[(0,1,0), (1,1,1), (2,1,4), (3,1,5), (4,1,6), (5,1,7), (6,1,8), (7,1,9), (8,1,10), (9,1,11), (10,1,12), (11,1,13), (12,1,14), (13,1,15), (14,1,16), (15,1,17), (16,1,18), (17,1,19), (18,1,20), (19,1,21), (20,1,22)]),
  (`BUFM.TameGeometry.JordanLabel.partition_comparison_from_unlabelled_components, #[(16,395,3), (17,395,1)]),
  (`BUFM.PositiveBG.class_starts_from_cyclic_descent_by_places, #[(0,4,0), (1,4,1), (2,4,4), (3,4,5), (4,4,6), (5,4,7), (6,4,8), (7,4,9), (8,4,10), (9,4,11), (10,4,12), (11,4,13), (12,4,14), (13,4,15), (14,4,16), (15,4,17), (16,4,18), (17,4,19), (18,4,20), (19,4,21), (20,4,22)]),
  (`BUFM.PositiveBG.class_starts_from_the_filtered_fundamental_sequence, #[(0,2,0), (1,2,1), (2,2,4), (3,2,5), (4,2,6), (5,2,7), (6,2,8), (7,2,9), (8,2,10), (9,2,11), (10,2,12), (11,2,13), (12,2,14), (13,2,15), (14,2,16), (15,2,17), (16,2,18), (17,2,19), (18,2,20), (19,2,21), (20,2,22)]),
  (`BUFM.PositiveBG.class_starts_from_the_discrete_flag_quotient, #[(0,0,0), (1,0,1), (2,0,4), (3,0,5), (4,0,6), (5,0,7), (6,0,8), (7,0,9), (8,0,10), (9,0,11), (10,0,12), (11,0,13), (12,0,14), (13,0,15), (14,0,16), (15,0,17), (16,0,18), (17,0,19), (18,0,20), (19,0,21), (20,0,22)]),
  (`BUFM.PositiveBG.class_starts_from_the_rational_fermat_fibres, #[(0,3,0), (1,3,1), (2,3,4), (3,3,5), (4,3,6), (5,3,7), (6,3,8), (7,3,9), (8,3,10), (9,3,11), (10,3,12), (11,3,13), (12,3,14), (13,3,15), (14,3,16), (15,3,17), (16,3,18), (17,3,19), (18,3,20), (19,3,21), (20,3,22)]),
  (`BUFM.PositiveBG.class_starts_from_the_separate_local_comparisons, #[(0,5,0), (1,5,1), (2,5,4), (3,5,5), (4,5,6), (5,5,7), (6,5,8), (7,5,9), (8,5,10), (9,5,11), (10,5,12), (11,5,13), (12,5,14), (13,5,15), (14,5,16), (15,5,17), (16,5,18), (17,5,19), (18,5,20), (19,5,21), (20,5,22)]),
  (`BUFM.PositiveBG.Published.CuspidalData.withDiscreteTwists.ordered, #[(0,1,0), (1,397,15)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.odd_with_blocks, #[(13,383,3), (14,383,0), (15,383,4), (16,383,11), (17,383,16)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.closed_commutators, #[(3,254,0)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.closed_test, #[(3,254,0)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.commutator_inertia, #[(4,238,0)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.commuting, #[(4,238,0)]),
  (`BUFM.PositiveBG.attachments_of_residues, #[(0,45,10), (1,397,8), (2,397,7), (3,6,9), (4,397,5), (5,46,13), (6,397,3)]),
  (`BUFM.Series.change_ring, #[(11,395,3)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Common.FromGood.from_cm_to_cm, #[(22,267,8), (23,267,7), (24,326,3), (37,364,0), (38,267,9), (39,267,0), (40,327,15), (41,326,4), (42,337,5)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Common.FromGood.from_real_to_cm, #[(17,267,8), (18,267,7), (19,326,3), (32,364,0), (33,267,9), (34,267,0), (35,327,15), (36,326,4), (37,337,5)]),
  (`BUFM.SectionNine.finite_stable_fibre, #[(80,395,3)]),
  (`BUFM.Primes.Catalogue.FullSpace.Realization.normalized_roots, #[(26,395,2), (27,395,3)]),
  (`BUFM.Primes.Catalogue.FullSpace.Slice.triangular_roots, #[(24,395,2), (25,395,3)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.OrderedClassification.on_generic, #[(4,395,12)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.OrderedClassification.single_value, #[(4,395,12)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.discrete_twist, #[(5,254,8), (6,254,0), (7,395,12)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.dyadic_supply, #[(73,395,19), (74,364,0)]),
  (`BUFM.Series.minimize_presentation, #[(14,395,3)]),
  (`BUFM.SingleBlock.single_block_extension, #[(16,395,13)]),
  (`BUFM.SingleBlock.single_monodromy_cosets, #[(17,395,13)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.DyadicTraceFibre.initial, #[(20,379,3), (21,379,0), (25,379,4)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.dyadic_initial, #[(73,379,3), (74,379,0), (122,379,4)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.OddFibre.initial, #[(13,395,19)]),
  (`BUFM.PositiveBG.PlaceRing.DirectArtin.RingPairings.cochain, #[(0,103,0)]),
  (`BUFM.PositiveBG.class_starts_from_the_shared_polarized_initial_data, #[(0,6,0), (1,6,1), (2,6,4), (3,6,5), (4,6,6), (5,6,7), (6,6,8), (7,6,9), (8,6,10), (9,6,11), (10,6,12), (11,6,13), (12,6,14), (13,6,15), (14,6,16), (15,6,17), (16,6,18), (17,6,19), (18,6,20), (19,6,21), (20,6,22)]),
  (`BUFM.PositiveBG.class_starts_from_the_crystalline_solution_map, #[(0,12,0), (1,12,1), (2,12,4), (3,12,5), (4,12,6), (5,12,7), (6,12,8), (7,12,10), (8,12,11), (9,12,12), (10,12,13), (11,12,14), (12,12,15), (13,12,16), (14,12,17), (15,12,18), (16,12,19), (17,12,20), (18,12,21), (19,12,22), (20,12,23), (21,12,24), (22,12,25)]),
  (`BUFM.PositiveBG.class_starts_from_the_parameter_traces_for_the_cuspidal_blocks, #[(0,13,0), (1,13,1), (2,13,4), (3,13,5), (4,13,6), (5,13,7), (6,13,8), (7,13,10), (8,13,11), (9,13,12), (10,13,13), (11,13,14), (12,13,15), (13,13,16), (14,13,17), (15,13,18), (16,13,19), (17,13,20), (18,13,21), (19,13,22), (20,13,23), (21,13,24), (22,13,25)]),
  (`BUFM.PositiveBG.class_starts_from_the_fixed_parabolics_and_the_discrete_twist_formula, #[(0,10,0), (1,10,1), (2,10,4), (3,10,5), (4,10,6), (5,10,7), (6,10,8), (7,10,10), (8,10,11), (9,10,12), (10,10,13), (11,10,14), (12,10,15), (13,10,16), (14,10,17), (15,10,18), (16,10,19), (17,10,20), (18,10,21), (19,10,22), (20,10,23), (21,10,24), (22,10,25)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.Identified.unipotent_for_packet, #[(18,377,3), (19,377,4), (20,377,7), (22,377,0), (23,345,18)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_local_components, #[(0,275,0), (1,275,3), (2,275,4), (3,275,5), (4,275,6), (5,275,7), (6,275,8), (7,275,10), (8,275,12), (9,275,13), (10,275,14), (11,275,21), (12,275,22), (13,275,23), (14,275,24), (15,275,25), (16,275,26), (17,275,27), (18,275,28), (19,275,29), (20,275,30), (21,275,31), (22,275,32), (23,275,33), (24,275,34), (25,275,35), (26,275,36), (27,275,37), (28,275,38), (29,275,39), (30,275,40)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_period_comparisons, #[(0,205,0), (1,205,1), (2,205,4), (3,205,5), (4,205,6), (5,205,7), (6,205,8), (7,205,9), (8,205,12), (9,205,13), (10,205,14), (11,205,17), (12,205,18), (13,205,19), (14,205,20), (15,205,21), (16,205,22), (17,205,23), (18,205,24), (19,205,25), (20,205,26), (21,205,27), (22,205,28), (23,205,29), (24,205,30), (25,205,31)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_the_two_pencils, #[(0,143,0), (1,143,1), (2,143,4), (3,143,5), (4,143,6), (5,143,7), (6,143,8), (7,143,9), (8,143,12), (9,143,13), (10,143,14), (11,143,15), (12,143,16), (13,143,17), (14,143,18), (15,143,20), (16,143,21), (17,143,22), (18,143,23), (19,143,24), (20,143,25), (21,143,26), (22,143,27), (23,143,28), (24,143,29)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_independent_symbols, #[(0,102,0), (1,102,3), (2,102,4), (3,102,5), (4,102,6), (5,102,7), (6,102,8), (7,102,10), (8,102,11), (9,102,12), (10,102,13), (11,102,14), (12,102,15), (13,102,16), (14,102,17), (15,102,18), (16,102,19), (17,102,20), (18,102,21), (19,102,22), (20,102,23), (21,102,24), (22,102,25)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_normalized_symbols, #[(0,105,0), (1,105,1), (2,105,4), (3,105,5), (4,105,6), (5,105,7), (6,105,8), (7,105,9), (8,105,12), (9,105,13), (10,105,14), (11,105,15), (12,105,16), (13,105,17), (14,105,19), (15,105,20), (16,105,21), (17,105,22), (18,105,23), (19,105,24), (20,105,25), (21,105,26), (22,105,27), (23,105,28)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_the_comparisons, #[(0,142,0), (1,142,1), (2,142,4), (3,142,5), (4,142,6), (5,142,7), (6,142,8), (7,142,9), (8,142,12), (9,142,13), (10,142,14), (11,142,15), (12,142,16), (13,142,17), (14,142,19), (15,142,20), (16,142,21), (17,142,22), (18,142,23), (19,142,24), (20,142,25), (21,142,26), (22,142,27), (23,142,28)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_the_intrinsic_cuspidal_data, #[(0,46,0), (1,46,3), (2,46,4), (3,46,5), (4,46,6), (5,46,7), (6,46,8), (7,46,10), (8,46,11), (9,46,12), (10,46,13), (11,46,14), (12,46,15), (13,46,16), (14,46,17), (15,46,18), (16,46,19), (17,46,20), (18,46,21), (19,46,22), (20,46,23), (21,46,24), (22,46,25), (23,46,26)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_the_label_comparison, #[(0,103,0), (1,103,1), (2,103,4), (3,103,5), (4,103,6), (5,103,7), (6,103,8), (7,103,9), (8,103,11), (9,103,12), (10,103,13), (11,103,14), (12,103,15), (13,103,16), (14,103,17), (15,103,18), (16,103,19), (17,103,20), (18,103,21), (19,103,22), (20,103,23), (21,103,24), (22,103,25), (23,103,26), (24,103,27)]),
  (`BUFM.PositiveBG.SameSpectrum.initial_from_the_reference_class_number, #[(0,104,0), (1,104,1), (2,104,4), (3,104,5), (4,104,6), (5,104,7), (6,104,8), (7,104,9), (8,104,12), (9,104,13), (10,104,14), (11,104,15), (12,104,16), (13,104,17), (14,104,19), (15,104,20), (16,104,21), (17,104,22), (18,104,23), (19,104,24), (20,104,25), (21,104,26), (22,104,27), (23,104,28)]),
  (`BUFM.Series.transported_equations, #[(11,395,3)]),
  (`BUFM.Incidence.CompletedChart.normal_generization, #[(11,395,1)]),
  (`BUFM.Incidence.normal_on_spanning, #[(11,395,1)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar.OnePeriodLift.all, #[(0,102,3), (1,267,8), (2,267,9), (16,102,10)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar.PeriodTraceTest.one, #[(0,102,3), (1,267,8), (2,267,9), (16,102,10)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.DiscreteTwists.parameter, #[(1,397,11), (2,397,12), (7,395,12), (8,397,10)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.after_tower, #[(55,377,3), (57,377,4), (58,377,7), (69,377,0), (70,345,18), (71,379,7)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar.ReferenceAttachmentsWithSeparateMaps.iff, #[(0,103,4), (1,103,12), (2,103,0), (3,103,11)]),
  (`BUFM.Patch.System.Traces.two_limits, #[(28,395,4)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsOnConstants.iff, #[(0,0,8), (1,46,13)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Prescriptions.quantified, #[(36,364,0), (37,364,2)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.dyadic_at_all_places, #[(73,379,3), (74,379,0), (123,379,4)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.Identified.integral_at_clean, #[(14,364,0)]),
  (`BUFM.PositiveBG.Published.CharacterTensor.laws, #[(0,1,0), (1,397,15), (2,1,4)]),
  (`BUFM.PositiveBG.SinglePlace.for_twisted_model, #[(9,364,0)]),
  (`BUFM.PositiveBG.SinglePlace.regular_after_twisting, #[(17,364,0)]),
  (`BUFM.PositiveBG.Specialization.RegularAt.blocks, #[(19,364,0)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.center_trivial, #[(55,377,3)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.recover_code, #[(5,238,0)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.LocalData.cuspidal, #[(58,377,0), (61,377,3), (65,397,13)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.flags, #[(57,376,0), (62,376,1)]),
  (`BUFM.PositiveBG.Published.PerPlaceArithmetic.iff, #[(0,103,0), (1,103,11)]),
  (`BUFM.PositiveBG.PlaceRing.DirectArtin.RingPairings.separate, #[(0,103,0), (4,103,11)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.TestsWithSeparateSymbols.iff, #[(0,103,0), (1,3,8), (2,397,2)]),
  (`BUFM.TameGeometry.MatrixTheorem.FixedResidue.UnitType.Theorem.separate, #[(2,103,0), (3,103,11)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.relativePeriod.separate, #[(2,103,12), (3,103,0), (6,397,2)]),
  (`BUFM.SingleBlock.open_kernel_cosets, #[(20,395,13)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.from_marked_geometry, #[(43,379,3), (44,379,0), (48,379,12), (64,379,4), (67,379,26), (68,379,13)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.from_marked_section, #[(43,379,3), (44,379,0), (48,379,12), (61,379,4), (64,379,26), (65,379,13)]),
  (`BUFM.PositiveBG.Completions.Outcome.residue_congruence, #[(18,364,0)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.SatakeChoice.independence_of_isobaric_uniqueness, #[(0,40,3), (1,397,14), (2,397,22)]),
  (`BUFM.PositiveBG.SinglePlace.OrdinaryFibre.at_every_place, #[(11,377,3), (23,377,0)]),
  (`BUFM.Primes.Marking.Ambient.Projection.every_label, #[(44,395,3)]),
  (`BUFM.PositiveBG.arithmetic_iff_classes, #[(0,103,0)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar.AttachmentsAtOneLift.all, #[(0,397,8), (1,397,7), (2,397,9), (3,397,3), (4,102,11)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar.GaloisAttachments.one, #[(0,397,8), (1,397,7), (2,397,9), (3,397,4)]),
  (`BUFM.PositiveBG.SinglePlace.InitialSource.with_blocks, #[(24,395,19)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.explicit_center, #[(34,377,3)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.tower_from_initial_points, #[(21,377,3), (22,377,4), (23,377,7), (32,379,4), (33,377,0), (34,377,2), (38,345,18), (39,379,6), (40,379,7)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.polarized_model, #[(34,377,3)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.simultaneous, #[(57,377,3), (59,377,4), (60,377,7), (75,377,0), (76,345,18), (77,379,7)]),
  (`BUFM.SectionTen.involutive_dimension_bound, #[(81,395,3)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.Artin.unique, #[(3,103,0)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormSubgroups.iff, #[(3,103,0), (4,103,11)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormTheorem.subgroups, #[(3,103,0), (5,103,11)]),
  (`BUFM.Polar.Presentation.stable_presentation, #[(50,395,3)]),
  (`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.centerSum.transported, #[(0,265,3), (1,267,8), (2,267,9), (7,267,0)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.odd_at_all_places, #[(32,395,19)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.Artin.prime_tests, #[(3,103,0), (13,103,11)]),
  (`BUFM.PositiveBG.PlaceRing.DirectArtin.cochain_iff_classes, #[(0,103,0)]),
  (`BUFM.PositiveBG.PlaceRing.DirectArtin.FinitePairings.cochain, #[(0,103,0)]),
  (`BUFM.PositiveBG.SinglePlace.SymplecticConstruction.specialize_blocks, #[(14,383,3), (17,383,0), (18,383,16), (19,383,11)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.global_character, #[(5,254,8), (6,254,0)]),
  (`BUFM.PositiveBG.SinglePlace.GoodTraces.every_block, #[(20,364,0)]),
  (`BUFM.PositiveBG.initial_from_normalized_components, #[(0,344,0), (1,344,1), (2,344,4), (3,344,5), (4,344,6), (5,344,7), (6,344,14), (7,344,15), (8,344,16), (9,344,17), (10,344,18), (11,344,19), (12,344,20), (13,344,21), (14,344,22), (15,344,23), (16,344,24), (17,344,25), (18,344,26), (19,344,27), (20,344,28), (21,344,29), (22,344,30), (23,344,31), (24,344,32), (25,344,33)]),
  (`BUFM.PositiveBG.class_starts_from_one_reciprocity, #[(0,25,0), (1,25,1), (2,25,4), (3,25,5), (4,25,6), (5,25,7), (6,25,8), (7,25,10), (8,25,11), (9,25,12), (10,25,13), (11,25,14), (12,25,15), (13,25,16), (14,25,17), (15,25,18), (16,25,19), (17,25,20), (18,25,21), (19,25,22), (20,25,23), (21,25,24), (22,25,25), (23,25,26)]),
  (`BUFM.PositiveBG.class_starts_from_the_normalized_bruhat_filtration, #[(0,6,0), (1,6,1), (2,6,4), (3,6,5), (4,6,6), (5,6,7), (6,6,8), (7,6,9), (8,6,10), (9,6,11), (10,6,12), (11,6,13), (12,6,14), (13,6,15), (14,6,16), (15,6,17), (16,6,18), (17,6,19), (18,6,20), (19,6,21), (20,6,22)]),
  (`BUFM.PositiveBG.class_starts_from_compact_first_duality_over_prime_power_rings, #[(0,7,0), (1,6,1), (2,7,4), (3,7,5), (4,7,6), (5,7,7), (6,7,8), (7,7,10), (8,7,11), (9,7,12), (10,7,13), (11,7,14), (12,6,13), (13,7,16), (14,7,17), (15,7,18), (16,7,19), (17,7,20), (18,7,21), (19,7,22), (20,7,23), (21,7,24), (22,7,25)]),
  (`BUFM.PositiveBG.class_starts_from_transfer_once_per_scalar_class, #[(0,6,0), (1,6,1), (2,6,4), (3,6,5), (4,6,6), (5,6,7), (6,7,8), (7,6,8), (8,6,9), (9,6,10), (10,6,11), (11,6,12), (12,6,13), (13,6,14), (14,6,15), (15,6,16), (16,7,19), (17,6,17), (18,6,18), (19,6,19), (20,6,20), (21,7,24), (22,6,22)]),
  (`BUFM.PositiveBG.class_starts_from_the_integral_lattice_class_number_theorem, #[(0,6,0), (1,6,1), (2,6,4), (3,6,5), (4,6,6), (5,6,7), (6,6,8), (7,6,9), (8,6,10), (9,6,11), (10,6,12), (11,6,13), (12,6,14), (13,6,15), (14,6,16), (15,6,17), (16,6,18), (17,6,19), (18,6,20), (19,6,21), (20,6,22)]),
  (`BUFM.PositiveBG.class_starts_from_the_geometric_fibre_functor_on_the_open_line, #[(0,6,0), (1,6,1), (2,6,4), (3,6,5), (4,6,6), (5,6,7), (6,7,8), (7,6,8), (8,6,9), (9,6,10), (10,6,11), (11,6,12), (12,6,13), (13,6,14), (14,6,15), (15,6,16), (16,6,17), (17,6,18), (18,6,19), (19,6,20), (20,6,21), (21,6,22)]),
  (`BUFM.PositiveBG.class_starts_from_the_common_cuspidal_realization, #[(0,6,0), (1,6,1), (2,6,4), (3,6,5), (4,6,6), (5,6,7), (6,6,8), (7,6,9), (8,6,10), (9,6,11), (10,6,12), (11,6,13), (12,6,14), (13,6,15), (14,6,16), (15,6,17), (16,6,18), (17,6,19), (18,6,20), (19,6,21), (20,6,22)]),
  (`BUFM.PositiveBG.class_starts_from_reference_periods_at_the_coefficient_places, #[(0,7,0), (1,7,1), (2,7,4), (3,7,5), (4,7,6), (5,7,7), (6,7,8), (7,7,10), (8,7,11), (9,7,12), (10,7,13), (11,7,14), (12,6,13), (13,7,16), (14,7,17), (15,7,18), (16,7,19), (17,7,20), (18,7,21), (19,7,22), (20,7,23), (21,7,24), (22,7,25)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.attached_cusp, #[(34,377,3), (36,377,4), (37,377,7), (39,377,0), (40,345,18), (41,379,6)]),
  (`BUFM.PositiveBG.class_starts_from_a_single_frobenius_lift_for_the_period_traces, #[(0,7,0), (1,7,1), (2,7,4), (3,7,5), (4,7,6), (5,7,7), (6,7,8), (7,7,10), (8,7,11), (9,7,12), (10,7,13), (11,7,14), (12,397,1), (13,7,16), (14,7,17), (15,7,18), (16,7,19), (17,7,20), (18,7,21), (19,7,22), (20,7,23), (21,7,24), (22,7,25)]),
  (`BUFM.PositiveBG.class_starts_from_the_twists_of_the_discrete_parameters, #[(0,10,0), (1,10,1), (2,10,4), (3,10,5), (4,10,6), (5,10,7), (6,10,8), (7,10,10), (8,10,11), (9,10,12), (10,10,13), (11,397,15), (12,10,15), (13,10,16), (14,10,17), (15,10,18), (16,10,19), (17,10,20), (18,10,21), (19,10,22), (20,10,23), (21,10,24), (22,10,25)]),
  (`BUFM.PositiveBG.class_starts_from_the_ordered_inductions, #[(0,11,0), (1,11,1), (2,11,4), (3,11,5), (4,11,6), (5,11,7), (6,11,8), (7,11,10), (8,11,11), (9,11,12), (10,11,13), (11,11,14), (12,11,15), (13,11,16), (14,11,17), (15,11,18), (16,11,19), (17,11,20), (18,11,21), (19,11,22), (20,11,23), (21,11,24), (22,11,25)]),
  (`BUFM.PositiveBG.class_starts_from_the_boundary_on_the_original_pencil, #[(0,9,0), (1,9,1), (2,9,4), (3,9,5), (4,9,6), (5,9,7), (6,9,8), (7,9,10), (8,9,11), (9,9,12), (10,9,13), (11,9,14), (12,9,15), (13,9,16), (14,9,17), (15,9,18), (16,9,19), (17,9,20), (18,9,21), (19,9,22), (20,9,23), (21,9,24), (22,9,25)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Fields.initial, #[(35,395,19)]),
  (`BUFM.PositiveBG.initial_from_one_reciprocity, #[(0,25,0), (1,25,1), (2,25,4), (3,25,5), (4,25,6), (5,25,7), (6,25,8), (7,25,10), (8,25,11), (9,25,12), (10,25,13), (11,25,14), (12,25,15), (13,25,16), (14,25,17), (15,25,18), (16,25,19), (17,25,20), (18,25,21), (19,25,22), (20,25,23), (21,25,24), (22,25,25), (23,25,26)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.integral_polarization, #[(34,377,3)]),
  (`BUFM.PositiveBG.counterexample_on_a_disc, #[(3,393,0)]),
  (`BUFM.PositiveBG.disc_of_failure, #[(0,393,0)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.artin_kernel, #[(4,254,8), (5,254,0)]),
  (`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.away_from_cusps, #[(0,265,3), (1,267,8), (2,267,9), (8,267,0), (24,46,6)]),
  (`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.period_from_cusps, #[(0,265,3), (1,267,8), (2,267,9), (8,267,0), (27,46,6)]),
  (`BUFM.PositiveBG.Published.CuspidalData.withPrimeTests.iff, #[(0,1,0)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.local_character, #[(5,254,8), (6,254,0)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.Families.marked, #[(21,379,3), (22,379,0), (23,379,12), (26,379,4), (29,379,13), (30,379,14), (31,379,15), (32,379,26)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.start_at, #[(21,377,3), (22,377,4), (23,377,7), (32,379,4), (33,377,0), (34,345,18), (35,379,6)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.odd_marked, #[(12,326,8), (13,326,3), (14,396,146)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Selected.old_from_packet, #[(55,377,3), (59,377,0), (60,377,4), (61,377,7), (62,345,18)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.InitialCusp.polarized, #[(22,303,7), (27,303,3), (28,303,12), (29,397,6)]),
  (`BUFM.Series.presentation_from_counts, #[(8,395,3)]),
  (`BUFM.Polar.Presentation.exact_presentation, #[(50,395,3)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.prescribed_multiplier, #[(34,377,3)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Prescriptions.field_and_cusp, #[(35,377,3), (37,377,4), (38,377,7), (46,377,0), (47,377,2), (50,345,18), (51,379,6), (52,379,7)]),
  (`BUFM.Series.relative_inverse, #[(10,395,3)]),
  (`BUFM.Polar.Presentation.presentation_before_and_after_change, #[(50,395,3)]),
  (`BUFM.PositiveBG.class_starts_from_unitary_base_change, #[(0,24,0), (1,24,1), (2,24,4), (3,24,5), (4,24,6), (5,24,7), (6,24,8), (7,24,10), (8,24,11), (9,24,12), (10,24,13), (11,24,14), (12,24,15), (13,24,16), (14,24,17), (15,24,18), (16,24,19), (17,24,20), (18,24,21), (19,24,22), (20,24,23), (21,24,24), (22,24,25), (23,24,26)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.StartAt.packet, #[(21,377,3), (22,377,4), (23,377,7), (28,377,0), (29,345,18)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.initial_with_avoidance, #[(21,395,19)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Common.FromGood.at_place_together, #[(11,267,8), (13,364,0), (16,267,9), (17,267,0)]),
  (`BUFM.PositiveBG.SinglePlace.Seed.all_real_extensions, #[(6,346,29), (7,346,20), (8,346,31), (9,377,3), (10,364,0), (11,391,1), (12,346,36), (13,395,43), (14,346,30), (15,346,32), (16,347,33), (17,348,35)]),
  (`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.centerSum.read_at_ranks, #[(0,265,3), (1,267,8), (2,267,9), (9,267,0), (16,46,6)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Prescriptions.quantified_clean, #[(36,364,0), (37,364,2)]),
  (`BUFM.PositiveBG.InitialSources.odd_at_every_place, #[(0,326,3), (1,326,8), (2,396,146)]),
  (`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.period_of_transfer, #[(0,265,3), (1,267,8), (2,267,9), (8,267,0), (27,46,6)]),
  (`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.restriction_of_transfer, #[(0,265,3), (1,267,8), (2,267,9), (8,267,0), (24,46,6)]),
  (`BUFM.PositiveBG.SameSpectrum.original_detection, #[(0,6,0), (1,254,0), (2,6,12)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.forward_steinberg, #[(5,397,7), (6,254,0), (7,397,10), (8,395,39)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia.model_steinberg, #[(5,254,8), (6,254,0), (7,395,70)]),
  (`BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.Identified.Compatible.integral_inertia, #[(14,364,0)]),
  (`BUFM.PositiveBG.class_starts_from_inert_subquotients_on_one_spectrum, #[(0,7,0), (1,7,1), (2,7,4), (3,7,5), (4,7,6), (5,7,7), (6,7,8), (7,7,10), (8,7,11), (9,7,12), (10,7,13), (11,7,14), (12,7,15), (13,7,16), (14,7,17), (15,7,18), (16,7,19), (17,7,20), (18,7,21), (19,7,22), (20,7,23), (21,7,24), (22,7,25)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.dyadic_formula, #[(34,377,3)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Centered.odd_formula, #[(34,377,3)]),
  (`BUFM.PositiveBG.packet_starts_from_one_reciprocity, #[(0,25,0), (1,25,1), (2,25,4), (3,25,5), (4,25,6), (5,25,7), (6,25,8), (7,25,10), (8,25,11), (9,25,12), (10,25,13), (11,25,14), (12,25,15), (13,25,16), (14,25,17), (15,25,18), (16,25,19), (17,25,20), (18,25,21), (19,25,22), (20,25,23), (21,25,24), (22,25,25), (23,25,26)]),
  (`BUFM.PositiveBG.SameSpectrum.both_initial_cusps_with_all_comparisons, #[(0,6,0), (1,6,1), (2,6,4), (3,6,5), (4,6,6), (5,6,7), (6,6,8), (7,6,9), (8,6,10), (9,6,11), (10,6,12), (11,6,13), (12,6,14), (13,6,15), (14,6,16), (15,6,17), (16,6,18), (17,6,19), (18,6,20), (19,6,21), (20,6,22)]),
  (`BUFM.PositiveBG.class_starts_from_one_forward_local_correspondence, #[(0,15,0), (1,15,1), (2,15,4), (3,15,5), (4,15,6), (5,15,7), (6,15,8), (7,15,10), (8,15,11), (9,15,12), (10,15,13), (11,15,14), (12,15,15), (13,15,16), (14,15,17), (15,15,18), (16,15,19), (17,15,20), (18,15,21), (19,15,22), (20,15,23), (21,15,24), (22,15,25)]),
  (`BUFM.PositiveBG.prescribed_starts, #[(0,364,0), (1,344,4), (2,344,7), (3,344,14), (4,379,4), (5,386,5), (6,386,6)]),
  (`BUFM.PositiveBG.SinglePlace.FermatComparison.both_places, #[(34,364,0)]),
  (`BUFM.PositiveBG.class_starts_from_the_two_nodal_formulas_before_projection, #[(0,8,0), (1,8,1), (2,8,4), (3,8,5), (4,8,6), (5,8,7), (6,8,8), (7,8,10), (8,8,11), (9,8,12), (10,8,13), (11,8,14), (12,8,15), (13,8,16), (14,8,17), (15,8,18), (16,8,19), (17,8,20), (18,8,21), (19,8,22), (20,8,23), (21,8,24), (22,8,25)]),
  (`BUFM.Primes.Catalogue.FullSpace.Slice.triangular_dimension, #[(26,395,2), (27,395,3)]),
  (`BUFM.Primes.Catalogue.FullSpace.normalized_dimension, #[(26,395,2), (27,395,3)]),
  (`BUFM.PositiveBG.SinglePlace.Induction.universal_induced_witness, #[(6,346,29), (7,391,1), (8,395,71), (9,346,30)]),
  (`BUFM.PositiveBG.both_marked_from_one_reciprocity, #[(0,25,0), (1,25,1), (2,25,4), (3,25,5), (4,25,6), (5,25,7), (6,25,8), (7,25,10), (8,25,11), (9,25,12), (10,25,13), (11,25,14), (12,25,15), (13,25,16), (14,25,17), (15,25,18), (16,25,19), (17,25,20), (18,25,21), (19,25,22), (20,25,23), (21,25,24), (22,25,25), (23,25,26)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.through_observed_companions, #[(57,379,3), (58,379,0), (63,379,12), (80,379,4), (94,379,13)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Parameter.trace_after_transport, #[(6,254,0)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.at_the_observed_fibre, #[(61,379,3), (62,379,0), (80,379,4)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.at_the_observed_section, #[(58,379,3), (59,379,0), (75,379,4)]),
  (`BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.match_twisted_cusp, #[(6,267,8), (7,265,3), (8,267,0), (11,267,9)]),
  (`BUFM.PositiveBG.SameSpectrum.BothPolarizedCusps.forget, #[(0,1,0), (1,396,21)]),
  (`BUFM.PositiveBG.SameSpectrum.SmoothInitialFor.forget, #[(0,1,0), (1,396,22)]),
  (`BUFM.PositiveBG.SameSpectrum.BothInitialCusps.forget, #[(0,1,0), (1,396,199)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.ClassStart.on_smooth, #[(21,303,7), (24,303,3), (25,303,12), (26,397,6), (28,396,191)]),
  (`BUFM.PositiveBG.InitialSources.class_starts, #[(0,303,3), (1,303,12), (2,303,7), (3,396,146), (4,303,5), (5,303,15), (6,303,16)]),
  (`BUFM.PositiveBG.SameSpectrum.InitialFor.forget, #[(0,46,3), (1,396,84)]),
  (`BUFM.PositiveBG.InitialSources.dyadic_at_every_place, #[(0,326,3), (1,326,8), (2,396,146)]),
  (`BUFM.Reduction.InductionDomain.LaunchAny.dyadic_marked, #[(12,326,8), (13,326,3), (14,396,146)]),
  (`BUFM.PositiveBG.SameSpectrum.smooth_starts, #[(0,303,3), (1,303,12), (2,397,6), (3,303,7), (4,396,217), (5,396,191)]),
  (`BUFM.PositiveBG.SameSpectrum.keep_all_comparisons, #[(0,303,3), (1,303,12), (2,397,6), (3,303,7), (4,396,221), (5,364,0)]),
  (`BUFM.PositiveBG.SameSpectrum.retain_polarization, #[(0,303,3), (1,303,12), (2,397,6), (3,303,7), (4,396,222)])
]

def pick (vals : Array (Array Expr)) (i j : Nat) : CoreM Expr := do
  let a := vals[0]!
  let f (key : Name) := mkConst key [Level.param `u]
  if i < vals.size then return (vals[i]!)[j]!
  if i == 395 then
    if j == 19 then return mkApp (f `BUFM.StageTransfer.actualSource) (vals[377]!)[3]!
    if j == 12 then return mkApp2 (f `BUFM.StageTransfer.actualModels) a[0]! a[12]!
    if j == 70 then return mkApp2 (f `BUFM.StageTransfer.actualCorrespondence) a[0]! a[12]!
    return mkAppN (f (fresh "input" j)) a
  if i == 396 then return mkAppN (f (fresh "applyTogether" j)) a
  if i == 397 then
    if j == 1 then
      let z := vals[7]!
      return mkApp3 (f `BUFM.StageTransfer.oneLift) z[0]! z[10]! z[15]!
    if j == 2 then return (vals[103]!)[11]!
    let r := vals[7]!
    if j == 3 then return mkApp3 (f `BUFM.StageTransfer.oneAt) r[0]! r[10]! r[15]!
    if j == 4 then return mkApp3 (f `BUFM.StageTransfer.allAt) r[0]! r[10]! r[15]!
    if j == 5 then
      let s := vals[6]!
      return mkApp3 (f `BUFM.StageTransfer.atResidue) s[0]! s[8]! s[10]!
    if j == 6 then return mkApp2 (f `BUFM.PositiveBG.SameSpectrum.original) r[0]! (vals[254]!)[0]!
    if j == 7 then return mkApp (f `BUFM.StageTransfer.firstSymbols) r[0]!
    if j == 8 then return mkApp (f `BUFM.StageTransfer.firstSpectrum) r[0]!
    if j == 9 then return mkApp (f `BUFM.StageTransfer.firstPeriod) r[10]!
    if j == 10 then return mkApp (f `BUFM.StageTransfer.firstLocal) r[0]!
    if j == 11 then return mkApp (f `BUFM.StageTransfer.firstReciprocity) r[0]!
    if j == 12 then return mkApp (f `BUFM.StageTransfer.firstWeil) r[0]!
    if j == 13 then
      let s := vals[377]!
      return mkApp3 (f `BUFM.StageTransfer.primeChanges) s[3]! s[4]! s[6]!
    if j == 14 then return mkApp2 (f `BUFM.StageTransfer.recoverProducts) (vals[40]!)[3]! r[6]!
    if j == 15 then
      let t := vals[10]!
      return mkApp2 (f `BUFM.PositiveBG.Published.CuspidalData.withFixedParabolics.discrete) t[0]! t[14]!
    if j == 22 then return mkApp (f `BUFM.StageTransfer.frobenius) a[1]!
  throwError "unknown input {i} {j}"

def mixed (e : Environment) (vals : Array (Array Expr)) (start : Array Arg)
    (key n : Name) (refs : Array (Nat × Nat × Nat)) : CoreM (TheoremVal × Nat) := do
  let (v,t) ← specialized e n
  let (args,goal) := expose t `supp
  let mut fixed := #[]
  let mut inner := #[]
  let mut ys := #[]
  for k in [:args.size] do
    if let some (_,i,j) := refs.find? (fun r => r.1 == k) then
      fixed := fixed.push args[k]!.x
      ys := ys.push (← pick vals i j)
    else inner := inner.push args[k]!
  unless fixed.size == refs.size do throwError "repeated input for {n}"
  let (conclusion,actual) := specializeAt v goal args inner fixed ys
  let th : TheoremVal :=
    { name := key, type := bind start conclusion, value := bind start actual true, levelParams := [`u] }
  return (th,inner.size)


def register (d : TheoremVal) : CoreM Unit := do
  unless !d.type.hasFVar && !d.value.hasFVar && !d.type.hasMVar && !d.value.hasMVar do
    throwError "unresolved variables in {d.name}"
  addDecl (.thmDecl d)
  let some (.thmInfo h) := (← getEnv).toKernelEnv.find? d.name | throwError "not checked {d.name}"
  unless h.type == d.type && h.value == d.value do throwError "term changed {d.name}"

def audit (ns : Array Name) (s : CollectAxioms.State := {}) : CoreM CollectAxioms.State := do
  let env ← getEnv
  let mut st := s
  for n in ns do
    st := (((CollectAxioms.collect n).run env).run st).2
  for n in st.axioms do
    unless #[`propext,`Quot.sound,`Classical.choice].contains n do throwError "extra axiom {n}"
  for n in stages do
    if st.visited.contains n then throwError "used the original conclusion via {n}"
  return st

def saveRows (file header : String) (rows : Array String) : CoreM Unit :=
  IO.FS.writeFile file (String.intercalate "\n" (header :: rows.toList) ++ "\n")

def generate : CoreM Unit := do
  let env ← getEnv
  let contexts ← stages.mapM (theoremAt env)
  let a := contexts[0]!
  let mut paths : Array String := #[]
  let mut roots := #[]
  for i in [:stages.size - 1] do
    let f := contexts[i]!
    let g := contexts[i+1]!
    let d := step i f g
    let c := compose (i+1) a g
    paths := paths.push s!"{i}\t{f.name}\t{(columns f.type).size}\t{g.name}\t{(columns g.type).size}\t{d.name}\t{c.name}"
    register d
    register c
    roots := roots.push d.name |>.push c.name
  logInfo m!"Kernel checked {roots.size} adjacent and composite transfers"
  let mut rows : Array String := #[]
  for (n,isProof) in objectives, j in [:objectives.size] do
    let (r,i) ← derive env contexts (j+1) n isProof
    register r
    roots := roots.push r.name
    rows := rows.push s!"{j+1}\t{n}\t{isProof}\t{i}\t{stages[i]!}\t{r.name}"
  logInfo m!"Kernel checked {objectives.size} context projections"
  let old ← audit roots
  for n in #[`BUFM.PositiveBG.Torsion, `BUFM.PositiveBG.Boston.Inertial, `BUFM.PositiveBG.Boston.FiniteImage] do
    if old.visited.contains n then throwError "depends on the target statement {n}"
  logInfo m!"Inputs checked. Axioms {old.axioms}"

  let start := (expose a.type `context).1
  let (vals,rowsA,inputNames) ← splitPath contexts start fun d => do
    addDecl d
    let [n] := d.getNames | throwError "nonatomic declaration"
    let some c := (← getEnv).toKernelEnv.find? n | throwError "did not check {n}"
    if c.isUnsafe || c.isPartial then throwError "unsafe or partial {n}"
  let explicitInputs ← audit inputNames old
  for n in #[`BUFM.PositiveBG.Torsion, `BUFM.PositiveBG.Boston.Inertial, `BUFM.PositiveBG.Boston.FiniteImage] do
    if explicitInputs.visited.contains n then throwError "used target in an input {n}"
  logInfo m!"Checked concrete data on {vals.size} contexts. Axioms {explicitInputs.axioms}"
  saveRows "actual-inputs.tsv" "stage\tsource\tbinderNumber\tname\tkind\targument" rowsA

  let mut next := #[]
  let mut count := 0
  let mut supplied : Array String := #[]
  for (n,bs) in bindings, j in [:bindings.size] do
    let th ← onSupplement env a (j+1) n bs
    register th
    for (i,code) in bs do
      let input := if code == 0 then "withSymbols" else if code == 1 then "B"
        else if code == 2 then "frobenius" else toString (fresh "input" (code-2))
      supplied := supplied.push s!"{j+1}\t{n}\t{i+1}\t{input}\t{th.name}"
    count := count+bs.size
    next := next.push th.name
  let fin ← audit next explicitInputs
  logInfo m!"Kernel checked {bindings.size} specializations for {count} parameters. Axioms {fin.axioms}"

  saveRows "stage-transfers.tsv" "edge\tsource\tbinders\ttarget\tbindersNext\tadjacent\tfromFirst" paths
  saveRows "supplied-inputs.tsv" "input\tname\tproposition\tstage\tsource\tcertificate" rows
  saveRows "specialized-steps.tsv" "step\tname\tbinderNumber\tsupplied\tcertificate" supplied

  let mut certs := #[]
  let mut mixedRows := #[]
  let mut total := 0
  let mut full := 0
  for (n,bs) in mixedPlan, j in [:mixedPlan.size] do
    let (th,r) ← mixed env vals start (fresh "applyTogether" (j+1)) n bs
    register th
    certs := certs.push th.name
    total := total + bs.size
    if r == 0 then full := full+1
    for (k,i,l) in bs do
      let value ← pick vals i l
      let src := if i < stages.size then toString stages[i]! else "derived"
      let arg := if i < stages.size then toString (l+1) else "-"
      let h := if value.isFVar then toString (vals[0]!.idxOf value+1) else toString value.getAppFn.constName!
      mixedRows := mixedRows.push s!"{j+1}\t{n}\t{k+1}\t{r}\t{src}\t{arg}\t{h}\t{th.name}"
  let finish ← audit certs fin
  logInfo m!"Kernel checked {mixedPlan.size} joint applications, {total} inputs, {full} entire. Axioms {finish.axioms}"
  saveRows "joint-steps.tsv" "step\tname\tbinderNumber\tremaining\tsource\tstageBinder\targument\tcertificate" mixedRows

run_cmd Elab.Command.liftCoreM generate

end HypothesisTransfer

