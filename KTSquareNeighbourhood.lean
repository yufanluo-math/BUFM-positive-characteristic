import KTLocalSquare
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx.Quadratic
universe u v
open scoped Classical NumberField
open NumberField Reduction Primes Completions Avoidance
open SinglePlace.Induction FiniteUnits CompletedPoints Approximation
open Module Function Filter Topology
variable {K : Type u} [Field K] [NumberField K] {v : Place K}

open SinglePlace.Induction.LocalIntegers

theorem radius_nonsquare (x : Values) : radius ≠ x^2 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [radius]
  | coe a =>
    rw [radius,← WithZero.coe_pow]
    intro h
    have hh := congrArg Multiplicative.toAdd (WithZero.coe_inj.mp h)
    rw [toAdd_pow,two_smul,toAdd_ofAdd] at hh
    omega

theorem nonsquare (v : Place K) : ∃ x : (finiteTarget v).F, ¬ IsSquare x := by
  obtain ⟨π,hπ⟩ := (FiniteUnits.spectrum v).valuation_exists_uniformizer K
  have hp : W (fieldAt v) (intoField v π) = radius := (global_value v π).trans hπ
  refine ⟨intoField v π,?_⟩
  intro h
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp h
  rw [hx,map_pow] at hp
  exact radius_nonsquare _ hp.symm

def avoids (v : Place K) (u : K) : Set (finiteTarget v).F :=
  {x | ¬ IsSquare (x^2 - (finiteTarget v).into u)}

theorem avoids_open (v : Place K) (u : K) : IsOpen (avoids v u) := by
  exact ((square_closed (F:=(finiteTarget v).F)).preimage (f:=fun x ↦ x^2 - (finiteTarget v).into u)
      (by fun_prop)).isOpen_compl

theorem avoids_nonempty (v : Place K) {u : K} (hu : u ≠ 0) : (avoids v u).Nonempty := by
  obtain ⟨x,hx⟩ := nonsquare v
  have hp := RationalSet.prime v
  letI : CharZero (finiteTarget v).F := charZero_of_injective_algebraMap (algebraMap K _).injective
  exact test_local (F:=(finiteTarget v).F) hp.pos ((actual v).place.at_prime hp rfl) hx
    ((map_ne_zero (finiteTarget v).into).mpr hu)

#print axioms avoids_nonempty
end BUFM.PositiveBG.Specialization.Approx.Quadratic
end
