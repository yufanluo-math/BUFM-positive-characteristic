import CoreBatch13106
import CoreBatch10822


-- WittAlgebraic
section



/-! # Agreement with the chosen algebraic unramified extension -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open BUFM.PositiveBG BUFM.PositiveBG.SinglePlace.Hodge TateFixed Inertial
open BUFM.PositiveBG.Crystalline.Rational OverUnramified
open Logarithm.Change.Ground Radicals Tilt Division Fontaine
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open scoped nonZeroDivisors
attribute [local instance] cpBase perfect_residue

theorem w_root {x : maximalUnramified p} (h : torsionLift x) :
    emb (standardCp p) x.val ∈ (nr p).fieldRange := by
  obtain ⟨a,he,ha⟩ := h
  obtain ⟨z,hz,hw⟩ := Tilt.lift_rep ha
  refine ⟨algebraMap (W₀ p) (k₀ p) (Constants.lift a),?_⟩
  rw [nr_witt,w,RingHom.comp_apply,← hw,Fontaine.eval,hz,he]

theorem w_base (x : ℚ_[p]) :
    algebraMap ℚ_[p] (standardCp p).C x ∈ (nr p).fieldRange := by
  have hi (a : ℤ_[p]) :
      algebraMap ℚ_[p] (standardCp p).C (algebraMap ℤ_[p] ℚ_[p] a) ∈ (nr p).fieldRange := by
    refine ⟨algebraMap (W₀ p) (k₀ p) (Constants.base p a),?_⟩
    rw [nr_witt,w,RingHom.comp_apply,scalars_eq,integral_scalar]
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A:=ℤ_[p]) x
  rw [map_div₀]
  exact Subfield.div_mem _ (hi a) (hi b)

theorem w_algebraic (x : maximalUnramified p) :
    emb (standardCp p) x.val ∈ (nr p).fieldRange := by
  have hx : x ∈ Algebra.adjoin ℚ_[p] {z : maximalUnramified p | torsionLift z} := by
    rw [← IntermediateField.adjoin_algebraic_toSubalgebra
      (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z)]
    exact root_generation x
  apply Algebra.adjoin_induction (p := fun z _ ↦ emb (standardCp p) z.val ∈ (nr p).fieldRange)
    _ _ _ _ hx
  · exact fun _ h ↦ w_root h
  · exact fun r ↦ w_base r
  · intro a b _ _ ha hb
    rw [IntermediateField.coe_add,map_add]
    exact Subfield.add_mem _ ha hb
  · intro a b _ _ ha hb
    rw [IntermediateField.coe_mul,map_mul]
    exact Subfield.mul_mem _ ha hb

end BUFM.FixedField
end

end


-- WittFixed
section



/-! # All inertia invariants in the completed algebraic closure -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open BUFM.PositiveBG BUFM.PositiveBG.SinglePlace.Hodge TateFixed Inertial
open BUFM.PositiveBG.Crystalline.Rational OverUnramified
open Logarithm.Change.Ground Radicals Tilt Division Fontaine
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open scoped nonZeroDivisors
attribute [local instance] cpBase perfect_residue

theorem w_fixed {g : G p} (hg : Inertia g) (a : W₀ p) :
    operation (standardCp p) g (w p a) = w p a := by
  change auto (standardCp p) g (theta p (Tilt.inclusion p a)) = theta p (Tilt.inclusion p a)
  rw [← Fontaine.equivariant,Tilt.natural,Constants.inertia_witt hg]

theorem nr_fixed {g : G p} (hg : Inertia g) (z : k₀ p) :
    operation (standardCp p) g (nr p z) = nr p z := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A:=W₀ p) z
  rw [map_div₀,map_div₀,nr_witt,nr_witt,w_fixed hg,w_fixed hg]

theorem cp_inertia (x : (standardCp p).C) :
    (∀ g : G p, Inertia g → operation (standardCp p) g x = x) ↔
    ∃ z : k₀ p, nr p z = x := by
  constructor
  · intro hx
    have h := (fixed_iff (standardCp p) (maximalUnramified p) x).mp
      (by rw [OverUnramified.fixing];exact hx)
    refine closure_minimal ?_ (nr_closed p) h
    rintro _ ⟨z,rfl⟩
    exact w_algebraic z
  · rintro ⟨z,rfl⟩ g hg
    exact nr_fixed hg z

end BUFM.FixedField
end

end
