import FixedAccuracy
import CoreBatch13112




/-! # The completed field, its rational scalars, and one chosen primitive root -/

noncomputable section
namespace BUFM.Sen.Concrete
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false
open BUFM.PositiveBG
open BUFM.PositiveBG.SinglePlace.Hodge TateFixed Inertial RationalSen
open BUFM.PositiveBG.Crystalline.Rational OverUnramified
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open BUFM.Sen BUFM.FixedField
open scoped Classical
attribute [local instance] cpBase
variable {p : ℕ} [hp : Fact p.Prime] {M : IntermediateField ℚ_[p] (A p)}
attribute [local instance] compact_full compact ultra
variable [FiniteDimensional ℚ_[p] M]
open Logarithm.Change.Ground Radicals Tilt Division Fontaine
open IsLocalRing
attribute [local instance] perfect_residue

variable (M)

def system : Action (group M) (C p) where
  act := σ
  unit x := by change operation (standardCp p) 1 x = x;rw [map_one];rfl
  comp g h x := by
    change operation (standardCp p) (g.val*h.val) x = _
    rw [map_mul];rfl
  norm g x := norm_action _ _ _
  detect := detect
  lift := lift_unit
  small := ⟨p,fun g ↦ map_natCast _ _,p_nonzero p,p_pos p⟩
  gap := gap

theorem ax : (system M).Approx ((p:ℝ)^2) := accuracy

def scalars : Sen.Rational.Scalars (system M) p where
  val := algebraMap ℚ_[p] (C p)
  norm := rational_magnitude (standardCp p)
  fixed g x := (auto (standardCp p) g.val).commutes x

theorem roots : ∃ (R : Roots (C p) p) (V : OpenSubgroup (group M)),
    R.z ∈ (system M).K V := by
  letI : NeZero (p*p) := ⟨(mul_pos hp.out.pos hp.out.pos).ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (A p) (p*p)
  let E := IntermediateField.adjoin ℚ_[p] ({z} : Set (A p))
  letI : FiniteDimensional ℚ_[p] E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R:=ℚ_[p]) z)
  let V : OpenSubgroup (group M) := ⟨E.fixingSubgroup.comap (group M).subtype,
    E.fixingSubgroup_isOpen.preimage continuous_subtype_val⟩
  have h₁ : (emb (standardCp p) z)^(p*p) = 1 := by rw [← map_pow,hz.pow_eq_one,map_one]
  have h₂ : (emb (standardCp p) z)^p ≠ 1 := by
    rw [← map_pow]
    intro he
    exact hz.pow_ne_one_of_pos_of_lt hp.out.pos
      (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.out.one_lt hp.out.pos)
      ((emb (standardCp p)).injective (he.trans (map_one _).symm))
  refine ⟨⟨hp.out,p_pos p,emb (standardCp p) z,h₁,h₂⟩,V,?_⟩
  intro g hg
  exact (on_base _ g.val _).trans (congrArg (emb (standardCp p))
    ((E.mem_fixingSubgroup_iff g.val).mp hg _ (IntermediateField.mem_adjoin_simple_self _ _)))

end BUFM.Sen.Concrete
end
