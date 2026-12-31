import CoreBatch19102
import CoreBatch10564



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 290000
variable {p : ℕ} [Fact p.Prime]
open BUFM.Periods.Truncated
namespace Radicals.Tilt
open IsLocalRing
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace Division.Fontaine.LT
open BUFM.PositiveBG.Specialization.NormExtension UniformSpace
open BUFM.Periods.DivisionTower
open Fundamental BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image
attribute [local instance] wint aint
open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing
set_option maxHeartbeats 4800000
set_option maxRecDepth 6800

open BUFM.Periods.Specializations Filter

attribute [local instance] valuation_ground fractions_ground
variable {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B]
    [ValuationRing B] [Algebra (Inertial.O p) B]
local notation "S" => Sample (Inertial.O p) B

theorem witt_tails (p : ℕ) [Fact p.Prime] : Tails p (Witt p) := by
  refine tails_of_series ?_ (fun a ↦ series_sums (π:=(p:Witt p)) a)
  intro x hx
  apply IsHausdorff.haus (I:=Ideal.span {(p:Witt p)}) inferInstance
  intro n
  rw [SModEq.sub_mem,sub_zero,smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact hx n

theorem xi_nonzero (p : ℕ) [Fact p.Prime] : ξ p≠0 := by
  intro he
  exact (reflected p).regular (by rw [he,map_zero])

theorem theta_kernel_iff (x : Witt p) : th p x=0 ↔ ξ p ∣ x := by
  rw [←Ideal.mem_span_singleton,←kernel,RingHom.mem_ker]
  exact ⟨fun h ↦ congrArg Subtype.val h,fun h ↦ Subtype.ext h⟩

theorem crystal_reduction (p : ℕ) [Fact p.Prime] :
    Reduction2 p (toPlus p) (toA p) (ξ p) := by
  haveI : IsDomain (Witt p) := (toA_injective p).isDomain _
  exact reduce_square (disk_sep p) (disk_prime p) (xi_nonzero p) theta_kernel_iff
    (fun w hw ↦ power_reflect w 2 hw) mod_square

abbrev crystals (p : ℕ) [Fact p.Prime] (B : Type u) [CommRing B] [IsDomain B] [IsLocalRing B]
    [ValuationRing B] [Algebra (Inertial.O p) B] : Families (Sample (Inertial.O p) B) (Acris p) :=
  (crystal_reduction p).families (digits p B)

theorem crystal_input {g : S → Witt p} (h : (digits p B).valid g) :
    (crystals p B).valid (fun w ↦ input p (g w)) :=
  (crystal_reduction p).image _ h

theorem crystal_residue {g : S → Acris p} (h : (crystals p B).valid g) :
    (bounded p B).valid (fun w ↦ residueA p (g w)) := by
  obtain ⟨y,hy,he⟩ := h
  have ee : (fun w ↦ residueA p (g w))=(fun w ↦ th p (y w)) :=
    funext fun w ↦ mod_square_eq _ _ (he w)
  rw [ee]
  exact digit_residue hy

theorem crystal_geometric (a : S → ℕ → Acris p) (x : S → Acris p)
    (ha : ∀ n, (crystals p B).valid (fun w ↦ a w n))
    (hx : ∀ w : S, Converges p (fun n ↦ (p:Acris p)^n*a w n) (x w)) :
    (crystals p B).valid x :=
  (crystal_reduction p).geometric (digits p B) (witt_tails p)
    (tilts p B).witt_closed ha hx



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end
