import CoreBatch00563
import CoreBatch10781
import Packed743.B0051
import Packed743.B0050
import Packed743.B0049
import Packed743.B0046
import Packed743.B0005
import CoreBatch00477
import Packed743.B0027


-- Extended755.E380
section




/-! # Inducing the centered line characters at the given place -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {v : Place K} {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
open CuspidalBlocks Jacquet.Parabolic Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace

open FullComponents.LocalFactors FullComponents.LocalFactors.LocalSupport
open Jacquet.Rect Control.Steinberg Panel.OppositeFlags

def centeredLines (v : Place K) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    ι → (panel v).Fˣ →* ULift.{u} ℂ :=
  cancelAxis (UpperPoints.atPrime v ι 1) (panelVal v)
    (ComplexRoots.root (complexLift.{u}).toRingHom v).ne_zero

theorem ordinaryFlags_factor (v : Place K) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    subquotient (blocks ι) (fun _ ↦ 0)
      (fun i ↦ single (v:=v) (centeredLines v ι i)) (ordinaryFlags v ι) := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  apply from_principal_factor
  dsimp only [centeredLines]
  rw [remove_delta]
  exact flag_factor (ULift.{u} ℂ) (panel v) (steps ι (panel v).F)

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- Extended755.E381
section



/-! # Computing the Weil trace of the flag quotient on its character lines -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {v : Place K} {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
open CuspidalBlocks Jacquet.Parabolic Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace

open FullComponents.LocalFactors FullComponents.LocalFactors.LocalSupport
open Jacquet.Rect Control.Steinberg Panel.OppositeFlags
open LocalWD

theorem centeredLines_open (v : Place K) (i : ι) :
    letI := (placeTopology v).top
    letI := (placeTopology v).ring
    IsOpen ((centeredLines v ι i).ker : Set (panel v).Fˣ) := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  apply Subgroup.isOpen_of_mem_nhds
  have h := ((placeTopology v).unit_open (panelVal v)).mem_nhds
    (x:=(1 : (panel v).Fˣ)) (panelVal v).toDiscrete.one
  apply Filter.mem_of_superset h
  intro g hg
  change (panelVal v).order g = 0 at hg
  change centeredLines v ι i g = 1
  simp only [centeredLines,cancelAxis,MonoidHom.coe_mk,OneHom.coe_mk,hg,mul_zero,zpow_zero]

theorem centeredLines_simple (v : Place K) (i : ι) :
    (single (v:=v) (centeredLines v ι i)).simple :=
  single_simple _ (centeredLines_open v i)

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {v : Place K} {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
open CuspidalBlocks Jacquet.Parabolic Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace

open FullComponents.LocalFactors FullComponents.LocalFactors.LocalSupport
open Jacquet.Rect Control.Steinberg Panel.OppositeFlags
open LocalWD

theorem centeredLines_value (v : Place K) (i : ι) (x : (panel v).Fˣ) :
    toComplex (v:=v) complexLift (centeredLines v ι i) x =
      (sqrtNorm v).val ^
        (Torus.exponent ((UpperPoints.atPrime v ι 1).e i) * (panelVal v).order x) := by
  change complexLift.{u}.symm (complexLift.{u} (sqrtNorm v).val ^
    (Torus.exponent ((UpperPoints.atPrime v ι 1).e i) * (panelVal v).order x)) = _
  rw [map_zpow₀,RingEquiv.symm_apply_apply]

theorem ordinaryFlags_trace [Nonempty ι] (L : SmoothAssignment v R₂)
    (h : (ordinaryFlags v ι).simple) (g : group (reference v)) :
    ((L.param _ h).r g).val.trace =
      ∑ i : Fin (Fintype.card ι), (sqrtNorm v).val ^ (Torus.exponent i *
        (panelVal v).order ((R₂.atFrob (reference v)).toUnits g)) := by
  refine (L.trace _ h (lines (centeredLines v ι) (centeredLines_simple v))
    (ordinaryFlags_factor v ι) g).trans ?_
  apply Fintype.sum_equiv (UpperPoints.atPrime v ι 1).e.toEquiv
  intro i
  have H := single_cusp (centeredLines_simple v i)
  refine (line_det_trace (Fintype.card_eq_one_iff.mpr ⟨PUnit.unit,fun _ ↦ rfl⟩)
    _ g).trans ?_
  exact (L.centre _ H _ (single_central _) g).trans (centeredLines_value v i _)

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- Extended755.E382
section


/-! # Inertial and geometric evaluations of the character sum -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {v : Place K} {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
open CuspidalBlocks Jacquet.Parabolic Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace

open FullComponents.LocalFactors FullComponents.LocalFactors.LocalSupport
open Jacquet.Rect Control.Steinberg Panel.OppositeFlags
open LocalWD

theorem flags_geometric [Nonempty ι] (L : SmoothAssignment v R₂)
    (h : (ordinaryFlags v ι).simple) :
    ((L.param _ h).r (frob (reference v))⁻¹).val.trace =
      ∑ i : Fin (Fintype.card ι), (sqrtNorm v).val ^ Torus.exponent i := by
  rw [ordinaryFlags_trace]
  have hz : (panelVal (reference v).v).order
      ((R₂.atFrob (reference v)).toUnits (frob (reference v))⁻¹) = 1 := by
    rw [map_inv,(panelVal (reference v).v).inverse,
      (R₂.atFrob (reference v)).valuation,neg_neg]
  simp only [show (panelVal v).order _ = 1 from hz,mul_one]

theorem flags_inertia_trace [Nonempty ι] (L : SmoothAssignment v R₂)
    (h : (ordinaryFlags v ι).simple) (x : inertia (reference v).w) :
    ((L.param _ h).r (LocalWeil.incl (reference v) x)).val.trace = (Fintype.card ι : ℂ) := by
  rw [ordinaryFlags_trace]
  have hz : (panelVal (reference v).v).order ((R₂.atFrob (reference v)).toUnits
      (LocalWeil.incl (reference v) x)) = 0 := by
    rw [(R₂.atFrob (reference v)).restriction,(panelVal (reference v).v).zero_units]
  simp only [show (panelVal v).order _ = 0 from hz,mul_zero,zpow_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- Extended755.E383
section


/-! # The trace of the averaging projection and the top monodromy power -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {v : Place K} {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
open CuspidalBlocks Jacquet.Parabolic Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace

open FullComponents.LocalFactors FullComponents.LocalFactors.LocalSupport
open Jacquet.Rect Control.Steinberg Panel.OppositeFlags
open LocalWD

theorem scalar_from_inertial_traces {n : ℕ} (hn : 0 < n)
    (H : Subgroup (GL (Fin n) ℂ)) [Fintype H]
    (h : ∀ g : H, g.val.val.trace = (n : ℂ)) (g : H) : g.val = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let q := (Fintype.card H : ℂ)
  have hq : q ≠ 0 := by unfold q; exact_mod_cast (Fintype.card_ne_zero (α:=H))
  let T : Matrix (Fin n) (Fin n) ℂ := q⁻¹ • ∑ a : H, a.val.val
  have inv (b : H) : b.val.val * T = T := by
    unfold T
    rw [mul_smul_comm, Finset.mul_sum]
    exact congrArg (q⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft b) (fun a : H ↦ a.val.val))
  have hp : T*T = T := by
    conv_lhs => lhs; unfold T
    rw [smul_mul_assoc,Finset.sum_mul]
    simp only [inv,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ]
    change q⁻¹ • (q • T) = T
    rw [inv_smul_smul₀ hq]
  have ht : T.trace = (n : ℂ) := by
    unfold T
    rw [Matrix.trace_smul,Matrix.trace_sum]
    simp only [h,Finset.sum_const,Finset.card_univ]
    change q⁻¹ * (Fintype.card H • (n : ℂ)) = _
    rw [nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hq,one_mul]
  have hc : T.charpoly = (1 : Matrix (Fin n) (Fin n) ℂ).charpoly := by
    apply TracePairing.charpoly
    intro k hk
    have hd : T^k = T := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      clear hk
      induction a with
      | zero => exact pow_one T
      | succ a ih => rw [pow_succ,ih,hp]
    rw [hd,one_pow,ht,Matrix.trace_one,Fintype.card_fin]
  have hu : IsUnit T := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_eq_sign_charpoly_coeff,hc,
      ← Matrix.det_eq_sign_charpoly_coeff,Matrix.det_one]
    exact isUnit_one
  exact Units.ext (hu.mul_right_cancel ((inv g).trans (one_mul _).symm))

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {v : Place K} {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
open CuspidalBlocks Jacquet.Parabolic Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace

open FullComponents.LocalFactors FullComponents.LocalFactors.LocalSupport
open Jacquet.Rect Control.Steinberg Panel.OppositeFlags
open LocalWD

theorem flags_inertia [Nonempty ι] (L : SmoothAssignment v R₂)
    (h : (ordinaryFlags v ι).simple) :
    (L.param _ h).r.comp (LocalWeil.incl (reference v)) = 1 := by
  letI : CompactSpace (inertia (reference v).w) := compact_inertia _
  let A := (L.param _ h).r.comp (LocalWeil.incl (reference v))
  let H := A.range
  letI : Fintype H := (L.param _ h).lc.range_finite.fintype
  have ht : ∀ g : H, g.val.val.trace = (Fintype.card ι : ℂ) := by
    rintro ⟨_,i,rfl⟩
    exact flags_inertia_trace L h i
  apply MonoidHom.ext
  intro i
  exact scalar_from_inertial_traces Fintype.card_pos H ht ⟨A i,i,rfl⟩

theorem flags_special [Nonempty ι] (L : SmoothAssignment v R₂)
    (h : (ordinaryFlags v ι).simple)
    (hN : (L.param _ h).N ^ (Fintype.card ι - 1) ≠ 0) :
    (L.param _ h).label.special := by
  have hn := Fintype.card_pos (α:=ι)
  refine ⟨flags_inertia L h,(L.param _ h).nil hn,?_⟩
  intro d hd he
  change (L.param _ h).N ^ d = 0 at he
  apply hN
  exact pow_eq_zero_of_le (by omega : d ≤ Fintype.card ι - 1) he

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- Extended755.E384
section





/-! # The geometric trace fixes the scale of the entire flag chain -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {v : Place K} {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
open CuspidalBlocks Jacquet.Parabolic Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace

open FullComponents.LocalFactors FullComponents.LocalFactors.LocalSupport
open Jacquet.Rect Control.Steinberg Panel.OppositeFlags
open LocalWD
variable {n : ℕ}

theorem trace_in_chain {A : Parameter (reference v) n} {x : ℂˣ} (h : A.orderedChain x) :
    (A.r (frob (reference v))⁻¹).val.trace =
      (∑ i : Fin n, (Primes.norm v : ℂ) ^ (n-1-i.val)) * x.val := by
  obtain ⟨_,B,hB,_,_⟩ := h
  rw [← linear_trace,LinearMap.trace_eq_matrix_trace ℂ B,Matrix.trace,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Matrix.toLin'_apply,hB]
  simp only [map_smul,Basis.repr_self,Finsupp.smul_apply,Finsupp.single_eq_same,
    smul_eq_mul,mul_one]
  rfl

theorem nonzero_norm_sum (v : Place K) (hn : 0 < n) :
    (∑ i : Fin n, (Primes.norm v : ℂ) ^ (n-1-i.val)) ≠ 0 := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h : 0 < ∑ i : Fin n, (Primes.norm v : ℕ) ^ (n-1-i.val) := by
    exact Finset.sum_pos (fun _ _ ↦ pow_pos (by have := positive_norm v; omega) _)
      Finset.univ_nonempty
  exact_mod_cast h.ne'

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {v : Place K} {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
open CuspidalBlocks Jacquet.Parabolic Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace

open FullComponents.LocalFactors FullComponents.LocalFactors.LocalSupport
open Jacquet.Rect Control.Steinberg Panel.OppositeFlags
open LocalWD
variable {n : ℕ}

theorem centered_sum (v : Place K) (n : ℕ) :
    (∑ i : Fin n, (sqrtNorm v).val ^ Torus.exponent i) =
      (∑ i : Fin n, (Primes.norm v : ℂ) ^ (n-1-i.val)) *
        (sqrtNorm v ^ (1 - (n : ℤ))).val := by
  rw [Finset.sum_mul,Units.val_zpow_eq_zpow_val]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sqrt_square v,← pow_mul,← zpow_natCast,← zpow_add₀ (sqrtNorm v).ne_zero]
  congr 1
  unfold Torus.exponent
  push_cast
  omega

theorem flags_ordered [Nonempty ι] (L : SmoothAssignment v R₂)
    (h : (ordinaryFlags v ι).simple)
    (hN : (L.param _ h).N ^ (Fintype.card ι - 1) ≠ 0) :
    (L.param _ h).orderedChain (sqrtNorm v ^ (1 - (Fintype.card ι : ℤ))) := by
  obtain ⟨x,hx⟩ := (L.param _ h).ordered_of_regular Fintype.card_pos (flags_special L h hN)
  have hx' := trace_in_chain hx
  rw [flags_geometric L h,centered_sum] at hx'
  have e : sqrtNorm v ^ (1 - (Fintype.card ι : ℤ)) = x :=
    Units.ext (mul_left_cancel₀ (nonzero_norm_sum v Fintype.card_pos) hx')
  rw [e]
  exact hx

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- Extended755.E388
section




/-! # Excluding shorter chains by a simultaneous Weil and monodromy projector -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {v : Place K} {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
open CuspidalBlocks Jacquet.Parabolic Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace

open FullComponents.LocalFactors FullComponents.LocalFactors.LocalSupport
open Jacquet.Rect Control.Steinberg Panel.OppositeFlags
open LocalWD
variable {n : ℕ}
open SatakePolynomial SatakePolynomial.StringProjection
variable {z : Frobenius K}

def noSummand (A : Parameter z n) : Prop :=
  ∀ P : Module.End ℂ (Fin n → ℂ),
    (∀ g, Commute P (toLin' (A.r g).val)) → Commute P (toLin' A.N) →
      IsIdempotentElem P → P = 0 ∨ P = 1

theorem inertia_free_degree (R₂ : LocalWeil.Reciprocity R₁) {A : Parameter z n}
    (hu : A.r.comp (LocalWeil.incl z) = 1) (g : group z) :
    A.r g = A.r (frob z)⁻¹ ^ exponentAt R₂ z g := by
  let e : ULift.{u} (GL (Fin n) ℂ) ≃* GL (Fin n) ℂ := MulEquiv.ulift
  let r := e.symm.toMonoidHom.comp A.r
  have hh : ∀ i, r (LocalWeil.incl z i) = 1 := by
    intro i
    have he : A.r (LocalWeil.incl z i) = 1 := DFunLike.congr_fun hu i
    rw [MonoidHom.comp_apply,he,map_one]
  have he := congrArg e (via_degree r hh R₂ g)
  simp only [r,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,map_zpow,
    MulEquiv.apply_symm_apply] at he
  exact he

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {v : Place K} {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
open CuspidalBlocks Jacquet.Parabolic Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace

open FullComponents.LocalFactors FullComponents.LocalFactors.LocalSupport
open Jacquet.Rect Control.Steinberg Panel.OppositeFlags
open LocalWD
variable {n : ℕ}
open SatakePolynomial SatakePolynomial.StringProjection
variable {z : Frobenius K}

theorem noSummand.indecomposable_pair (R₂ : LocalWeil.Reciprocity R₁)
    {A : Parameter z n} (h : noSummand A) (hu : A.r.comp (LocalWeil.incl z) = 1) :
    StringProjection.indecomposable (toLin' (A.r (frob z)⁻¹).val) (toLin' A.N) := by
  intro P hf hn hp
  refine h P (fun g ↦ ?_) hn hp
  have h' : Commute (Matrix.toLinAlgEquiv'.symm P) (A.r (frob z)⁻¹).val := by
    have e := hf.map Matrix.toLinAlgEquiv'.symm
    change Commute _ (Matrix.toLinAlgEquiv'.symm
      (Matrix.toLinAlgEquiv' (A.r (frob z)⁻¹).val)) at e
    rw [AlgEquiv.symm_apply_apply] at e
    exact e
  have e := (h'.units_zpow_right (exponentAt R₂ z g)).map Matrix.toLinAlgEquiv'
  rw [AlgEquiv.apply_symm_apply,← inertia_free_degree R₂ hu g] at e
  exact e

theorem noSummand.last_power (R₂ : LocalWeil.Reciprocity R₁)
    {A : Parameter z n} (h : noSummand A) (hu : A.r.comp (LocalWeil.incl z) = 1)
    (hs : A.FrobeniusSemisimple) (hn : 0 < n) : A.N ^ (n-1) ≠ 0 := by
  let N := Matrix.toLinAlgEquiv' A.N
  let F := Matrix.toLinAlgEquiv' (A.r (frob z)⁻¹).val
  obtain ⟨B,a,he⟩ := eigenbasis hs
  have hb : ∀ i, F (B i) = a i • B i := he
  have hf : Function.Injective F :=
    Matrix.mulVec_injective_iff_isUnit.mpr (A.r (frob z)⁻¹).isUnit
  have hq := positive_norm z.v
  have hd : Function.Injective fun i : ℕ ↦ (Primes.norm z.v : ℂ)^i := by
    intro i j hij
    apply (pow_right_strictMono₀ hq).injective
    dsimp only at hij ⊢
    exact_mod_cast hij
  have hr (v) : N (F v) = (Primes.norm z.v : ℂ) • F (N v) := by
    simp only [N,F,Matrix.toLinAlgEquiv'_apply,Matrix.mulVec_mulVec,A.geom_covariance,
      Matrix.smul_mulVec_assoc]
  have dim : finrank ℂ (Fin n → ℂ) = n := by rw [finrank_pi,Fintype.card_fin]
  have e := top_power B hb hf (h.indecomposable_pair R₂ hu) hr hd
    (by exact_mod_cast (lt_trans Nat.zero_lt_one hq).ne') (dim.symm ▸ hn)
  rw [dim] at e
  intro he'
  exact e (by change Matrix.toLinAlgEquiv' A.N ^ (n-1) = 0; rw [← map_pow,he',map_zero])

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- Extended755.E389
section


/-! # The unshifted correspondence on the ordinary flags -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {v : Place K} {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
open CuspidalBlocks Jacquet.Parabolic Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace

open FullComponents.LocalFactors FullComponents.LocalFactors.LocalSupport
open Jacquet.Rect Control.Steinberg Panel.OppositeFlags
open LocalWD
variable {n : ℕ}
open SatakePolynomial SatakePolynomial.StringProjection
variable {z : Frobenius K}

theorem centered_of_indecomposable [Nonempty ι] (L : SmoothAssignment v R₂)
    (h : (ordinaryFlags v ι).simple) (hd : noSummand (L.param _ h)) :
    (L.param _ h).orderedChain (sqrtNorm v ^ (1 - (Fintype.card ι : ℤ))) :=
  flags_ordered L h (hd.last_power R₂ (flags_inertia L h) (L.normal _ h) Fintype.card_pos)

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- Extended755.E390
section



/-! # The forward correspondence before computing the flag string -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

open Control.Steinberg Rect
variable {V W : LocalSpace (panel b) ι}

open scoped Classical

structure DiscreteFlagsAt (b : Place N) (R : LocalWeil.Reciprocity R₁)
    extends SmoothAssignment b R where
  onto : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (D : Parameter (reference b) (Fintype.card ι)), D.FrobeniusSemisimple →
      ∃ (V : LocalSpace (panel b) ι) (h : V.simple), (param V h).label = D.label
  injective : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V W : LocalSpace (panel b) ι) (h : V.simple) (h' : W.simple),
    (param V h).label = (param W h').label →
      ∃ e : V.space ≃ₗ[ULift.{u} ℂ] W.space, ∀ g x, e (V.r g x) = W.r g (e x)
  spherical : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.simple),
    HasFixed V.compact.act ↔ Parameter.LocalClass.spherical (param V h).label
  flags : ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι],
    ∃ h : (ordinaryFlags b ι).simple,
      noSummand (param (ordinaryFlags b ι) h)
  twist : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.simple) (α : ℂˣ),
    (param (changeScalar V α) (changeScalar_simple h α)).label =
      (unramShift R α (param V h)).label

def DiscreteFlagsAt.correspondence (L : DiscreteFlagsAt b R) : CorrespondenceAt b R where
  toSmoothAssignment := L.toSmoothAssignment
  onto := L.onto
  injective := L.injective
  spherical := L.spherical
  twist := L.twist
  flags ι _ _ _ := by
    obtain ⟨h,hd⟩ := L.flags ι
    exact ⟨h,centered_of_indecomposable L.toSmoothAssignment h hd⟩

end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

open Control.Steinberg Rect
variable {V W : LocalSpace (panel b) ι}

open scoped Classical


structure DiscreteFlags.{a} {R₁ : ReciprocitySystem.{a}}
    (R₂ : LocalWeil.Reciprocity R₁) where
  atPlace : ∀ {N : Type a} [Field N] [NumberField N] (y : Place N), DiscreteFlagsAt y R₂

def DiscreteFlags.bijections {R₂ : LocalWeil.Reciprocity R₁} (L : DiscreteFlags R₂) :
    Bijections R₂ where
  atPlace y := DiscreteFlagsAt.correspondence R₂ (L.atPlace y)

end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection

end

end
