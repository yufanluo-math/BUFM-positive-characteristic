import CoreBatch00128
import CoreBatch00122
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import BUFM.OperatorSpaces
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.Discriminant
import BUFM.FlagEtale
import BUFM.FiniteNormalization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Positive.GenericDual
import BUFM.CommonCosets
import CoreBatch00110
import Positive.AutomorphicPieces


-- Positive.LiftedDVR
section





/-! # A lift of a residual irreducible polynomial over a discrete valuation ring -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R T : Type u} [CommRing R] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]

open Reduction.FiniteDVR
variable [IsDomain R] [IsDiscreteValuationRing R]

theorem lifted_domain (hm : f.Monic) (hi : Irreducible (f.map (residue R))) :
    IsDomain (AdjoinRoot f) ∧ Function.Injective (algebraMap R (AdjoinRoot f)) := by
  have hf := Monic.irreducible_of_irreducible_map (residue R) f hm hi
  exact ⟨AdjoinRoot.isDomain_of_prime hf.prime,AdjoinRoot.of.injective_of_degree_ne_zero
    (natDegree_pos_iff_degree_pos.mp (lt_of_lt_of_le hi.natDegree_pos natDegree_map_le)).ne'⟩

theorem lifted_valuation [IsDomain T] [IsLocalRing T] [IsNoetherianRing T]
    (a : R →+* T) (hi : Function.Injective a) (hf : a.IsIntegral)
    (q : T →+* F) (hq : Function.Surjective q)
    (hk : RingHom.ker q = Ideal.map a (RingHom.ker (residue R))) :
    IsDiscreteValuationRing T := by
  have he := not_field hi hf (IsDiscreteValuationRing.not_a_field R)
  have ht := IsDiscreteValuationRing.TFAE T (isField_iff_maximalIdeal_eq.not.mpr he)
  apply (ht.out 0 4).mpr
  rw [← eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective q hq),hk,ker_residue]
  obtain ⟨z,hz⟩ := Submodule.IsPrincipal.principal (maximalIdeal R)
  change maximalIdeal R = Ideal.span {z} at hz
  rw [hz,Ideal.map_span,Set.image_singleton]
  exact ⟨a z,rfl⟩

end BUFM.Geometry.EtaleConstruction

end
end


-- Positive.UnramifiedExtension
section





/-! # Finite unramified constant extensions in any residue characteristic -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R T : Type u} [CommRing R] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]

open Reduction.FiniteDVR
variable [IsDomain R] [IsDiscreteValuationRing R]

variable [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [Finite F]

theorem unramified (hc : Patch.CompleteFinite.{u}) (b : ResidueField R →+* F) :
    Nonempty (UnramifiedConstants R F b) := by
  obtain ⟨f,hm,hi,hs,q,hq,he,hk⟩ := presentation (s:=residue R) residue_surjective b
  obtain ⟨hd,hi'⟩ := lifted_domain hm hi
  let a := algebraMap R (AdjoinRoot f)
  haveI hm' := (AdjoinRoot.powerBasis' hm).finite
  have ha : a.Finite := finite_map hm'
  obtain ⟨hl,ht⟩ := hc a ha
  haveI := IsNoetherianRing.of_finite R (AdjoinRoot f)
  haveI := lifted_valuation a hi' ha.to_isIntegral q hq hk
  haveI := (faithfulSMul_iff_algebraMap_injective R (AdjoinRoot f)).mpr hi'
  haveI := is_local ha.to_isIntegral
  haveI := finite_residue ha
  exact ⟨⟨AdjoinRoot f,q,hq,he,lift_reduction hm hs⟩⟩

theorem constants (hc : Patch.CompleteFinite.{u}) : EtaleConstants.{u} where
  dvr b := unramified hc b
  finite b := finite_fields b

end BUFM.Geometry.EtaleConstruction

end
end


-- Positive.MonicOverNormalBase
section



/-! # Monogenic lifts over a normal local base and the derivative unit -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2400000
variable {R A T : Type u} [CommRing R] [CommRing A] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]

theorem prime_of_monic_normal [IsDomain R] [IsIntegrallyClosed R]
    (hm : f.Monic) (hi : Irreducible f) : Prime f := by
  let K := FractionRing R
  let t := algebraMap R K
  have hp : Prime (f.map t) :=
    ((Monic.irreducible_iff_irreducible_map_fraction_map (K := K) hm).mp hi).prime
  refine ⟨hi.ne_zero,hi.not_isUnit,?_⟩
  intro a b hd
  have h (x : R[X]) : f.map t ∣ x.map t ↔ f ∣ x :=
    Polynomial.map_dvd_map t (IsFractionRing.injective R K) hm
  have h' := (h _).mpr hd
  rw [Polynomial.map_mul] at h'
  exact (hp.dvd_or_dvd h').imp (h _).mp (h _).mp

theorem lifted_local_domain [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing R]
    (hm : f.Monic) (hi : Irreducible (f.map (residue R))) :
    IsDomain (AdjoinRoot f) ∧ Function.Injective (algebraMap R (AdjoinRoot f)) := by
  have hf := Monic.irreducible_of_irreducible_map (residue R) f hm hi
  exact ⟨AdjoinRoot.isDomain_of_prime (prime_of_monic_normal hm hf),
    AdjoinRoot.of.injective_of_degree_ne_zero
      (natDegree_pos_iff_degree_pos.mp (lt_of_lt_of_le hi.natDegree_pos natDegree_map_le)).ne'⟩

theorem derivative_unit [IsLocalRing R] [IsLocalRing (AdjoinRoot f)]
    [IsLocalHom (AdjoinRoot.of f)] (hs : (f.map (residue R)).Separable) :
    IsUnit (aeval (AdjoinRoot.root f) (derivative f)) := by
  let φ := ResidueField.map (AdjoinRoot.of f)
  have hr : (f.map (residue R)).eval₂ φ (residue _ (AdjoinRoot.root f)) = 0 := by
    rw [eval₂_map,ResidueField.map_comp_residue,← hom_eval₂,AdjoinRoot.eval₂_root,map_zero]
  have he := hs.eval₂_derivative_ne_zero φ hr
  rw [derivative_map,eval₂_map,ResidueField.map_comp_residue,← hom_eval₂] at he
  exact (residue_ne_zero_iff_isUnit _).mp he

end BUFM.Geometry.EtaleConstruction

end
end


-- Positive.PowerBasisOverFractions
section



/-! # Passing a single integral algebra generator to the fraction field -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2400000
variable {R A T : Type u} [CommRing R] [CommRing A] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]

open IntermediateField

theorem lift_power_basis (K L : Type u) [Field K] [Field L] [Algebra K L]
    (x : L) (hi : IsIntegral K x) (ht : K⟮x⟯ = ⊤) (hs : IsSeparable K x) :
    Algebra.IsSeparable K L ∧ ∃ B : PowerBasis K L, B.gen = x := by
  haveI := (isSeparable_adjoin_simple_iff_isSeparable K L).mpr hs
  refine ⟨⟨fun y ↦ isSeparable_of_mem_isSeparable K L (L := K⟮x⟯) (by rw [ht]; exact mem_top)⟩,?_⟩
  let e := (equivOfEq ht).trans (topEquiv (F := K) (E := L))
  refine ⟨(adjoin.powerBasis hi).map e,?_⟩
  rw [PowerBasis.map_gen,adjoin.powerBasis_gen]
  rfl

variable (K L : Type u) [Field K] [Field L] [Algebra R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L]
    [Algebra R A] [Algebra A L] [IsScalarTower R A L] [IsFractionRing A L] {x : A}

theorem gen_fraction (h : Algebra.adjoin R {x} = ⊤) :
    K⟮algebraMap A L x⟯ = ⊤ := by
  let B := K⟮algebraMap A L x⟯
  have hb (a : A) : algebraMap A L a ∈ B := by
    have ha : a ∈ Algebra.adjoin R {x} := by rw [h];exact Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain rfl : y = x := hy
      exact mem_adjoin_simple_self _ _
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply R A L,IsScalarTower.algebraMap_apply R K L]
      exact B.algebraMap_mem _
    | add y z _ _ hy hz => rw [map_add];exact B.add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul];exact B.mul_mem hy hz
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := A) y
  exact B.div_mem (hb a) (hb b)

end BUFM.Geometry.EtaleConstruction

end
end


-- Positive.InvertPowerDiscriminant
section



/-! # The integral closure lies in the power order when the derivative is a unit -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2400000
variable {R A T : Type u} [CommRing R] [CommRing A] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]

variable (K : Type u) {L : Type u} [Field K] [Field L] [Algebra R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [Module.Finite K L] [Algebra.IsSeparable K L]

theorem inverse_discriminant (B : PowerBasis K L)
    (h : IsIntegral R (aeval B.gen (derivative (minpoly K B.gen)))⁻¹) :
    IsIntegral R (Algebra.discr K B.basis)⁻¹ := by
  let N : L →*₀ K := { Algebra.norm K with map_zero' := Algebra.norm_zero }
  have hv (x : L) : (Algebra.norm K x)⁻¹ = Algebra.norm K x⁻¹ := (map_inv₀ N x).symm
  rw [Algebra.discr_powerBasis_eq_norm,mul_inv,← inv_pow,inv_neg,inv_one,hv]
  exact (isIntegral_one.neg.pow _).mul (Algebra.isIntegral_norm K h)

variable [IsIntegrallyClosed R] [IsFractionRing R K]

theorem in_order (B : PowerBasis K L) (hx : IsIntegral R B.gen)
    (h : IsIntegral R (aeval B.gen (derivative (minpoly K B.gen)))⁻¹)
    {z : L} (hz : IsIntegral R z) : z ∈ Algebra.adjoin R {B.gen} := by
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp (inverse_discriminant K B h)
  have h₁ := Algebra.discr_mul_isIntegral_mem_adjoin K (B := B) hx hz
  have h₂ := (Algebra.adjoin R {B.gen}).mul_mem
    ((Algebra.adjoin R {B.gen}).algebraMap_mem r) h₁
  rw [IsScalarTower.algebraMap_apply R K L,hr,Algebra.smul_def,← mul_assoc,
    ← map_mul,inv_mul_cancel₀ (Algebra.discr_not_zero_of_basis _ _),map_one,one_mul] at h₂
  exact h₂

end BUFM.Geometry.EtaleConstruction

end
end


-- Positive.NormalPowerOrder
section


/-! # Normality of a monogenic domain with invertible derivative -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2400000
variable {R A T : Type u} [CommRing R] [CommRing A] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]

variable [IsIntegrallyClosed R] [Algebra R A]
    [Module.Finite R A] {x : A}
    (K L : Type u) [Field K] [Field L] [Algebra R K] [Algebra R L] [Algebra A L]
    [Algebra K L] [IsScalarTower R K L] [IsScalarTower R A L]
    [IsFractionRing R K] [IsFractionRing A L]

omit [IsIntegrallyClosed R] [IsFractionRing A L] in
theorem inverse_integral (b : A) (hb : IsUnit b) :
    IsIntegral R ((algebraMap A L b)⁻¹) := by
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp hb
  have hi : algebraMap A L c = (algebraMap A L b)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul,hc,map_one])
  rw [← hi]
  exact (IsIntegral.of_finite R c).algebraMap

include K L in
theorem normal_power_order (h : Algebra.adjoin R {x} = ⊤)
    (hm : f.Monic) (hi : Irreducible f) (hx : aeval x f = 0)
    (hu : IsUnit (aeval x (derivative f))) : IsIntegrallyClosed A := by
  let y := algebraMap A L x
  have hy : IsIntegral R y := (IsIntegral.of_finite R x).algebraMap
  have hg : Irreducible (f.map (algebraMap R K)) :=
    (Monic.irreducible_iff_irreducible_map_fraction_map hm).mp hi
  have he : minpoly K y = f.map (algebraMap R K) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic hg _ (hm.map _)
    rw [aeval_map_algebraMap,show y = algebraMap A L x from rfl,aeval_algebraMap_apply,hx,map_zero]
  have hd : aeval y (derivative (minpoly K y)) = algebraMap A L (aeval x (derivative f)) := by
    rw [he,derivative_map,aeval_map_algebraMap,aeval_algebraMap_apply]
  have hs : IsSeparable K y := by
    rw [IsSeparable,separable_iff_derivative_ne_zero (he.symm ▸ hg)]
    intro hz
    rw [hz,map_zero] at hd
    exact (hu.map (algebraMap A L)).ne_zero hd.symm
  obtain ⟨hs',B,hB⟩ := lift_power_basis K L y hy.tower_top (gen_fraction K L h) hs
  haveI := B.finite
  apply (isIntegrallyClosed_iff L).mpr
  intro z hz
  have hmem := in_order K B (R := R) (by rw [hB];exact hy)
    (by rw [hB,hd];exact inverse_integral L _ hu) (isIntegral_trans z hz)
  rw [hB,Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p,hp⟩ := hmem
  exact ⟨aeval x p,(aeval_algebraMap_apply L x p).symm.trans hp⟩

end BUFM.Geometry.EtaleConstruction

end
end


-- Positive.NormalMonicExtension
section


/-! # Normality of the extension defined by a monic residual presentation -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2400000
variable {R A T : Type u} [CommRing R] [CommRing A] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]

theorem normal_order [IsDomain R] [IsIntegrallyClosed R] [IsDomain A]
    [Algebra R A] [Module.Finite R A] (ha : Function.Injective (algebraMap R A))
    {x : A} (h : Algebra.adjoin R {x} = ⊤)
    (hm : f.Monic) (hi : Irreducible f) (hx : aeval x f = 0)
    (hu : IsUnit (aeval x (derivative f))) : IsIntegrallyClosed A := by
  let K := FractionRing R
  let L := FractionRing A
  have ht : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R A L]
    exact (IsFractionRing.injective A L).comp ha
  letI := (IsFractionRing.lift (K := K) ht).toAlgebra
  haveI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq
    (fun x ↦ (IsFractionRing.lift_algebraMap ht x).symm)
  exact normal_power_order K L h hm hi hx hu

theorem normal_adjoin [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing R]
    [IsDomain (AdjoinRoot f)] [IsLocalRing (AdjoinRoot f)]
    [IsLocalHom (AdjoinRoot.of f)] (hm : f.Monic) (hi : Irreducible (f.map (residue R)))
    (hs : (f.map (residue R)).Separable) : IsIntegrallyClosed (AdjoinRoot f) := by
  letI := (AdjoinRoot.powerBasis' hm).finite
  have hx := (AdjoinRoot.powerBasis' hm).adjoin_gen_eq_top
  rw [AdjoinRoot.powerBasis'_gen] at hx
  exact normal_order (lifted_local_domain hm hi).2 hx hm
    (Monic.irreducible_of_irreducible_map (residue R) f hm hi) (AdjoinRoot.eval₂_root f)
    (derivative_unit hs)

end BUFM.Geometry.EtaleConstruction

end
end


-- Positive.UniqueMonicLift
section



/-! # Uniqueness of a monogenic lift with fixed reduction -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2400000
variable {R A T : Type u} [CommRing R] [CommRing A] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]

theorem equal_if_simple [IsLocalRing T] (p : T[X]) (x y : T)
    (hx : p.eval x = 0) (hy : p.eval y = 0) (he : residue T x = residue T y)
    (hu : IsUnit (p.derivative.eval x)) : x = y := by
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from hx)
  rw [hg,derivative_mul,derivative_X_sub_C,one_mul,eval_add,eval_mul,eval_sub,
    eval_X,eval_C,sub_self,zero_mul,add_zero] at hu
  have hu' : IsUnit (g.eval y) := by
    rw [← residue_ne_zero_iff_isUnit,← eval₂_at_apply,← he,eval₂_at_apply]
    exact (residue_ne_zero_iff_isUnit _).mpr hu
  rw [hg,eval_mul,eval_sub,eval_X,eval_C] at hy
  exact (sub_eq_zero.mp (hu'.mul_right_cancel (hy.trans (zero_mul _).symm))).symm

theorem monic_hensel [IsLocalRing R] [IsLocalRing (AdjoinRoot f)]
    [IsLocalHom (AdjoinRoot.of f)] (hm : f.Monic) (hs : (f.map (residue R)).Separable) :
    Incidence.HenselMap R (AdjoinRoot f) (AdjoinRoot.of f) := by
  constructor
  intro T _ _ _ _ _ a r hr
  obtain ⟨g,hg,he⟩ := lift_reduction hm hs a r hr
  refine ⟨g,⟨hg,he⟩,?_⟩
  rintro z ⟨hz,hz'⟩
  apply ext_on_root _ _ (hz.trans hg.symm)
  apply equal_if_simple (f.map a)
  · rw [eval_map,← hz,← hom_eval₂,AdjoinRoot.eval₂_root,map_zero]
  · rw [eval_map,← hg,← hom_eval₂,AdjoinRoot.eval₂_root,map_zero]
  · exact DFunLike.congr_fun (hz'.trans he.symm) _
  · rw [derivative_map,eval_map,← hz,← hom_eval₂]
    exact (derivative_unit hs).map z

end BUFM.Geometry.EtaleConstruction

end
end


-- Positive.CompleteFiniteAlgebra
section



/-! # Every finite domain over a complete Noetherian local ring is complete local -/
noncomputable section
namespace BUFM.Patch.CompleteAlgebra
open IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R}
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem complete_finite : CompleteFinite.{u} := by
  intro A B _ _ _ _ _ _ f hf
  letI := f.toAlgebra
  haveI : Module.Finite A B := hf
  haveI := IsNoetherianRing.of_finite A B
  let J := Ideal.map f (maximalIdeal A)
  have hJ : J ≠ ⊤ := proper hf.to_isIntegral
  haveI : IsAdicComplete J B := by
    haveI : IsHausdorff J B := IsHausdorff.of_isDomain J hJ
    haveI : IsPrecomplete J B := extend_prec (S:=B) (I:=maximalIdeal A)
    exact IsAdicComplete.mk
  haveI : IsArtinianRing (B ⧸ J) := artinian hf
  haveI : IsLocalRing B := local_of_complete (I:=J)
  have h := closed_prime hf.to_isIntegral
  obtain ⟨a,ha⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
  haveI := cofinal_prec (I:=J) (le_maximalIdeal hJ) ha
  haveI := IsHausdorff.of_isLocalRing (maximalIdeal B) B (maximalIdeal.isMaximal B).ne_top
  exact ⟨inferInstance,IsAdicComplete.mk⟩

end BUFM.Patch.CompleteAlgebra

end
end


-- Positive.EtaleCoefficientsAtFlags
section



/-! # Normal coefficient rings with prescribed finite residue extensions -/
noncomputable section
namespace BUFM.Geometry.EtaleConstruction
open Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2400000
variable {R A T : Type u} [CommRing R] [CommRing A] [CommRing T] {f : R[X]}
    {E F : Type u} [Field E] [Field F]

open Reduction.FiniteDVR Incidence Ordinary

theorem residue_equiv [IsLocalRing A] (q : A →+* E) (hq : Function.Surjective q) :
    ∃ e : ResidueField A ≃+* E, e.toRingHom.comp (residue A) = q := by
  letI := IsLocalHom.of_surjective q hq
  have he := ResidueField.lift_comp_residue q
  have h : Function.Surjective (ResidueField.lift q) := by
    intro x
    obtain ⟨a,rfl⟩ := hq x
    exact ⟨residue A a,ResidueField.lift_residue_apply q a⟩
  exact ⟨RingEquiv.ofBijective _ ⟨(ResidueField.lift q).injective,h⟩,he⟩

theorem etale_lifts : EtaleLifts.{u} := by
  intro R T _ _ _ _ p _ hR hn hT v
  haveI := hR.noetherian
  haveI := hR.complete
  haveI := hR.residue
  haveI := hR.prime
  haveI := hT.residue
  haveI := hn.2.1
  haveI := hn.2.2
  haveI := Series.toward_finite v
  obtain ⟨f,hm,hi,hs,q,hq,he,_⟩ :=
    presentation (s := residue R) residue_surjective (ResidueField.map v)
  obtain ⟨hd,hj⟩ := lifted_local_domain hm hi
  letI := (AdjoinRoot.powerBasis' hm).finite
  have ha := finite_map (AdjoinRoot.powerBasis' hm).finite
  obtain ⟨hl,hc⟩ := Patch.CompleteAlgebra.complete_finite _ ha
  haveI : IsLocalHom (AdjoinRoot.of f) := is_local ha.to_isIntegral
  obtain ⟨e,h⟩ := residue_equiv q hq
  have hA : Coefficient p (AdjoinRoot f) :=
    ⟨IsNoetherianRing.of_finite R _,hc,Finite.of_injective e e.injective,
      charP_of_injective_ringHom (ResidueField.map (AdjoinRoot.of f)).injective p⟩
  refine ⟨⟨AdjoinRoot f,AdjoinRoot.of f,e,hA,⟨hl,hd,normal_adjoin hm hi hs⟩,
    hj,ha,monic_hensel hm hs,?_⟩⟩
  rw [h,he,ResidueField.map_comp_residue]

end BUFM.Geometry.EtaleConstruction

end
end


-- Positive.BirationalNormalization
section





/-! # The integral closure in the fraction field and its birational map -/
noncomputable section
namespace BUFM.Geometry.Canonical
open IsLocalRing
universe u
variable (R : Type u) [CommRing R] [IsDomain R]
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000


abbrev closure := integralClosure R (FractionRing R)

theorem normal : IsIntegrallyClosed (closure R) :=
  integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing R)

omit [IsDomain R] in
theorem injective : Function.Injective (algebraMap R (closure R)) := by
  intro a b e
  exact IsFractionRing.injective R (FractionRing R) (congrArg Subtype.val e)

theorem birational : Birational (algebraMap R (closure R)) where
  inj := injective R
  clear y := by
    obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=R) y.val
    have hn : algebraMap R (FractionRing R) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    refine ⟨a,b,fun hz ↦ hn (congrArg Subtype.val hz),?_⟩
    apply Subtype.ext
    exact (mul_comm _ _).trans ((div_eq_iff hn).mp he).symm

end BUFM.Geometry.Canonical

end
end


-- Positive.CompleteLocalNormalization
section


/-! # Locality and completeness of the canonical normalization using only module finiteness -/
noncomputable section
namespace BUFM.Geometry.Canonical
open IsLocalRing
universe u
variable (R : Type u) [CommRing R] [IsDomain R]
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000


/-- Finiteness of the normalization of a complete Noetherian local
domain. There is no condition on the residue field here. -/
def Nagata.{a} : Prop :=
  ∀ (A : Type a) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A], Module.Finite A (integralClosure A (FractionRing A))

theorem from_finite [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] (h : Module.Finite R (closure R)) :
    Nonempty (FiniteNormalization R) := by
  have hf : (algebraMap R (closure R)).Finite := by
    have he : (algebraMap R (closure R)).toAlgebra =
        (inferInstance : Algebra R (closure R)) := Algebra.algebra_ext _ _ (fun _ ↦ rfl)
    unfold RingHom.Finite
    rw [he]
    exact h
  obtain ⟨hl,hc⟩ := Patch.CompleteAlgebra.complete_finite _ hf
  haveI := normal R
  haveI := Reduction.FiniteDVR.finite_residue hf
  exact ⟨{ A := closure R
           v := algebraMap R (closure R)
           finite := hf
           birational := birational R }⟩

theorem Nagata.normalizations (h : Nagata.{u}) : Normalizations.{u} :=
  fun A _ _ _ _ _ _ ↦ from_finite A (h A)

end BUFM.Geometry.Canonical

end
end


-- Positive.FiniteOverExtension
section


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance
variable {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] {V' : FieldView A K}
    (B : CMStep j τ W V' X)
    [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))]
    (D : Whole.Lock p j (P.model T) H τ η O)

theorem by_cosets {M E' Q : Type*} [Monoid M] [Group E'] [Group Q] (r : G →* M)
    (s : Q →* E') [Finite (E' ⧸ s.range)] (a : G →* E')
    (h : (r '' { g | a g ∈ s.range }).Finite) : (Set.range r).Finite := by
  let y : G → E' ⧸ s.range := fun g ↦ a g
  choose z hz using fun u : Set.range y ↦ u.property
  apply (((Set.finite_range (r ∘ z)).prod h).image (fun w ↦ w.1 * w.2)).subset
  rintro _ ⟨g,rfl⟩
  let u : Set.range y := ⟨_,Set.mem_range_self g⟩
  have hm : a ((z u)⁻¹*g) ∈ s.range := by
    rw [map_mul,map_inv]
    exact QuotientGroup.eq.mp (hz u)
  exact ⟨(r (z u),r ((z u)⁻¹*g)),⟨Set.mem_range_self u,⟨_,hm,rfl⟩⟩,by
    change r (z u) * r ((z u)⁻¹*g) = r g
    rw [← map_mul,mul_inv_cancel_left]⟩

omit [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))] in
theorem infinite_lattice :
    ¬ (Set.range (Whole.lattice L E B.source)).Finite := by
  intro h
  haveI := (W.tower V').finite
  apply PairedModel.infinite O τ η L.infinite
  apply by_cosets _ (W.tower V').emb j
  apply (h.image (fun z ↦ z.mat.val)).subset
  rintro _ ⟨g,⟨x,hx⟩,rfl⟩
  obtain ⟨hp,he⟩ := B.value x
  refine ⟨_,Set.mem_range_self (V'.emb x),?_⟩
  exact (Whole.lattice_at L E B.source hp).trans
    (congrArg (PairedModel.matrix O (P.model T) τ η) (B.faithful (he.trans hx)))
end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.BruhatIndex
section


/-! # From ordinary double coset representatives to a single cell of the flag set -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

variable {H : Subgroup G} {Z : Type u} [MulAction H Z] {z : Z}
    {a : H} {c : Common χ a.val I} {P : Z → Prop}

/-- The stabilizer of the base flag is the Iwahori, and the cell is its
orbit on the flag specified by the Weyl representative. -/
structure Cell (U H : Subgroup G) [MulAction H Z] (z : Z) (a : H) (P : Z → Prop) : Prop where
  le : U ≤ H
  stabilizes : ∀ g : H, g • z = z ↔ g.val ∈ U
  orbit : ∀ x, P x ↔ ∃ g : H, g • z = z ∧ (g*a) • z = x

namespace Cell
variable (b : Cell U H z a P) (c : Common χ a.val I)

def elem (i : I) : H := ⟨(c.c i).val,b.le (c.c i).property⟩ * a

omit [Fintype I] in
theorem value (i : I) : (b.elem c i).val = c.reps i := rfl

def point (i : I) : {x // P x} :=
  ⟨b.elem c i • z,(b.orbit _).mpr ⟨⟨(c.c i).val,b.le (c.c i).property⟩,
    (b.stabilizes _).mpr (c.c i).property,rfl⟩⟩

omit [Fintype I] in
theorem injective : Function.Injective (b.point c) := by
  intro i j he
  have h : ((b.elem c j)⁻¹ * b.elem c i) • z = z := by
    rw [mul_smul,inv_smul_eq_iff]
    exact congrArg Subtype.val he
  let u : U := ⟨_,(b.stabilizes _).mp h⟩
  apply c.unique i j u
  change c.reps i = c.reps j * ((c.reps j)⁻¹ * c.reps i)
  rw [mul_inv_cancel_left]

omit [Fintype I] in
theorem surjective : Function.Surjective (b.point c) := by
  rintro ⟨x,hx⟩
  obtain ⟨g,hg,rfl⟩ := (b.orbit x).mp hx
  obtain ⟨i,v,he⟩ := c.cover ⟨g.val,(b.stabilizes g).mp hg⟩
  let w : H := ⟨v.val,b.le v.property⟩
  have hw : w • z = z := (b.stabilizes _).mpr v.property
  have hgw : g*a = b.elem c i*w := Subtype.ext he
  exact ⟨i,Subtype.ext (show b.elem c i • z = (g*a) • z by rw [hgw,mul_smul,hw])⟩

def numbering : I ≃ {x // P x} :=
  Equiv.ofBijective _ ⟨b.injective c,b.surjective c⟩

end Cell

end BUFM.Control

end
end


-- BUFM.CompanionReduction
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module
universe u
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d : ℕ}
set_option maxHeartbeats 850000
open Polynomial

variable {G R L : Type u} [Group G] [CommRing R] [Field L]

abbrev modRep (q : R →+* k) (r : G →* GL ι R) : G →* GL ι k :=
  (GeneralLinearGroup.map q).comp r

theorem reduced_word (q : R →+* k) (e : R →+* L) (he : Function.Injective e)
    (s t : G →* GL ι R) (h : ∀ g, (modRep e s g).val.trace = (modRep e t g).val.trace)
    (g : G) : (modRep q s g).val.trace = (modRep q t g).val.trace := by
  have ht {Y : Type u} [Field Y] (p : R →+* Y) (a : G →* GL ι R) :
      (modRep p a g).val.trace = p ((a g).val.trace) :=
    (AddMonoidHom.map_trace p (a g).val).symm
  rw [ht,ht]
  apply congrArg q
  apply he
  rw [← ht,← ht]
  exact h g

end BUFM.Dwork

end
end


-- Positive.PieceDetection
section


/-! # Separation, scalar action and visibility after cutting -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)
omit [Group W] [Fintype ιw] [DecidableEq ιw] [Fintype Ω] [Fact p.Prime]
    [CharP (ResidueField O) p] [Fintype J] [DecidableEq J] [∀ e, DecidableEq (T e)]
include Z₀

theorem Pieces.separates (x : LinearMap.range (H.projector D))
    (hx : ∀ i, restrictRows H D V₀ i x = 0) : x = 0 :=
  Subtype.ext (Z₀.detects x.val ((H.idempotent D).fixed x) hx)

theorem Pieces.seen (i : E) : ∃ x, restrictRows H D V₀ i x ≠ 0 := by
  obtain ⟨x,hx⟩ := Z₀.visible i
  exact ⟨(H.projector D).rangeRestrict x,hx⟩

theorem Pieces.transforms (i : E) : Transforms (restrictRows H D V₀ i) (w i) := by
  intro g x y hy
  change V₀ i y.val = _ • V₀ i x.val
  rw [show y.val = shift g x.val from funext hy]
  exact Z₀.weight i g _

theorem Pieces.eigen (z : I) (i : E) (n : ℕ) (x : LinearMap.range (H.projector D)) :
    restrictRows H D V₀ i (push (H.projector D) (H.T z n) x) =
      Z₀.α z i n • restrictRows H D V₀ i x := by
  exact (congrArg (V₀ i) (RawHecke.push_val (H.hecke z n) x)).trans (Z₀.good _ _ _ _)

end Cover
end BUFM.Control

end
end
