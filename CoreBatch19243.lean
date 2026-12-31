import ChInfinite
import CoreBatch10721
import BrCupPairings
import CoreBatch19152
import CoreBatch10560
import CoreBatch00269
import Positive.Preparation
import CoreBatch10042
import CoreBatch00358
import Thm13Equivalent
import CoreBatch10571


-- DirectFrob
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

namespace Direct
theorem prime_in_coset (K : Type u) [Field K] [NumberField K] (a : GK K)
    (J : Subgroup (GK K)) (ho : IsOpen (J : Set (GK K)))
    (S : Set (Place K)) (B : Set ℕ) (hs : S.Finite) (hb : B.Finite) :
    ∃ z : Primes.Frobenius K, z.v ∉ S ∧ Primes.below z.v ∉ B ∧ a⁻¹ * z.φ ∈ J := by
  haveI := top_group (K := K)
  haveI := compact_galois (K := K)
  haveI := J.quotient_finite_of_isOpen ho
  haveI : J.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let N := J.normalCore
  have hn : IsOpen (N : Set (GK K)) :=
    N.isOpen_of_isClosed_of_finiteIndex (J.normalCore_isClosed (J.isClosed_of_isOpen ho))
  let f := QuotientGroup.mk' N
  have h : IsLocallyConstant f := by
    intro s
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    refine ⟨(fun y ↦ x⁻¹ * y) ⁻¹' (N : Set (GK K)),?_,
      hn.preimage (continuous_const.mul continuous_id),?_⟩
    · intro y hy
      have he : f x = f y := QuotientGroup.eq.mpr hy
      exact Set.mem_preimage.mpr (he ▸ (show f x ∈ s from hx))
    · change x⁻¹ * x ∈ N
      rw [inv_mul_cancel]
      exact N.one_mem
  obtain ⟨v,hv,hb',_,he⟩ := (chebotarev K).quotients f
    (QuotientGroup.mk'_surjective N) h (f a) S B hs hb
  have hm : f a ∈ {u | ∃ z : Primes.Frobenius K, z.v = v ∧ f z.φ = u} := by
    rw [he]
    exact IsConj.refl (f a)
  obtain ⟨z,rfl,hz⟩ := hm
  exact ⟨z,hv,hb',J.normalCore_le (QuotientGroup.eq.mp hz.symm)⟩
end Direct

end BUFM.Theorem13
end


end


-- DirectMany
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

namespace Direct
variable (U : Witness.{u,v} p n) (e : U.S = ∅) (C : GenericLaws.{u,v}) (M : First.{u,v} p n)
include e C M
theorem frob_avoid (a : GK U.K) (J : Subgroup (GK U.K)) (ho : IsOpen (J : Set (GK U.K)))
    {S : Set (Place U.K)} {B : Set ℕ} {T : Set U.D.D}
    (hs : S.Finite) (hb : B.Finite) (ht : T.Finite) :
    ∃ z : Primes.Frobenius U.K, z.v ∉ S ∧ Primes.below z.v ∉ B ∧
      a⁻¹ * z.φ ∈ J ∧ tr U z.φ ∉ T := by
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp
    (fun h ↦ oscillate U e C M a J ho (ht.subset h))
  obtain ⟨g,rfl⟩ := hx
  obtain ⟨N,hn,ha⟩ := avoid_zeros U (a * g.val) ht hx'
  obtain ⟨z,hz,hz',h⟩ := prime_in_coset U.K (a * g.val) (J ⊓ N) (ho.inter hn) S B hs hb
  refine ⟨z,hz,hz',?_,ha _ h.2⟩
  have h' := J.mul_mem g.property h.1
  rwa [_root_.mul_inv_rev,← mul_assoc,← mul_assoc, mul_inv_cancel,one_mul] at h'

theorem abundant (a : GK U.K) (J : Subgroup (GK U.K)) (ho : IsOpen (J : Set (GK U.K)))
    {S : Set (Place U.K)} {B : Set ℕ}
    (hs : S.Finite) (hb : B.Finite) :
    {x | ∃ z : Primes.Frobenius U.K, z.v ∉ S ∧ Primes.below z.v ∉ B ∧
      a⁻¹ * z.φ ∈ J ∧ tr U z.φ = x}.Infinite := by
  intro he
  obtain ⟨z,hz,hz',h,h'⟩ := frob_avoid U e C M a J ho hs hb he
  exact h' ⟨z,hz,hz',h,rfl⟩
end Direct

end BUFM.Theorem13
end

end


-- DirectStrong
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

namespace Direct
attribute [local instance] ZMod.algebra

variable (U : Witness.{u,v} p n)
def large (g : GK U.K) : Prop :=
  Transcendental (ZMod p) (tr U g) ∧ ¬ IsOfFinOrder (U.r g)

theorem generic_primes (e : U.S = ∅) (C : GenericLaws.{u,v}) (M : First.{u,v} p n)
    (a : GK U.K) (J : Subgroup (GK U.K)) (ho : IsOpen (J : Set (GK U.K)))
    {S : Set (Place U.K)} {B : Set ℕ}
    (hs : S.Finite) (hb : B.Finite) :
    {x | ∃ z : Primes.Frobenius U.K, z.v ∉ S ∧ Primes.below z.v ∉ B ∧
      a⁻¹ * z.φ ∈ J ∧ large U z.φ ∧ tr U z.φ = x}.Infinite := by
  haveI : Nonempty (Fin n) := ⟨⟨0,U.pos⟩⟩
  apply ((abundant U e C M a J ho hs hb).diff (constants_finite U.D)).mono
  rintro _ ⟨⟨z,hz,hz',h,rfl⟩,h'⟩
  exact ⟨z,hz,hz',h,⟨h',fun hT ↦ h' (periodic_tr (p:=p) hT)⟩,rfl⟩
end Direct

end BUFM.Theorem13
end


end


-- DirectArithmetic
section











set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 290000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD.Infinity.Global
open NormClasses.Fundamental
theorem hilbert (K : Type u) [Field K] [NumberField K] : Classes.HilbertClass K := by
  let d := Single.normalizedSymbols.{u}.complete.every
  let P := d.theorems.fields.allFields
  have h : P.FiniteNorm := d.theorems.fields.test.norm
  have B := NormClasses.FiniteArtin.toGlobal d (CyclicBound.global_transfer d)
  have N : ∀ (L : Type u) [Field L] [NumberField L], NormTheorem P L :=
    fun L _ _ ↦ ((B L).quotients.normGroups d.theorems.fields.test).fixed h
  let R := LocalSymbols.assembled
    (LocalWD.Infinity.Global.finite (LocalWD.Infinity.Global.forget N))
    (fun L _ _ ↦ (chebotarev L).quotients)
  exact SinglePlace.Induction.GlobalArtin.hilbert (PlaceRing.DirectArtin.Global P.family R)

theorem uniformAbelian : AbelianExponent.{u} ∧ AbelianAway.{u} :=
  let d := Single.normalizedSymbols.{u}.complete
  let P := LocalRank.from_dual (GlobalBrauer.Fibre.kernelPairings d)
  Classes.both hilbert P.finite.generates Published.deriveTame.localTame.quotients

theorem lawful : GenericLaws.{u,u} where
  classBound := uniformAbelian.1
  classAway := uniformAbelian.2
  burnside := Density.absolute
  pit _ := TameGeometry.TensorCompletion.Direct.principal
  normalize p _ := FiniteDVR.normalize Geometry.FullNagata.normalizations p
  endDensity := Density.image_spanning
  iwasawa p _ := IntegralFlags.iwasawa p
  extensions p _ := FiniteDVR.extensions Patch.CompleteAlgebra.complete_finite
    Geometry.FullNagata.normalizations p
  residue _ := IntegralLevels.residue_abelian
  conjugate _ := IntegralLevels.transitive
  frobenius _ := IntegralLevels.frobenius
  tame K _ _ p h := (Published.deriveTame.localTame.quotients K p h).presentation

end BUFM.Theorem13
end




end


-- DirectUniform
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Theorem13
open PositiveBG Reduction Primes Curves
open Matrix IsLocalRing
open scoped Classical PowerSeries NumberField
universe u v
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6500
variable {K : Type u} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

theorem any_density : EndDensity.{u,v,v} := by
  intro G _ L _ _ W _ _ _ r hr
  let F := r.toHomUnits
  let s := (Units.coeHom (Module.End L W)).comp F.range.subtype
  have he : Set.range r = Set.range s := F.rangeRestrict_surjective.range_comp s
  rw [he]
  apply lawful.{v}.endDensity
  intro U hU
  apply hr U
  exact fun g ↦ hU (F.rangeRestrict g)

theorem any_burnside : Burnside.{u,v} := by
  intro G _ L _ n r hr
  have he : Set.range (matrices r) = Set.range (matrices r.range.subtype) :=
    r.rangeRestrict_surjective.range_comp (matrices r.range.subtype)
  unfold matrixSpan
  rw [he]
  apply lawful.{v}.burnside r.range.subtype
  intro W hW
  apply hr W
  exact fun g ↦ hW (r.rangeRestrict g)

theorem laws : GenericLaws.{u,v} where
  classBound := lawful.{u}.classBound
  classAway := lawful.{u}.classAway
  burnside := any_burnside
  pit := lawful.{v}.pit
  normalize := lawful.{v}.normalize
  endDensity := any_density
  iwasawa := lawful.{v}.iwasawa
  extensions := lawful.{v}.extensions
  residue := lawful.{u}.residue
  conjugate := lawful.{u}.conjugate
  frobenius := lawful.{u}.frobenius
  tame := lawful.{u}.tame

end BUFM.Theorem13
end





end
