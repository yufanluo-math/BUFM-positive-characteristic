import CoreBatch16153
import CoreBatch10902
import CoreBatch10918
import CoreBatch00286
import CoreBatch00300
import RedETransfer
import CoreBatch16127
import CoreBatch18130
import RedEPairing
import CoreBatch18125
import CoreBatch16158
import CoreBatch16148
import CoreBatch16199


-- ChebLine
section




set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u v
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

open Rankin

open BUFM.PositiveBG.PrimeSums
namespace DegreeOne
section
variable {G : Type v} [Group G] (r : classes K →* G) (hr : IsLocallyConstant r) (χ : G →* ℂˣ)

def entire : fullGroup K →* ℂˣ := χ.comp (r.comp (project K))

include hr in
theorem entire_lc : IsLocallyConstant (entire r χ) :=
  ((hr.comp_continuous (project_cont K)).comp χ)

theorem entire_principal (x : Kˣ) : entire r χ (LocalWD.Infinity.principal K x) = 1 := by
  simp [entire,project_principal]

def ideleChar (hr : IsLocallyConstant r) (χ : G →* ℂˣ) : ClassChar K where
  fin := (entire r χ).comp (finitePart K)
  inf := (entire r χ).comp (MonoidHom.inr _ _)
  cont := (entire_lc r hr χ).continuous.comp (continuous_finitePart K)
  arch := (entire_lc r hr χ).continuous.comp (continuous_const.prodMk continuous_id)
  principal x := by
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← map_mul]
    change entire r χ ((SinglePlace.Induction.diagonal K x,1)*(1,diagonalPart x)) = 1
    rw [Prod.mk_mul_mk,mul_one,one_mul]
    exact entire_principal r χ x

theorem full_char (hr : IsLocallyConstant r) (χ : G →* ℂˣ) :
    (ideleChar r hr χ).full = entire r χ := by
  apply MonoidHom.ext
  rintro ⟨x,y⟩
  change entire r χ (x,1) * entire r χ (1,y) = entire r χ (x,y)
  rw [← map_mul,Prod.mk_mul_mk,mul_one,one_mul]

theorem entire_injective (hs : Function.Surjective r) {χ ψ : G →* ℂˣ}
    (h : entire r χ = entire r ψ) : χ = ψ := by
  apply MonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := hs z
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective
    (LocalWD.Infinity.principal K).range x
  exact DFunLike.congr_fun h a

end

def basis (K : Type u) [Field K] [NumberField K] : ClassicalSpace K 1 :=
  Constituent.constant classicalVectors K

theorem central_basis : Central (basis K).V 1 where
  continuous := continuous_const
  action a z x g := by
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp
      (show x.val ∈ constants K from x.prop)
    rw [← ht,MonoidHom.one_apply,Units.val_one,map_one,one_mul]
    rfl

def line (C : ClassChar K) : IntegralSpace K 1 := ClassicalSpace.ordinary ((basis K).twist C)

theorem central_line (C : ClassChar K) : Central (line C).V C.full := by
  have h := twisted_central (X:=basis K) central_basis C
  rw [pow_one,mul_one] at h
  exact h

theorem allowed (X : IntegralSpace K 1) : Admissibility X.minimal :=
  ⟨X.read.smooth,X.read.compact_finite,fun _ h hh L ↦ (X.read.one_types L).finite h hh⟩

theorem growth_line (C : ClassChar K) (h : ∀ x, ‖(C.full x).val‖ = 1) :
    growth (line C) = 0 := by
  rw [growth,unique_central _ (ClassicalSpace.central _).choose_spec (central_line C),h]
  simp

theorem finite_line (C : ClassChar K) : (functions (line C).read).central C.fin := by
  have h := (central_line C).finite (line C).read.discrete
  intro z x
  have e := h z x
  change _ = complexLift.{u} (C.fin z * C.inf 1).val • x at e
  rwa [map_one,mul_one] at e

theorem same_finite {X Y : IntegralSpace K 1} {C D : ClassChar K}
    (hc : (functions X.read).central C.fin) (hd : (functions Y.read).central D.fin)
    (hi : Isomorphic (K:=K) ⟨1,X⟩ ⟨1,Y⟩) : C.fin = D.fin := by
  obtain ⟨n,A,B,ha,hb,e,he⟩ := hi
  cases ha
  cases hb
  letI : Nontrivial X.V := (functions X.read).nonzero
  obtain ⟨x,hx⟩ := exists_ne (0 : X.V)
  apply MonoidHom.ext
  intro z
  have h := he.finite (scalarAtFinite 1 z) x
  change e ((functions X.read).action _ _) = (functions Y.read).action _ _ at h
  rw [hc,hd,map_smul] at h
  exact Units.ext (complexLift.{u}.injective ((smul_left_injective _ (e.map_ne_zero_iff.mpr hx)) h))

end DegreeOne
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end




end


-- ChebHecke
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u v
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

open Rankin

open BUFM.PositiveBG.PrimeSums
namespace DegreeOne
variable {G : Type v} [Group G] {r : classes K →* G}

theorem not_iso {χ ψ : G →* ℂˣ} (hr : IsLocallyConstant r)
    (hs : Function.Surjective r) (hp : χ ≠ ψ) :
    ¬ Isomorphic (K:=K) ⟨1,line (ideleChar r hr χ)⟩ ⟨1,line (ideleChar r hr ψ)⟩ := by
  intro he
  have h := same_finite (X:=line (ideleChar r hr χ)) (Y:=line (ideleChar r hr ψ))
    (finite_line _) (finite_line _) he
  exact hp (entire_injective r hs
    (unique_complex (entire_lc r hr χ) (entire_lc r hr ψ)
      (entire_principal r χ) (entire_principal r ψ) h))

theorem same_growth [Finite G] (hr : IsLocallyConstant r) (χ : G →* ℂˣ) :
    growth (line (ideleChar r hr χ)) = 0 := by
  apply growth_line
  intro x
  rw [full_char]
  exact c_unit χ _

open Isobaric.Chamber Jacquet Control Control.Panel Jacquet.Parabolic.Blocks Jacquet.CosetSpace
open AtCoefficient.Demushkin.Primary

theorem top_is_scalar {ι : Type u} [Fintype ι] [LinearOrder ι] (P : Panel.Place.{u}) :
    step P (Finset.univ : Finset ι) = scalarElement ι P.F P.uniformizer := by
  apply Units.ext
  rw [step,Panel.Place.torus_matrix]
  change Matrix.diagonal _ = Matrix.scalar ι _
  simp only [Matrix.scalar_apply,vector,Finset.mem_univ,if_true]

theorem hecke_line (C : ClassChar K) :
    ∀ᶠ v : Place K in Filter.cofinite, (functions (line C).read).hecke v
      (fun _ ↦ (C.fin (slot v (panel v).uniformizer)).val) := by
  let X := line C
  letI : Nontrivial X.V := (functions X.read).nonzero
  obtain ⟨x,hx⟩ := exists_ne (0 : X.V)
  obtain ⟨D,hD⟩ := (allowed X).smooth x
  filter_upwards [D.outside] with v hv
  refine ⟨x,hx,fun k ↦ hD _ (D.one_mem_product v k.val (by rw [hv]; exact k.prop)),?_⟩
  intro j hj h
  have hc : Fintype.card (Ix.{u} 1) = 1 := by simp [Ix]
  have hj' : j = Fintype.card (Ix.{u} 1) := by omega
  subst j
  let P := panel v
  let J : Places (Ix.{u} 1) (Fintype.card (Ix.{u} 1)) := ⟨Finset.univ,
    Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl _,Finset.card_univ⟩⟩
  let R := oneRepresentative (P.hyp (Ix.{u} 1)) (step P Finset.univ) (top_step_central P)
  refine ⟨J,_,inferInstance,R,?_⟩
  rw [Fintype.sum_unique]
  simp only [J,R,OrdinaryReps.line,oneRepresentative,Subgroup.coe_one,one_mul,top_is_scalar]
  rw [(finite_line C).at_place]
  simp [Isobaric.sphericalValues,hc,Multiset.esymm,Multiset.powersetCard_one]

end DegreeOne
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end




end


-- ChebClassPrime
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u v
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

open Rankin

open BUFM.PositiveBG.PrimeSums
namespace DegreeOne
variable {G : Type v} [Group G] {r : classes K →* G}

def atPrimeClass (v : Place K) : classes K :=
  project K (finitePart K (slot v (panel v).uniformizer))

def parameter (r : classes K →* G) (χ : G →* ℂˣ) (v : Place K) : Ix.{u} 1 → ℂ :=
  fun _ ↦ χ (r (atPrimeClass v))

theorem product_one (r : classes K →* G) (χ : G →* ℂˣ) (S : Set (Place K)) :
    rankinFactor (S:=S) (fun v ↦ parameter r χ v.val)
      (fun v ↦ parameter r 1 v.val) =
      PrimeSums.euler (atChar (fun v : Outside S ↦ r (atPrimeClass v.val)) χ) := by
  funext s v
  simp [rankinFactor,Rankin.factor,Fintype.prod_unique,parameter,PrimeSums.euler,atom,atChar,inversePower,PrimeSums.weight]

theorem hit [Finite G] [IsCyclic G] (rs : RankinSelberg.{u}) (hr : IsLocallyConstant r)
    (hs : Function.Surjective r) (t : G) (P : Place K → Prop)
    (hp : ∀ᶠ v in Filter.cofinite, P v) :
    ∃ v : Place K, P v ∧ r (atPrimeClass v) = t ∧ (Primes.norm v).Prime := by
  classical
  haveI : Finite (G →* ℂˣ) := (BUFM.Kummer.bound_characters G ℂ).1
  let X (χ : G →* ℂˣ) := line (ideleChar r hr χ)
  have all : ∀ᶠ v in Filter.cofinite, P v ∧
      ∀ χ : G →* ℂˣ, (functions (X χ).read).hecke v (parameter r χ v) := by
    exact hp.and (Filter.eventually_all.mpr fun χ ↦ hecke_line (ideleChar r hr χ))
  let S := {v : Place K | ¬ (P v ∧ ∀ χ : G →* ℂˣ, (functions (X χ).read).hecke v (parameter r χ v))}
  have hS : S.Finite := all
  have hs' (v : Outside S) : P v.val ∧ ∀ χ : G →* ℂˣ,
      (functions (X χ).read).hecke v.val (parameter r χ v.val) := not_not.mp v.prop
  let g (v : Outside S) := r (atPrimeClass v.val)
  have h0 : ProductLimit (PrimeSums.euler (atChar g 1)) Rankin.pole := by
    unfold g
    rw [← product_one]
    exact rs.diagonal (X 1) (allowed _) S hS _ (fun v ↦ (hs' v).2 _)
  have h1 : ∀ χ : G →* ℂˣ, χ ≠ 1 → ProductLimit (PrimeSums.euler (atChar g χ)) 1 := by
    intro χ hχ
    unfold g
    rw [← product_one]
    exact rs.distinct (X χ) (X 1) (allowed _) (allowed _) (not_iso hr hs hχ)
      (by unfold X; rw [same_growth,same_growth]) S hS _ _
      (fun v ↦ (hs' v).2 _) (fun v ↦ (hs' v).2 _)
  obtain ⟨v,hv,h⟩ := cyclic_hit h0 h1 t
  exact ⟨v.val,(hs' v).1,hv,h⟩

end DegreeOne
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end




end


-- ChebWeil
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u v
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

open Rankin

open BUFM.PositiveBG.PrimeSums
namespace DegreeOne
open PlaceRing.LocalWeil
theorem uniformizer_lift {A : ReciprocitySystem.{u}} {z : Primes.Frobenius K}
    (D : ArtinMap A z) :
    ∃ f : LocalWeil.group z, D.toUnits f = (panel z.v).uniformizer⁻¹ ∧
      Primes.IsFrobenius z.w z.v f.val := by
  let t := (panel z.v).uniformizer⁻¹
  obtain ⟨x,hx⟩ := unit_of_zero (panelVal z.v) (t * (D.toUnits (frob z))⁻¹) (by
    unfold t
    rw [(panelVal z.v).mul,(panelVal z.v).inverse,(panelVal z.v).inverse,
      (panelVal z.v).uniformizer,D.valuation]
    decide)
  obtain ⟨a,ha⟩ := ((unitsCopy z.v).surjective.comp (A.atFrob z).quotient.surjective) x
  refine ⟨incl z a * frob z,?_,z.frob.1,?_⟩
  · rw [map_mul,D.restriction,show unitsCopy z.v ((A.atFrob z).δ a) = x from ha,
      hx,inv_mul_cancel_right]
  · intro y
    refine ⟨applyInt (a.val * z.φ) y - y ^ Primes.norm z.v,Ideal.Quotient.eq.mp ?_,rfl⟩
    rw [apply_mul,inert_eq.mp a.prop, frob_red z.frob,map_pow]

variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

theorem at_prime {P : LocalSymbols.{u}} {Z : FieldView K L}
    {r : classes K →* (L ≃ₐ[K] L)} (H : Artin P Z r) (v : Place K) :
    ∃ (w : RootIdeal K) (φ : GK K), Primes.IsFrobenius w v φ ∧
      Step.restriction Z φ = (r (atPrimeClass v))⁻¹ := by
  let z := LocalWD.reference v
  obtain ⟨f,hf,h'⟩ := uniformizer_lift (P.family.weilSystem.atFrob z)
  refine ⟨z.w,f.val,h',?_⟩
  have h := H.compatible z.v _ f.val (P.on_weil z f).symm
  rw [hf,map_inv,map_inv,map_inv,map_inv] at h
  exact h.symm

end DegreeOne
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end




end


-- ChebCongruence
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u v
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

open Rankin

open BUFM.PositiveBG.PrimeSums
namespace DegreeOne
open scoped NumberField
variable [Algebra K L]

def contract (Z : FieldView K L) : 𝓞 L →+* AInt K :=
  Z.integers.symm.toRingHom.comp (embedInt L)

theorem embed_value (Z : FieldView K L) (a : 𝓞 L) :
    (contract Z a : AlgebraicClosure K) = Z.subfield a := rfl

theorem contract_down (Z : FieldView K L) {w : RootIdeal K} {v : Place K}
    (hw : Above w v) : Ideal.under (𝓞 K) (w.comap (contract Z)) = v.val := by
  ext a
  change contract Z (algebraMap (𝓞 K) (𝓞 L) a) ∈ w ↔ a ∈ v.val
  have he : (contract Z (algebraMap (𝓞 K) (𝓞 L) a) : AlgebraicClosure K) =
      algebraMap K (AlgebraicClosure K) (a : K) := Z.subfield.commutes a
  rw [hw.2 a]
  refine ⟨fun h ↦ ⟨_,h,he⟩,?_⟩
  rintro ⟨b,hb,h⟩
  rwa [show contract Z (algebraMap (𝓞 K) (𝓞 L) a) = b from Subtype.ext (he.trans h.symm)]

variable [IsGalois K L]

theorem contract_frob (Z : FieldView K L) {w : RootIdeal K} {v : Place K} {g : GK K}
    (h : Primes.IsFrobenius w v g) (x y : 𝓞 L) (hy : (y : L) = Step.restriction Z g x) :
    y - x ^ Primes.norm v ∈ w.comap (contract Z) := by
  have he : contract Z y = applyInt g (contract Z x) :=
    Subtype.ext ((embed_value Z y).trans ((congrArg Z.subfield hy).trans (Step.commutes Z g x)))
  change contract Z _ ∈ w
  rw [map_sub,he,map_pow]
  apply Ideal.Quotient.eq.mp
  rw [map_pow, frob_red h]

/-- We work with integral congruences, so the result does not need a
separate finite-ramification hypothesis. -/
theorem cyclic [IsCyclic (L ≃ₐ[K] L)]
    (rs : RankinSelberg.{u}) {A : LocalSymbols.{u}} (ha : NormClasses.ClassNormLaw A K)
    (σ : L ≃ₐ[K] L) (P : Place K → Prop) (hp : ∀ᶠ v in Filter.cofinite, P v) :
    ∃ v : Place K, P v ∧ (Primes.norm v).Prime ∧
      ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Ideal.under (𝓞 K) Q = v.val ∧
        ∀ x y : 𝓞 L, (y : L) = σ x → y - x ^ Primes.norm v ∈ Q := by
  let Z := FieldView.choose K L
  have hc : commutative K L := by
    letI : CommGroup (L ≃ₐ[K] L) := IsCyclic.commGroup
    exact fun _ _ ↦ mul_comm _ _
  obtain ⟨r,H,_⟩ := ha.quotients.artin Z hc
  obtain ⟨v,hv,hh,hn⟩ := hit rs H.smooth H.onto σ⁻¹ P hp
  obtain ⟨w,g,hg,he⟩ := at_prime H v
  rw [hh,inv_inv] at he
  exact ⟨v,hv,hn,_,hg.1.1.comap (contract Z),contract_down Z hg.1,
    fun x y h ↦ contract_frob Z hg x y (by rw [he]; exact h)⟩

end DegreeOne
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end




end


-- ChebDescent
section




set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u v
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

open Rankin

open BUFM.PositiveBG.PrimeSums
namespace DegreeOne
open Primes.IntegralLevels
open scoped NumberField
open IntermediateField

theorem prime_down (K : Type u) [Field K] [NumberField K] [Algebra K L]
    (v : Place L) (h : (Primes.norm v).Prime) :
    Primes.norm (Reduction.below K v) = Primes.norm v := by
  obtain ⟨d,hd,he⟩ := RelativeFrobenius.power K v
  have hdiv : Primes.norm (Reduction.below K v) ∣ Primes.norm v := by
    rw [he]
    exact dvd_pow_self _ hd.ne'
  exact (h.eq_one_or_self_of_dvd _ hdiv).resolve_left
    (by have := PrimeSums.two_le (Reduction.below K v);omega)

theorem descended {A : LocalSymbols.{u}} (rs : RankinSelberg.{u})
    (ha : ∀ F : Type u, ∀ [Field F] [NumberField F], NormClasses.ClassNormLaw A F)
    {E : Primes.IntegralLevels.Layer K} [FiniteDimensional K E] [IsGalois K E]
    (σ : E ≃ₐ[K] E) (M : IntermediateField K E) [IsCyclic (E ≃ₐ[M] E)]
    (τ : E ≃ₐ[M] E) (ht : ∀ x : E, τ x = σ x) :
    (primesFor E σ).Infinite := by
  intro hn
  haveI := NumberField.of_module_finite K E
  haveI := NumberField.of_module_finite K M
  have hp : ∀ᶠ v : Place M in Filter.cofinite, Reduction.below K v ∉ primesFor E σ := by
    exact Filter.eventually_cofinite.mpr
      (by simpa using (Reduction.above_finite (L:=M) hn))
  obtain ⟨v,hv,hp',Q,hQ,he,h⟩ := cyclic rs (ha M) τ _ hp
  apply hv
  refine ⟨Q,hQ,?_,fun x ↦ ?_⟩
  · change Q.comap (algebraMap (𝓞 K) (𝓞 E)) =
      v.val.comap (algebraMap (𝓞 K) (𝓞 M))
    rw [← he,IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 M) (𝓞 E)]
    rfl
  · rw [prime_down K v hp']
    apply h
    rw [ht]
    exact algebraMap_galRestrict_apply (𝓞 K) σ x

theorem all_primes {A : LocalSymbols.{u}} (rs : RankinSelberg.{u})
    (ha : ∀ F : Type u, ∀ [Field F] [NumberField F], NormClasses.ClassNormLaw A F)
    (K : Type u) [Field K] [NumberField K] : InfiniteFrobenius K := by
  intro E _ _ σ
  let M := fixedField (Subgroup.zpowers σ)
  have he : M.fixingSubgroup = Subgroup.zpowers σ :=
    fixingSubgroup_fixedField (Subgroup.zpowers σ)
  haveI : IsCyclic M.fixingSubgroup := 
    M.fixingSubgroup.isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ,he.symm⟩
  haveI : IsCyclic (E ≃ₐ[M] E) :=
    isCyclic_of_surjective M.fixingSubgroupEquiv M.fixingSubgroupEquiv.surjective
  have hmem : σ ∈ M.fixingSubgroup := he.symm ▸ Subgroup.mem_zpowers σ
  exact descended rs ha σ M (M.fixingSubgroupEquiv ⟨σ,hmem⟩) (fun _ ↦ rfl)

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent in
theorem infinite (F : FiniteReciprocity.{u}) (rs : RankinSelberg.{u}) (B : NormClasses.FiniteArtin.{u})
    (K : Type u) [Field K] [NumberField K] : InfiniteFrobenius K :=
  all_primes rs (NormClasses.FiniteArtin.toGlobal F.every B) K



end DegreeOne
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end




end


-- RedENodal
section



/-! # Integral symmetries and rank-one variation on each diagonal character -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

namespace Node
open Matrix Module Primes SinglePlace Coefficient Mirror
open IntegralPencil IntegralPencil.RealLabels
open Dwork.Fermat Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open Middle Control.Adeles.Pieces
variable {m n : ℕ} [NeZero m]
variable {K : Type u} [Field K] {C : Betti m K}
  {ω : AlgebraicClosure K} {z : rootsOfUnity m (AlgebraicClosure K)}

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Circles
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
variable [CharZero K] {X : RealLabels.RankedFermat C} {A : GL C.W ℤ}

structure Variation (C : Betti m K) (A : GL C.W ℤ) : Prop where
  reversal : Commute A.val C.J
  symmetry : ∀ g, Commute A.val (C.a g)
  form : A.valᵀ * C.Q.val * A.val = C.Q.val
  line : ∀ χ : diagonals m (AlgebraicClosure K) →* (AlgebraicClosure K)ˣ,
    ∃ v : C.W → AlgebraicClosure K, ∀ x ∈ Diamond.weight
      (linear (C.stalk (AlgebraicClosure K)).ρ) χ, ∃ a : AlgebraicClosure K,
        Specialize.cast (AlgebraicClosure K) A *ᵥ x - x = a • v

theorem variation (h : NodalAtOne X A) (hω : IsPrimitiveRoot ω m) (ho : Odd m) :
    Variation C A := by
  have H := Nodal.WithReversal.consequences h hω (Nodal.full_injective m) ho
    (Diamond.extendedCup_skew (K:=Cplx.{u}) C.skew)
    (fun g ↦ (Diamond.extended_pairing_iff (J:=C.Q.val) (A:=C.a g) Cplx.{u}).mpr (C.cup g))
    ((Diamond.extended_pairing_iff (J:=C.Q.val) (A:=C.J) Cplx.{u}).mpr C.perm)
  refine ⟨Diamond.commute_integral (C:=A.val) (A:=C.J) (K:=Cplx.{u}) H.1,
    (fun g ↦ Diamond.commute_integral (C:=A.val) (A:=C.a g) (K:=Cplx.{u}) (H.2.1 g)),
    (Diamond.extended_pairing_iff (J:=C.Q.val) (A:=A.val) Cplx.{u}).mp H.2.2.1,?_⟩
  let j := std.symm.toRingHom.comp X.j
  intro χ
  let χ' := (Units.map j.toMonoidHom).comp χ
  obtain ⟨v,hv⟩ := H.2.2.2.line H.2.1 χ'
  apply Decompose.pullback j
    (fun x ↦ x ∈ Diamond.weight (linear (C.stalk (AlgebraicClosure K)).ρ) χ)
    (fun x ↦ Specialize.cast (AlgebraicClosure K) A *ᵥ x - x)
  refine ⟨v,fun x hx ↦ ?_⟩
  have hx' : j ∘ x ∈ Diamond.weight (linear (C.stalk Cplx.{u}).ρ) χ' := by
    refine Decompose.weight_map j (fun g ↦ ?_) hx
    exact Matrix.ext (fun r s ↦ (map_intCast j (C.a g r s)).symm)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (hv (Submodule.mem_map.mpr ⟨j ∘ x,hx',rfl⟩))
  refine ⟨a,?_⟩
  change a • v = (Specialize.cast Cplx.{u} A *ᵥ (j ∘ x) - j ∘ x) at ha
  rw [ha,← Specialize.map_cast j]
  funext i
  rw [Function.comp_apply,Pi.sub_apply,map_sub,j.map_mulVec]
  rfl

end Node

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEProjector
section




/-! # The projector, its self-adjointness, and base change of integral identities -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

namespace Actual
open Matrix Module Primes SinglePlace Coefficient Mirror
open IntegralPencil IntegralPencil.RealLabels
open Dwork.Fermat Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open Middle Control.Adeles.Pieces
variable {m n : ℕ} [NeZero m]
variable {K : Type u} [Field K] {C : Betti m K}
  {ω : AlgebraicClosure K} {z : rootsOfUnity m (AlgebraicClosure K)}

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Circles
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
variable [CharZero K] {X : RealLabels.RankedFermat C} {A : GL C.W ℤ}

open Eigenlines
variable (hω : IsPrimitiveRoot ω m) (hd : n+2 < m)

abbrev flip (C : Betti m K) := C.flipData hω (Betti.chosen_primitive hω) hd

theorem reality (X : RealLabels.RankedFermat C) :
    (RealOrder.real m ω X.j).subtype.mapMatrix (Circles.projection hω X n) =
      (flip hω hd C).idempotent := by
  rw [Circles.specification,← RealOrder.Projective.projective_average hω
    ((X.complex hω).betti hω),RealOrder.forget_eq hω C hd]

theorem adjoint (C : Betti m K) :
    (flip hω hd C).idempotentᵀ * Specialize.cast (AlgebraicClosure K) C.Q =
      Specialize.cast (AlgebraicClosure K) C.Q * (flip hω hd C).idempotent :=
  (flip hω hd C).self_adjoint (formAt (AlgebraicClosure K) C.Q).val
    (C.diagonal_cup _) (C.reversal_cup _)
    ⟨Mirror.rev,Mirror.rev,Mirror.rev_rev,Mirror.rev_rev⟩ (C.stalk _).flip
      (character_rev hω (Betti.chosen_primitive hω))

theorem symmetry (A : GL C.W ℤ) (hj : Commute A.val C.J)
    (ha : ∀ d, Commute A.val (C.a d)) :
    Commute (Specialize.cast (AlgebraicClosure K) A) (flip hω hd C).J ∧
    ∀ d, Commute (Specialize.cast (AlgebraicClosure K) A) ((C.stalk (AlgebraicClosure K)).ρ d) :=
  ⟨hj.map (Int.castRingHom (AlgebraicClosure K)).mapMatrix,
    fun d ↦ (ha d).map (Int.castRingHom (AlgebraicClosure K)).mapMatrix⟩

theorem pairing (A : GL C.W ℤ) (ha : A.valᵀ * C.Q.val * A.val = C.Q.val) :
    (Specialize.cast (AlgebraicClosure K) A)ᵀ *
      Specialize.cast (AlgebraicClosure K) C.Q * Specialize.cast (AlgebraicClosure K) A =
        Specialize.cast (AlgebraicClosure K) C.Q := by
  have h := congrArg (Int.castRingHom (AlgebraicClosure K)).mapMatrix ha
  rw [map_mul,map_mul] at h
  exact h

theorem order (F : FermatBasis C) (z : rootsOfUnity m (AlgebraicClosure K)) :
    (deck F z)^m = 1 := by
  have h : (axis z (Mirror.center m))^m = 1 := by
    funext i
    rw [Pi.pow_apply]
    exact Subtype.ext ((mem_rootsOfUnity _ _).mp (axis z (Mirror.center m) i).property)
  change ((bettiAt (AlgebraicClosure K) F.a) (axis z (Mirror.center m)))^m = 1
  rw [← map_pow,h,map_one]

end Actual

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEDataPaths
section


/-! # The arithmetic part of the even pencil input -/
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

open Dwork.DualPair.Integral.NodalOrbit Dwork.Fermat

inductive PencilCheckEvenData (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      Hypersurface.Charts.RelativePencil (OK K) m p →
      ∃ (Y₀ : PencilCheck.Levels (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U p),
        let C₀ := Y₀.cover.betti (evenOrigin hD m hm ho) (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        PencilCheck.compatible (evenOrigin hD m hm ho) C₀ (BUFM.Singular.Central.evenLabels m) (RingHom.id (AlgebraicClosure K)) ∧
        (∀ a ha, BettiLevel.reversed (evenOrigin hD m hm ho) (C₀ a ha) (Circles.Nodal.reverseSlots (Circles.Nodal.coordinates m))) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        T.fullMapsOrigin (RingHom.id _) ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.entire ht.choose_spec.1).a ∧
        ∀ c : T.Tower, evenMapsTrace (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 c ∧
        evenStalkLocalPeriods (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T M ht.choose_spec.1 (Fintype.card ι) c)

def PencilCheckEvenReduced (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      PencilCheckEvenData hF hD M m K ι ht dim ho he hm

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end


end


-- RedKPaths
section


/-! # Odd-pencil data after eliminating the local monodromy premise

The two remaining fields are copied from PencilCheckOddPaths of PencilCheckPaths.
-/
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 4400000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

inductive PencilCheckOddData (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves

    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U 2),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        PencilCheck.compatible (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddMapsOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit : ∃ (P : Fin (D.m-1) → Piece (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (s : Piece.sequence P),
      let C := Piece.graded P s
      ∃ (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtPole (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U ℓ),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        PencilCheck.compatible (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddMapsOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddStalkSingle Ω ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ ((hC.origin).marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def PencilCheckOddReduced (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      PencilCheckOddData T hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e


end CharacterPair
end BUFM.PositiveBG
end


end


-- RedICUse
section




set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

variable {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    {B : LocalModule v n V} {θ : atCenter v n →* ℂˣ}
    {P Q : atGroup v n → V →ₗ[Coefficient.{u}] Coefficient.{u}}

/-- Lifting into a right-translation representation of bounded functions.
There is no Whittaker character or unipotent covariance in this input. -/
def BoundedLifting.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] (v : InfinitePlace F) {m : ℕ}, 1 < m →
    ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V]
      (B : LocalModule v m V), B.Admissible → ∀ θ : atCenter v m →* ℂˣ,
      (∀ z, ‖(θ z).val‖ = 1) → ∀ i : V →ₗ[Coefficient.{a}] LocalPairSpace v m,
      Function.Injective i → SmoothPair B θ i → Nonempty (Analytic.Extension i)

/-- Local multiplicity one for two continuous functionals on an
irreducible admissible isometric Banach representation. -/
def ContinuousUniqueness.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] (v : InfinitePlace F) {m : ℕ}, 1 < m →
    Analytic.FunctionalUniqueness (includeCompact v m) {g | atUpper g} atWhittaker

theorem from_continuous (L : BoundedLifting.{u}) (A : ContinuousUniqueness.{u}) :
    AdmissibleUniqueness.{u} := by
  intro F _ _ v m hm V _ _ B ha θ hθ P Q hP hQ hQ₀
  let i := pairMap hP hQ
  have hn : ∃ x g, (i x g).2 ≠ 0 := by
    by_contra! h
    apply hQ₀
    funext g
    exact LinearMap.ext fun x ↦ ULift.ext _ _ (h x g)
  have hh := smooth_pair hP hQ
  have hi := hh.inj hn
  obtain ⟨e⟩ := L v hm B ha θ hθ i hi hh
  have hu : Analytic.pairTranslation {g | atUpper g} atWhittaker i :=
    fun b hb x t ↦ Prod.ext (hP.unipotent b hb t x) (hQ.unipotent b hb t x)
  haveI := compactAt v m
  obtain ⟨c,hc⟩ := Analytic.realization (a:=includeCompact v m) (ρ:=B.compact)
    (b:=pathAt) (d:=B.infinitesimal) (A v hm) (includeContinuous _ _) e.integrates
    hi hh.compact B.finite ha hh.infinitesimal B.simple hu hn
  exact ⟨complexLift.{u} c,funext fun g ↦ LinearMap.ext fun x ↦ ULift.ext _ _ (hc x g)⟩

open LocalLanglands.SmoothDual

theorem from_functionals (hG : GelfandKazhdan.{u}) (L : BoundedLifting.{u})
    (A : ContinuousUniqueness.{u}) (rs : RankinSelberg.{u})
    {Z : HigherCharacters.{u}} (U : Z.SpectrumLaws) : MatrixIndependence.{u} :=
  from_admissible hG (from_continuous L A) rs U

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end





end


-- RedIDUse
section





set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

open RealOrComplex

/-- The local functional theorem for GL_n(ℝ) and GL_n(ℂ), with the
orthogonal and unitary compact groups and the standard trace character. -/
def StandardUniqueness.{a} : Prop :=
  ∀ (r : Bool) {m : ℕ}, 1 < m →
    Analytic.FunctionalUniqueness (rotations.{a} r m).subtype
      {g | upper g} RealOrComplex.character

theorem standard_to_continuous (A : StandardUniqueness.{u}) : ContinuousUniqueness.{u} := by
  intro F _ _ v m hm
  let s := base v
  have hs : site s = v := InfinitePlace.mk_embedding _
  rw [← hs]
  intro E _ _ _
  refine Analytic.FunctionalUniqueness.pull (a:=(rotations.{u} (realFlag s) m).subtype)
    (a':=includeCompact (site s) m) (U:={g | upper g}) (ψ:=RealOrComplex.character)
    (U':={g | atUpper g}) (ψ':=atWhittaker) (A (realFlag s) hm) (enter s m) (enterK s m)
    (fun x ↦ ⟨_,enter_left s x⟩) (enterK_onto s m)
    (enter_continuous s m) (enterK_commutes s m) ?_ ?_ (F:=E)
  · exact fun _ hb ↦ enter_upper s hb
  exact fun b _ ↦ enter_character s b

open LocalLanglands.SmoothDual

theorem from_standard (hG : GelfandKazhdan.{u}) (L : BoundedLifting.{u})
    (A : StandardUniqueness.{u}) (rs : RankinSelberg.{u})
    {Z : HigherCharacters.{u}} (U : Z.SpectrumLaws) : MatrixIndependence.{u} :=
  from_functionals hG L (standard_to_continuous A) rs U

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end





end


-- RedIDClassical
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace Whittaker
open CuspidalModel.WhittakerProof
open FormTests
open BUFM.Jacquet.Whittaker
attribute [local instance] compact
variable {X Y : IntegralSpace K n} {η₀ : Idelic K →* ℂˣ}
  {μ : Measure ((traceCharacter K).unipotent n).Domain} [IsProbabilityMeasure μ]


open LocalArch BUFM.PositiveBG.SmoothTest
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {S : Submodule Coefficient.{u} X.V}
    {W T : Adelic.Factor K n → X.V →ₗ[Coefficient.{u}] Coefficient.{u}}

variable {v : InfinitePlace K}
open BUFM.Jacquet.Whittaker.AtInfinity

open RealOrComplex

/-- Specialized extension of smooth, compact-finite right realizations on
GL over ℝ and ℂ. The target consists of pairs of bounded functions.
The central subgroup acts by unitary scalars. -/
def StandardLifting.{a} : Prop :=
  ∀ (r : Bool) {m : ℕ}, 1 < m →
    ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V]
      (B : ModuleTest r m V) (i : V →ₗ[Coefficient.{a}] BoundedPair r m),
      SmoothBounded B i → Nonempty (Analytic.Extension i)

theorem standard_lifting (L : StandardLifting.{u}) : BoundedLifting.{u} := by
  intro F _ _ v m hm
  let s := base v
  have e : site s = v := InfinitePlace.mk_embedding _
  rw [← e]
  intro V _ _ B ha θ hθ i hi h
  obtain ⟨Z⟩ := L (realFlag s) hm (moduleAt ha) _ (reframe_smooth ha hθ hi h)
  exact ⟨Analytic.Extension.pull (i:=i) (p:=enter s m) (hp:=enter_continuous s m)
    Z (atSite s m) (site_continuous s m) (enter_left s)⟩

open LocalLanglands.SmoothDual

theorem from_classical (hG : GelfandKazhdan.{u}) (L : StandardLifting.{u})
    (A : StandardUniqueness.{u}) (rs : RankinSelberg.{u})
    {Z : HigherCharacters.{u}} (U : Z.SpectrumLaws) : MatrixIndependence.{u} :=
  from_standard hG (standard_lifting L) A rs U

end Whittaker

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end





end
