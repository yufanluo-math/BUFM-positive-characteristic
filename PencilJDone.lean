import CoreBatch18176
import ChInfinite
import CoreBatch10412





set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type u} [Fintype J] {s : J → ZMod m}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.PoleProof.Fermat
variable {B Ω M : Type u} [Field B] [Field Ω] [CharZero Ω] [Field M] 
    (v : PrimeOf K) (f : kappa v →+* B)
    (j : M →+* Ω) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (τ : K →ₐ[ℚ] Ω)

open ProjectiveBetti Primes Reduction PositiveBG.SinglePlace
variable {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) {ξ : M} (hx : IsPrimitiveRoot ξ m)
   (Y : Lattice M J m) (hj : Fintype.card J = m)
   (θ : K →ₐ[ℚ] Cplx.{u})
   (he : (std.symm.toRingHom.comp Y.j) ξ = θ ζ)
   {n : ℕ} [NeZero n] (hG : IsUnit (Fintype.card (J → rootsOfUnity m M):ZMod n))

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

variable [Algebra L K] (Q : FieldView L K) (β : AlgebraicClosure L →+* ℂ)
   (hr : RealBase L) (hn : Nonreal K) (hD : finrank L K = 2)
   (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)

variable {z : Frobenius L} {w : Frobenius K} (hw : w.w = Q.transfer z.w)

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global PlaceRing.DirectArtin

theorem all_chebotarev (K : Type u) [Field K] [NumberField K] : Chebotarev K :=
  (BUFM.Theorem13.chebotarev K).quotients

theorem all_ray : RayAvatar.Reciprocity.{u} := by
  let d : EveryField.{u} := Single.normalizedSymbols.complete.every
  have h := NormClasses.FiniteArtin.toGlobal d (CyclicBound.global_transfer d)
  let P := d.theorems.fields.allFields
  have hN : ∀ (K : Type u) [Field K] [NumberField K], NormTheorem P K :=
    fun K _ _ => ((h K).quotients.normGroups d.theorems.fields.test).fixed d.theorems.fields.test.norm
  let B := LocalSymbols.assembled (Infinity.Global.finite (Infinity.Global.forget hN)) all_chebotarev
  exact (GlobalArtin.RationalModulus.all_rays (Global _ B) all_chebotarev).reciprocity

def actual_ray (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n] :
    RayAvatar.Quotient K n :=
  Classical.choice (all_ray K n (NeZero.ne n))

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type u} [Fintype J] {s : J → ZMod m}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.PoleProof.Fermat
variable {B Ω M : Type u} [Field B] [Field Ω] [CharZero Ω] [Field M] 
    (v : PrimeOf K) (f : kappa v →+* B)
    (j : M →+* Ω) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (τ : K →ₐ[ℚ] Ω)

open ProjectiveBetti Primes Reduction PositiveBG.SinglePlace
variable {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) {ξ : M} (hx : IsPrimitiveRoot ξ m)
   (Y : Lattice M J m) (hj : Fintype.card J = m)
   (θ : K →ₐ[ℚ] Cplx.{u})
   (he : (std.symm.toRingHom.comp Y.j) ξ = θ ζ)
   {n : ℕ} [NeZero n] (hG : IsUnit (Fintype.card (J → rootsOfUnity m M):ZMod n))

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

variable [Algebra L K] (Q : FieldView L K) (β : AlgebraicClosure L →+* ℂ)
   (hr : RealBase L) (hn : Nonreal K) (hD : finrank L K = 2)
   (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)

variable {z : Frobenius L} {w : Frobenius K} (hw : w.w = Q.transfer z.w)

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global PlaceRing.DirectArtin

attribute [local instance] PositiveBG.CharacterPair.atResidue
variable {z : K} (h : IsPrimitiveRoot z m)
  (U : Central.Marking K m e) (V : Central.Marking (AlgebraicClosure L) m e)
  (hp : ¬ p ∣ m) (a : ℕ) (ht : RootTrace m L)

structure FromCM (r : GK L →* Matrix U.W U.W (ZMod (p^a))) : Prop where
  locally : IsLocallyConstant r
  infinity : ∀ t : GK L, realOn β t → r t = conjBettiMod O U (p^a)
  frob : ∀ z : Frobenius K, z.v ∉ atPrime K p → ∀ hv : z.v ∉ atPrime K m,
        haveI := res_max z.v
        r (Q.emb z.φ⁻¹) = fermatEnd U.projective (reduced_unit h J hp a)
          (matchRoots (Orientation.tag_primitive h hv) (anchor_primitive h)).symm (Primes.norm z.v)

structure FromTrace (r : GK L →* Matrix V.W V.W (ZMod (p^a))) : Prop where
  locally : IsLocallyConstant r
  infinity : ∀ t : GK L, realOn β t → r t = conjBettiMod O V (p^a)
  frob : ∀ z : Frobenius L, z.v ∉ atPrime L p → ∀ hv : z.v ∉ atPrime L m, fixesRoots m z.φ⁻¹ →
        let φ := RingHom.id (AlgebraicClosure L)
        let ρ := MulEquiv.ofBijective (redHom z φ) (red_bijective z φ ht.choose_spec.1 hv)
        r z.φ⁻¹ = fermatEnd V.projective (reduced_unit ht.choose_spec.1 J hp a)
          ρ (Primes.norm z.v)

include hr hn hD in
theorem origin_odd {D : Numbers} (O : Central.Orientation D.m I)
    (h : IsPrimitiveRoot z D.m) (U : Central.Marking K D.m e) (hp : ¬p ∣ D.m) :
    ∃ r, FromCM O Q β h U hp a r := by
  obtain ⟨r,hl,hc,he⟩ := origin_numbers O Q β hr hn hD h U hp a
    (oddDegree D) (conductor_numbers D) (all_chebotarev K) (actual_ray K _)
  exact ⟨r,hl,hc,he⟩

include hr in
theorem origin_even (hp' : m.Prime) (hm : 2 < m) :
    ∃ r, FromTrace O β V hp a ht r := by
  obtain ⟨r,hl,hc,he⟩ := origin_trace O β hr V hp a ht hm
    ⟨hp'.odd_of_ne_two hm.ne',.inl hp'⟩ all_chebotarev all_ray
  exact ⟨r,hl,hc,he⟩

end General
end Jacobi
end BUFM.PoleProof
end



