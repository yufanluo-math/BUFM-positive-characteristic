import PencilJGeo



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

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians Meridians.Analytic
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open Compass.PencilCharts PurityModel Realization
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity
attribute [local instance] Compass.PencilCharts.localPaths
variable (P : PointedLine L m) (hm : 2 < m) {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
    (A₀ : CoverOn (chosen L m)) (j₁ : X ≃ A₀.atZero)
    (σ : RootIndex.{u} m → Equiv.Perm X) (r : GK L →* Equiv.Perm X)

open Singular.LocalSystem
variable {W : Type u} [Fintype W] [DecidableEq W]
    {Y₀ : Type u} (u₀ : (W → ZMod n) ≃ Y₀)
    (R : GK L →* Matrix W W (ZMod n))

variable (o : Odd (m-3+1)) {a : ℕ}
   (D : PencilCheck.Level β A.U p a) (T : GK L →* Matrix A.W A.W (ZMod (p^a)))

include hr in
theorem realizes_follows (hh : atMostTwo L m) (hl : IsLocallyConstant T)
    (hc : ∀ t : GK L, realOn β t → T t = conjBettiMod O A (p^a))
    (hreal : (D.cover.betti O o).atReal (conjugation m I))
    (hs : ∀ z : Frobenius L, z.v ∉ atPrime L p → z.v ∉ atPrime L m →
       fixesRoots m z.φ⁻¹ → ∀ v, ((D.cover.betti O o).level o).origin z.φ⁻¹ v = T z.φ⁻¹ *ᵥ v) :
    Realizes O A β o D T := by
  obtain ⟨t,ht⟩ := real_origin β _ (hr _) rfl
  let B := D.cover.betti O o
  let U := B.level o
  let S := fun g => ∀ v, U.origin g v = T g *ᵥ v
  refine propagate (all_chebotarev L) hh (finite_modulus (NeZero.ne m) L) ht
    (P:=S) ?_ ?_ ?_ hs
  · have h := ((origin_lc U).comp₂ hl (fun x y => ∀ v, x v = y *ᵥ v)).isClosed_fiber True
    simpa only [eq_iff_iff,iff_true] using h
  · intro x y hx hy v
    rw [origin_mul,hy,hx,Matrix.mulVec_mulVec,map_mul]
  · intro v
    rw [linear_infinity B o hreal ht v,(B.infinity o hreal).columns_eq _ ht,hc _ ht]
    rfl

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

variable {ι : Type u} [Fintype ι] {D : Numbers} {i : ι ≃ Index D.r}
   {ξ₁ : K} (h : IsPrimitiveRoot ξ₁ D.m)
   (O₁ : Central.Orientation D.m (Slots (Matching.labels D i)))
   (Y₁ : Central.Marking K D.m (Equiv.refl (Slots (Matching.labels D i))))
   (o : Odd (D.m-3+1)) (hp : ¬ p ∣ D.m)
   (P : PointedLine L D.m)
set_option maxHeartbeats 4600000

def oddRep (a : ℕ) := (origin_odd Q β hr hn hD a O₁ h Y₁ hp).choose

def OddGeometry : Prop :=
  ∀ a : ℕ, 0 < a → MarkedGeometry O₁ Y₁ β P (oddDegree D) o (oddRep Q β hr hn hD h O₁ Y₁ hp a)

theorem odd_explicit_iff (Z : PencilCheck.Levels β Y₁.U p) :
    oddExplicit Q h O₁ Y₁ (Z.cover.betti O₁ o) o ↔
      ∀ (a : ℕ) (ha : 0 < a), Realizes O₁ Y₁ β o (Z a ha) (oddRep Q β hr hn hD h O₁ Y₁ hp a) := by
  have ht (a : ℕ) := (origin_odd Q β hr hn hD a O₁ h Y₁ hp).choose_spec
  constructor
  · intro ht' a ha
    obtain ⟨hc,hf⟩ := ht' a ha
    refine realizes_follows O₁ Y₁ β hr o _ _ (cm_roots Q hr hn hD h)
      (ht a).locally (ht a).infinity hc ?_
    intro z hu hv hg v
    obtain ⟨f,he,_,hg'⟩ := fixedAbove Q hr hn hD h z hg
    rw [←hg',oddRep,(ht a).frob f (awayAbove he hu) (awayAbove he hv)]
    exact hf hp f (awayAbove he hu) (awayAbove he hv) v
  · intro he a ha
    refine ⟨Realizes.infinity O₁ Y₁ β hr o _ _ (he a ha) (ht a).infinity,?_⟩
    intro hp' f hu hv
    haveI := res_max f.v
    intro v
    exact (he a ha _ v).trans (congrArg (fun X => X *ᵥ v) ((ht a).frob f hu hv))

theorem odd_geometry_iff :
    (∃ Z : PencilCheck.Levels β Y₁.U p, oddExplicit Q h O₁ Y₁ (Z.cover.betti O₁ o) o) ↔
      OddGeometry Q β hr hn hD h O₁ Y₁ o hp P := by
  have hu (a : ℕ) := marked_geometry_iff O₁ Y₁ β P (oddDegree D) o
    (oddRep Q β hr hn hD h O₁ Y₁ hp a) (origin_odd Q β hr hn hD a O₁ h Y₁ hp).choose_spec.locally
  constructor
  · rintro ⟨Z,hZ⟩ a ha
    exact (hu a).mp ⟨Z a ha,(odd_explicit_iff Q β hr hn hD h O₁ Y₁ o hp Z).mp hZ a ha⟩
  · intro hv
    choose Z hZ using fun a ha => (hu a).mpr (hv a ha)
    exact ⟨Z,(odd_explicit_iff Q β hr hn hD h O₁ Y₁ o hp Z).mpr hZ⟩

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
  {m : ℕ} [Fact m.Prime] {J : Type u} [Fintype J] {s : J → ZMod m}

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

open RealCohomology.IntegralPencil
variable (O₁ : Central.Orientation m (Circles.EvenFrame.Coordinates.{u} m))
   (Y₁ : Central.EvenMarking m L)
   (o : Odd (m-3+1)) (hp : ¬ p ∣ m)
   (ht : RootTrace m L) (hm : 2 < m) (P : PointedLine L m)
set_option maxHeartbeats 4600000

def evenRep (a : ℕ) := (origin_even O₁ Y₁.reversal.L.j hr Y₁ hp a ht Fact.out hm).choose

def EvenGeometry : Prop :=
  ∀ a : ℕ, 0 < a → MarkedGeometry O₁ Y₁ Y₁.reversal.L.j P hm o (evenRep hr O₁ Y₁ hp ht hm a)

theorem even_explicit_iff (Z : PencilCheck.Levels Y₁.reversal.L.j Y₁.U p) :
    evenExplicit O₁ Y₁ (Z.cover.betti O₁ o) o ht ↔
      ∀ (a : ℕ) (ha : 0 < a), Realizes O₁ Y₁ Y₁.reversal.L.j o (Z a ha) (evenRep hr O₁ Y₁ hp ht hm a) := by
  have he (a : ℕ) := (origin_even O₁ Y₁.reversal.L.j hr Y₁ hp a ht Fact.out hm).choose_spec
  constructor
  · intro ht' a ha
    obtain ⟨hc,hf⟩ := ht' a ha
    refine realizes_follows O₁ Y₁ Y₁.reversal.L.j hr o _ _ (atMostTwo.of_trace ht)
      (he a).locally (he a).infinity hc ?_
    intro z hu hv hg v
    exact (hf hp z hu hv hg v).trans (congrArg (fun X => X *ᵥ v) ((he a).frob z hu hv hg)).symm
  · intro hs a ha
    refine ⟨Realizes.infinity O₁ Y₁ Y₁.reversal.L.j hr o _ _ (hs a ha) (he a).infinity,?_⟩
    intro hp' z hu hv hg
    intro φ ρ v
    exact (hs a ha _ v).trans (congrArg (fun X => X *ᵥ v) ((he a).frob z hu hv hg))

theorem even_geometry_iff :
    (∃ Z : PencilCheck.Levels Y₁.reversal.L.j Y₁.U p, evenExplicit O₁ Y₁ (Z.cover.betti O₁ o) o ht) ↔
      EvenGeometry hr O₁ Y₁ o hp ht hm P := by
  have hu (a : ℕ) := marked_geometry_iff O₁ Y₁ Y₁.reversal.L.j P hm o
    (evenRep hr O₁ Y₁ hp ht hm a) (origin_even O₁ Y₁.reversal.L.j hr Y₁ hp a ht Fact.out hm).choose_spec.locally
  constructor
  · rintro ⟨Z,hZ⟩ a ha
    exact (hu a).mp ⟨Z a ha,(even_explicit_iff hr O₁ Y₁ o hp ht hm Z).mp hZ a ha⟩
  · intro hv
    choose Z hZ using fun a ha => (hu a).mpr (hv a ha)
    exact ⟨Z,(even_explicit_iff hr O₁ Y₁ o hp ht hm Z).mpr hZ⟩

end General
end Jacobi
end BUFM.PoleProof
end


