import PencilJDone
import PencilRHDescent
import CoreBatch18166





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

abbrev stalk : arithGroup L m →* P.Γ := (P.equivalence GenericSets.affine_sites).genericMap

theorem generic_eval (g : arithGroup L m) (x : X) (a : A₀.A) :
    g (genericMark A₀ j₁ P x a) =
      genericMark A₀ j₁ P (characters P A₀ j₁ (stalk P g) x) a := by
  have h := (P.equivalence GenericSets.affine_sites).atGeneric g A₀ (j₁ x) a
  change g (genericMark A₀ j₁ P x a) =
    Equiv.ulift (P.paths.fromZero A₀ (onZero P A₀ (stalk P g) (j₁ x))) a at h
  rw [←char_apply P A₀ j₁] at h
  exact h

def Vertical (p : ℕ) [Fact p.Prime] (ρ : P.Γ → Equiv.Perm X) : Prop :=
  let U := chosen L m
  letI := (GroundLine.scalar U p).toAlgebra
  letI := Algebra.compHom U.Ω (GroundLine.scalar U p)
  haveI : IsScalarTower (OpenLine.Base (OK L) m p) U.R U.Ω :=
    IsScalarTower.of_algebraMap_eq' rfl
  let R := OpenLine.Base (OK L) m p
  let f := OpenLine.ofPoly (R := OK L) m p
  ∀ W : Ideal (integralClosure R U.Ω), W.IsPrime →
    (∃ v : Ideal (OK L), v.IsMaximal ∧
      ∀ q, algebraMap R (integralClosure R U.Ω) (f q) ∈ W ↔ q.map (Ideal.Quotient.mk v) = 0) →
    ∀ g : U.Ω ≃ₐ[U.R] U.Ω, linearInertia W g → ρ (stalk P g) = 1

theorem vertical_formula :
    verticallyGood p A₀ ↔ Vertical P p (characters P A₀ j₁) := by
  constructor
  · intro h W hW hv g hg
    apply Equiv.ext
    intro x
    apply (genericMark A₀ j₁ P).injective
    apply AlgHom.ext
    intro a
    rw [← generic_eval]
    exact h W hW hv g hg _ a
  · intro h W hW hv g hg χ a
    obtain ⟨x,rfl⟩ := (genericMark A₀ j₁ P).surjective χ
    rw [generic_eval,h W hW hv g hg]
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

def Formula (x : P.Γ) := geo P β hm σ (part P x) * r (P.pr x)

structure Geometry (p : ℕ) [Fact p.Prime] : Prop where
  arithmetic : Compat P β hm σ r
  vertical : Vertical P p (Formula β P hm σ r)

theorem formula_eq (h : Acts β j₁ (fun i x => σ i x)) (hr : atOrigin A₀ j₁ r) (x : P.Γ) :
    characters P A₀ j₁ x = Formula β P hm σ r x :=
  ((exactly P β hm A₀ σ r j₁).mp ⟨h,hr⟩).determine P _ _ x

theorem geometry_iff (hr : IsLocallyConstant r) :
    (∃ (A : CoverOn (chosen L m)) (j : X ≃ A.atZero),
      Acts β j (fun i x => σ i x) ∧ atOrigin A j r ∧ verticallyGood p A) ↔
    Geometry β P hm σ r p := by
  have eq (A : CoverOn (chosen L m)) (j : X ≃ A.atZero)
      (h : Acts β j (fun i x => σ i x)) (h₀ : atOrigin A j r) :
      verticallyGood p A ↔ Vertical P p (Formula β P hm σ r) := by
    rw [vertical_formula P A j,←funext (formula_eq β P hm A j σ r h h₀)]
  constructor
  · rintro ⟨A,j,h,h₀,hv⟩
    exact ⟨(arithmetic_iff P β hm σ r hr).mp ⟨A,j,h,h₀⟩,(eq A j h h₀).mp hv⟩
  · intro h
    obtain ⟨A,j,h₁,h₂⟩ := (arithmetic_iff P β hm σ r hr).mpr h.arithmetic
    exact ⟨A,j,h₁,h₂,(eq A j h₁ h₂).mpr h.vertical⟩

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

def sheetAction : GK L →* Equiv.Perm Y₀ where
  toFun g :=
    { toFun y := u₀ (R g *ᵥ u₀.symm y)
      invFun y := u₀ (R g⁻¹ *ᵥ u₀.symm y)
      left_inv y := by
        dsimp only
        rw [Equiv.symm_apply_apply,Matrix.mulVec_mulVec,←map_mul,inv_mul_cancel,
          map_one,one_mulVec,Equiv.apply_symm_apply]
      right_inv y := by
        dsimp only
        rw [Equiv.symm_apply_apply,Matrix.mulVec_mulVec,←map_mul,mul_inv_cancel,
          map_one,one_mulVec,Equiv.apply_symm_apply] }
  map_one' := by
    apply Equiv.ext
    intro x
    exact show u₀ (R 1 *ᵥ u₀.symm x) = x by
      rw [map_one,one_mulVec,Equiv.apply_symm_apply]
  map_mul' x y := by
    apply Equiv.ext
    intro z
    change u₀ (R (x*y) *ᵥ u₀.symm z) = u₀ (R x *ᵥ u₀.symm (u₀ (R y *ᵥ u₀.symm z)))
    rw [Equiv.symm_apply_apply,Matrix.mulVec_mulVec,map_mul]

theorem sheetAction_eval (g : GK L) (v : W → ZMod n) :
    sheetAction u₀ R g (u₀ v) = u₀ (R g *ᵥ v) := by
  change u₀ (R g *ᵥ u₀.symm (u₀ v)) = _
  rw [Equiv.symm_apply_apply]

theorem sheetAction_loc (h : IsLocallyConstant R) : IsLocallyConstant (sheetAction u₀ R) := by
  apply locally_follows h
  intro x y he
  apply Equiv.ext
  intro z
  change u₀ (R x *ᵥ u₀.symm z) = u₀ (R y *ᵥ u₀.symm z)
  rw [he]

variable (o : Odd (m-3+1)) (a : ℕ)

def sheetBasis (n : ℕ) [NeZero n] :
    (A.W → ZMod n) ≃ ModSheet n (Singular.Fermat.Fibre m I) (m-3) :=
  (WithValues.marking n A.U.basis O.P o).trans (dualSheet n O.P o).symm

theorem transport_atOrigin {B : CoverOn (chosen L m)} (h : atOrigin A₀ j₁ r)
    (e : B.A ≃ₐ[(chosen L m).R] A₀.A) :
    atOrigin B (j₁.trans (transportZero e)) r := by
  intro g x b
  exact h g x (e b)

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

def Realizes : Prop :=
  ∀ g v, ((D.cover.betti O o).level o).origin g v = T g *ᵥ v

theorem realizes_iff :
    Realizes O A β o D T ↔
      atOrigin _ D.comparison (sheetAction (sheetBasis O A o (p^a)) T) := by
  let l := (D.cover.betti O o).level o
  let B := sheetBasis O A o (p^a)
  constructor
  · intro h g x y
    obtain ⟨v,rfl⟩ := B.surjective x
    change actOn g (l.zero v y) = D.comparison (sheetAction B T g (B v)) y
    rw [sheetAction_eval,←h]
    exact (l.zero_eval g v y).symm
  · intro h g v
    apply l.zero.injective
    apply points_equal
    intro y
    rw [show l.zero (((D.cover.betti O o).level o).origin g v) y = _ from l.zero_eval g v y]
    have e := h g (B v) y
    change actOn g (l.zero v y) = D.comparison (sheetAction B T g (B v)) y at e
    rw [sheetAction_eval] at e
    exact e

include hr in
theorem Realizes.infinity (h : Realizes O A β o D T)
    (hc : ∀ t : GK L, realOn β t → T t = conjBettiMod O A (p^a)) :
    (D.cover.betti O o).atReal (conjugation m I) := by
  obtain ⟨t,ht⟩ := real_origin β _ (hr _) rfl
  intro x b
  obtain ⟨v,rfl⟩ := (WithValues.marking (p^a) A.U.basis O.P o).surjective x
  rw [WithValues.pull_marking]
  have he := ((D.cover.betti O o).level o).zero_eval t v b
  rw [h,hc _ ht] at he
  exact (congrArg β he).trans (ht _)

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

def MarkedGeometry : Prop := by
  let b := sheetBasis O A o (p^a)
  letI := Fintype.ofEquiv (A.W → ZMod (p^a)) b
  letI := Nonempty.intro (b 0)
  exact Geometry β P hm (BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.PurityModel.rotation A.U (p^a)) (sheetAction b T) p

theorem marked_geometry_iff (h : IsLocallyConstant T) :
    (∃ D : PencilCheck.Level β A.U p a, Realizes O A β o D T) ↔
      MarkedGeometry O A β P hm o T := by
  let b := sheetBasis O A o (p^a)
  letI := Fintype.ofEquiv (A.W → ZMod (p^a)) b
  letI := Nonempty.intro (b 0)
  change _ ↔ Geometry β P hm (BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.PurityModel.rotation A.U (p^a)) (sheetAction b T) p
  rw [←geometry_iff β P hm _ _ (sheetAction_loc b T h)]
  constructor
  · rintro ⟨D,hD⟩
    exact ⟨_,D.comparison,D.loops,(realizes_iff O A β o D T).mp hD,(PurityModel.restrict D).inertia⟩
  · rintro ⟨B,j,hl,he,hv⟩
    let R : RationalLevel β A.U p a := ⟨B,j,hl,hv⟩
    exact ⟨R.extend,(realizes_iff O A β o R.extend T).mpr
      (transport_atOrigin B j _ he hv.extension.some.iso)⟩

end General
end Jacobi
end BUFM.PoleProof
end


