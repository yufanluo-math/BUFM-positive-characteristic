import PencilJPadic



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

variable {E : Type u} [Field E] [Algebra L E] {u₀ : FieldView L E}
   {t : E} {ht : t^m ≠ 1} (η : Between u₀ t ht)
open PadicInt

variable (B₀ : ZMod m → GL W ℤ)

open Based Based.ResidueColumns SinglePlace.BaseChange.LocalComparison.WD

variable (B₁ : ZMod m → GL A.W ℤ) (hB : A.U.integral.Acts (fun i => (B₁ i).val))

def finiteAt (x : P.Γ) : Matrix W W (ZMod n) :=
  (finiteTurns β P hm B₀ n (part P x)).val * R (P.pr x)

include hB
theorem geo_matrix :
    let b := sheetBasis O A o n
    letI := Fintype.ofEquiv (A.W → ZMod n) b
    letI := Nonempty.intro (b 0)
    geo P β hm (BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.PurityModel.rotation A.U n) = (permutationRep b).comp (finiteTurns β P hm B₁ n) := by
  let b := sheetBasis O A o n
  letI := Fintype.ofEquiv (A.W → ZMod n) b
  letI := Nonempty.intro (b 0)
  apply Realization.unique P β hm (geo_loc P β hm (BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.PurityModel.rotation A.U n))
    ((finiteTurns_loc β P hm B₁).comp (permutationRep b))
  intro i
  rw [geo_on,MonoidHom.comp_apply,finiteTurns_on]
  apply Equiv.ext
  intro x
  obtain ⟨v,rfl⟩ := b.surjective x
  rw [permutationRep_apply]
  exact rotation_matrix O A o _ hB i v

theorem moving_matrix (x : P.Γ) (v : A.W → ZMod (p^a)) :
    moving O A β P hm o T x v = finiteAt β P hm T B₁ x *ᵥ v := by
  let b := sheetBasis O A o (p^a)
  letI := Fintype.ofEquiv (A.W → ZMod (p^a)) b
  letI := Nonempty.intro (b 0)
  dsimp only [moving,Formula,finiteAt]
  rw [geo_matrix (n:=p^a) O A β P hm o B₁ hB,←permutationRep_comp]
  change b.symm ((permutationRep b (finiteTurns _ _ _ _ _ _))
      (permutationRep b (T.toHomUnits (P.pr x)) (b v))) = _
  rw [permutationRep_apply,permutationRep_apply,Equiv.symm_apply_apply,mulVec_mulVec]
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

open Singular.LocalSystem
variable {W : Type u} [Fintype W] [DecidableEq W]
    {Y₀ : Type u} (u₀ : (W → ZMod n) ≃ Y₀)
    (R : GK L →* Matrix W W (ZMod n))

variable (o : Odd (m-3+1)) {a : ℕ}
   (D : PencilCheck.Level β A.U p a) (T : GK L →* Matrix A.W A.W (ZMod (p^a)))

variable {E : Type u} [Field E] [Algebra L E] {u₀ : FieldView L E}
   {t : E} {ht : t^m ≠ 1} (η : Between u₀ t ht)
open PadicInt

variable (B₀ : ZMod m → GL W ℤ)

open Based Based.ResidueColumns SinglePlace.BaseChange.LocalComparison.WD

variable (B₁ : ZMod m → GL A.W ℤ) (hB : A.U.integral.Acts (fun i => (B₁ i).val))

def VerticalMatrix (p : ℕ) [Fact p.Prime] {H : Type v} [One H] (ρ : P.Γ → H) : Prop :=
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

def finiteCompat : Prop :=
  ∀ (g : GK L) (i : RootIndex.{u} m),
    (finiteTurns β P hm B₀ n (inner P g (gen P β hm i))).val * R g =
      R g * (Int.castRingHom _).mapMatrix (B₀ i.down).val

theorem perm_equal (b : (W → ZMod n) ≃ Y₀) (x y : GL W (ZMod n)) :
    permutationRep b x = permutationRep b y ↔ x.val = y.val :=
  ⟨fun h => congrArg Units.val (permutationRep_injective b h), fun h => congrArg _ (Units.ext h)⟩

theorem perm_one (b : (W → ZMod n) ≃ Y₀) (x : GL W (ZMod n)) :
    permutationRep b x = 1 ↔ x.val = 1 := by
  rw [←map_one (permutationRep b),perm_equal]
  rfl

include hB
theorem matrix_compat :
    let b := sheetBasis O A o (p^a)
    letI := Fintype.ofEquiv (A.W → ZMod (p^a)) b
    letI := Nonempty.intro (b 0)
    Compat P β hm (BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.PurityModel.rotation A.U (p^a)) (sheetAction b T) ↔
      finiteCompat β P hm T B₁ := by
  let b := sheetBasis O A o (p^a)
  letI := Fintype.ofEquiv (A.W → ZMod (p^a)) b
  letI := Nonempty.intro (b 0)
  change Compat P β hm (BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.PurityModel.rotation A.U (p^a)) (sheetAction b T) ↔ _
  unfold Compat finiteCompat
  apply forall_congr'
  intro g
  apply forall_congr'
  intro i
  rw [eq_mul_inv_iff_mul_eq,←geo_on P β hm (BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.PurityModel.rotation A.U (p^a)) i,
    geo_matrix (n:=p^a) O A β P hm o B₁ hB,←permutationRep_comp]
  simp only [b,MonoidHom.comp_apply,finiteTurns_on,←map_mul]
  rw [perm_equal]
  rfl

theorem matrix_vertical :
    let b := sheetBasis O A o (p^a)
    letI := Fintype.ofEquiv (A.W → ZMod (p^a)) b
    letI := Nonempty.intro (b 0)
    Vertical P p (Formula β P hm (BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.PurityModel.rotation A.U (p^a)) (sheetAction b T)) ↔
      VerticalMatrix P p (finiteAt β P hm T B₁) := by
  let b := sheetBasis O A o (p^a)
  letI := Fintype.ofEquiv (A.W → ZMod (p^a)) b
  letI := Nonempty.intro (b 0)
  change Vertical P p (Formula β P hm (BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.PurityModel.rotation A.U (p^a)) (sheetAction b T)) ↔ _
  unfold Formula
  rw [geo_matrix (n:=p^a) O A β P hm o B₁ hB,←permutationRep_comp]
  constructor
  · intro h W hW hv g hg
    have he := h W hW hv g hg
    simp only [b,MonoidHom.comp_apply,←map_mul,perm_one] at he
    exact he
  · intro h W hW hv g hg
    simp only [b,MonoidHom.comp_apply,←map_mul,perm_one]
    exact h W hW hv g hg

theorem matrix_geometry :
    MarkedGeometry O A β P hm o T ↔ finiteCompat β P hm T B₁ ∧
      VerticalMatrix P p (finiteAt β P hm T B₁) := by
  let b := sheetBasis O A o (p^a)
  letI := Fintype.ofEquiv (A.W → ZMod (p^a)) b
  letI := Nonempty.intro (b 0)
  have h₁ := matrix_compat O A β P hm o T B₁ hB
  have h₂ := matrix_vertical O A β P hm o T B₁ hB
  dsimp only at h₁ h₂
  rw [←h₁,←h₂]
  exact ⟨fun h => ⟨h.arithmetic,h.vertical⟩, fun h => ⟨h.1,h.2⟩⟩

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

variable {E : Type u} [Field E] [Algebra L E] {u₀ : FieldView L E}
   {t : E} {ht : t^m ≠ 1} (η : Between u₀ t ht)
open PadicInt

variable (B₀ : ZMod m → GL W ℤ)

open Based Based.ResidueColumns SinglePlace.BaseChange.LocalComparison.WD

variable (B₁ : ZMod m → GL A.W ℤ) (hB : A.U.integral.Acts (fun i => (B₁ i).val))

variable (U : PositiveLevels (GK L) W p)

def pAt (x : P.Γ) : Matrix W W ℤ_[p] :=
  (geometricLevels β P hm B₀ p).representation (part P x) * U.representation (P.pr x)

theorem reduceTurns (x : P.pr.ker) (a : ℕ) (ha : 0 < a) :
    (toZModPow a).mapMatrix ((geometricLevels β P hm B₀ p).representation x) =
      (finiteTurns β P hm B₀ (p^a) x).val :=
  PositiveLevels.reduction _ _ _ ha

theorem reduceAt (x : P.Γ) (a : ℕ) (ha : 0 < a) :
    (toZModPow a).mapMatrix (pAt β P hm B₀ U x) = finiteAt β P hm (U.r a ha) B₀ x := by
  unfold pAt finiteAt
  rw [map_mul,reduceTurns _ _ _ _ _ _ ha,U.reduction _ _ ha]

def pCompatible : Prop :=
  ∀ (g : GK L) (i : RootIndex.{u} m),
    (geometricLevels β P hm B₀ p).representation (inner P g (gen P β hm i)) * U.representation g =
      U.representation g * (Int.castRingHom _).mapMatrix (B₀ i.down).val

theorem pCompatible_iff :
    pCompatible β P hm B₀ U ↔ ∀ a ha, finiteCompat β P hm (U.r a ha) B₀ := by
  have intcast (a : ℕ) (h : Matrix W W ℤ) :
      (toZModPow (p:=p) a).mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix h) =
        (Int.castRingHom _).mapMatrix h := by
    rw [←RingHom.comp_apply,RingHom.mapMatrix_comp]
    rw [Subsingleton.elim ((toZModPow (p:=p) a).comp (Int.castRingHom ℤ_[p])) (Int.castRingHom _)]
  constructor
  · intro h a ha g i
    have he := congrArg (toZModPow a).mapMatrix (h g i)
    rw [map_mul,map_mul,reduceTurns _ _ _ _ _ _ ha,U.reduction _ _ ha,intcast] at he
    exact he
  · intro h g i
    apply positive_ext
    intro a ha
    rw [map_mul,map_mul,reduceTurns _ _ _ _ _ _ ha,U.reduction _ _ ha,intcast]
    exact h a ha g i

theorem pVertical_iff :
    VerticalMatrix P p (pAt β P hm B₀ U) ↔
      ∀ a ha, VerticalMatrix P p (finiteAt β P hm (U.r a ha) B₀) := by
  constructor
  · intro h a ha Q₀ hQ hv g hg
    rw [←reduceAt _ _ _ _ _ _ a ha,h Q₀ hQ hv g hg,map_one]
  · intro h Q₀ hQ hv g hg
    apply positive_ext
    intro a ha
    rw [reduceAt _ _ _ _ _ _ a ha,map_one]
    exact h a ha Q₀ hQ hv g hg

structure pGeometry : Prop where
  arithmetic : pCompatible β P hm B₀ U
  vertical : VerticalMatrix P p (pAt β P hm B₀ U)

include hB in
theorem pGeometry_iff (T₁ : PositiveLevels (GK L) A.W p) :
    pGeometry β P hm B₁ T₁ ↔
      ∀ a ha, MarkedGeometry O A β P hm o (T₁.r a ha) := by
  simp only [matrix_geometry O A β P hm o _ B₁ hB,forall_and,←pCompatible_iff,←pVertical_iff]
  exact ⟨fun h => ⟨h.arithmetic,h.vertical⟩, fun h => ⟨h.1,h.2⟩⟩

end General
end Jacobi
end BUFM.PoleProof
end


