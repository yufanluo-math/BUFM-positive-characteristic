import PencilJCentral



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

def specialization : GK E →* P.Γ := Paths.via P.identify (Levels.basedPath P η)

theorem character_specialization (g : GK E) (x : X) :
    η.send A₀ (j₁ (Realization.characters P A₀ j₁ (specialization P η g) x)) =
      GeometricPoint.move g (η.send A₀ (j₁ x)) := by
  let q := Levels.basedPath P η
  let s : (fibre (chosen L m)).obj A₀ := P.paths.fromZero A₀ (j₁ x)
  rw [char_apply]
  change q.atPoint A₀ (P.identify (Paths.via P.identify q g) • s) = _
  rw [Paths.along_path]
  refine (q.acting g s).trans ?_
  change GeometricPoint.move g (η.send A₀ (P.paths.zero.atPoint A₀
    ((P.paths.zero.atPoint A₀).symm (j₁ x)))) = _
  rw [Equiv.apply_symm_apply]

def moving (x : P.Γ) : Equiv.Perm (A.W → ZMod (p^a)) := by
  let b := sheetBasis O A o (p^a)
  letI := Fintype.ofEquiv (A.W → ZMod (p^a)) b
  letI := Nonempty.intro (b 0)
  exact b.symm.permCongr
    (Formula β P hm (BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.PurityModel.rotation A.U (p^a)) (sheetAction b T) x)

theorem Realizes.specialize (h : Realizes O A β o D T) (g : GK E) :
    ((D.cover.betti O o).level o).action η g =
      moving O A β P hm o T (specialization P η g) := by
  let b := sheetBasis O A o (p^a)
  letI := Fintype.ofEquiv (A.W → ZMod (p^a)) b
  letI := Nonempty.intro (b 0)
  let C := GroundLine.changeBase p (chosen L m) D.V
  let U := (D.cover.betti O o).level o
  let R := Realization.characters P C D.comparison
  have eq := formula_eq β P hm C D.comparison (BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.PurityModel.rotation A.U (p^a))
    (sheetAction b T) D.loops ((realizes_iff O A β o D T).mp h) (specialization P η g)
  dsimp only [moving]
  rw [←eq]
  apply Equiv.ext
  intro v
  change (U.label η).symm (GeometricPoint.move g (U.label η v)) =
    b.symm (R (specialization P η g) (b v))
  apply (U.label η).symm_apply_eq.mpr
  change GeometricPoint.move g (η.send C (D.comparison (b v))) =
    η.send C (D.comparison (b (b.symm (R (specialization P η g) (b v)))))
  rw [Equiv.apply_symm_apply]
  exact (character_specialization P C D.comparison η g (b v)).symm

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

theorem sheetBasis_red (v : A.W → ℤ) : sheetBasis O A o n (Compass.Integral.red n v) =
    LocalSystem.reduce n ⟨A.U.basis v⟩ := by
  rw [sheetBasis,Equiv.trans_apply,WithValues.marking_red,dualSheet_central]

theorem rotation_turn (i : RootIndex.{u} m) (v : A.W → ℤ) :
    BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.PurityModel.rotation A.U n i (sheetBasis O A o n (Compass.Integral.red n v)) =
      sheetBasis O A o n (Compass.Integral.red n (A.U.integral.turn i.down v)) := by
  let f := A.U.atlas.reduction n (m-3)
  let a := fun x : A.W → ℤ => sheetBasis O A o n (Compass.Integral.red n x)
  have ha (x : A.W → ℤ) :
      f (A.U.integral.base x).val = (PencilCheck.modBase A.U n (a x)).val := by
    unfold a
    rw [sheetBasis_red]
    rfl
  exact (partition.{u} m).transport A.U.integral.cover (A.U.atlas.modCover _ _)
    A.U.integral.base (PencilCheck.modBase A.U n) f (A.U.atlas.reduction_continuous _ _)
    (fun _ => rfl) a ha i v

theorem rotation_matrix (M₀ : ZMod m → Matrix A.W A.W ℤ) (h : A.U.integral.Acts M₀)
    (i : RootIndex.{u} m) (v : A.W → ZMod n) :
    BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.PurityModel.rotation A.U n i (sheetBasis O A o n v) =
      sheetBasis O A o n ((Int.castRingHom _).mapMatrix (M₀ i.down) *ᵥ v) := by
  obtain ⟨w,rfl⟩ := Compass.Integral.red_onto v
  rw [rotation_turn,h,Compass.Integral.red_matrix]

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

def finiteTurns (n : ℕ) [NeZero n] : P.pr.ker →* GL W (ZMod n) :=
  (free P β hm _ (fun i => Matrix.GeneralLinearGroup.map
    (Int.castRingHom (ZMod n)) (B₀ i.down))).exists.choose

theorem finiteTurns_loc : IsLocallyConstant (finiteTurns β P hm B₀ n) :=
  (free P β hm _ (fun i => Matrix.GeneralLinearGroup.map
    (Int.castRingHom (ZMod n)) (B₀ i.down))).exists.choose_spec.1

theorem finiteTurns_on (i : RootIndex.{u} m) :
    finiteTurns β P hm B₀ n (gen P β hm i) =
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod n)) (B₀ i.down) :=
  (free P β hm _ (fun i => Matrix.GeneralLinearGroup.map
    (Int.castRingHom (ZMod n)) (B₀ i.down))).exists.choose_spec.2 i

theorem finiteTurns_nat {k : ℕ} [NeZero k] (f : ZMod n →+* ZMod k) (x : P.pr.ker) :
    f.mapMatrix (finiteTurns β P hm B₀ n x).val = (finiteTurns β P hm B₀ k x).val := by
  let y := Matrix.GeneralLinearGroup.map (n:=W) f
  have he : y.comp (finiteTurns β P hm B₀ n) = finiteTurns β P hm B₀ k := by
    refine Realization.unique P β hm ((finiteTurns_loc β P hm B₀).comp y)
      (finiteTurns_loc β P hm B₀) (fun i => ?_)
    rw [MonoidHom.comp_apply,finiteTurns_on,finiteTurns_on]
    apply Units.ext
    change f.mapMatrix ((Int.castRingHom _).mapMatrix _) = (Int.castRingHom _).mapMatrix _
    rw [← RingHom.comp_apply,RingHom.mapMatrix_comp]
    congr 2
    exact Subsingleton.elim _ _
  exact congrArg Units.val (DFunLike.congr_fun he x)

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

def permutationRep : GL W (ZMod n) →* Equiv.Perm Y₀ where
  toFun g :=
    { toFun y := u₀ (g.val *ᵥ u₀.symm y)
      invFun y := u₀ ((g⁻¹).val *ᵥ u₀.symm y)
      left_inv y := by
        dsimp only
        rw [Equiv.symm_apply_apply,Matrix.mulVec_mulVec,Units.inv_mul,
          one_mulVec,Equiv.apply_symm_apply]
      right_inv y := by
        dsimp only
        rw [Equiv.symm_apply_apply,Matrix.mulVec_mulVec,Units.mul_inv,
          one_mulVec,Equiv.apply_symm_apply] }
  map_one' := by
    apply Equiv.ext
    intro x
    exact show u₀ ((1:Matrix W W (ZMod n)) *ᵥ u₀.symm x) = x by
      rw [one_mulVec,Equiv.apply_symm_apply]
  map_mul' x y := by
    apply Equiv.ext
    intro z
    change u₀ ((x.val*y.val) *ᵥ u₀.symm z) = u₀ (x.val *ᵥ u₀.symm (u₀ (y.val *ᵥ u₀.symm z)))
    rw [Equiv.symm_apply_apply,Matrix.mulVec_mulVec]

theorem permutationRep_apply (g : GL W (ZMod n)) (v : W → ZMod n) :
    permutationRep u₀ g (u₀ v) = u₀ (g.val *ᵥ v) := by
  change u₀ (g.val *ᵥ u₀.symm (u₀ v)) = _
  rw [Equiv.symm_apply_apply]

theorem permutationRep_injective : Injective (permutationRep u₀) := by
  intro x y he
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  apply u₀.injective
  rw [←permutationRep_apply,←permutationRep_apply,he]

theorem permutationRep_comp : (permutationRep u₀).comp R.toHomUnits = sheetAction u₀ R := by
  apply MonoidHom.ext
  intro x
  apply Equiv.ext
  intro v
  obtain ⟨w,rfl⟩ := u₀.surjective v
  rw [MonoidHom.comp_apply,permutationRep_apply,sheetAction_eval]
  rfl

end General
end Jacobi
end BUFM.PoleProof
end


