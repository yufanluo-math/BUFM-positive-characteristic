import PencilJpAt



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

variable (T₁ : PositiveLevels (GK L) A.W p) (Z : PencilCheck.Levels β A.U p)
   (hZ : ∀ a ha, Realizes O A β o (Z a ha) (T₁.r a ha))

theorem turns_are_units (M₀ : ZMod m → Matrix A.W A.W ℤ) (h : A.U.integral.Acts M₀)
    (i : ZMod m) : IsUnit (M₀ i) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro v
  obtain ⟨x,rfl⟩ := (A.U.integral.turn i).surjective v
  exact ⟨x,(h i x).symm⟩

def asTurns (M₀ : ZMod m → Matrix A.W A.W ℤ) (h : A.U.integral.Acts M₀) :
    ZMod m → GL A.W ℤ := fun i => (turns_are_units A M₀ h i).unit

theorem asTurns_act (M₀ : ZMod m → Matrix A.W A.W ℤ) (h : A.U.integral.Acts M₀) :
    A.U.integral.Acts (fun i => (asTurns A M₀ h i).val) := h

include hZ hB
theorem stalk_finite (g : GK E) (a : ℕ) (ha : 0 < a) (v : A.W → ZMod (p^a)) :
    (BettiCovers.levels (Z.cover.betti O o) o a ha).action η g v =
      (toZModPow a).mapMatrix (pAt β P hm B₁ T₁ (specialization P η g)) *ᵥ v := by
  change (((Z a ha).cover.betti O o).level o).action η g v = _
  rw [Realizes.specialize O A β P hm o _ _ η (hZ a ha),moving_matrix O A β P hm o _ B₁ hB,
    reduceAt _ _ _ _ _ _ a ha]

theorem stalk_eq [NumberField E] (c : (BettiCovers.levels (Z.cover.betti O o) o).Tower)
    (g : GK E) :
    c.stalk η g = pAt β P hm B₁ T₁ (specialization P η g) := by
  apply positive_ext
  intro a ha
  apply Matrix.ext_of_mulVec_single
  intro i
  have hh := c.agrees η g a ha (Pi.single i 1)
  exact hh.symm.trans (stalk_finite O A β P hm o η B₁ hB T₁ Z hZ g a ha (Pi.single i 1))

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

theorem matrix_lc {G : Type u} [Group G] [TopologicalSpace G] (X : PositiveLevels G W p)
    (a : ℕ) (ha : 0 < a) : IsLocallyConstant (X.r a ha) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  suffices ∀ᶠ y in 𝓝 x, ∀ i j, X.r a ha y i j = X.r a ha x i j from
    this.mono fun _ h => Matrix.ext h
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  exact fun j => (IsLocallyConstant.iff_eventually_eq _).mp (X.lc a ha i j) x

theorem finiteCompat_all (h : finiteCompat β P hm R B₀)
    (g : GK L) (x : P.pr.ker) :
    (finiteTurns β P hm B₀ n (inner P g x)).val * R g =
      R g * (finiteTurns β P hm B₀ n x).val := by
  have h₀ : Respects P β hm (finiteTurns β P hm B₀ n) R.toHomUnits := by
    intro y i
    rw [finiteTurns_on,eq_mul_inv_iff_mul_eq]
    exact Units.ext (h y i)
  have he := h₀.all P β hm _ _ (finiteTurns_loc β P hm B₀) g x
  exact congrArg Units.val (eq_mul_inv_iff_mul_eq.mp he)

theorem pCompatible_all (h : pCompatible β P hm B₀ U)
    (g : GK L) (x : P.pr.ker) :
    (geometricLevels β P hm B₀ p).representation (inner P g x) * U.representation g =
      U.representation g * (geometricLevels β P hm B₀ p).representation x := by
  apply positive_ext
  intro a ha
  rw [map_mul,map_mul,reduceTurns _ _ _ _ _ _ ha,reduceTurns _ _ _ _ _ _ ha,U.reduction _ _ ha]
  exact finiteCompat_all β P hm _ B₀ ((pCompatible_iff β P hm B₀ U).mp h a ha) g x

def representationAt (h : pCompatible β P hm B₀ U) : P.Γ →* Matrix W W ℤ_[p] where
  toFun := pAt β P hm B₀ U
  map_one' := by
    have he : part P 1 = 1 := by simpa using part_zero P 1
    simp only [pAt,he,map_one,one_mul]
  map_mul' := by
    intro x y
    simp only [pAt,part_mul,map_mul,mul_assoc]
    rw [←mul_assoc _ (U.representation _),pCompatible_all β P hm B₀ U h,mul_assoc]

theorem pAt_cont (i j : W) : Continuous fun x => pAt β P hm B₀ U x i j := by
  simp only [pAt,Matrix.mul_apply]
  apply continuous_finset_sum
  intro k _
  exact (((geometricLevels β P hm B₀ p).continuous i k).comp (part_cont P)).mul
    ((U.continuous k j).comp P.cont)

theorem pAt_origin (g : GK L) :
    pAt β P hm B₀ U (P.sections.zero g) = U.representation g := by
  simp only [pAt,part_zero,P.sections.proj,map_one,one_mul]

theorem pAt_kernel (x : P.pr.ker) :
    pAt β P hm B₀ U x = (geometricLevels β P hm B₀ p).representation x := by
  simp only [pAt,part_kernel,MonoidHom.mem_ker.mp x.prop,map_one,mul_one]

theorem pAt_turn (i : RootIndex.{u} m) :
    pAt β P hm B₀ U (gen P β hm i) = (Int.castRingHom _).mapMatrix (B₀ i.down).val := by
  rw [pAt_kernel,geometricLevels_on]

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

variable (T₁ : PositiveLevels (GK L) A.W p) (Z : PencilCheck.Levels β A.U p)
   (hZ : ∀ a ha, Realizes O A β o (Z a ha) (T₁.r a ha))

include hB in
theorem tower_criterion :
    pGeometry β P hm B₁ T₁ ↔
      ∃ Z : PencilCheck.Levels β A.U p,
        ∀ a ha, Realizes O A β o (Z a ha) (T₁.r a ha) := by
  rw [pGeometry_iff O A β P hm o B₁ hB T₁]
  constructor
  · intro h
    have he (a : ℕ) (ha : 0 < a) :=
      (marked_geometry_iff O A β P hm o _ (matrix_lc T₁ a ha)).mpr (h a ha)
    choose Z hZ using he
    exact ⟨Z,hZ⟩
  · rintro ⟨Z,hZ⟩ a ha
    exact (marked_geometry_iff O A β P hm o _ (matrix_lc T₁ a ha)).mp ⟨_,hZ a ha⟩

end General
end Jacobi
end BUFM.PoleProof
end


