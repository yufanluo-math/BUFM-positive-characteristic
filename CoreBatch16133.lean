import AlexanderRestriction
import CoreBatch00676
import CoreBatch16127
import CoreBatch16130
import CoreBatch00683
import CoreBatch16101
import CoreBatch00707
import CoreBatch00682
import Mathlib.LinearAlgebra.Trace
import CoreBatch16118
import CoreBatch10062
import ClosedFermatFibre
import TopolSpheres


-- FermatTopology
section





/-! # Classical integral topology of smooth complex hypersurfaces -/
noncomputable section
namespace BUFM.Singular.Central
open Finset Module
open scoped Classical
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 550000
universe u v w
open Fermat Integral Ambient
open BUFM.Dwork.DualPair.Integral.NodalOrbit
variable {m : ℕ} [NeZero m] {J : Type u} [Fintype J]

/-- A choice of fundamental class and the integral topological results
used here, with no reference to an intersection matrix or any group action. -/
structure Orientation (m : ℕ) (J : Type u) [Fintype J] where
  P : Poincare (Fibre m J) (m-3)
  embedding : Function.Injective (push (top (m-3)) (includePoint m J))
  support : ∀ j : C(VanishingSphere m,Fibre m J),
    Function.Injective j → AtSupport P.fundamental j

/-- Only smooth projective hypersurfaces in odd complex dimension are used. -/
def FermatTopology : Prop :=
  ∀ {m : ℕ} [NeZero m], 2 < m → Odd m → ∀ {J : Type u} [Fintype J], Fintype.card J = m →
    (∀ x : J → ℂ, x ≠ 0 → ∑ i, x i ^ m = 0 → ∃ i, (m:ℂ) * x i ^ (m-1) ≠ 0) →
      Nonempty (Orientation m J)

def oriented (h : FermatTopology.{u}) (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m) :
    Orientation m J :=
  Classical.choice (h hm ho hc (fun x hx _ ↦ Fourier.smooth x hx))

namespace Orientation

omit [NeZero m] [Fintype J] in
theorem odd_degree (hm : 2 < m) (ho : Odd m) : Odd (m-3+1) := by
  rw [Nat.odd_iff] at ho ⊢
  omega

variable (O : Orientation m J) (hm : 2 < m) (ho : Odd m)

def middle (hm : 2 < m) (ho : Odd m) : Middle m J where
  D := O.P.lattice (odd_degree hm ho)
  preserves a s := O.P.invariant _ _ (transform_inj a s _) (top_fixed a s O.embedding _)

theorem sphere (hc : Fintype.card J = m) :
    SphereDuality ((O.middle hm ho).frame hc)
      ((O.middle hm ho).D.intersection.gram (O.middle hm ho).D.basis) := by
  intro j hj
  obtain ⟨D,e⟩ := supported_evaluation O.P j (O.support j hj) (euclidean_free hm)
  refine ⟨D,fun v z ↦ ?_⟩
  let L := (O.middle hm ho).D
  change D (Pair.restrict (Set.range j)ᶜ (m-3) (L.basis v)) z =
    (L.intersection.gram L.basis).toBilin' v (L.basis.symm (push (m-3) j z))
  rw [e,L.intersection.gram_pair,L.basis.apply_symm_apply]
  rfl

end Orientation
end BUFM.Singular.Central
end

end


-- ProjectiveHomology
section



/-! # Two consequences of the integral topology of projective hypersurfaces -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 410000
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ}

def pushZero (f : C(X,Y)) : H0 X →+ H0 Y :=
  QuotientAddGroup.map _ _ (chains 0 f) (by
    rintro _ ⟨c,rfl⟩
    exact ⟨chains 1 f c,natural f c⟩)

/-- The comparison in degree n, including ordinary zeroth homology. -/
def BelowMiddle (f : C(X,Y)) : ℕ → Prop
  | 0 => Function.Bijective (pushZero f) ∧ Nonempty (H0 Y ≃+ ℤ)
  | k+1 => Function.Bijective (push k f) ∧ Nonempty (H Y k ≃+ ℤ)

theorem BelowMiddle.free {f : C(X,Y)} (h : BelowMiddle f n) : LowerFree X n := by
  cases n with
  | zero =>
    obtain ⟨hb,⟨e⟩⟩ := h
    exact Module.Free.of_equiv ((AddEquiv.ofBijective (pushZero f) hb).trans e).symm.toIntLinearEquiv
  | succ k =>
    obtain ⟨hb,⟨e⟩⟩ := h
    exact Module.Free.of_equiv ((AddEquiv.ofBijective (push k f) hb).trans e).symm.toIntLinearEquiv

/-- A nonzero degree against an ambient cohomology class detects the entire
cyclic top homology. The induced map need not have primitive image. -/
theorem push_injective_of_degree (f : C(X,Y)) (z : H X n)
    (hz : Function.Surjective (fun t : ℤ ↦ t • z))
    (a : Coh Y n) (hd : kronecker n (pullCoh n f a) z ≠ 0) :
    Function.Injective (push n f) := by
  rw [natural_pair] at hd
  intro x y hxy
  obtain ⟨s,rfl⟩ := hz x
  obtain ⟨t,rfl⟩ := hz y
  have eq := congrArg (kronecker n a) hxy
  simp only [map_zsmul,zsmul_eq_mul] at eq
  exact congrArg (fun k : ℤ ↦ k • z) (mul_right_cancel₀ hd eq)

end BUFM.Singular.Integral
end

end


-- FermatLineClass
section


/-! # The top homology of the central hypersurface detected by a line -/
noncomputable section
namespace BUFM.Singular.Central
open Finset Module
open scoped Classical
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 550000
universe u v w
open Fermat Integral Ambient
open BUFM.Dwork.DualPair.Integral.NodalOrbit
variable {m : ℕ} [NeZero m] {J : Type u} [Fintype J]

/-- Integral duality, the comparison below the middle degree, and the
intersection pairing of a projective line with a smooth hypersurface.
The last field only uses simple intersections, in a single affine chart. -/
structure ProjectiveData (m : ℕ) (J : Type u) [Fintype J] where
  fundamental : H (Fibre m J) (top (m-3))
  generates : Function.Surjective (fun t : ℤ ↦ t • fundamental)
  comparison : BelowMiddle (includePoint m J) (m-3)
  finite : Module.Finite ℤ (H (Fibre m J) (m-3))
  iso : Function.Bijective (Integral.cap (Integral.degree (m-3)) fundamental)
  support : ∀ j : C(VanishingSphere m,Fibre m J),
    Function.Injective j → AtSupport fundamental j
  transverse : ∀ (a b : J) (T : Finset ℂ), Slice.Transverse m a b T →
    ∃ η : Coh (Projective J) (top (m-3)),
      kronecker _ (pullCoh _ (includePoint m J) η) fundamental = ∑ _z ∈ T, (1 : ℤ)

def ProjectiveTopology : Prop :=
  ∀ {m : ℕ} [NeZero m], 2 < m → Odd m → ∀ {J : Type u} [Fintype J], Fintype.card J = m →
    (∀ x : J → ℂ, x ≠ 0 → ∑ i, x i ^ m = 0 → ∃ i, (m:ℂ) * x i ^ (m-1) ≠ 0) →
      Nonempty (ProjectiveData m J)

namespace ProjectiveData
variable (P : ProjectiveData m J) (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m)
include hm ho hc

theorem line_degree : ∃ η : Coh (Projective J) (top (m-3)),
    kronecker _ (pullCoh _ (includePoint m J) η) P.fundamental = (m : ℤ) := by
  obtain ⟨a,b,T,ht,he⟩ := Slice.intersection hm ho hc
  obtain ⟨η,hη⟩ := P.transverse a b T ht
  exact ⟨η,by simpa only [Finset.sum_const,he,nsmul_eq_mul,mul_one] using hη⟩

include P in
theorem detects : Function.Injective (push (top (m-3)) (includePoint m J)) := by
  obtain ⟨η,hη⟩ := P.line_degree hm ho hc
  apply push_injective_of_degree _ _ P.generates η
  rw [hη]
  exact Int.ofNat_ne_zero.mpr (NeZero.ne m)

def orientation (P : ProjectiveData m J) (hm : 2 < m) (ho : Odd m)
    (hc : Fintype.card J = m) : Orientation m J where
  P := ⟨P.fundamental,P.comparison.free,P.finite,P.iso⟩
  embedding := P.detects hm ho hc
  support := P.support

end ProjectiveData

theorem ProjectiveTopology.topology (h : ProjectiveTopology.{u}) : FermatTopology.{u} := by
  intro m _ hm ho J _ hc hs
  obtain ⟨P⟩ := h hm ho hc hs
  exact ⟨P.orientation hm ho hc⟩

end BUFM.Singular.Central
end

end


-- ComplexPullbackTrace
section






/-! # From the complex cohomological trace to the integral homological trace -/

noncomputable section
namespace BUFM.Singular
open Module Matrix Finset
open scoped Classical
universe u v
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 460000

namespace Integral.WithValues.ComplexCoefficients
variable {X : Type u} [TopologicalSpace X] {n : ℕ}

abbrev cocycles (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Submodule ℂ (Chain X (n+1) →+ ℂ) where
  carrier := (closed ℂ X n : Set _)
  zero_mem' := (closed ℂ X n).zero_mem
  add_mem' := (closed ℂ X n).add_mem
  smul_mem' c a ha := by
    intro y
    change c * a (boundary (n+1) y) = 0
    rw [ha y,mul_zero]

abbrev exacts (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Submodule ℂ (cocycles X n) where
  carrier := fun x ↦ x ∈ (coboundary (X:=X) (R:=ℂ) n).range
  zero_mem' := (coboundary (X:=X) (R:=ℂ) n).range.zero_mem
  add_mem' := (coboundary (X:=X) (R:=ℂ) n).range.add_mem
  smul_mem' c a ha := by
    obtain ⟨b,rfl⟩ := ha
    exact ⟨c • b,rfl⟩

/-- This is the quotient of the closed complex cochains by the exact cochains. -/
def coefficients (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Module ℂ (Coh ℂ X n) :=
  inferInstanceAs (Module ℂ ((cocycles X n) ⧸ exacts X n))

attribute [local instance] coefficients

theorem evaluation_smul (c : ℂ) (a : Coh ℂ X n) (z : H X n) :
    kronecker n (c • a) z = c * kronecker n a z := by
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=X) (R:=ℂ) n).range a
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) z
  rfl

/-- The actual pullback induced by precomposition on singular cochains. -/
def pull (n : ℕ) (f : C(X,X)) : Module.End ℂ (Coh ℂ X n) where
  toFun := pullCoh n f
  map_add' := map_add _
  map_smul' c x := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary (X:=X) (R:=ℂ) n).range x
    rfl

variable {W : Type v} [Fintype W] [DecidableEq W] (B : (W → ℤ) ≃+ H X n)

/-- Evaluate a cohomology class on the marked integral cycles. -/
def columns : Coh ℂ X n →ₗ[ℂ] (W → ℂ) where
  toFun a i := kronecker n a (B (Pi.single i 1))
  map_add' a b := by funext i; simp
  map_smul' c a := by funext i; exact evaluation_smul c a _

theorem expand (a : Coh ℂ X n) (x : W → ℤ) :
    kronecker n a (B x) = ∑ i, (x i : ℂ) * columns B a i := by
  have he : x = ∑ i, x i • (Pi.single i 1 : W → ℤ) := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply,smul_eq_mul]
  calc
    _ = kronecker n a (B (∑ i, x i • (Pi.single i 1 : W → ℤ))) := by
      exact congrArg (fun z ↦ kronecker n a (B z)) he
    _ = _ := by
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul,map_zsmul,zsmul_eq_mul]
      rfl

theorem bijective (h : LowerFree X n) : Function.Bijective (columns B) := by
  constructor
  · intro a b hab
    apply kronecker_injective h
    apply AddMonoidHom.ext
    intro z
    obtain ⟨x,rfl⟩ := B.surjective z
    rw [expand B,expand B,hab]
  · intro y
    let t : H X n →+ ℂ :=
      { toFun z := ∑ i, ((B.symm z i : ℤ) : ℂ) * y i
        map_zero' := by simp
        map_add' := by intro x z; simp [add_mul,Finset.sum_add_distrib] }
    obtain ⟨a,ha⟩ := kronecker_surjective X n t
    refine ⟨a,?_⟩
    funext j
    change kronecker n a (B (Pi.single j 1)) = _
    rw [ha]
    simp [t,Pi.single_apply]

def coordinates (h : LowerFree X n) : Coh ℂ X n ≃ₗ[ℂ] (W → ℂ) :=
  LinearEquiv.ofBijective (columns B) (bijective B h)

open BUFM.Singular.Central

theorem transpose (h : LowerFree X n) (f : C(X,X)) :
    (coordinates B h).conj (pull n f) =
      Matrix.toLin' (((Int.castRingHom ℂ).mapMatrix (matrix B f))ᵀ) := by
  apply LinearMap.ext
  intro y
  obtain ⟨a,rfl⟩ := (coordinates B h).surjective y
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,Matrix.toLin'_apply]
  funext j
  change kronecker n (pullCoh n f a) (B (Pi.single j 1)) =
    (_ *ᵥ columns B a) j
  rw [natural_pair,matrix_apply,Matrix.mulVec_single_one,expand B]
  rfl

theorem trace_integral (h : LowerFree X n) (f : C(X,X)) :
    LinearMap.trace ℂ _ (pull n f) = ((matrix B f).trace : ℂ) := by
  rw [← LinearMap.trace_conj' (pull n f) (coordinates B h),transpose,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ W),LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin',Matrix.trace_transpose]
  simp [Matrix.trace,Matrix.diag_apply]

end Integral.WithValues.ComplexCoefficients

namespace Central.Fourier
open Fermat Integral Integral.WithValues.ComplexCoefficients
attribute [local instance] Integral.WithValues.ComplexCoefficients.coefficients

/-- Chênevert, Corollary 2.5, restricted to the odd-dimensional Fermat
hypersurface. In odd middle degree the ambient summand is zero. -/
def ComplexTrace : Prop :=
  ∀ {m : ℕ} [NeZero m], 2 < m → Odd m →
    ∀ {J : Type u} [Fintype J], Fintype.card J = m →
    (∀ x : J → ℂ, x ≠ 0 → ∑ i, x i ^ m = 0 → ∃ i, (m:ℂ) * x i ^ (m-1) ≠ 0) →
    ∀ (c : J → rootsOfUnity m ℂ),
      diagonalMap c ^ m = 1 →
      (∀ x, (∑ i, (diagonalMap c x i)^m) = ∑ i, x i ^ m) →
      LinearMap.trace ℂ _ (pull (m-3) (transform (representation c) (Equiv.refl _))) =
        ((-1:ℂ)^(m-2) / (m:ℂ)) * ∑ a : rootsOfUnity m ℂ,
          (1-(m:ℂ)) ^ finrank ℂ (Module.End.eigenspace (diagonalMap c) a.val.val)

theorem ComplexTrace.integral (T : ComplexTrace.{u}) (P : ProjectiveTopology.{u}) :
    Chenevert.{u} := by
  intro m _ hm ho J W _ _ _ hc hs B c h1 h2
  obtain ⟨Q⟩ := P hm ho hc hs
  have ht := T hm ho hc hs c h1 h2
  rw [trace_integral B Q.comparison.free] at ht
  have hm' : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h := congrArg ((m:ℂ) * ·) ht
  dsimp only at h
  rw [←mul_assoc,mul_div_cancel₀ _ hm'] at h
  exact_mod_cast h

end Central.Fourier
end BUFM.Singular
end

end


-- FermatPullback
section



/-! # Complex conjugation and holomorphic automorphisms on the central fibre -/
noncomputable section
namespace BUFM.Singular.Fermat
open scoped Classical ComplexConjugate
universe u
variable {J : Type u} [Fintype J] {m : ℕ}

def conjugateCone (x : Cone m J) : Cone m J := by
  refine ⟨fun i ↦ conj (coord x i),?_,?_⟩
  · intro h
    apply x.property.1
    funext i
    apply (starRingEnd ℂ).injective
    rw [Pi.zero_apply,map_zero]
    exact congrFun h i
  · simp only [←map_pow,←map_sum]
    exact (congrArg (starRingEnd ℂ) x.property.2).trans (map_zero _)

def conjugation (m : ℕ) (J : Type u) [Fintype J] : C(Fibre m J,Fibre m J) where
  toFun := Quot.lift (fun x ↦ line (conjugateCone x)) (by
    rintro x y ⟨a,ha,h⟩
    refine same (show conj a ≠ 0 from (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr ha) fun j ↦ ?_
    change conj (coord y j) = conj a * conj (coord x j)
    rw [h,map_mul])
  continuous_toFun := by
    apply continuous_quot_lift
    have hc : Continuous (conjugateCone (m:=m) (J:=J)) := by
      apply Continuous.subtype_mk
      exact continuous_pi fun i ↦ (coord_continuous i).star
    exact continuous_quot_mk.comp hc

end BUFM.Singular.Fermat

namespace BUFM.Singular.Central.Orientation
open Matrix Fermat Integral Ambient
open Integral.WithValues
open scoped Classical
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 550000
universe u v
variable {m : ℕ} [NeZero m] {J : Type u} [Fintype J]
    {W : Type v} [Fintype W] [DecidableEq W]
    (O : Orientation m J) (B : (W → ℤ) ≃+ H (Fibre m J) (m-3))

include O in
theorem pull_inverse (c : Root m J) (s : Equiv.Perm J) (z : H (Fibre m J) (m-3)) :
    Integral.pullCoh (m-3) (transform c s) (O.P.dual.symm z) =
      O.P.dual.symm (push (m-3) (transform (inverse c s) s.symm) z) := by
  apply O.P.dual.injective
  rw [O.P.dual.apply_symm_apply]
  apply transform_inj c s
  change push (m-3) (transform c s) (cap _ O.P.fundamental _) = _
  have e : (transform c s).comp (transform (inverse c s) s.symm) = ContinuousMap.id _ :=
    ContinuousMap.ext (fun x ↦ (auto c s).apply_symm_apply x)
  rw [← cap_push,top_fixed c s O.embedding,← push_comp,e,push_id]
  exact O.P.dual.apply_symm_apply z

theorem pull_matrix (c : Root m J) (s : Equiv.Perm J) :
    cohomologyMatrix B O.P (transform c s) =
      matrix B (transform (inverse c s) s.symm) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply (integralFrame B O.P).injective
  rw [← matrix_on_basis]
  exact (O.pull_inverse c s _).trans (congrArg O.P.dual.symm (matrix_apply B _ _))

end BUFM.Singular.Central.Orientation
end

end


-- TorsionBetti
section



/-! # Finite Betti comparison with no prior choice of matrix coordinates -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}


open BUFM.Singular
open BUFM.Singular.Integral
open BUFM.Singular.Integral.WithValues
variable {Y : Type u} [TopologicalSpace Y] {d : ℕ}
    {B₀ : (W → ℤ) ≃+ H Y d} {D₀ : Poincare Y d}

structure BettiLevel (β : AlgebraicClosure L →+* ℂ)
    (X : Compass.Integral m W) (B₀ : (W → ℤ) ≃+ H Y d) (D₀ : Poincare Y d)
    (p : ℕ) [Fact p.Prime] (a : ℕ) where
  V : Type u
  [ring : CommRing V]
  [alg : Algebra (OpenLine.Base (OK L) m p) V]
  [finite : Module.Finite (OpenLine.Base (OK L) m p) V]
  [flat : Module.Flat (OpenLine.Base (OK L) m p) V]
  [etale : Algebra.Etale (OpenLine.Base (OK L) m p) V]
  comparison : WithValues.Coh (ZMod (p^a)) Y d ≃ (GroundLine.changeBase p (chosen L m) V).atZero
  reduction :
    ∃ f : X.Y → Point (Compass.baseMap β) (GroundLine.changeBase p (chosen L m) V),
      Continuous f ∧ (∀ y, (f y).coord = (X.p y).val) ∧
      ∀ (v : W → ℤ) b, (f (X.base v).val).value b =
        β (comparison (WithValues.red (p^a) d (integralFrame B₀ D₀ v)) b)

attribute [instance] BettiLevel.ring BettiLevel.alg BettiLevel.finite BettiLevel.flat BettiLevel.etale

namespace BettiLevel
variable (T : BettiLevel β V B₀ D₀ p a)

def level (ho : Odd (d+1)) : Level β V p a where
  V := T.V
  zero := (marking (p^a) B₀ D₀ ho).trans T.comparison
  reduction := by
    obtain ⟨f,hf,he,hs⟩ := T.reduction
    refine ⟨f,hf,he,fun v b ↦ ?_⟩
    rw [Equiv.trans_apply,marking_red]
    exact hs v b

abbrev action (g : GK L) (x : WithValues.Coh (ZMod (p^a)) Y d) :=
  T.comparison.symm (move g (T.comparison x))

variable (ho : Odd (d+1))

theorem transport (g : GK L) (v : W → ZMod (p^a)) :
    marking (p^a) B₀ D₀ ho ((T.level ho).origin g v) =
      T.action g (marking (p^a) B₀ D₀ ho v) := by
  apply T.comparison.injective
  exact ((T.level ho).zero_move g v).trans (T.comparison.apply_symm_apply _).symm

def pairing : Prop :=
  ∀ (g : GK L) x y,
    cupEval (degree d) D₀.fundamental (T.action g x) (T.action g y) =
      toZModPow a ((epsilon L p g)^((2:ℤ)-m)).val * cupEval (degree d) D₀.fundamental x y

theorem regular_pairing (h : T.pairing) :
    (T.level ho).cupFunction ((D₀.lattice ho).intersection.gram B₀) := by
  apply Level.regular_cup
  intro g v w
  unfold Level.gramValue
  rw [←cup_gram,←cup_gram,T.transport,T.transport]
  exact h g _ _

def atReal (c : C(Y,Y)) : Prop :=
  ∀ x b, β (T.comparison (WithValues.pullCoh d c x) b) = star (β (T.comparison x b))

theorem infinity {c : C(Y,Y)} (h : T.atReal c) :
    (T.level ho).integralAtInfinity (cohomologyMatrix B₀ D₀ c) := by
  intro j b
  have u := h (marking (p^a) B₀ D₀ ho (Pi.single j 1)) b
  rw [pull_marking,Matrix.mulVec_single_one] at u
  exact u

end BettiLevel

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end


-- CohomologyOperators
section


/-! # Equivariance on cohomology supplies the regular operators -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}


open BUFM.Singular
open BUFM.Singular.Integral
open BUFM.Singular.Integral.WithValues
variable {Y : Type u} [TopologicalSpace Y] {d : ℕ}
    {B₀ : (W → ℤ) ≃+ H Y d} {D₀ : Poincare Y d}


namespace BettiLevel
variable (T : BettiLevel β V B₀ D₀ p a)

def functorial {G : Type u} {I : Type v} (ξ : G → I → AlgebraicClosure L)
    (f : G → C(Y,Y)) : Prop :=
  ∀ (g : GK L) (z w : G), (∀ i, actOn g (ξ z i) = ξ w i) →
    ∀ x, T.action g (WithValues.pullCoh d (f z) x) = WithValues.pullCoh d (f w) (T.action g x)

theorem regular {G : Type u} [Finite G] {I : Type v} {ξ : G → I → AlgebraicClosure L}
    (hi : Function.Injective ξ) (hm : ∀ (g : GK L) z, ∃ w, ∀ i, actOn g (ξ z i) = ξ w i)
    {f : G → C(Y,Y)} (ho : Odd (d+1)) (h : T.functorial ξ f)
    (A : G → Matrix W W ℤ) (he : ∀ z, cohomologyMatrix B₀ D₀ (f z) = A z) :
    (T.level ho).restrictedOperators ξ A := by
  apply Level.regular_operator _ _ hi
  intro g z
  obtain ⟨w,hw⟩ := hm g z
  refine ⟨w, hw,fun v ↦ ?_⟩
  apply (marking (p^a) B₀ D₀ ho).injective
  rw [← he,← he,T.transport,← pull_marking,← pull_marking,T.transport]
  exact h g z w hw _

end BettiLevel

omit [Fintype α] [NumberField L] [NeZero m] in
theorem labelled_inj (φ : K →+* AlgebraicClosure L) :
    Function.Injective (labelledRoot (α:=α) (m:=m) φ) := by
  intro z w hw
  funext i
  exact Subtype.ext (Units.ext (φ.injective (congrFun hw i)))

omit [Fintype α] [NumberField L] in
theorem move_labelled (φ : K →+* AlgebraicClosure L) {c : K} (hc : IsPrimitiveRoot c m)
    (g : GK L) (z : α → rootsOfUnity m K) :
    ∃ w : α → rootsOfUnity m K, ∀ i, actOn g (labelledRoot φ z i) = labelledRoot φ w i := by
  have he (i : α) : ∃ a : rootsOfUnity m K, actOn g (labelledRoot φ z i) = φ a.val.val := by
    have hl : (actOn g (labelledRoot φ z i)) ^ m = 1 := by
      unfold labelledRoot
      rw [← map_pow,← map_pow,(mem_rootsOfUnity' _ _).mp (z i).property,map_one,map_one]
    obtain ⟨k,_,hk⟩ := (hc.map_of_injective φ.injective).eq_pow_of_pow_eq_one hl
    have hr : (c^k)^m = 1 := by rw [← pow_mul,mul_comm,pow_mul,hc.pow_eq_one,one_pow]
    let u := Units.mk0 (c^k) (pow_ne_zero k (hc.ne_zero (NeZero.ne m)))
    refine ⟨⟨u,(mem_rootsOfUnity' _ _).mpr hr⟩,?_⟩
    change _ = φ (c^k)
    rw [map_pow]
    exact hk.symm
  choose w hw using he
  exact ⟨w,hw⟩

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end


-- FermatBetti
section


/-! # Cohomological comparison for the full diagonal group and the reversal -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}


open BUFM.Singular
open BUFM.Singular.Integral
open BUFM.Singular.Integral.WithValues
variable {Y : Type u} [TopologicalSpace Y] {d : ℕ}
    {B₀ : (W → ℤ) ≃+ H Y d} {D₀ : Poincare Y d}


open BUFM.Singular.Fermat BUFM.Singular.Central
open BUFM.PositiveBG.RealCohomology.Descent.ProjectiveBetti

variable {J : Type u} [Fintype J] (O : Central.Orientation m J)
    {B₁ : (W → ℤ) ≃+ H (Fibre m J) (m-3)}

namespace BettiLevel

def diagonalMap (e : J ≃ α) (j : K →+* ℂ) (z : α → rootsOfUnity m K) :
    C(Fibre m J,Fibre m J) :=
  Fermat.transform (Pencil.Lattice.coefficients j (z ∘ e)) (Equiv.refl J)

variable (T : BettiLevel β V B₁ O.P p a)
  (ho : Odd (m-3+1))

theorem diagonal_formula (e : J ≃ α) (j : K →+* ℂ)
    (φ : K →+* AlgebraicClosure L) {c : K} (hc : IsPrimitiveRoot c m)
    (h : T.functorial (labelledRoot φ) (diagonalMap e j)) :
    (T.level ho).restrictedOperators (labelledRoot φ)
      (pull (projectiveAction B₁ j e)) := by
  apply T.regular (labelled_inj φ) (move_labelled φ hc) ho h
  intro z
  rw [projectiveAction_apply,diagonalMap,O.pull_matrix]
  rfl

def reversed (s : Equiv.Perm J) : Prop :=
  T.functorial (fun (_ : ULift.{u} Unit) (_ : Empty) ↦ (0 : AlgebraicClosure L))
    (fun _ ↦ symmetryMap m s)

theorem reversal_formula (s : Equiv.Perm J) (hs : ∀ i, s (s i) = i)
    (h : reversed O T s) :
    (T.level ho).restrictedOperators
      (fun (_ : ULift.{u} Unit) (_ : Empty) ↦ (0 : AlgebraicClosure L))
      (fun _ ↦ reverseMatrix B₁ s) := by
  refine T.regular (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ z ↦ ⟨z,fun i ↦ i.elim⟩) ho h _ (fun z ↦ ?_)
  let b : Root m J := ⟨fun _ ↦ 1,fun _ ↦ one_pow _⟩
  have hi : Fermat.inverse b s = b := by
    apply Subtype.ext
    funext i
    exact inv_one
  have he : s.symm = s := by
    apply Equiv.ext
    intro i
    exact s.injective ((s.apply_symm_apply i).trans (hs _).symm)
  change cohomologyMatrix _ _ (Fermat.transform b s) = _
  rw [O.pull_matrix,hi,he]
  rfl

end BettiLevel

abbrev BettiCovers (β : AlgebraicClosure L →+* ℂ)
    (V : Compass.Integral m W) (B₁ : (W → ℤ) ≃+ H (Fibre m J) (m-3))
    (O : Central.Orientation m J) (p : ℕ) [Fact p.Prime] :=
  ∀ a : ℕ, 0 < a → BettiLevel β V B₁ O.P p a

namespace BettiCovers

variable {O}
def levels (T : BettiCovers β V B₁ O p) (ho : Odd (m-3+1)) : Levels β V p :=
  fun a ha ↦ (T a ha).level ho

end BettiCovers

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end


-- CommonFibre
section


/-! # One comparison at zero in every positive precision -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}


open BUFM.Singular
open BUFM.Singular.Integral
open BUFM.Singular.Integral.WithValues
variable {Y : Type u} [TopologicalSpace Y] {d : ℕ}
    {B₀ : (W → ℤ) ≃+ H Y d} {D₀ : Poincare Y d}


open BUFM.Singular.Fermat BUFM.Singular.Central
open BUFM.PositiveBG.RealCohomology.Descent.ProjectiveBetti

variable {J : Type u} [Fintype J] (O : Central.Orientation m J)
    {B₁ : (W → ℤ) ≃+ H (Fibre m J) (m-3)}

namespace BettiCovers

def natural (T : BettiCovers β V B₁ O p) (e : J ≃ α)
    (φ : K →+* AlgebraicClosure L) : Prop :=
  ∀ a ha, (T a ha).atReal (Fermat.conjugation m J) ∧
    (T a ha).pairing ∧ (T a ha).functorial (labelledRoot φ) (BettiLevel.diagonalMap e (β.comp φ))

theorem recover (T : BettiCovers β V B₁ O p) (e : J ≃ α)
    (φ : K →+* AlgebraicClosure L) {c : K} (hc : IsPrimitiveRoot c m)
    (ho : Odd (m-3+1)) (h : natural O T e φ) :
    ∃ M, ∀ a ha, (levels T ho a ha).integralAtInfinity M ∧
      (levels T ho a ha).cupFunction ((O.P.lattice ho).intersection.gram B₁) ∧
      (levels T ho a ha).restrictedOperators (labelledRoot φ)
        (pull (projectiveAction B₁ (β.comp φ) e)) := by
  refine ⟨cohomologyMatrix B₁ O.P (Fermat.conjugation m J),fun a ha ↦ ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h a ha
  exact ⟨(T a ha).infinity ho h₁,(T a ha).regular_pairing ho h₂,
    BettiLevel.diagonal_formula O (T a ha) ho e _ φ hc h₃⟩

end BettiCovers

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end


-- FiniteBettiMap
section




/-! Finite analytic comparison and the induced map on integral homology. -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}


open BUFM.Singular
open BUFM.Singular.Integral
open BUFM.Singular.Integral.WithValues
variable {Y : Type u} [TopologicalSpace Y] {d : ℕ}
    {B₀ : (W → ℤ) ≃+ H Y d} {D₀ : Poincare Y d}


open BUFM.Singular.Fermat BUFM.Singular.Central
open BUFM.PositiveBG.RealCohomology.Descent.ProjectiveBetti

variable {J : Type u} [Fintype J] (O : Central.Orientation m J)
    {B₁ : (W → ℤ) ≃+ H (Fibre m J) (m-3)}


open BUFM.Singular.LocalSystem
attribute [local instance] Compass.PencilCharts.localPaths
open Compass.PencilCharts
variable {U₁ : Frame m J W}

structure FiniteBettiLevel (β : AlgebraicClosure L →+* ℂ)
    (U₁ : Frame m J W) (p : ℕ) [Fact p.Prime] (a : ℕ) where
  V : Type u
  [ring : CommRing V]
  [alg : Algebra (OpenLine.Base (OK L) m p) V]
  [finite : Module.Finite (OpenLine.Base (OK L) m p) V]
  [flat : Module.Flat (OpenLine.Base (OK L) m p) V]
  [etale : Algebra.Etale (OpenLine.Base (OK L) m p) V]
  comparison : ModSheet (p^a) (Fibre m J) (m-3) ≃ (GroundLine.changeBase p (chosen L m) V).atZero
  analytic :
    IsCoveringMap (U₁.atlas.modπ (p^a) (m-3)) →
    (∀ s, Finite (Over (U₁.atlas.modπ (p^a) (m-3)) s)) →
    ∃ f : U₁.atlas.ModTotal (p^a) (m-3) → Point (Compass.baseMap β) (GroundLine.changeBase p (chosen L m) V),
      Continuous f ∧ (∀ y, (f y).coord = (U₁.atlas.modπ (p^a) (m-3) y).val) ∧
      ∀ v : ModSheet (p^a) (Fibre m J) (m-3), ∀ b,
        (f ⟨start m,v⟩).value b = β (comparison v b)

attribute [instance] FiniteBettiLevel.ring FiniteBettiLevel.alg FiniteBettiLevel.finite
  FiniteBettiLevel.flat FiniteBettiLevel.etale

namespace FiniteBettiLevel
variable (T : FiniteBettiLevel β U₁ p a)
def betti (ho : Odd (m-3+1)) : BettiLevel β U₁.integral U₁.basis O.P p a where
  V := T.V
  comparison := (dualSheet (p^a) O.P ho).symm.trans T.comparison
  reduction := by
    obtain ⟨f,hf,hp,hz⟩ := T.analytic (U₁.atlas.modCover _ _)
      (finite_sheets _ O.P ho U₁.basis U₁.atlas)
    refine ⟨f ∘ U₁.atlas.reduction (p^a) (m-3),hf.comp (U₁.atlas.reduction_continuous _ _),?_,?_⟩
    · exact fun y ↦ hp _
    · intro v b
      rw [Equiv.trans_apply,dualSheet_central]
      exact hz (LocalSystem.reduce (p^a) ⟨U₁.basis v⟩) b
end FiniteBettiLevel

def FiniteBettiCovers (β : AlgebraicClosure L →+* ℂ)
    (D : Frame m J W) (p : ℕ) [Fact p.Prime] :=
  ∀ a : ℕ, 0 < a → FiniteBettiLevel β D p a

def FiniteBettiCovers.betti (T : FiniteBettiCovers β U₁ p) (ho : Odd (m-3+1)) :
    BettiCovers β U₁.integral U₁.basis O p :=
  fun a ha ↦ (T a ha).betti O ho

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end


-- ClosedHypersurface
section




/-! # Integral topology of the closed Fermat hypersurface
A single duality statement for compact subsets and the degree of the
hypersurface suffice. All parametrizations use the actual quotient topology. -/

noncomputable section
namespace BUFM.Singular.Central
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 610000
universe u
open Fermat Integral Ambient
open BUFM.Dwork.DualPair.Integral.NodalOrbit
variable {m : ℕ} [NeZero m] {J : Type u} [Fintype J]

structure ClosedData (m : ℕ) (J : Type u) [Fintype J] where
  fundamental : H (Fibre m J) (top (m-3))
  generates : Function.Surjective (fun t : ℤ ↦ t • fundamental)
  comparison : BelowMiddle (includePoint m J) (m-3)
  finite : Module.Finite ℤ (H (Fibre m J) (m-3))
  duality : ClosedDuality (n:=m-3) fundamental (VanishingSphere m)
  degree : ∃ η : Coh (Projective J) (top (m-3)),
    kronecker _ (pullCoh _ (includePoint m J) η) fundamental = (m : ℤ)

def ClosedTopology : Prop :=
  ∀ {m : ℕ} [NeZero m], 2 < m → Odd m → ∀ {J : Type u} [Fintype J], Fintype.card J = m →
    (∀ x : J → ℂ, x ≠ 0 → ∑ i, x i ^ m = 0 → ∃ i, (m:ℂ) * x i ^ (m-1) ≠ 0) →
      Nonempty (ClosedData m J)

namespace ClosedData

theorem points {a b : J} {T : Finset ℂ} (h : Slice.Transverse m a b T) :
    T = nthRootsFinset m (-1 : ℂ) := by
  ext z
  rw [h.points,Slice.restrict h.different,one_pow,mem_nthRootsFinset (NeZero.pos m),
    eq_neg_iff_add_eq_zero]

theorem transverse (P : ClosedData m J) (ho : Odd m) (a b : J) (T : Finset ℂ)
    (ht : Slice.Transverse m a b T) :
    ∃ η : Coh (Projective J) (top (m-3)),
      kronecker _ (pullCoh _ (includePoint m J) η) P.fundamental = ∑ _z ∈ T, (1 : ℤ) := by
  rw [points ht,Finset.sum_const,Slice.count ho,nsmul_eq_mul,mul_one]
  exact P.degree

omit [NeZero m] in
theorem support (P : ClosedData m J) (j : C(VanishingSphere m,Fibre m J))
    (hj : Function.Injective j) : AtSupport P.fundamental j := by
  letI : T2Space (Fibre m J) := Lines.hausdorff
  letI : CompactSpace (VanishingSphere m) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m-1))) 1)
  exact P.duality.parametrized j hj

def projective (P : ClosedData m J) (ho : Odd m) : ProjectiveData m J where
  fundamental := P.fundamental
  generates := P.generates
  comparison := P.comparison
  finite := P.finite
  iso := P.duality.absolute Lines.compact
  support := P.support
  transverse := P.transverse ho

end ClosedData

theorem ClosedTopology.projective (h : ClosedTopology.{u}) : ProjectiveTopology.{u} := by
  intro m _ hm ho J _ hc hs
  obtain ⟨P⟩ := h hm ho hc hs
  exact ⟨P.projective ho⟩

end BUFM.Singular.Central
end

end


-- TopolClosed
section



/-! # Choosing one integral orientation for all compact supports

The restriction square can use a separately chosen fundamental class
at every compact support. A single nonzero integral degree identifies
all changes of fundamental class with units of the integers. We apply
the corresponding automorphism to the target of the restriction map.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
universe u v
namespace BUFM.Singular.Integral
variable {X : Type u} [TopologicalSpace X] {n : ℕ}

def rescale (M : Type u) [AddCommGroup M] {a b : ℤ} (h : a*b = 1) : M ≃+ M where
  toFun x := a • x
  invFun x := b • x
  left_inv x := by change b • a • x = x; rw [← mul_smul,mul_comm,h,one_smul]
  right_inv x := by change a • b • x = x; rw [← mul_smul,h,one_smul]
  map_add' x y := smul_add a x y

theorem change_generator {M : Type u} [AddCommGroup M] {z w : M}
    (hz : Function.Surjective (fun t : ℤ ↦ t • z))
    (hw : Function.Surjective (fun t : ℤ ↦ t • w))
    {L : M →+ ℤ} (hne : L z ≠ 0) :
    ∃ a b : ℤ, a*b = 1 ∧ a • w = z := by
  obtain ⟨a,ha⟩ := hw z
  obtain ⟨b,hb⟩ := hz w
  change a • w = z at ha
  change b • z = w at hb
  refine ⟨a,b,?_,ha⟩
  have h : (a*b) • z = z := by rw [mul_smul,hb,ha]
  apply mul_right_cancel₀ hne
  rw [one_mul]
  have hm := congrArg L h
  simpa only [map_zsmul,zsmul_eq_mul,Int.cast_id] using hm

/-- The input allows either sign independently at each support.
In the sphere case only supports with a basis of contractible open sets
are tested. -/
def LocalComparisons (X : Type u) [TopologicalSpace X] (n : ℕ)
    (Y : Type v) [TopologicalSpace Y] : Prop :=
  ∀ K : Set X, IsCompact K →
    (K = Set.univ ∨ (Nonempty (Y ≃ₜ K) ∧ ContractibleBasis K)) →
    ∃ w : H X (top n), Function.Surjective (fun t : ℤ ↦ t • w) ∧
    ∃ D : Coh K n ≃+ Pair.Relative Kᶜ n, ∀ c : Coh X n,
      D (pullCoh n (Pair.inclusion K) c) = Pair.restrict Kᶜ n (cap (degree n) w c)

theorem LocalComparisons.common {Y : Type v} [TopologicalSpace Y] (h : LocalComparisons X n Y)
    (hc : ContractibleBasis Y)
    {z : H X (top n)} (hz : Function.Surjective (fun t : ℤ ↦ t • z))
    {L : H X (top n) →+ ℤ} (hne : L z ≠ 0) : ClosedDuality (n:=n) z Y := by
  intro K hk hs
  have hs' : K = Set.univ ∨ (Nonempty (Y ≃ₜ K) ∧ ContractibleBasis K) := by
    rcases hs with e | he
    · exact Or.inl e
    · obtain ⟨e⟩ := he
      exact Or.inr ⟨⟨e⟩,hc.transport e⟩
  obtain ⟨w,hw,D,hD⟩ := h K hk hs'
  obtain ⟨a,b,hab,ha⟩ := change_generator hz hw hne
  refine ⟨D.trans (rescale _ hab),fun c ↦ ?_⟩
  change a • D _ = _
  rw [hD,← ha,map_zsmul,AddMonoidHom.smul_apply,map_zsmul]

end BUFM.Singular.Integral

namespace BUFM.Singular.Central
open Fermat Integral Ambient
open BUFM.Dwork.DualPair.Integral.NodalOrbit

def LocalTopology : Prop :=
  ∀ {m : ℕ} [NeZero m], 2 < m → Odd m → ∀ {J : Type u} [Fintype J], Fintype.card J = m →
    (∀ x : J → ℂ, x ≠ 0 → ∑ i, x i ^ m = 0 → ∃ i, (m:ℂ) * x i ^ (m-1) ≠ 0) →
    BelowMiddle (includePoint m J) (m-3) ∧
    Module.Finite ℤ (H (Fibre m J) (m-3)) ∧
    (∃ z : H (Fibre m J) (top (m-3)), Function.Surjective (fun t : ℤ ↦ t • z) ∧
      ∃ η : Coh (Projective J) (top (m-3)),
        kronecker _ (pullCoh _ (includePoint m J) η) z = (m : ℤ)) ∧
    LocalComparisons (Fibre m J) (m-3) (VanishingSphere m)

theorem LocalTopology.closed (h : LocalTopology.{u}) : ClosedTopology.{u} := by
  intro m _ hm ho J _ hc hs
  obtain ⟨hbelow,hfin,⟨z,hz,η,he⟩,hd⟩ := h hm ho hc hs
  have hn : kronecker _ (pullCoh _ (includePoint m J) η) z ≠ 0 := by
    rw [he]
    exact Nat.cast_ne_zero.mpr (NeZero.ne m)
  exact ⟨⟨z,hz,hbelow,hfin,hd.common SphereLocal.basis hz hn,η,he⟩⟩

theorem LocalTopology.projective (h : LocalTopology.{u}) : ProjectiveTopology.{u} :=
  ClosedTopology.projective h.closed

end BUFM.Singular.Central

#print axioms BUFM.Singular.Central.LocalTopology.closed
#print axioms BUFM.Singular.Central.LocalTopology.projective

end
end
