import CoreBatch10007
import CoreBatch00290
import CoreBatch10006
import CoreBatch00315
import CoreBatch00357
import CoreBatch00293
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.FieldTheory.Galois.Infinite
import CoreBatch00755
import Mathlib.RingTheory.Etale.Pi
import Mathlib.CategoryTheory.Galois.EssSurj
import Mathlib.RingTheory.Etale.Field
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix


-- Positive.OldLevelOnChart
section





/-! # The integral Iwahori in a prescribed split chart -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

open Matrix CompactPoints PositiveBG PositiveBG.PlaceRing UnitaryForm OrdinaryGroup
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F]
    {i : I} {L : Panel.Place.{u}} {P}
namespace Chart
variable (C : P.Chart ι i L)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 185000

variable {D : P.Uniform} {Y : Submodule F (D.points → F)} {a : D.model.AutomorphicPart Y}
    {W : Submodule F Y} {V : Type u} [AddCommGroup V] [Module F V]
    {s : P.G i →* Module.End F V}

def levelProjection (h : C.Preserves (full L ι 1)) :
    P.K i →* full L ι 1 :=
  (C.e.toMonoidHom.comp (P.K i).subtype).codRestrict _ (fun g ↦ (h _).mpr g.prop)

def splitting (ι : Type u) [Fintype ι] [LinearOrder ι] (hl : Local.Factors L) :=
  UpperPoints.frame hl (Fintype.orderIsoFinOfCardEq ι rfl).symm 1

def Unramified (hl : Local.Factors L) (d : L.Valuation) (w : Fˣ)
    (s : P.G i →* Module.End F V) : Prop :=
  letI := C.t.top
  letI := C.t.ring
  (splitting ι hl).UnramifiedSupport d w.ne_zero (C.pull s)

def principal {hl : Local.Factors L} {d : L.Valuation} {w : Fˣ}
    (h : C.Preserves (full L ι 1)) (b : SimplePart (a.atPlace (P.single i).inl) W)
    (hc : C.Unramified (V:=↥W) hl d w b.2.1.subaction) :
    Panel.UnramifiedPrincipalFactor (Fintype.card ι) (V:=↥W)
      (b.2.1.subaction.comp (P.K i).subtype) := by
  letI := C.t.top
  haveI := C.t.ring
  exact {
    P := L
    ι := ι
    D := splitting ι hl
    d := d
    cofinal := C.t.cofinal d
    K := full L ι 1
    level := (full_shape Nat.one_pos).triangular
    compact := C.t.full_compact 1 ι
    projection := C.levelProjection h
    s := C.pull (F:=F) (V:=↥W) b.2.1.subaction
    agree := fun g ↦ congrArg (⇑b.2.1.subaction) (C.e.symm_apply_apply g.val).symm
    smooth := C.irred b
    root := w.val
    nonzero := w.ne_zero
    principal := hc }

end Chart

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.OneUnramifiedConstituent
section




/-! # An unramified principal series at a prescribed split place -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

open Matrix CompactPoints PositiveBG PositiveBG.PlaceRing UnitaryForm OrdinaryGroup
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F]
    {i : I} {L : Panel.Place.{u}} {P}
namespace Chart
variable (C : P.Chart ι i L)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 185000

variable {D : P.Uniform} {Y : Submodule F (D.points → F)} {a : D.model.AutomorphicPart Y}
    {W : Submodule F Y} {V : Type u} [AddCommGroup V] [Module F V]
    {s : P.G i →* Module.End F V}

open Isobaric.Chamber
variable {C} {w : Fˣ} {hl : Local.Factors L} {d : L.Valuation}

def unramifiedPart (C : P.Chart ι i L) (hl : Local.Factors L) (d : L.Valuation)
    (w : Fˣ) (a : D.model.AutomorphicPart Y) : Prop :=
  ∃ W : Submodule F Y, ∃ b : SimplePart (a.atPlace (P.single i).inl) W,
    C.Unramified (V:=↥W) hl d w b.2.1.subaction

theorem unramifiedPart.every (h : C.unramifiedPart hl d w a)
    (b : SimplePart (a.atPlace (P.single i).inl) W) :
    C.Unramified (V:=↥W) hl d w b.2.1.subaction := by
  letI := C.t.top
  letI := C.t.ring
  obtain ⟨W',c,χ,hχ,⟨B⟩⟩ := h
  obtain ⟨f,hf,he⟩ := (P.single i).between (R:=a.whole) a.irreducible b c
  exact ⟨χ,hχ,⟨restrictPrincipal B f hf.1 (fun g ↦ he (C.e.symm g))⟩⟩

end Chart

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.TheZeroFibreAndItsPathsBeforeTheChoiceOfAFiniteAction
section


/-! # A based fibre functor and paths on every finite étale cover -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

variable [TopologicalSpace Γ] [NeZero m] {P : LinePaths pr m} {q : U.GenericSurjection pr}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y}

theorem initial (K : Type u) [Field K] (m : ℕ) [NeZero m] : (0:K)^m ≠ 1 := by
  rw [zero_pow (NeZero.ne m)]
  exact zero_ne_one

abbrev CoverOn.atZero (C : CoverOn U) := C.fibre (initial K m)

/-- The chosen paths between fibre functors, evaluated on one cover. -/
structure PathsOn (q : U.GenericSurjection pr) (P : LinePaths pr m) (C : CoverOn U) where
  action : Γ →* Equiv.Perm C.atZero
  zero : ∀ (g : GK K) (x : C.atZero) a, actOn g (x a) = (action (P.zero g) x) a
  generic : C.atZero ≃ (C.A →ₐ[U.R] U.Ω)
  atGeneric : ∀ (g : U.Ω ≃ₐ[U.R] U.Ω) x a, g (generic x a) = generic (action (q.η g) x) a
  path : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
    (_W : FieldView K H) (t : H) (ht : t^m ≠ 1), C.atZero ≃ C.fibre ht
  atSection : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
    (W : FieldView K H) (t : H) (ht : t^m ≠ 1) (g : GK H) x a,
    actOn g (path W t ht x a) = path W t ht (action (P.path W t ht g) x) a

def Classification (U : Base K m) (P : LinePaths pr m) : Prop :=
  ∃ (q : U.GenericSurjection pr) (paths : ∀ C : CoverOn U, PathsOn q P C),
    ∀ (Y : Type u) [Finite Y] [Nonempty Y] (ρ : Γ →* Equiv.Perm Y), IsLocallyConstant ρ →
      ∃ (C : CoverOn U) (e : Y ≃ C.atZero), ∀ g y, e (ρ g y) = (paths C).action g (e y)

end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheDiagonalIdempotentAndItsValuesOnAPairOfGeometricPoints
section



/-! # The diagonal of an étale algebra separates pairs of points -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine
open scoped TensorProduct Classical
open Reduction Primes
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 490000
namespace Orbits
variable {R A Ω : Type u} [CommRing R] [CommRing A] [Field Ω] [Algebra R A] [Algebra R Ω]


def atPair (x y : A →ₐ[R] Ω) : A ⊗[R] A →ₐ[R] Ω :=
  Algebra.TensorProduct.lift x y (fun _ _ ↦ Commute.all _ _)

theorem atPair_tmul (x y : A →ₐ[R] Ω) (a b : A) :
    atPair x y (a ⊗ₜ[R] b) = x a * y b := rfl

theorem diagonal [Algebra.Etale R A] :
    ∃ d : A ⊗[R] A, ∀ x y : A →ₐ[R] Ω, atPair x y d = if x = y then 1 else 0 := by
  obtain ⟨d,hd,hm⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct
    (R:=R) (S:=A)).mp inferInstance
  refine ⟨d,fun x y ↦ ?_⟩
  split_ifs with h
  · subst y
    have e : atPair x x = x.comp (Algebra.TensorProduct.lmul' R) := by
      apply Algebra.TensorProduct.ext'
      intro a b
      exact (map_mul x a b).symm
    rw [e,AlgHom.comp_apply,hm,map_one]
  · by_contra hne
    apply h
    apply AlgHom.ext
    intro a
    have e := congrArg (atPair x y) (hd a)
    rw [map_mul,map_sub,atPair_tmul,atPair_tmul,map_one,map_one,one_mul,mul_one,map_zero] at e
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hne)).symm
end Orbits
end BUFM.PositiveBG.LinePaths.GeometricLine

end
end


-- Positive.ContractingTheDiagonalAlongAUnionOfOrbits
section


/-! # A partial sum over embeddings gives an element of the original algebra -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine
open scoped TensorProduct Classical
open Reduction Primes
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 490000
namespace Orbits
variable {R A Ω : Type u} [CommRing R] [CommRing A] [Field Ω] [Algebra R A] [Algebra R Ω]


theorem contract (T : Finset (A →ₐ[R] Ω))
    (h : ∀ b : A, ∃ r : R, algebraMap R Ω r = ∑ y ∈ T, y b) (d : A ⊗[R] A) :
    ∃ a : A, ∀ x : A →ₐ[R] Ω, x a = ∑ y ∈ T, atPair x y d := by
  induction d using TensorProduct.induction_on with
  | zero => exact ⟨0,fun _ ↦ by simp⟩
  | tmul a b =>
    obtain ⟨r,hr⟩ := h b
    refine ⟨a * algebraMap R A r,fun x ↦ ?_⟩
    simp only [map_mul,AlgHom.commutes,hr,Finset.mul_sum,atPair_tmul]
  | add t u ht hu =>
    obtain ⟨a,ha⟩ := ht
    obtain ⟨b,hb⟩ := hu
    exact ⟨a+b,fun x ↦ by simp only [map_add,ha,hb,Finset.sum_add_distrib]⟩

theorem indicator [Algebra.Etale R A] (T : Finset (A →ₐ[R] Ω))
    (h : ∀ b : A, ∃ r : R, algebraMap R Ω r = ∑ y ∈ T, y b) :
    ∃ a : A, ∀ x : A →ₐ[R] Ω, x a = if x ∈ T then 1 else 0 := by
  obtain ⟨d,hd⟩ := diagonal (R:=R) (A:=A) (Ω:=Ω)
  obtain ⟨a,ha⟩ := contract T h d
  exact ⟨a,fun x ↦ by simp only [ha,hd,Finset.sum_ite_eq]⟩
end Orbits
end BUFM.PositiveBG.LinePaths.GeometricLine

end
end


-- Positive.ThePartialTraceOverTheNormalCoordinateRing
section



/-! # Descent of the sum over an invariant set of geometric points -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine
open scoped TensorProduct Classical
open Reduction Primes
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 490000
namespace Orbits
variable {R A Ω : Type u} [CommRing R] [CommRing A] [Field Ω] [Algebra R A] [Algebra R Ω]


variable [IsIntegrallyClosed R] (L : Type u) [Field L] [Algebra R L]
    [IsFractionRing R L] [Algebra L Ω] [IsScalarTower R L Ω] [IsGalois L Ω]
include L

theorem fixed_integral {z : Ω} (hi : IsIntegral R z)
    (hf : ∀ σ : Ω ≃ₐ[R] Ω, σ z = z) : ∃ r : R, algebraMap R Ω r = z := by
  have h : ∃ b, algebraMap L Ω b = z := by
    rw [← Set.mem_range,← IntermediateField.mem_bot,← InfiniteGalois.fixedField_bot]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr (fun g _ ↦ hf (g.restrictScalars R))
  obtain ⟨b,hb⟩ := h
  have he : IsIntegral R b :=
    (isIntegral_algebraMap_iff (algebraMap L Ω).injective).mp (hb.symm ▸ hi)
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp he
  exact ⟨r,by rw [IsScalarTower.algebraMap_apply R L Ω,hr,hb]⟩

theorem partial_trace [Module.Finite R A] (T : Finset (A →ₐ[R] Ω))
    (hs : ∀ (σ : Ω ≃ₐ[R] Ω) (x : A →ₐ[R] Ω), x ∈ T → σ.toAlgHom.comp x ∈ T)
    (b : A) : ∃ r : R, algebraMap R Ω r = ∑ y ∈ T, y b := by
  apply fixed_integral L
  · exact IsIntegral.sum (fun y : A →ₐ[R] Ω ↦ y b)
      (fun y _ ↦ (Algebra.IsIntegral.isIntegral (R:=R) b).map y)
  intro σ
  rw [map_sum]
  refine Finset.sum_bij (fun y _ ↦ σ.toAlgHom.comp y) (hs σ) ?_ ?_ (fun _ _ ↦ rfl)
  · intro x _ y _ h
    exact AlgHom.ext fun b ↦ σ.injective (DFunLike.congr_fun h b)
  · intro y hy
    exact ⟨_,hs σ.symm y hy,AlgHom.ext fun b ↦ σ.apply_symm_apply (y b)⟩
end Orbits
end BUFM.PositiveBG.LinePaths.GeometricLine

end
end


-- Positive.EveryGeometricGenericPointTogetherDetectsIdempotents
section




/-! # Geometric points detect equations in a flat étale algebra -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine
open scoped TensorProduct Classical
open Reduction Primes
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 490000
namespace Orbits
variable {R A Ω : Type u} [CommRing R] [CommRing A] [Field Ω] [Algebra R A] [Algebra R Ω]


variable [Algebra.Etale R A] [Module.Flat R A] [FaithfulSMul R Ω] [IsAlgClosed Ω]

theorem detect {a b : A} (h : ∀ x : A →ₐ[R] Ω, x a = x b) : a = b := by
  apply (TensorProduct.lid R A).symm.injective
  apply genericMap_injective (R:=R) (A:=A) (D:=R) (Ω:=Ω)
  apply GeometricPoints.separates (Ω:=Ω)
  intro f
  simp only [TensorProduct.lid_symm_apply,genericMap,Algebra.TensorProduct.map_tmul,
    map_one,AlgHom.id_apply]
  exact h ((f.restrictScalars R).comp (Algebra.TensorProduct.includeRight (A:=Ω)))

theorem constant_on_connected
    (hc : ∀ a : A, IsIdempotentElem a → a = 0 ∨ a = 1)
    {T : Finset (A →ₐ[R] Ω)} {a : A}
    (ha : ∀ x : A →ₐ[R] Ω, x a = if x ∈ T then 1 else 0)
    {x : A →ₐ[R] Ω} (hx : x ∈ T) (y : A →ₐ[R] Ω) : y ∈ T := by
  have hi : IsIdempotentElem a := by
    apply detect (R:=R) (Ω:=Ω)
    intro z
    rw [map_mul,ha]
    split <;> simp
  rcases hc a hi with he | he
  · have e := ha x
    rw [he,map_zero,if_pos hx] at e
    exact (zero_ne_one e).elim
  · by_contra h
    have e := ha y
    rw [he,map_one,if_neg h] at e
    exact one_ne_zero e
end Orbits
end BUFM.PositiveBG.LinePaths.GeometricLine

end
end


-- Positive.TheGenericOrbitOfAConnectedFiniteEtaleAlgebra
section


/-! # Connected finite étale algebras over a normal domain have one geometric generic orbit -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine
open scoped TensorProduct Classical
open Reduction Primes
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 490000
namespace Orbits
variable {R A Ω : Type u} [CommRing R] [CommRing A] [Field Ω] [Algebra R A] [Algebra R Ω]


variable [Algebra.Etale R A] [Module.Flat R A] [Module.Finite R A] [FaithfulSMul R Ω]
    [IsAlgClosed Ω] [IsIntegrallyClosed R]

theorem transitive (L : Type u) [Field L] [Algebra R L] [IsFractionRing R L]
    [Algebra L Ω] [IsScalarTower R L Ω] [IsGalois L Ω]
    [Finite (A →ₐ[R] Ω)] (hc : ∀ a : A, IsIdempotentElem a → a = 0 ∨ a = 1)
    (x y : A →ₐ[R] Ω) : ∃ σ : Ω ≃ₐ[R] Ω, σ.toAlgHom.comp x = y := by
  letI := Fintype.ofFinite (A →ₐ[R] Ω)
  let T := Finset.univ.filter (fun z : A →ₐ[R] Ω ↦ ∃ σ : Ω ≃ₐ[R] Ω, σ.toAlgHom.comp x = z)
  have mem (z : A →ₐ[R] Ω) :
      z ∈ T ↔ ∃ σ : Ω ≃ₐ[R] Ω, σ.toAlgHom.comp x = z := by simp only
        [T,Finset.mem_filter,Finset.mem_univ,true_and]
  have hs : ∀ (σ : Ω ≃ₐ[R] Ω) (z : A →ₐ[R] Ω), z ∈ T → σ.toAlgHom.comp z ∈ T := by
    intro σ z hz
    obtain ⟨τ,rfl⟩ := (mem z).mp hz
    exact (mem _).mpr ⟨τ.trans σ,rfl⟩
  obtain ⟨a,ha⟩ := indicator T (partial_trace L T hs)
  exact (mem y).mp (constant_on_connected hc ha ((mem x).mpr ⟨AlgEquiv.refl,rfl⟩) y)
end Orbits
end BUFM.PositiveBG.LinePaths.GeometricLine

end
end


-- Positive.TheFunctionFieldInsideTheChosenGeometricClosure
section


/-! # Passing between the normal coordinate ring and its field of fractions -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine
open scoped TensorProduct Classical
open Reduction Primes
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 490000
namespace Orbits
variable {R A Ω : Type u} [CommRing R] [CommRing A] [Field Ω] [Algebra R A] [Algebra R Ω]


open scoped Polynomial

theorem coordinate (K : Type u) [Field K] [CharZero K] {m : ℕ} [NeZero m] (U : Base K m) :
    IsIntegrallyClosed U.R ∧ FaithfulSMul U.R U.Ω ∧ CharZero U.R := by
  have he : Function.Injective (algebraMap U.R U.overConstants) :=
    Algebra.TensorProduct.includeLeft_injective (R:=K) (S:=K) (A:=U.R)
      (algebraMap K (AlgebraicClosure K)).injective
  refine ⟨isIntegrallyClosed_of_isLocalization U.R (Submonoid.powers
    ((Polynomial.X : K[X])^m - 1))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (polynomial_nonzero K m)),?_,?_⟩
  · rw [faithfulSMul_iff_algebraMap_injective,IsScalarTower.algebraMap_eq
      U.R U.overConstants U.Ω]
    exact (FaithfulSMul.algebraMap_injective _ _).comp he
  · refine ⟨fun a b h ↦ Nat.cast_injective (R:=K) ((algebraMap K U.R).injective ?_)⟩
    rwa [map_natCast,map_natCast]

theorem fraction [IsDomain R] [FaithfulSMul R Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic R Ω] :
    ∃ (_ : Algebra (FractionRing R) Ω) (_ : IsScalarTower R (FractionRing R) Ω),
      IsAlgClosure (FractionRing R) Ω := by
  let f : FractionRing R →+* Ω := IsFractionRing.lift (FaithfulSMul.algebraMap_injective R Ω)
  letI := f.toAlgebra
  letI : IsScalarTower R (FractionRing R) Ω := IsScalarTower.of_algebraMap_eq
    (fun r ↦ (IsFractionRing.lift_algebraMap (K:=FractionRing R)
      (FaithfulSMul.algebraMap_injective R Ω) r).symm)
  exact ⟨f.toAlgebra,‹IsScalarTower R (FractionRing R) Ω›,inferInstance,
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective R (FractionRing R))⟩
end Orbits
end BUFM.PositiveBG.LinePaths.GeometricLine

end
end


-- Positive.RestrictingTheGenericAutomorphismsToTheCoordinateRing
section


/-! # The compact space of lifts and its coordinate maps -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine
open scoped TensorProduct Classical
open Reduction Primes
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 490000
namespace Orbits
variable {R A Ω : Type u} [CommRing R] [CommRing A] [Field Ω] [Algebra R A] [Algebra R Ω]


variable {L : Type u} [Field L] [Algebra R L] [IsFractionRing R L] [Algebra L Ω]
    [IsScalarTower R L Ω]

theorem lifts (L : Type u) [Field L] [Algebra R L] [IsFractionRing R L] [Algebra L Ω]
    [IsScalarTower R L Ω] (σ : Ω ≃ₐ[R] Ω) :
    ∃ τ : Ω ≃ₐ[L] Ω, τ.restrictScalars R = σ := by
  have h : σ.toRingEquiv.toRingHom.comp (algebraMap L Ω) = algebraMap L Ω := by
    apply IsFractionRing.ringHom_ext (A:=R)
    intro r
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply R L Ω]
    exact σ.commutes r
  exact ⟨AlgEquiv.ofRingEquiv (R:=L) (f:=σ.toRingEquiv)
    (fun x ↦ DFunLike.congr_fun h x),rfl⟩

omit [Algebra R Ω] [Algebra R L] [IsFractionRing R L] [IsScalarTower R L Ω] in
theorem point_lc [Algebra.IsAlgebraic L Ω] (x : Ω) :
    IsLocallyConstant (fun σ : Ω ≃ₐ[L] Ω ↦ σ x) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun σ ↦ ?_
  let E := IntermediateField.adjoin L ({x} : Set Ω)
  haveI := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R:=L) x)
  refine ⟨_,E.fixingSubgroup_isOpen.leftCoset σ,
    ⟨1,E.fixingSubgroup.one_mem',mul_one σ⟩,?_⟩
  rintro _ ⟨h,hh,rfl⟩
  exact congrArg σ ((E.mem_fixingSubgroup_iff h).mp hh x
    (IntermediateField.mem_adjoin_simple_self L x))
end Orbits
end BUFM.PositiveBG.LinePaths.GeometricLine

end
end


-- Positive.AnIdempotentAndTheSplitEtaleAlgebraOfDegreeTwo
section



/-! # The split two-point scheme represents the functor of idempotents -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine
open scoped TensorProduct Classical
open Reduction Primes
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 490000
namespace Orbits
variable {R A Ω : Type u} [CommRing R] [CommRing A] [Field Ω] [Algebra R A] [Algebra R Ω]


theorem split_etale (R : Type u) [CommRing R] [IsNoetherianRing R] :
    Algebra.Etale R (Bool → R) := by
  refine ⟨?_,(Algebra.FinitePresentation.of_finiteType).mp inferInstance⟩
  apply (Algebra.FormallyEtale.pi_iff.{0,u} (R:=R) (fun _ : Bool ↦ R)).mpr
  intro i
  constructor
  intro B _ _ I _
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨Algebra.ofId R B,Subsingleton.elim _ _⟩⟩

variable (R) {e : A}

def classifyIdem (he : IsIdempotentElem e) : (Bool → R) →ₐ[R] A where
  toFun f := algebraMap R A (f true) * e + algebraMap R A (f false) * (1-e)
  map_zero' := by simp
  map_one' := by simp
  map_add' f g := by simp only [Pi.add_apply,map_add];ring
  map_mul' f g := by
    simp only [Pi.mul_apply,map_mul]
    linear_combination
      - (algebraMap R A (f true)-algebraMap R A (f false)) *
        (algebraMap R A (g true)-algebraMap R A (g false)) * he.eq
  commutes' r := by
    change algebraMap R A r * e + algebraMap R A r * (1-e) = _
    ring
end Orbits
end BUFM.PositiveBG.LinePaths.GeometricLine

end
end


-- Positive.TheFibreFunctorOnThePuncturedLineBeforeTakingTheGenericAction
section


/-! # Finite étale classification stated in terms of morphisms and essential surjectivity -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

variable [TopologicalSpace Γ] [NeZero m] {P : LinePaths pr m}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y}

structure Fibres (P : LinePaths pr m) (C : CoverOn U) where
  action : Γ →* Equiv.Perm C.atZero
  zero : ∀ (g : GK K) (x : C.atZero) a, actOn g (x a) = (action (P.zero g) x) a
  generic : C.atZero ≃ (C.A →ₐ[U.R] U.Ω)
  lc : ∀ x, IsLocallyConstant (fun g ↦ action g x)
  path : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
    (_W : FieldView K H) (t : H) (ht : t^m ≠ 1), C.atZero ≃ C.fibre ht
  atSection : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
    (W : FieldView K H) (t : H) (ht : t^m ≠ 1) (g : GK H) x a,
    actOn g (path W t ht x a) = path W t ht (action (P.path W t ht g) x) a


structure Equivalence (U : Base K m) (P : LinePaths pr m) where
  T : ∀ C : CoverOn U, Fibres P C
  fullFaithful : ∀ (C D : CoverOn U) (f : C.atZero → D.atZero),
    (∀ g x, f ((T C).action g x) = (T D).action g (f x)) ↔
    ∃ j : D.A →ₐ[U.R] C.A, ∀ x, (T D).generic (f x) = ((T C).generic x).comp j
  essential : ∀ (Y : Type u) [Finite Y] [Nonempty Y] (ρ : Γ →* Equiv.Perm Y),
    IsLocallyConstant ρ → ∃ (C : CoverOn U) (e : Y ≃ C.atZero),
      ∀ g y, e (ρ g y) = (T C).action g (e y)
  constants : ∀ c : AlgebraicClosure K, ∃ (C : CoverOn U) (x : C.atZero) (a : C.A),
    ∀ g : Γ, (T C).generic ((T C).action g x) a = U.embed (actOn (pr g) c)
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheGeometricFibreFunctorOfAlgebrasOnTheOpenLine
section





/-! # The geometric fibre as a finite-set valued functor on the open line -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

namespace GeometricPoint

theorem finite_fibre (C : CoverOn U) : Finite (C.A →ₐ[U.R] U.Ω) := by
  let j : (C.A →ₐ[U.R] U.Ω) → ((U.Ω ⊗[U.R] C.A) →ₐ[U.Ω] U.Ω) :=
    fun x ↦ Algebra.TensorProduct.lift (AlgHom.id U.Ω U.Ω) x (fun _ _ ↦ Commute.all _ _)
  refine Finite.of_injective j ?_
  intro x y h
  ext a
  have q := DFunLike.congr_fun h ((1 : U.Ω) ⊗ₜ[U.R] a)
  simpa only [j, Algebra.TensorProduct.lift_tmul, map_one, one_mul] using q

instance category (U : Base K m) : Category.{u} (CoverOn U) where
  Hom C D := D.A →ₐ[U.R] C.A
  id C := AlgHom.id U.R C.A
  comp f g := AlgHom.comp f g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def fibre (U : Base K m) : CoverOn U ⥤ FintypeCat.{u+1} where
  obj C := by
    letI := finite_fibre C
    letI := Fintype.ofFinite (C.A →ₐ[U.R] U.Ω)
    exact FintypeCat.of (ULift.{u+1} (C.A →ₐ[U.R] U.Ω))
  map {C D} f := fun (x : ULift.{u+1} (C.A →ₐ[U.R] U.Ω)) ↦ ULift.up (x.down.comp
    (show D.A →ₐ[U.R] C.A from f))
  map_id _ := rfl
  map_comp _ _ := rfl

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheConstantCoverOfAFiniteExtensionOverTheGeometricLine
section


/-! # Constant finite étale algebras and their maps on the geometric fibre -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

namespace GeometricPoint

open IntermediateField
open scoped IntermediateField
variable [CharZero K] {E L : Type u} [Field E] [Field L] [Algebra K E] [Algebra K L]
   [FiniteDimensional K E] [FiniteDimensional K L]

def constant (U : Base K m) (E : Type u) [Field E] [Algebra K E]
    [FiniteDimensional K E] : CoverOn U := by
  haveI : Algebra.Etale K E :=
    ⟨Algebra.FormallyEtale.of_isSeparable K E,
      (Algebra.FinitePresentation.of_finiteType).mp inferInstance⟩
  exact ⟨U.R ⊗[K] E⟩

def fromField (U : Base K m) (j : E →ₐ[K] L) :
    constant U L ⟶ constant U E :=
  Algebra.TensorProduct.map (AlgHom.id U.R U.R) j

def common (U : Base K m) (i : E →ₐ[K] AlgebraicClosure K) :
    ((constant U E).A →ₐ[U.R] U.Ω) :=
  (IsScalarTower.toAlgHom U.R U.overConstants U.Ω).comp
    (Algebra.TensorProduct.map (AlgHom.id U.R U.R) i)

theorem common_apply (i : E →ₐ[K] AlgebraicClosure K) (x : E) :
    (show U.R ⊗[K] E →ₐ[U.R] U.Ω from common U i) (1 ⊗ₜ[K] x) = U.embed (i x) := by
  change algebraMap U.overConstants U.Ω
    (Algebra.TensorProduct.map (AlgHom.id U.R U.R) i (1 ⊗ₜ[K] x)) = _
  rw [Algebra.TensorProduct.map_tmul,map_one]
  rfl

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.EveryPointOfAConstantCoverComesFromAnEmbedding
section


/-! # Recovering an embedding from a geometric point of a constant cover -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

namespace GeometricPoint

open IntermediateField
open scoped IntermediateField
variable [CharZero K] {E L : Type u} [Field E] [Field L] [Algebra K E] [Algebra K L]
   [FiniteDimensional K E] [FiniteDimensional K L]

variable (U)

theorem constant_points :
    Function.Bijective (common (E:=E) U) := by
  constructor
  · intro i j h
    ext x
    apply U.embed.injective
    rw [← common_apply, ← common_apply,h]
  · intro p
    letI : Algebra K U.Ω := Algebra.compHom U.Ω (algebraMap K U.R)
    haveI : IsScalarTower K U.R U.Ω := IsScalarTower.of_algebraMap_eq' rfl
    let t : AlgebraicClosure K →ₐ[K] U.Ω := {
      U.embed with
      commutes' := fun x ↦ by
        change algebraMap U.overConstants U.Ω
          ((Algebra.TensorProduct.includeRight : AlgebraicClosure K →ₐ[K] U.overConstants)
            (algebraMap K (AlgebraicClosure K) x)) = _
        rw [AlgHom.commutes,IsScalarTower.algebraMap_apply K U.R U.overConstants,
          ← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    }
    have bij : Function.Bijective (fun f : E →ₐ[K] AlgebraicClosure K ↦ t.comp f) := by
      rw [Fintype.bijective_iff_injective_and_card,AlgHom.card,AlgHom.card]
      exact ⟨fun _ _ h ↦ AlgHom.ext fun x ↦ t.injective (DFunLike.congr_fun h x),rfl⟩
    let q : U.R ⊗[K] E →ₐ[U.R] U.Ω := p
    obtain ⟨i,hi⟩ := bij.2 ((q.restrictScalars K).comp Algebra.TensorProduct.includeRight)
    refine ⟨i,?_⟩
    change (show U.R ⊗[K] E →ₐ[U.R] U.Ω from common U i) = q
    ext x
    exact (common_apply (U:=U) i x).trans (DFunLike.congr_fun hi x)

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.NaturalityOnTheConstantGeometricPointsOfTheOpenLine
section


/-! # The restriction of a natural automorphism to embeddings of finite fields of constants -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

namespace GeometricPoint

open IntermediateField
open scoped IntermediateField
variable [CharZero K] {E L : Type u} [Field E] [Field L] [Algebra K E] [Algebra K L]
   [FiniteDimensional K E] [FiniteDimensional K L]

def chart (U : Base K m) (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E] :
    (E →ₐ[K] AlgebraicClosure K) ≃ (fibre U).obj (constant U E) :=
  (Equiv.ofBijective _ (constant_points (E:=E) U)).trans Equiv.ulift.symm

theorem chart_map (j : E →ₐ[K] L) (i : L →ₐ[K] AlgebraicClosure K) :
    chart U E (i.comp j) = (fibre U).map (fromField U j) (chart U L i) := by
  letI : Algebra K U.Ω := Algebra.compHom U.Ω (algebraMap K U.R)
  haveI : IsScalarTower K U.R U.Ω := IsScalarTower.of_algebraMap_eq' rfl
  apply ULift.ext
  change (show U.R ⊗[K] E →ₐ[U.R] U.Ω from common U (i.comp j)) =
    (show U.R ⊗[K] L →ₐ[U.R] U.Ω from common U i).comp
      (Algebra.TensorProduct.map (AlgHom.id U.R U.R) j)
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  apply AlgHom.ext
  intro x
  apply (common_apply (U:=U) (i.comp j) x).trans
  change U.embed (i (j x)) =
    (show U.R ⊗[K] L →ₐ[U.R] U.Ω from common U i)
      (Algebra.TensorProduct.map (AlgHom.id U.R U.R) j (1 ⊗ₜ[K] x))
  rw [Algebra.TensorProduct.map_tmul,map_one]
  exact (common_apply i (j x)).symm

def onField (g : Aut (fibre U)) (i : E →ₐ[K] AlgebraicClosure K) : E →ₐ[K] AlgebraicClosure K :=
  (chart U E).symm (g • chart U E i)

theorem chart_action (g : Aut (fibre U)) (i : E →ₐ[K] AlgebraicClosure K) :
    chart U E (onField g i) = g • chart U E i := (chart U E).apply_symm_apply _

theorem compatible (g : Aut (fibre U)) (j : E →ₐ[K] L) (i : L →ₐ[K] AlgebraicClosure K) :
    onField g (i.comp j) = (onField g i).comp j := by
  apply (chart U E).injective
  rw [chart_action,chart_map,chart_map,chart_action]
  exact FunctorToFintypeCat.naturality _ _ g.hom _ _

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end
