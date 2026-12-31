import CoreBatch00559
import CoreBatch10454
import CoreBatch10033
import CoreBatch10021
import Mathlib.RingTheory.Flat.EquationalCriterion
import CoreBatch10025
import CoreBatch00560
import Mathlib.CategoryTheory.Action.Limits


-- Extended755.E166
section





/-! # Geometric points extend across an injection of finite étale algebras. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
open scoped Classical
open GeometricLine.Orbits
open Specialization.RadicalCover.Generic.Splitting.Pullback.Geometric
universe u
variable {R A E : Type u} [CommRing R] [CommRing A] [Field E] [Algebra R A] [Algebra R E]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 480000


theorem points_finite [Module.Finite R A] : Finite (A →ₐ[R] E) := by
  let j : (A →ₐ[R] E) → ((E ⊗[R] A) →ₐ[E] E) :=
    fun x ↦ Algebra.TensorProduct.lift (AlgHom.id E E) x (fun _ _ ↦ Commute.all _ _)
  refine Finite.of_injective j ?_
  intro x y h
  ext a
  have q := DFunLike.congr_fun h ((1 : E) ⊗ₜ[R] a)
  simpa only [j, Algebra.TensorProduct.lift_tmul, map_one, one_mul] using q

variable [IsDomain R] [IsIntegrallyClosed R] [CharZero R] [FaithfulSMul R E]
  [IsAlgClosed E] [Algebra.IsAlgebraic R E] [Module.Finite R A] [Algebra.Etale R A]

theorem mark (p : (A →ₐ[R] E) → Prop) (h : ∀ (σ : E ≃ₐ[R] E) (x : A →ₐ[R] E),
    p x → p (σ.toAlgHom.comp x)) :
    ∃ a : A, ∀ x : A →ₐ[R] E, (p x → x a = 1) ∧ (¬p x → x a = 0) := by
  letI := points_finite (R:=R) (A:=A) (E:=E)
  let T := (Set.toFinite {x | p x}).toFinset
  have ht (x) : x ∈ T ↔ p x := Set.Finite.mem_toFinset _
  have hs : ∀ (σ : E ≃ₐ[R] E) (x : A →ₐ[R] E), x ∈ T → σ.toAlgHom.comp x ∈ T :=
    fun σ x hx ↦ (ht _).mpr (h σ x ((ht _).mp hx))
  obtain ⟨a,t,w⟩ := fraction (R:=R) (Ω:=E)
  letI : CharZero E := (RingHom.charZero_iff
    (FaithfulSMul.algebraMap_injective R E)).mp inferInstance
  letI : CharZero (FractionRing R) := (RingHom.charZero_iff
    (algebraMap (FractionRing R) E).injective).mpr inferInstance
  letI := IsAlgClosure.isGalois (FractionRing R) E
  obtain ⟨b,hb⟩ := indicator T (partial_trace (FractionRing R) T hs)
  exact ⟨b,fun x ↦ ⟨fun hx ↦ (hb x).trans (if_pos ((ht x).mpr hx)),
    fun hx ↦ (hb x).trans (if_neg (mt (ht x).mp hx))⟩⟩

end BUFM.PositiveBG.LinePaths.Diagonal

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
open scoped Classical
open GeometricLine.Orbits
open Specialization.RadicalCover.Generic.Splitting.Pullback.Geometric
universe u
variable {R A E : Type u} [CommRing R] [CommRing A] [Field E] [Algebra R A] [Algebra R E]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 480000

variable [IsDomain R] [IsIntegrallyClosed R] [CharZero R] [FaithfulSMul R E]
  [IsAlgClosed E] [Algebra.IsAlgebraic R E] [Module.Finite R A] [Algebra.Etale R A]


/-- Every geometric point extends across an injection. The image is
stable under all automorphisms of the geometric field, so a missing
orbit would give a nonzero idempotent in the kernel. -/
theorem extend_point {D : Type u} [CommRing D] [Algebra R D]
    [Module.Flat R D] [Algebra.Etale R D]
    (i : A →ₐ[R] D) (hi : Function.Injective i) (x : A →ₐ[R] E) :
    ∃ y : D →ₐ[R] E, y.comp i = x := by
  let p : (A →ₐ[R] E) → Prop := fun a ↦ ¬ ∃ y : D →ₐ[R] E, y.comp i = a
  have hs (σ : E ≃ₐ[R] E) (a : A →ₐ[R] E) (ha : p a) : p (σ.toAlgHom.comp a) := by
    rintro ⟨y,hy⟩
    refine ha ⟨σ.symm.toAlgHom.comp y, AlgHom.ext fun b ↦ ?_⟩
    change σ.symm (y.comp i b) = a b
    rw [hy]
    exact σ.symm_apply_apply _
  obtain ⟨v,hv⟩ := mark p hs
  have ev : v = 0 := by
    apply hi
    rw [map_zero]
    apply detect (R:=R) (Ω:=E)
    intro y
    rw [map_zero]
    exact (hv (y.comp i)).2 (fun h ↦ h ⟨y,rfl⟩)
  by_contra h
  have he := (hv x).1 h
  rw [ev,map_zero] at he
  exact zero_ne_one he

end BUFM.PositiveBG.LinePaths.Diagonal

end
end


-- Extended755.E168
section


/-! # Descent of arbitrary equivariant maps of finite geometric fibres. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
open scoped Classical
open GeometricLine.Orbits
open Specialization.RadicalCover.Generic.Splitting.Pullback.Geometric
universe u
variable {R A E : Type u} [CommRing R] [CommRing A] [Field E] [Algebra R A] [Algebra R E]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 480000

variable [IsDomain R] [IsIntegrallyClosed R] [CharZero R] [FaithfulSMul R E]
  [IsAlgClosed E] [Algebra.IsAlgebraic R E] [Module.Finite R A] [Algebra.Etale R A]


theorem equivariant_value (f : (A →ₐ[R] E) → E)
    (hf : ∀ x, IsIntegral R (f x))
    (he : ∀ (σ : E ≃ₐ[R] E) (x : A →ₐ[R] E), f (σ.toAlgHom.comp x) = σ (f x)) :
    ∃ a : A, ∀ x : A →ₐ[R] E, x a = f x := by
  obtain ⟨a,t,w⟩ := fraction (R:=R) (Ω:=E)
  letI : CharZero E := (RingHom.charZero_iff
    (FaithfulSMul.algebraMap_injective R E)).mp inferInstance
  letI : CharZero (FractionRing R) := (RingHom.charZero_iff
    (algebraMap (FractionRing R) E).injective).mpr inferInstance
  letI := IsAlgClosure.isGalois (FractionRing R) E
  letI := points_finite (R:=R) (A:=A) (E:=E)
  letI := Fintype.ofFinite (A →ₐ[R] E)
  refine interpolate (Equiv.refl _) f (fun b ↦ ?_)
  change ∃ k, algebraMap R E k = ∑ x : A →ₐ[R] E, x b * f x
  apply fixed_integral (FractionRing R)
  · exact IsIntegral.sum (fun x : A →ₐ[R] E ↦ x b * f x)
      (fun x _ ↦ ((Algebra.IsIntegral.isIntegral (R:=R) b).map x).mul (hf x))
  intro σ
  rw [map_sum]
  let e : Equiv.Perm (A →ₐ[R] E) :=
    ⟨fun x ↦ σ.toAlgHom.comp x, fun y ↦ σ.symm.toAlgHom.comp y,
      fun x ↦ AlgHom.ext (fun u ↦ σ.symm_apply_apply (x u)),
      fun y ↦ AlgHom.ext (fun u ↦ σ.apply_symm_apply (y u))⟩
  refine Fintype.sum_equiv e _ _ (fun x ↦ ?_)
  change σ (x b * f x) = σ (x b) * f (σ.toAlgHom.comp x)
  rw [map_mul, he]

end BUFM.PositiveBG.LinePaths.Diagonal

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
open scoped Classical
open GeometricLine.Orbits
open Specialization.RadicalCover.Generic.Splitting.Pullback.Geometric
universe u
variable {R A E : Type u} [CommRing R] [CommRing A] [Field E] [Algebra R A] [Algebra R E]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 480000

variable [IsDomain R] [IsIntegrallyClosed R] [CharZero R] [FaithfulSMul R E]
  [IsAlgClosed E] [Algebra.IsAlgebraic R E] [Module.Finite R A] [Algebra.Etale R A]


theorem equivariant_map [Module.Flat R A] {D : Type u} [CommRing D] [Algebra R D]
    [Module.Finite R D] (f : (A →ₐ[R] E) → D →ₐ[R] E)
    (he : ∀ (σ : E ≃ₐ[R] E) x, f (σ.toAlgHom.comp x) = σ.toAlgHom.comp (f x)) :
    ∃! i : D →ₐ[R] A, ∀ x : A →ₐ[R] E, x.comp i = f x := by
  have h (b : D) : ∃ a : A, ∀ x : A →ₐ[R] E, x a = f x b :=
    equivariant_value (fun x ↦ f x b)
      (fun x ↦ (Algebra.IsIntegral.isIntegral (R:=R) b).map (f x))
      (fun σ x ↦ DFunLike.congr_fun (he σ x) b)
  choose g hg using h
  let i : D →ₐ[R] A :=
    { toFun := g
      map_zero' := detect (R:=R) (Ω:=E) (fun x ↦ by rw [hg, map_zero, map_zero])
      map_one' := detect (R:=R) (Ω:=E) (fun x ↦ by rw [hg, map_one, map_one])
      map_mul' := fun a b ↦ detect (R:=R) (Ω:=E) (fun x ↦ by
        rw [hg, map_mul, map_mul, hg, hg])
      map_add' := fun a b ↦ detect (R:=R) (Ω:=E) (fun x ↦ by
        rw [hg, map_add, map_add, hg, hg])
      commutes' := fun r ↦ detect (R:=R) (Ω:=E) (fun x ↦ by
        rw [hg, AlgHom.commutes, AlgHom.commutes]) }
  refine ⟨i,fun x ↦ AlgHom.ext (fun b ↦ hg b x),fun j hj ↦ AlgHom.ext (fun b ↦ ?_)⟩
  apply detect (R:=R) (Ω:=E)
  intro x
  exact (DFunLike.congr_fun (hj x) b).trans (hg b x).symm

end BUFM.PositiveBG.LinePaths.Diagonal

end
end


-- Extended755.E167
section




/-! # The orbit tensor and the quotient by a finite group of automorphisms. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
open scoped Classical
open GeometricLine.Orbits
open Specialization.RadicalCover.Generic.Splitting.Pullback.Geometric
universe u
variable {R A E : Type u} [CommRing R] [CommRing A] [Field E] [Algebra R A] [Algebra R E]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 480000

namespace RightMaps
variable {G : Type u} [Group G] (d : RightMaps R A G)

theorem checked [Module.Flat R A] [Algebra.Etale R A] [FaithfulSMul R E] [IsAlgClosed E] : Tests R A E where
  points h := detect (R:=R) (Ω:=E) h
  pairs h := detect_pair (B:=R) (E:=E) h

def left (x : A ⊗[R] A →ₐ[R] E) : A →ₐ[R] E :=
  x.comp (Algebra.TensorProduct.includeLeft (S:=R))

def right (x : A ⊗[R] A →ₐ[R] E) : A →ₐ[R] E :=
  x.comp Algebra.TensorProduct.includeRight

theorem on_left (x y : A →ₐ[R] E) : left (readPair x y) = x := by
  apply AlgHom.ext
  intro a
  change x a * y 1 = x a
  rw [map_one, mul_one]

theorem on_right (x y : A →ₐ[R] E) : right (readPair x y) = y := by
  apply AlgHom.ext
  intro a
  change x 1 * y a = y a
  rw [map_one, one_mul]

variable [IsDomain R] [IsIntegrallyClosed R] [CharZero R] [FaithfulSMul R E]
  [IsAlgClosed E] [Algebra.IsAlgebraic R E] [Module.Finite R A] [Algebra.Etale R A]

theorem orbit_tensor : ∃ z : A ⊗[R] A, d.records E z := by
  letI : Algebra.Etale R (A ⊗[R] A) := Algebra.Etale.comp R A _
  let p := fun w : A ⊗[R] A →ₐ[R] E ↦ d.together (left w) (right w)
  have hs (σ : E ≃ₐ[R] E) (w : A ⊗[R] A →ₐ[R] E) (h : p w) :
      p (σ.toAlgHom.comp w) := by
    obtain ⟨g,hg⟩ := h
    exact ⟨g, congrArg (AlgHom.comp σ.toAlgHom) hg⟩
  obtain ⟨z,hz⟩ := mark p hs
  refine ⟨z,fun x y ↦ ?_⟩
  have h := hz (readPair x y)
  simpa only [p, on_left, on_right] using h

end RightMaps
end BUFM.PositiveBG.LinePaths.Diagonal

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
open scoped Classical
open GeometricLine.Orbits
open Specialization.RadicalCover.Generic.Splitting.Pullback.Geometric
universe u
variable {R A E : Type u} [CommRing R] [CommRing A] [Field E] [Algebra R A] [Algebra R E]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 480000

variable [IsDomain R] [IsIntegrallyClosed R] [CharZero R] [FaithfulSMul R E]
  [IsAlgClosed E] [Algebra.IsAlgebraic R E] [Module.Finite R A] [Algebra.Etale R A]

namespace RightMaps
variable {G : Type u} [Group G] (d : RightMaps R A G)

theorem quotient_algebra [IsNoetherianRing R] [Module.Flat R A] [Fintype G]
    {r : R} (hr : r * (Fintype.card G : R) = 1) :
    Module.Finite R d.fixed ∧ Module.Flat R d.fixed ∧ Algebra.Etale R d.fixed ∧
      (∀ x : d.fixed →ₐ[R] E, ∃ y : A →ₐ[R] E, y.comp d.fixed.val = x) ∧
      (∀ x y : A →ₐ[R] E, x.comp d.fixed.val = y.comp d.fixed.val ↔ d.together x y) := by
  obtain ⟨z,hz⟩ := d.orbit_tensor (E:=E)
  letI := Module.finitePresentation_of_finite R A
  letI : Module.Projective R A := Module.Flat.projective_of_finitePresentation
  letI := d.projective hr
  letI := d.finite hr
  letI := d.fixed_etale checked hz hr
  exact ⟨inferInstance, inferInstance, inferInstance,
    extend_point d.fixed.val (fun _ _ h ↦ Subtype.ext h), d.restriction_iff hz hr⟩

end RightMaps
end BUFM.PositiveBG.LinePaths.Diagonal

end
end


-- Extended755.E169
section



/-! # The geometric generic points of covers of the open line. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

abbrev points (X : CoverOn U) := X.A →ₐ[U.R] U.Ω

abbrev group (U : Base K m) := U.Ω ≃ₐ[U.R] U.Ω

def move (X : CoverOn U) (σ : group U) (x : points X) : points X :=
  σ.toAlgHom.comp x

def onArrow {X Y : CoverOn U} (f : X ⟶ Y) (x : points X) : points Y :=
  x.comp (show Y.A →ₐ[U.R] X.A from f)

theorem natural {X Y : CoverOn U} (f : X ⟶ Y) (σ : group U) (x : points X) :
    onArrow f (move X σ x) = move Y σ (onArrow f x) := rfl

variable [NeZero m] [CharZero K]

theorem full {X Y : CoverOn U} (f : points X → points Y)
    (he : ∀ (σ : group U) (x : points X), f (move X σ x) = move Y σ (f x)) :
    ∃ i : X ⟶ Y, ∀ x, onArrow i x = f x := by
  obtain ⟨hi,hs,hc⟩ := Orbits.coordinate K U
  obtain ⟨i,h,-⟩ := equivariant_map f he
  exact ⟨i,h⟩

theorem faithful {X Y : CoverOn U} {i j : X ⟶ Y}
    (h : ∀ x, onArrow i x = onArrow j x) : i = j := by
  haveI : FaithfulSMul U.R U.Ω := (Orbits.coordinate K U).2.1
  change (show Y.A →ₐ[U.R] X.A from i) = (show Y.A →ₐ[U.R] X.A from j)
  exact AlgHom.ext fun b ↦ Orbits.detect (R:=U.R) (Ω:=U.Ω)
    (fun x ↦ DFunLike.congr_fun (h x) b)

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

/-- Realization of a stable finite subset. The indexing type may be empty. -/
theorem choose_subset {X : CoverOn U} {T : Type u} [Finite T] (j : T → points X)
    (hj : Function.Injective j)
    (hs : ∀ (σ : group U) t, ∃ b, j b = move X σ (j t)) :
    ∃ (Y : CoverOn U) (i : Y ⟶ X) (e : T ≃ points Y), ∀ t, onArrow i (e t) = j t := by
  obtain ⟨hi,hs',hc⟩ := Orbits.coordinate K U
  obtain ⟨a,t,w⟩ := Orbits.fraction (R:=U.R) (Ω:=U.Ω)
  letI : CharZero U.Ω := (RingHom.charZero_iff
    (FaithfulSMul.algebraMap_injective U.R U.Ω)).mp inferInstance
  letI : CharZero (FractionRing U.R) := (RingHom.charZero_iff
    (algebraMap (FractionRing U.R) U.Ω).injective).mpr inferInstance
  letI := IsAlgClosure.isGalois (FractionRing U.R) U.Ω
  obtain ⟨D,d₁,d₂,d₃,d₄,d₅,i,e,-,he⟩ :=
    Specialization.RadicalCover.Generic.Splitting.Frames.select (FractionRing U.R) hj hs
  exact ⟨{ A := D },i,e,he⟩

theorem subset {X : CoverOn U} (p : points X → Prop)
    (hs : ∀ (σ : group U) x, p x → p (move X σ x)) :
    ∃ (Y : CoverOn U) (i : Y ⟶ X),
      Function.Injective (onArrow i) ∧ ∀ x, p x ↔ ∃ y, onArrow i y = x := by
  letI := finite_fibre X
  obtain ⟨Y,i,e,h⟩ := choose_subset (X:=X) (Subtype.val (p:=p)) Subtype.val_injective
    (fun σ t ↦ ⟨⟨_, hs σ t.val t.property⟩,rfl⟩)
  refine ⟨Y,i,?_,fun x ↦ ⟨fun hx ↦ ⟨_,h ⟨x,hx⟩⟩,?_⟩⟩
  · intro y z
    obtain ⟨u,rfl⟩ := e.surjective y
    obtain ⟨v,rfl⟩ := e.surjective z
    rw [h,h]
    exact fun a ↦ congrArg e (Subtype.ext a)
  · rintro ⟨y,rfl⟩
    obtain ⟨u,rfl⟩ := e.surjective y
    rw [h]
    exact u.property

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Extended755.E170
section



/-! # Realizing finite orbit spaces, a singleton and binary products. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

theorem quotient {X : CoverOn U} {G : Type u} [Group G] [Finite G]
    (d : RightMaps U.R X.A G) :
    ∃ (Y : CoverOn U) (f : X ⟶ Y),
      Function.Surjective (onArrow f) ∧
      ∀ x y : points X, onArrow f x = onArrow f y ↔ ∃ g, x.comp (d.act g) = y := by
  letI := Fintype.ofFinite G
  obtain ⟨hi,hs,hc⟩ := Orbits.coordinate K U
  letI : IsNoetherianRing U.R := IsLocalization.isNoetherianRing
    (Submonoid.powers ((Polynomial.X : K[X]) ^ m - 1)) U.R inferInstance
  let r := algebraMap K U.R (Fintype.card G : K)⁻¹
  have hr : r * (Fintype.card G : U.R) = 1 := by
    have h : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← map_natCast (algebraMap K U.R)]
    exact (map_mul (algebraMap K U.R) _ _).symm.trans
      ((congrArg (algebraMap K U.R) (inv_mul_cancel₀ h)).trans (map_one _))
  obtain ⟨a,b,c,hj,he⟩ := d.quotient_algebra (E:=U.Ω) hr
  exact ⟨{ A := d.fixed }, d.fixed.val, hj, he⟩

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

theorem terminal : ∃ T : CoverOn U, Nonempty (points T) ∧ Subsingleton (points T) := by
  letI : Algebra.Etale U.R U.R := by
    refine ⟨⟨?_⟩,inferInstance⟩
    intro B _ _ I _
    constructor
    · intro f g _
      exact AlgHom.ext (fun a ↦ (f.commutes a).trans (g.commutes a).symm)
    · intro g
      refine ⟨Algebra.ofId U.R B,AlgHom.ext (fun a ↦ ?_)⟩
      exact ((Ideal.Quotient.mkₐ U.R I).commutes a).trans (g.commutes a).symm
  refine ⟨{ A := U.R },⟨Algebra.ofId U.R U.Ω⟩,⟨fun f g ↦ ?_⟩⟩
  apply AlgHom.ext
  intro a
  exact (f.commutes a).trans (g.commutes a).symm

theorem product (X Y : CoverOn U) :
    ∃ (P : CoverOn U) (i : P ⟶ X) (j : P ⟶ Y),
      Function.Bijective (fun p : points P ↦ (onArrow i p, onArrow j p)) := by
  letI : Algebra.Etale U.R (X.A ⊗[U.R] Y.A) := Algebra.Etale.comp U.R X.A _
  letI : Module.Flat U.R (X.A ⊗[U.R] Y.A) := Module.Flat.trans U.R X.A _
  let P : CoverOn U := { A := X.A ⊗[U.R] Y.A }
  refine ⟨P,Algebra.TensorProduct.includeLeft (S:=U.R),Algebra.TensorProduct.includeRight,?_,?_⟩
  · intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    apply Algebra.TensorProduct.ext'
    intro a b
    have hx : x (a ⊗ₜ[U.R] b) =
        x (a ⊗ₜ[U.R] (1:Y.A)) * x ((1:X.A) ⊗ₜ[U.R] b) := by
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hx]
    have e₁ : x (a ⊗ₜ[U.R] (1:Y.A)) = y (a ⊗ₜ[U.R] (1:Y.A)) :=
      DFunLike.congr_fun h₁ a
    have e₂ : x ((1:X.A) ⊗ₜ[U.R] b) = y ((1:X.A) ⊗ₜ[U.R] b) :=
      DFunLike.congr_fun h₂ b
    rw [e₁,e₂,← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · rintro ⟨x,y⟩
    refine ⟨Algebra.TensorProduct.lift x y (fun _ _ ↦ mul_comm _ _), Prod.ext ?_ ?_⟩
    · apply AlgHom.ext
      intro a
      change x a * y 1 = x a
      rw [map_one, mul_one]
    · apply AlgHom.ext
      intro b
      change x 1 * y b = y b
      rw [map_one, one_mul]

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Extended755.E172
section



/-! # The geometric coproduct and pullback tests, and injectivity on monomorphisms. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

omit [CharZero K] [NeZero m] in
theorem coproduct {I : Type} [Finite I] (X : I → CoverOn U) :
    ∃ (P : CoverOn U) (j : ∀ i, X i ⟶ P),
      Function.Bijective (fun x : Σ i, points (X i) ↦ onArrow (j x.1) x.2) := by
  letI : IsNoetherianRing U.R := IsLocalization.isNoetherianRing
    (Submonoid.powers ((Polynomial.X : K[X]) ^ m - 1)) U.R inferInstance
  letI : ∀ i, Module.Projective U.R (X i).A := by
    intro i
    letI := Module.finitePresentation_of_finite U.R (X i).A
    exact Module.Flat.projective_of_finitePresentation
  letI := Components.projective_pi (R:=U.R) (fun i ↦ (X i).A)
  letI : Algebra.Etale U.R (∀ i, (X i).A) :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  refine ⟨{ A := ∀ i, (X i).A }, fun i ↦ Pi.evalAlgHom U.R (fun i ↦ (X i).A) i, ?_⟩
  exact Components.disjoint_union (R:=U.R) (E:=U.Ω) (A:=fun i ↦ (X i).A)

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

omit [NeZero m] [CharZero K] in
theorem arrow_comp {X Y Z : CoverOn U} (f : X ⟶ Y) (g : Y ⟶ Z) (x : points X) :
    onArrow (f ≫ g) x = onArrow g (onArrow f x) := rfl

theorem squares {X Y Z : CoverOn U} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (P : CoverOn U) (a : P ⟶ X) (b : P ⟶ Y),
      a ≫ f = b ≫ g ∧
      ∀ (x : points X) (y : points Y), onArrow f x = onArrow g y →
        ∃! p, onArrow a p = x ∧ onArrow b p = y := by
  obtain ⟨B,i,j,hi,hj⟩ := product X Y
  let c (p : points B) := onArrow f (onArrow i p) = onArrow g (onArrow j p)
  have stab (σ : group U) (p : points B) (h : c p) : c (move B σ p) := by
    unfold c
    rw [natural,natural,natural,natural]
    exact congrArg (move Z σ) h
  obtain ⟨P,k,hk,hc⟩ := subset c stab
  refine ⟨P,k ≫ i,k ≫ j,faithful (fun p ↦ (hc _).mpr ⟨p,rfl⟩),?_⟩
  intro x y h
  obtain ⟨q,hq⟩ := hj (x,y)
  obtain ⟨hx,hy⟩ := Prod.mk.inj hq
  have he : c q := by unfold c; rwa [hx,hy]
  obtain ⟨p,rfl⟩ := (hc _).mp he
  refine ⟨p,⟨hx,hy⟩,?_⟩
  rintro t ⟨ht,hu⟩
  exact hk (hi (Prod.ext (ht.trans hx.symm) (hu.trans hy.symm)))

theorem mono {X Y : CoverOn U} (f : X ⟶ Y) [Mono f] :
    Function.Injective (onArrow f) := by
  obtain ⟨P,i,j,h,e⟩ := squares f f
  intro x y hxy
  obtain ⟨p,⟨hp,hq⟩,-⟩ := e x y hxy
  rw [← hp, ← hq, (cancel_mono f).1 h]

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Extended755.E173
section


/-! # A pair of fixed points detects epimorphisms. Every subobject has a complement. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

omit [NeZero m] [CharZero K] in
theorem image {X Y : CoverOn U} (f : X ⟶ Y) (σ : group U) (y : points Y) :
    (∃ x, onArrow f x = move Y σ y) ↔ ∃ x, onArrow f x = y := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨move X σ.symm x,?_⟩
    rw [natural,h]
    exact AlgHom.ext fun a ↦ σ.symm_apply_apply (y a)
  · rintro ⟨x,rfl⟩
    exact ⟨move X σ x,natural f σ x⟩

omit [NeZero m] [CharZero K] in
theorem two_points (U : Base K m) :
    ∃ (D : CoverOn U) (u v : points D), u ≠ v ∧
      ∀ σ : group U, move D σ u = u ∧ move D σ v = v := by
  obtain ⟨T,⟨t⟩,ht⟩ := terminal (U:=U)
  obtain ⟨D,i,hi,-⟩ := coproduct (fun _ : Bool ↦ T)
  refine ⟨D,onArrow (i false) t,onArrow (i true) t,?_,fun σ ↦ ?_⟩
  · intro h
    have e : (⟨false,t⟩ : Σ _ : Bool, points T) = ⟨true,t⟩ := hi h
    exact Bool.false_ne_true (congrArg Sigma.fst e)
  · rw [← natural, ← natural,ht.elim (move T σ t) t]
    exact ⟨rfl,rfl⟩

theorem epi {X Y : CoverOn U} (f : X ⟶ Y) [Epi f] :
    Function.Surjective (onArrow f) := by
  obtain ⟨D,u,v,h,hd⟩ := two_points U
  let a (y : points Y) := if ∃ x, onArrow f x = y then u else v
  obtain ⟨i,hi⟩ := full (Y:=D) a (by
    intro σ y
    unfold a
    rw [image f σ y]
    split
    · exact (hd σ).1.symm
    · exact (hd σ).2.symm)
  obtain ⟨j,hj⟩ := full (X:=Y) (Y:=D) (fun _ ↦ u) (fun σ _ ↦ (hd σ).1.symm)
  have eq : f ≫ i = f ≫ j := by
    apply faithful
    intro x
    rw [arrow_comp,arrow_comp,hi,hj]
    exact if_pos ⟨x,rfl⟩
  have e : i = j := (cancel_epi f).1 eq
  intro y
  by_contra hn
  have hy : a y = v := if_neg hn
  exact h ((hj y).symm.trans ((e ▸ hi y : onArrow j y = a y).trans hy))

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

theorem complement {X Y : CoverOn U} (f : X ⟶ Y) [Mono f] :
    ∃ (Z : CoverOn U) (g : Z ⟶ Y), Function.Bijective (Sum.elim (onArrow f) (onArrow g)) := by
  obtain ⟨Z,g,hg,hz⟩ := subset (X:=Y) (fun y ↦ ¬ ∃ x, onArrow f x = y)
    (fun σ y h ↦ mt (image f σ y).mp h)
  have hn (a : points X) (b : points Z) : onArrow f a ≠ onArrow g b :=
    fun e ↦ (hz _).mpr ⟨b,rfl⟩ ⟨a,e⟩
  refine ⟨Z,g,?_,?_⟩
  · intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (mono f h)
      | inr b => exact (hn a b h).elim
    | inr a =>
      cases y with
      | inl b => exact (hn b a h.symm).elim
      | inr b => exact congrArg Sum.inr (hg h)
  · intro y
    by_cases h : ∃ x, onArrow f x = y
    · obtain ⟨x,hx⟩ := h
      exact ⟨Sum.inl x,hx⟩
    · obtain ⟨z,hz'⟩ := (hz y).mp h
      exact ⟨Sum.inr z,hz'⟩

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Extended755.E174
section



/-! # The two reflection statements follow from the embedding into sets with an action. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

def action (X : CoverOn U) : Action (Type u) (group U) where
  V := points X
  ρ :=
    { toFun := fun σ ↦ move X σ
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

def realize (U : Base K m) : CoverOn U ⥤ Action (Type u) (group U) where
  obj := action
  map i := { hom := onArrow i, comm := fun _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem realization_full : (realize U).Full where
  map_surjective {X Y} f := by
    obtain ⟨i,h⟩ := full (X:=X) (Y:=Y) f.hom (fun σ x ↦ congrFun (f.comm σ) x)
    exact ⟨i,Action.Hom.ext (funext h)⟩

theorem realization_faithful : (realize U).Faithful where
  map_injective h := faithful (congrFun (congrArg Action.Hom.hom h))

def plain (U : Base K m) : CoverOn U ⥤ Type u :=
  realize U ⋙ Action.forget (Type u) (group U)

theorem plain_isos : (plain U).ReflectsIsomorphisms := by
  letI := realization_full (U:=U)
  letI := realization_faithful (U:=U)
  constructor
  intro X Y f hf
  let e := Action.mkIso (M:=action X) (N:=action Y)
    (asIso ((plain U).map f)) (fun _ ↦ rfl)
  haveI : IsIso ((realize U).map f) := e.isIso_hom
  exact isIso_of_reflects_iso f (realize U)

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

variable {J : Type v} [Category.{w} J] {F : J ⥤ CoverOn U}

def reflectsLimits (t : Cone F) (h : IsLimit ((plain U).mapCone t)) : IsLimit t := by
  letI := realization_full (U:=U)
  letI := realization_faithful (U:=U)
  exact isLimitOfReflects (realize U)
    (isLimitOfReflects (Action.forget (Type u) (group U)) (c:=(realize U).mapCone t) h)

def reflectsColimits (t : Cocone F) (h : IsColimit ((plain U).mapCocone t)) : IsColimit t := by
  letI := realization_full (U:=U)
  letI := realization_faithful (U:=U)
  exact isColimitOfReflects (realize U)
    (isColimitOfReflects (Action.forget (Type u) (group U)) (c:=(realize U).mapCocone t) h)

theorem limits (t : Cone F) (h : IsLimit ((plain U).mapCone t)) :
    HasLimit F ∧ PreservesLimit F (plain U) :=
  ⟨⟨⟨⟨t,reflectsLimits t h⟩⟩⟩,preservesLimit_of_preserves_limit_cone (reflectsLimits t h) h⟩

theorem colimits (t : Cocone F) (h : IsColimit ((plain U).mapCocone t)) :
    HasColimit F ∧ PreservesColimit F (plain U) :=
  ⟨⟨⟨⟨t,reflectsColimits t h⟩⟩⟩,preservesColimit_of_preserves_colimit_cocone (reflectsColimits t h) h⟩

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Extended755.E175
section


/-! # Terminal objects, pullbacks and finite coproducts on the open line. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

theorem terminal_shape (F : Discrete PEmpty.{1} ⥤ CoverOn U) :
    HasLimit F ∧ PreservesLimit F (plain U) := by
  obtain ⟨T,⟨t⟩,ht⟩ := terminal (U:=U)
  let c : Cone F :=
    { pt := T
      π := { app := fun j ↦ PEmpty.elim j.as
             naturality := by intro j; exact PEmpty.elim j.as } }
  apply limits c
  apply Classical.choice
  apply (Types.isLimit_iff _).mpr
  intro s _
  exact ⟨t,fun j ↦ PEmpty.elim j.as,fun y _ ↦ ht.elim y t⟩

theorem pullback_cospan {X Y Z : CoverOn U} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) ∧ PreservesLimit (cospan f g) (plain U) := by
  obtain ⟨P,i,j,h,hp⟩ := squares f g
  apply limits (PullbackCone.mk i j h)
  apply Classical.choice
  apply (Types.isLimit_iff _).mpr
  intro s hs
  have e : onArrow f (s WalkingCospan.left) = s WalkingCospan.one :=
    hs WalkingCospan.Hom.inl
  have d : onArrow g (s WalkingCospan.right) = s WalkingCospan.one :=
    hs WalkingCospan.Hom.inr
  obtain ⟨p,⟨hi,hj⟩,hu⟩ := hp _ _ (e.trans d.symm)
  refine ⟨p,?_,fun q hq ↦ hu q ⟨hq WalkingCospan.left,hq WalkingCospan.right⟩⟩
  rintro (⟨⟩ | ⟨⟨⟩⟩)
  · exact (congrArg (onArrow f) hi).trans e
  · exact hi
  · exact hj

theorem pullback_shape (F : WalkingCospan ⥤ CoverOn U) :
    HasLimit F ∧ PreservesLimit F (plain U) := by
  obtain ⟨a,b⟩ := pullback_cospan (F.map WalkingCospan.Hom.inl) (F.map WalkingCospan.Hom.inr)
  exact ⟨hasLimit_of_iso (diagramIsoCospan F).symm,
    preservesLimit_of_iso_diagram (plain U) (diagramIsoCospan F).symm⟩

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

theorem discrete_shape {I : Type} [Finite I] (F : Discrete I ⥤ CoverOn U) :
    HasColimit F ∧ PreservesColimit F (plain U) := by
  obtain ⟨P,j,hj⟩ := coproduct (fun i : I ↦ F.obj (Discrete.mk i))
  let c : Cocone F := { pt := P, ι := Discrete.natTrans (fun i ↦ j i.as) }
  let e := Equiv.ofBijective _ hj
  let lift (s : Cocone (F ⋙ plain U)) (z : Σ i : I, points (F.obj (Discrete.mk i))) :=
    s.ι.app (Discrete.mk z.1) z.2
  apply colimits c
  refine { desc := fun s p ↦ lift s (e.symm p)
           fac := ?_
           uniq := ?_ }
  · intro s i
    funext x
    change lift s (e.symm (e ⟨i.as,x⟩)) = _
    rw [e.symm_apply_apply]
  · intro s w hw
    funext p
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective p
    rw [e.symm_apply_apply]
    exact congrFun (hw (Discrete.mk i)) x

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Extended755.E176
section


/-! # Complements and categorical quotients by finite groups. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

theorem split_mono {X Y : CoverOn U} (f : X ⟶ Y) [Mono f] :
    ∃ (Z : CoverOn U) (g : Z ⟶ Y), Nonempty (IsColimit (BinaryCofan.mk f g)) := by
  obtain ⟨Z,g,hg⟩ := complement f
  let e := Equiv.ofBijective _ hg
  let c := BinaryCofan.mk f g
  let lift (s : Cocone ((CategoryTheory.Limits.pair X Z) ⋙ plain U)) : points X ⊕ points Z → s.pt :=
    Sum.elim (s.ι.app (Discrete.mk WalkingPair.left)) (s.ι.app (Discrete.mk WalkingPair.right))
  refine ⟨Z,g,⟨reflectsColimits c ?_⟩⟩
  refine { desc := fun s p ↦ lift s (e.symm p)
           fac := ?_
           uniq := ?_ }
  · intro s j
    funext x
    rcases j with ⟨_ | _⟩
    · change lift s (e.symm (e (.inl x))) = _
      rw [e.symm_apply_apply]
      rfl
    · change lift s (e.symm (e (.inr x))) = _
      rw [e.symm_apply_apply]
      rfl
  · intro s w hw
    funext p
    obtain ⟨v,rfl⟩ := e.surjective p
    rw [e.symm_apply_apply]
    cases v with
    | inl x => exact congrFun (hw (Discrete.mk WalkingPair.left)) x
    | inr z => exact congrFun (hw (Discrete.mk WalkingPair.right)) z

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

variable {G : Type u} [Group G] (F : SingleObj G ⥤ CoverOn U)

def algebra_action : RightMaps U.R (F.obj (SingleObj.star G)).A G where
  act g := F.map (X:=SingleObj.star G) (Y:=SingleObj.star G) g
  unit := F.map_id (SingleObj.star G)
  comp a b := F.map_comp (X:=SingleObj.star G) (Y:=SingleObj.star G)
    (Z:=SingleObj.star G) b a

theorem orbit_cocone [Finite G] :
    ∃ c : Cocone F,
      Function.Surjective (onArrow (c.ι.app (SingleObj.star G))) ∧
      ∀ x y, onArrow (c.ι.app (SingleObj.star G)) x =
        onArrow (c.ι.app (SingleObj.star G)) y →
        ∃ g : SingleObj.star G ⟶ SingleObj.star G, onArrow (F.map g) x = y := by
  obtain ⟨Y,f,hf,he⟩ := quotient (X:=F.obj (SingleObj.star G)) (algebra_action F)
  have comm (g : SingleObj.star G ⟶ SingleObj.star G) : F.map g ≫ f = f := by
    symm
    apply faithful
    exact fun x ↦ (he _ _).mpr ⟨g,rfl⟩
  let c : Cocone F :=
    { pt := Y
      ι := { app := fun _ ↦ f
             naturality := by
               intro i j g
               exact (comm g).trans (Category.comp_id f).symm } }
  exact ⟨c,hf,fun x y h ↦ (he x y).mp h⟩

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open CategoryTheory CategoryTheory.Limits
open LinePaths.Diagonal
namespace GenericSets
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K : Type u} [Field K] {m : ℕ} {U : Base K m}

variable [NeZero m] [CharZero K]

theorem quotient_shape {G : Type u} [Group G] [Finite G] (F : SingleObj G ⥤ CoverOn U) :
    HasColimit F ∧ PreservesColimit F (plain U) := by
  obtain ⟨c,hs,hg⟩ := orbit_cocone F
  obtain ⟨r,hr⟩ := hs.hasRightInverse
  let u := SingleObj.star G
  let q := onArrow (c.ι.app u)
  have fac (s : Cocone (F ⋙ plain U)) (x : points (F.obj u)) :
      s.ι.app u (r (q x)) = s.ι.app u x := by
    obtain ⟨g,h⟩ := hg _ _ (hr (q x))
    have e : s.ι.app u (onArrow (F.map g) (r (q x))) = s.ι.app u (r (q x)) :=
      congrFun (s.w g) (r (q x))
    rw [h] at e
    exact e.symm
  apply colimits c
  refine { desc := fun s y ↦ s.ι.app u (r y)
           fac := fun s _ ↦ funext (fac s)
           uniq := ?_ }
  intro s w hw
  funext y
  obtain ⟨x,rfl⟩ := hs y
  exact (congrFun (hw u) x).trans (fac s x).symm

end GenericSets
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end
