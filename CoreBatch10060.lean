import CoreBatch10049
import CoreBatch10025
import CoreBatch10033


-- Positive.PointsOfTheIntegralCoverWithPrescribedMapOnConstants
section


/-! # A geometric point of the base change from two compatible homomorphisms -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L : Type u} [Field L] {m : ℕ} {U : Base L m}
    {R V : Type u} [CommRing R] [CommRing V] [Algebra R V] [Algebra R U.Ω]
    [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]
    {D : CoverOn U} [Algebra R D.A]
    (φ : D.A →ₐ[U.R] U.Ω) (hφ : ∀ a, φ (algebraMap R D.A a) = algebraMap R U.Ω a)
    (y : V →ₐ[R] U.Ω)
attribute [local instance] onTensor line_tower

def pairPoint (φ : D.A →ₐ[U.R] U.Ω)
    (hφ : ∀ a, φ (algebraMap R D.A a) = algebraMap R U.Ω a)
    (y : V →ₐ[R] U.Ω) : (fibre U).obj (onLine R V D) := by
  letI := φ.toRingHom.toAlgebra
  letI : IsScalarTower R D.A U.Ω := IsScalarTower.of_algebraMap_eq (fun a ↦ (hφ a).symm)
  letI : IsScalarTower U.R D.A U.Ω := IsScalarTower.of_algebraMap_eq
    (fun a ↦ (φ.commutes a).symm)
  exact ULift.up ((Algebra.TensorProduct.lift (Algebra.ofId D.A U.Ω) y
    (fun _ _ ↦ Commute.all _ _)).restrictScalars U.R)

theorem pair_tmul (a : D.A) (b : V) :
    (ULift.down (pairPoint φ hφ y)) (a ⊗ₜ[R] b) = φ a * y b := by
  letI := φ.toRingHom.toAlgebra
  letI : IsScalarTower R D.A U.Ω := IsScalarTower.of_algebraMap_eq (fun a ↦ (hφ a).symm)
  exact Algebra.TensorProduct.lift_tmul (Algebra.ofId D.A U.Ω) y
    (fun _ _ ↦ Commute.all _ _) a b

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.ReadingPointsAndDeckTransformationsOnTheIntegralTensorProduct
section


/-! # The two restrictions and the right translation of a geometric point -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L : Type u} [Field L] {m : ℕ} {U : Base L m}
    {R V : Type u} [CommRing R] [CommRing V] [Algebra R V] [Algebra R U.Ω]
    [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]
    {D : CoverOn U} [Algebra R D.A]
    (φ : D.A →ₐ[U.R] U.Ω) (hφ : ∀ a, φ (algebraMap R D.A a) = algebraMap R U.Ω a)
    (y : V →ₐ[R] U.Ω)
attribute [local instance] onTensor line_tower

theorem pair_constant :
    (fibre U).map (toConstant R V D) (pairPoint φ hφ y) = ULift.up φ := by
  apply ULift.ext
  apply AlgHom.ext
  intro a
  change (ULift.down (pairPoint φ hφ y)) (a ⊗ₜ[R] (1:V)) = φ a
  rw [pair_tmul,map_one,mul_one]

theorem pair_along (b : V) :
    (ULift.down (pairPoint φ hφ y)) (along R V D b) = y b := by
  change (ULift.down (pairPoint φ hφ y)) ((1:D.A) ⊗ₜ[R] b) = y b
  rw [pair_tmul,map_one,one_mul]

theorem pair_deck (r : V →ₐ[R] V) :
    (fibre U).map (deck R V D r) (pairPoint φ hφ y) = pairPoint φ hφ (y.comp r) := by
  apply ULift.ext
  apply AlgHom.ext
  intro z
  change D.A ⊗[R] V at z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    change (ULift.down (pairPoint φ hφ y))
      (Algebra.TensorProduct.map (AlgHom.id D.A D.A) r (a ⊗ₜ[R] b)) =
      (ULift.down (pairPoint φ hφ (y.comp r))) (a ⊗ₜ[R] b)
    rw [Algebra.TensorProduct.map_tmul,pair_tmul,pair_tmul]
    rfl

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.ProjectionOfAGeometricTupleCommutesWithChangeOfConstants
section


/-! # The effect of a coordinate projection on the fibre with fixed constants -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L : Type u} [Field L] {m : ℕ} {U : Base L m}
    {R V : Type u} [CommRing R] [CommRing V] [Algebra R V] [Algebra R U.Ω]
    [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]
    {D : CoverOn U} [Algebra R D.A]
    (φ : D.A →ₐ[U.R] U.Ω) (hφ : ∀ a, φ (algebraMap R D.A a) = algebraMap R U.Ω a)
    (y : V →ₐ[R] U.Ω)
attribute [local instance] onTensor line_tower
variable {A I : Type u} [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Flat R A] [Algebra.Etale R A]

def coordinateMap (D : CoverOn U) [Algebra R D.A] (f : V →ₐ[R] A) :
    onLine R A D ⟶ onLine R V D :=
  (Algebra.TensorProduct.map (AlgHom.id D.A D.A) f).restrictScalars U.R

theorem pair_coordinate (f : V →ₐ[R] A) (x : A →ₐ[R] U.Ω) :
    (fibre U).map (coordinateMap D f) (pairPoint φ hφ x) = pairPoint φ hφ (x.comp f) := by
  apply ULift.ext
  apply AlgHom.ext
  intro z
  change D.A ⊗[R] V at z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    change (ULift.down (pairPoint φ hφ x))
      (Algebra.TensorProduct.map (AlgHom.id D.A D.A) f (a ⊗ₜ[R] b)) =
      (ULift.down (pairPoint φ hφ (x.comp f))) (a ⊗ₜ[R] b)
    rw [Algebra.TensorProduct.map_tmul,pair_tmul,pair_tmul]
    rfl

omit [Algebra R U.Ω] in
theorem projected_tmul (f : V →ₐ[R] A) (x : (fibre U).obj (onLine R A D)) (a : D.A) (b : V) :
    ((ULift.down ((fibre U).map (coordinateMap D f) x)) (a ⊗ₜ[R] b)) =
    (ULift.down x) (a ⊗ₜ[R] f b) := by
  change (ULift.down x) (Algebra.TensorProduct.map (AlgHom.id D.A D.A) f (a ⊗ₜ[R] b)) = _
  rw [Algebra.TensorProduct.map_tmul]
  rfl

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.RecoveringTheSecondComponentOfAPointWithFixedConstants
section



/-! # Reading an integral point from its constant coordinates and right factor -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L : Type u} [Field L] {m : ℕ} {U : Base L m}
    {R V : Type u} [CommRing R] [CommRing V] [Algebra R V] [Algebra R U.Ω]
    [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]
    {D : CoverOn U} [Algebra R D.A]
    (φ : D.A →ₐ[U.R] U.Ω) (hφ : ∀ a, φ (algebraMap R D.A a) = algebraMap R U.Ω a)
    (y : V →ₐ[R] U.Ω)
attribute [local instance] onTensor line_tower
variable {A I : Type u} [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Flat R A] [Algebra.Etale R A]

theorem factor_point (x : (fibre U).obj (onLine R A D))
    (hx : ∀ a : D.A, ULift.down x (a ⊗ₜ[R] (1 : A)) = φ a)
    (hφ : ∀ a, φ (algebraMap R D.A a) = algebraMap R U.Ω a) :
    ∃ y : A →ₐ[R] U.Ω, x = pairPoint φ hφ y := by
  let b : A →+* U.Ω := (ULift.down x).toRingHom.comp (along R A D)
  have hb : ∀ r, b (algebraMap R A r) = algebraMap R U.Ω r := by
    intro r
    unfold b
    rw [RingHom.comp_apply,along_base]
    exact (hx _).trans (hφ r)
  let y : A →ₐ[R] U.Ω := ⟨b,hb⟩
  refine ⟨y,?_⟩
  apply ULift.ext
  apply AlgHom.ext
  intro z
  change D.A ⊗[R] A at z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a c =>
    change ULift.down x (a ⊗ₜ[R] c) = ULift.down (pairPoint φ hφ y) (a ⊗ₜ[R] c)
    rw [pair_tmul,← hx]
    change ULift.down x (a ⊗ₜ[R] c) =
      ULift.down x (a ⊗ₜ[R] (1:A)) * ULift.down x ((1:D.A) ⊗ₜ[R] c)
    rw [← map_mul]
    have ht : a ⊗ₜ[R] c = (a ⊗ₜ[R] (1:A)) * ((1:D.A) ⊗ₜ[R] c) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    exact congrArg (fun z : D.A ⊗[R] A ↦ ULift.down x z) ht

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.DistinguishingAProjectedTupleWithTheChosenConstantEmbedding
section


/-! # The coordinate projections detect the entire point -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L : Type u} [Field L] {m : ℕ} {U : Base L m}
    {R V : Type u} [CommRing R] [CommRing V] [Algebra R V] [Algebra R U.Ω]
    [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]
    {D : CoverOn U} [Algebra R D.A]
    (φ : D.A →ₐ[U.R] U.Ω) (hφ : ∀ a, φ (algebraMap R D.A a) = algebraMap R U.Ω a)
    (y : V →ₐ[R] U.Ω)
attribute [local instance] onTensor line_tower
variable {A I : Type u} [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Flat R A] [Algebra.Etale R A]

theorem projections [Nonempty I] (f : I → (V →ₐ[R] A))
    (hf : ∀ x y : A →ₐ[R] U.Ω, (∀ i, x.comp (f i) = y.comp (f i)) → x = y)
    (x : (fibre U).obj (onLine R A D)) (y : A →ₐ[R] U.Ω)
    (he : ∀ i, (fibre U).map (coordinateMap D (f i)) x = pairPoint φ hφ (y.comp (f i))) :
    x = pairPoint φ hφ y := by
  have hx : ∀ a : D.A, ULift.down x (a ⊗ₜ[R] (1:A)) = φ a := by
    intro a
    let i := Classical.arbitrary I
    have h := projected_tmul (f i) x a 1
    rw [he,pair_tmul,map_one,map_one,mul_one] at h
    exact h.symm
  obtain ⟨z,rfl⟩ := factor_point φ x hx hφ
  have h : z = y := by
    apply hf
    intro i
    have hh := he i
    rw [pair_coordinate] at hh
    exact AlgHom.ext fun b ↦ (pair_along φ hφ (z.comp (f i)) b).symm.trans
      (by rw [hh,pair_along])
  rw [h]

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.EquivarianceOfTheWholeTupleFromItsProjections
section


/-! # Naturality of the fibre action in each coordinate -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L : Type u} [Field L] {m : ℕ} {U : Base L m}
    {R V : Type u} [CommRing R] [CommRing V] [Algebra R V] [Algebra R U.Ω]
    [Module.Finite R V] [Module.Flat R V] [Algebra.Etale R V]
    {D : CoverOn U} [Algebra R D.A]
    (φ : D.A →ₐ[U.R] U.Ω) (hφ : ∀ a, φ (algebraMap R D.A a) = algebraMap R U.Ω a)
    (y : V →ₐ[R] U.Ω)
attribute [local instance] onTensor line_tower
variable {A I : Type u} [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Flat R A] [Algebra.Etale R A]

theorem transported [Nonempty I] (f : I → (V →ₐ[R] A))
    (hf : ∀ x y : A →ₐ[R] U.Ω, (∀ i, x.comp (f i) = y.comp (f i)) → x = y)
    (γ : Aut (fibre U)) (x y : A →ₐ[R] U.Ω)
    (he : ∀ i, γ • pairPoint φ hφ (x.comp (f i)) = pairPoint φ hφ (y.comp (f i))) :
    γ • pairPoint φ hφ x = pairPoint φ hφ y := by
  apply projections φ hφ f hf
  intro i
  have e := FunctorToFintypeCat.naturality _ _ γ.hom
    (coordinateMap D (f i)) (pairPoint φ hφ x)
  rw [pair_coordinate] at e
  exact e.symm.trans (he i)

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.FixingTheCMConstantsThroughTheIntegralGeometricPoint
section


/-! # An automorphism over the integral line fixes the chosen copy of the constant field -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}

variable {σ : U.Ω ≃+* U.Ω}
def fixes (U : Base L m) (Q : FieldView L N) (p : ℕ) [NeZero p] (σ : U.Ω ≃+* U.Ω) : Prop :=
  ∀ a, σ (atBase U Q p a) = atBase U Q p a

theorem fixes.constant (h : fixes U Q p σ) (a : N) :
    σ (U.embed (Q.subfield a)) = U.embed (Q.subfield a) := by
  letI := NumberField.of_module_finite L N
  letI := PlaceRing.fraction_ok N
  let f := U.embed.comp Q.subfield.toRingHom
  have he : σ.toRingHom.comp f = f := by
    apply IsFractionRing.ringHom_ext (A:=OK N)
    intro b
    change σ (U.embed (Q.subfield b.val)) = U.embed (Q.subfield b.val)
    rw [← base_constant (Q:=Q) (p:=p),h _]
  exact DFunLike.congr_fun he a

theorem fixes.line (h : fixes U Q p σ) (b : U.R) :
    σ (algebraMap U.R U.Ω b) = algebraMap U.R U.Ω b := by
  have he : σ.toRingHom.comp (algebraMap U.R U.Ω) = algebraMap U.R U.Ω := by
    apply IsLocalization.ringHom_ext (Submonoid.powers ((X : L[X])^m-1))
    apply Polynomial.ringHom_ext
    · intro a
      change σ (polynomial U (C a)) = polynomial U (C a)
      rw [← agrees_base,← Q.subfield.commutes,h.constant]
    · change σ (coord U) = coord U
      rw [← base_coordinate (Q:=Q) (p:=p),h _]
  exact DFunLike.congr_fun he b

def fixes.over (h : fixes U Q p σ) : U.Ω ≃ₐ[U.R] U.Ω :=
  { σ with commutes' := h.line }

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.FunctionFieldAutomorphismsActOnEveryGeometricFibre
section



/-! # Postcomposition realizes geometric point automorphisms in the fibre functor -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}

def post (s : U.Ω ≃ₐ[U.R] U.Ω) (D : CoverOn U) :
    Equiv.Perm ((fibre U).obj D) where
  toFun f := ULift.up (s.toAlgHom.comp (ULift.down f))
  invFun f := ULift.up (s.symm.toAlgHom.comp (ULift.down f))
  left_inv f := by
    apply ULift.ext
    exact AlgHom.ext fun x ↦ s.symm_apply_apply _
  right_inv f := by
    apply ULift.ext
    exact AlgHom.ext fun x ↦ s.apply_symm_apply _

def fibreAuto (s : U.Ω ≃ₐ[U.R] U.Ω) : Aut (fibre U) :=
  NatIso.ofComponents (fun C ↦ FintypeCat.equivEquivIso (post s C))
    (by intro B D f; rfl)

variable {σ : U.Ω ≃+* U.Ω}

theorem fixes.proj (h : fixes U Q p σ) (a : N) :
    actOn (projection U (fibreAuto h.over)) (Q.subfield a) = Q.subfield a := by
  rw [projection_on]
  apply U.embed.injective
  have e := chart_action (fibreAuto h.over) Q.subfield
  have v := congrArg (fun y : ULift.{u+1} ((GeometricPoint.constant U N).A →ₐ[U.R] U.Ω) ↦
    y.down ((1:U.R) ⊗ₜ[L] a)) e
  change common U (onField (fibreAuto h.over) Q.subfield) ((1:U.R) ⊗ₜ[L] a) =
    σ (common U Q.subfield ((1:U.R) ⊗ₜ[L] a)) at v
  exact (common_apply (U:=U) (onField (fibreAuto h.over) Q.subfield) a).symm.trans
    (v.trans ((congrArg σ (common_apply (U:=U) Q.subfield a)).trans (h.constant a)))

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.RightTranslationsOnAnIntegralModelOfARegularGenericFibre
section



/-! # Geometric regularity determines the integral translations -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}

open Pullback.Geometric

theorem descend (U : Base L m) (Q : FieldView L N) (p : ℕ) [NeZero p]
    {V G : Type u} [CommRing V] [Group G] [Finite G] [Algebra (OpenLine.Base (OK N) m p) V]
    [Module.Finite (OpenLine.Base (OK N) m p) V] [Module.Flat (OpenLine.Base (OK N) m p) V]
    [Algebra.Etale (OpenLine.Base (OK N) m p) V] :
    letI := (atBase U Q p).toAlgebra
    ∀ (e : G ≃ (V →ₐ[OpenLine.Base (OK N) m p] U.Ω)), leftAction e →
      ∃ (r : G →* (V →ₐ[OpenLine.Base (OK N) m p] V)) (_ : Pullback.Regular r),
        ∀ i g, (e i).comp (r g) = e (i*g) := by
  let B := OpenLine.Base (OK N) m p
  letI := (atBase U Q p).toAlgebra
  letI := NumberField.of_module_finite L N
  letI := base_normal N m p
  letI : IsDomain B := (faithful U Q p).isDomain _
  letI : FaithfulSMul B U.Ω := (faithfulSMul_iff_algebraMap_injective B U.Ω).mpr (faithful U Q p)
  letI := algebraic U Q p
  intro e h
  obtain ⟨a,t,w⟩ := Orbits.fraction (R:=B) (Ω:=U.Ω)
  letI : CharZero U.Ω := (RingHom.charZero_iff (ϕ:=U.embed)
    U.embed.injective).mp inferInstance
  letI : CharZero (FractionRing B) := (RingHom.charZero_iff
    (algebraMap (FractionRing B) U.Ω).injective).mpr inferInstance
  letI := IsAlgClosure.isGalois (FractionRing B) U.Ω
  exact descent e (FractionRing B) h

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end
