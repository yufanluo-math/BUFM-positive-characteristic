import Lean
import Verify
import AnalyticMeridians


-- ComplexPointCovers
section





/-! # Actual complex spectra and descent of components to a finite constant extension -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

theorem descends {R A F : Type u} [CommRing R] [CommRing A] [Field F] [IsAlgClosed F]
    [Algebra R F] [Algebra R A] [Module.Finite R A]
    {L : Type v} [Field L] (j : F →+* L) (f : A →+* L)
    (h : ∀ r : R, f (algebraMap R A r) = j (algebraMap R F r)) :
    ∃ x : A →ₐ[R] F, ∀ a, j (x a) = f a := by
  letI := j.toAlgebra
  letI : Algebra R L := Algebra.compHom L (algebraMap R F)
  letI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq' rfl
  let φ : A →ₐ[R] L := ⟨f,h⟩
  let C := integralClosure F L
  haveI : Algebra.IsIntegral F C := ⟨fun a ↦ integralClosure.isIntegral a⟩
  have he (a : A) : ∃ b, j b = f a := by
    have hi : IsIntegral F (φ a) :=
      (IsIntegral.map φ (Algebra.IsIntegral.isIntegral (R:=R) a)).tower_top
    obtain ⟨b,hb⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k:=F) (K:=C)).2 ⟨φ a,hi⟩
    exact ⟨b,congrArg Subtype.val hb⟩
  choose u hu using he
  exact ⟨{
    toFun := u
    map_zero' := j.injective (by rw [hu,map_zero,map_zero])
    map_one' := j.injective (by rw [hu,map_one,map_one])
    map_add' := fun _ _ ↦ j.injective (by rw [hu,map_add,map_add,hu,hu])
    map_mul' := fun _ _ ↦ j.injective (by rw [hu,map_mul,map_mul,hu,hu])
    commutes' := fun r ↦ j.injective ((hu _).trans (h r)) },hu⟩

end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

structure Point (b : K →+* ℂ) (B : CoverOn U) where
  value : B.A →+* ℂ
  over : ∀ a : K, value (algebraMap K B.A a) = b a

variable {b : K →+* ℂ}

omit [NeZero m] [NumberField K] in
theorem Point.ext {x y : Point b B} (e : ∀ t, x.value t = y.value t) : x = y := by
  have eq := RingHom.ext e
  cases x; cases y; cases eq
  rfl

instance : TopologicalSpace (Point b B) :=
  TopologicalSpace.induced (fun x ↦ (x.value : B.A → ℂ)) inferInstance

omit [NeZero m] [NumberField K] in
theorem Point.at_element (a : B.A) : Continuous (fun x : Point b B ↦ x.value a) :=
  (continuous_apply a).comp (continuous_induced_dom (f:=fun x : Point b B ↦
    (x.value : B.A → ℂ)))

open Polynomial
def parameter (U : Base K m) := algebraMap K[X] U.R X

def Point.coord (x : Point b B) := x.value (algebraMap U.R B.A (parameter U))

omit [NeZero m] [NumberField K] in
theorem Point.away (x : Point b B) : x.coord ^ m ≠ 1 := by
  have h := IsLocalization.map_units U.R
    (⟨(X : K[X])^m-1,Submonoid.mem_powers _⟩ :
      Submonoid.powers ((X : K[X])^m-1))
  have hh := ((IsUnit.map (algebraMap U.R B.A) h).map x.value).ne_zero
  change x.value (algebraMap U.R B.A (algebraMap K[X] U.R ((X : K[X])^m-1))) ≠ 0 at hh
  rw [map_sub,map_pow,map_one,map_sub,map_pow,map_one,map_sub,map_pow,map_one] at hh
  exact sub_ne_zero.mp hh

def Point.project {ζ : RootIndex.{u} m → ℂ} (e : ∀ i, ζ i ^ m = 1)
    (x : Point b B) : ↥((Set.range ζ)ᶜ) :=
  ⟨x.coord,fun ⟨i,hi⟩ ↦ x.away (hi ▸ e i)⟩

end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

open Polynomial
def ground {U : Base K m} (j : U.Ω →+* ℂ) : K →+* ℂ :=
  (j.comp (algebraMap U.R U.Ω)).comp (algebraMap K U.R)

def location {U : Base K m} (j : U.Ω →+* ℂ) : ℂ := j (algebraMap U.R U.Ω (parameter U))

variable (j : U.Ω →+* ℂ) {ζ : RootIndex.{u} m → ℂ} (e : ∀ i, ζ i ^ m = 1)

def specialize (x : (fibre U).obj B) : Point (ground (U:=U) j) B where
  value := j.comp x.down.toRingHom
  over a := by
    change j (x.down (algebraMap U.R B.A (algebraMap K U.R a))) = _
    rw [AlgHom.commutes]
    rfl

omit [NumberField K] [NeZero m] in
theorem specialize_coord (x : (fibre U).obj B) :
    (specialize j x).coord = location (U:=U) j := by
  change j (x.down (algebraMap U.R B.A (parameter U))) = _
  rw [AlgHom.commutes]
  rfl

omit [NumberField K] [NeZero m] in
theorem on_ground {x : Point (ground (U:=U) j) B}
    (h : x.coord = location (U:=U) j) (r : U.R) :
    x.value (algebraMap U.R B.A r) = j (algebraMap U.R U.Ω r) := by
  have eq : x.value.comp (algebraMap U.R B.A) = j.comp (algebraMap U.R U.Ω) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers ((X : K[X])^m - 1))
    apply Polynomial.ringHom_ext
    · intro a
      have t : algebraMap K[X] U.R (C a) = algebraMap K U.R a :=
        (IsScalarTower.algebraMap_apply K K[X] U.R a).symm
      simp only [RingHom.comp_apply,t]
      exact x.over a
    · exact h
  exact DFunLike.congr_fun eq r

def labels (j : U.Ω →+* ℂ) (e : ∀ i, ζ i ^ m = 1) (B : CoverOn U) :
    (fibre U).obj B ≃ Cuts.Fibre (Point.project (B:=B) (b:=ground (U:=U) j) e)
      (location (U:=U) j) :=
  Equiv.ofBijective (fun x ↦ ⟨specialize j x,specialize_coord j x⟩) (by
    constructor
    · intro x y he
      apply ULift.ext
      apply AlgHom.ext
      intro z
      exact j.injective (congrArg (fun r ↦ r.val.value z) he)
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := descends j x.value (on_ground (x:=x) j hx)
      exact ⟨ULift.up y,Subtype.ext (Point.ext hy)⟩)

end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

open Polynomial
variable (j : U.Ω →+* ℂ) (i : E →ₐ[K] AlgebraicClosure K)
    {ζ : RootIndex.{u} m → ℂ}

omit [NumberField K] [NeZero m] [FiniteDimensional K E] in
theorem restrict (a : K) : j (U.embed (i (algebraMap K E a))) = ground (U:=U) j a := by
  rw [i.commutes,agrees_base]
  change j (algebraMap U.R U.Ω (algebraMap K[X] U.R (algebraMap K K[X] a))) = _
  rw [← IsScalarTower.algebraMap_apply K K[X] U.R]
  rfl

def evaluate (x : Point (ground (U:=U) j) B) : B.A ⊗[K] E →+* ℂ := by
  letI := (ground (U:=U) j).toAlgebra
  let f : B.A →ₐ[K] ℂ := ⟨x.value,x.over⟩
  let g : E →ₐ[K] ℂ := ⟨j.comp (U.embed.comp i.toRingHom),restrict j i⟩
  exact (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _).toRingHom

omit [NumberField K] [NeZero m] [FiniteDimensional K E] in
theorem eval_tmul (x : Point (ground (U:=U) j) B) (a : B.A) (z : E) :
    evaluate j i x (a ⊗ₜ[K] z) = x.value a * j (U.embed (i z)) := rfl

omit [NumberField K] [NeZero m] [FiniteDimensional K E] in
theorem eval_cont (e : B.A ⊗[K] E) :
    Continuous (fun x : Point (ground (U:=U) j) B ↦ evaluate j i x e) := by
  induction e using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact continuous_const
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | tmul a t => exact (Point.at_element a).mul continuous_const

def cancel (B : CoverOn U) (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E] :
    (productCover B (constant U E)).A ≃ₐ[U.R] B.A ⊗[K] E :=
  Algebra.TensorProduct.cancelBaseChange K U.R U.R B.A E

omit [NeZero m] in
theorem on_product (x : (fibre U).obj B) (e : B.A ⊗[K] E) :
    j ((paired x (chart U E i)).down ((cancel B E).symm e)) =
      evaluate j i (specialize j x) e := by
  induction e using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a t =>
    change j (x.down a * common U i (1 ⊗ₜ[K] t)) = _
    rw [map_mul,eval_tmul]
    exact congrArg (fun c ↦ j (x.down a) * j c) (common_apply (U:=U) i t)

omit [NumberField K] [NeZero m] [FiniteDimensional K E] in
theorem clopen_eval {e : B.A ⊗[K] E} (he : IsIdempotentElem e) :
    IsClopen {x : Point (ground (U:=U) j) B | evaluate j i x e = 1} := by
  constructor
  · exact isClosed_eq (eval_cont j i e) continuous_const
  · have eq : {x : Point (ground (U:=U) j) B | evaluate j i x e = 1} =
        {x | evaluate j i x e ≠ 0} := by
      ext x
      exact ⟨fun h ↦ ne_zero_of_eq_one h,fun h ↦
        (IsIdempotentElem.iff_eq_zero_or_one.mp (he.map (evaluate j i x))).resolve_left h⟩
    rw [eq]
    exact isOpen_ne_fun (eval_cont j i e) continuous_const

end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v w
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
namespace Descent
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {F : Type u} [Field F] [Algebra K F]
    {L : Type v} [CommRing L] [Algebra K L]
    {D : Type w} [CommRing D] [Algebra K D]

def change (f : D →ₐ[K] L) : A ⊗[K] D →ₐ[K] A ⊗[K] L :=
  Algebra.TensorProduct.map (AlgHom.id K A) f

theorem change_inj (f : D →ₐ[K] L) (hf : Function.Injective f) :
    Function.Injective (change (A:=A) f) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M:=A) f.toLinearMap hf

theorem support (e : A ⊗[K] L) :
    ∃ T : Finset L, ∀ (B : Type v) [CommRing B] [Algebra K B] (f : B →ₐ[K] L),
      (∀ z ∈ T, z ∈ Set.range f) → ∃ d : A ⊗[K] B, change f d = e := by
  induction e using TensorProduct.induction_on with
  | zero => exact ⟨∅,fun B _ _ f _ ↦ ⟨0,map_zero _⟩⟩
  | tmul a b =>
    refine ⟨{b},?_⟩
    intro B _ _ f h
    obtain ⟨z,hz⟩ := h b (Finset.mem_singleton_self _)
    exact ⟨a ⊗ₜ[K] z,congrArg (fun t ↦ a ⊗ₜ[K] t) hz⟩
  | add e d he hd =>
    obtain ⟨T,hT⟩ := he
    obtain ⟨S,hS⟩ := hd
    refine ⟨T ∪ S,?_⟩
    intro B _ _ f h
    obtain ⟨e',he'⟩ := hT B f fun z hz ↦ h z (Finset.mem_union_left _ hz)
    obtain ⟨d',hd'⟩ := hS B f fun z hz ↦ h z (Finset.mem_union_right _ hz)
    exact ⟨e'+d',by rw [map_add,he',hd']⟩

def value (x : A →ₐ[K] L) : A ⊗[K] L →ₐ[K] L :=
  Algebra.TensorProduct.lift x (AlgHom.id K L) fun _ _ ↦ Commute.all _ _

theorem commute (x : A →ₐ[K] D) (f : D →ₐ[K] L) (e : A ⊗[K] D) :
    value (f.comp x) (change f e) = f (value x e) := by
  induction e using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add e d he hd => rw [map_add,map_add,map_add,map_add,he,hd]
  | tmul a b => exact (map_mul f (x a) b).symm

variable [Algebra F D] [Algebra F L] [IsScalarTower K F D] [IsScalarTower K F L]

theorem preserve [IsDomain D] (φ : D →ₐ[F] F) (ι : D →ₐ[F] L)
    (x : A →ₐ[K] F) {e : A ⊗[K] D} (he : IsIdempotentElem e) :
    algebraMap F L (value x (change (φ.restrictScalars K) e)) =
      value ((IsScalarTower.toAlgHom K F L).comp x) (change (ι.restrictScalars K) e) := by
  let y := (IsScalarTower.toAlgHom K F D).comp x
  have hφ : (φ.restrictScalars K).comp y = x := AlgHom.ext fun a ↦ φ.commutes (x a)
  have hι : (ι.restrictScalars K).comp y = (IsScalarTower.toAlgHom K F L).comp x :=
    AlgHom.ext fun a ↦ ι.commutes (x a)
  have hp := commute y (φ.restrictScalars K) e
  have hi := commute y (ι.restrictScalars K) e
  rw [hφ] at hp
  rw [hι] at hi
  rw [hp,hi]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map (value y)) with h|h
  · rw [h,map_zero,map_zero,map_zero]
  · rw [h,map_one,map_one,map_one]

theorem retract [IsAlgClosed F] [IsDomain L] {e : A ⊗[K] L}
    (he : IsIdempotentElem e) :
    ∃ c : A ⊗[K] F, IsIdempotentElem c ∧ ∀ x : A →ₐ[K] F,
      algebraMap F L (value x c) = value ((IsScalarTower.toAlgHom K F L).comp x) e := by
  obtain ⟨T,hT⟩ := support e
  let B := Algebra.adjoin F (T : Set L)
  haveI : Algebra.FiniteType F B := B.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset T)
  obtain ⟨φ⟩ := BUFM.Periods.LocalComparison.PeriodEquation.Specialization.at_closed_point (F:=F) (R:=B)
  obtain ⟨w,hw⟩ := hT B (B.val.restrictScalars K) (fun z hz ↦ ⟨⟨z,Algebra.subset_adjoin hz⟩,rfl⟩)
  have h : IsIdempotentElem w := by
    apply change_inj (B.val.restrictScalars K) (fun _ _ e ↦ Subtype.ext e)
    rw [map_mul,hw,he.eq]
  exact ⟨change (φ.restrictScalars K) w,h.map _,fun x ↦ by
    rw [← hw]
    exact preserve φ B.val x h⟩

end Descent
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v w
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
namespace Descent
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {F : Type u} [Field F] [Algebra K F]
    {L : Type v} [CommRing L] [Algebra K L]
    {D : Type w} [CommRing D] [Algebra K D]

theorem finite_coefficients [Algebra.IsAlgebraic K F] {e : A ⊗[K] F}
    (he : IsIdempotentElem e) :
    ∃ (E : IntermediateField K F) (_ : FiniteDimensional K E)
      (d : A ⊗[K] E), IsIdempotentElem d ∧ change E.val d = e := by
  obtain ⟨T,hT⟩ := support e
  let E := IntermediateField.adjoin K (T : Set F)
  haveI : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic (R:=K) x).isIntegral
  obtain ⟨d,hd⟩ := hT E E.val fun x hx ↦ ⟨⟨x,IntermediateField.subset_adjoin K _ hx⟩,rfl⟩
  refine ⟨E,inferInstance,d,?_,hd⟩
  apply change_inj E.val (fun _ _ e ↦ Subtype.ext e)
  rw [map_mul,hd,he.eq]

end Descent
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

open Polynomial
variable (j : U.Ω →+* ℂ) (i : E →ₐ[K] AlgebraicClosure K)
    {ζ : RootIndex.{u} m → ℂ}

theorem same_value {B : CoverOn (chosen K m)} (j : (chosen K m).Ω →+* ℂ)
    {x y : (fibre (chosen K m)).obj B} (h : SameComponent x y)
    {d : B.A ⊗[K] E} (hd : IsIdempotentElem d) :
    evaluate j i (specialize j y) d = evaluate j i (specialize j x) d := by
  rw [← on_product,← on_product]
  exact congrArg j (h E i _ (hd.map (cancel B E).symm))

theorem same_component_of_values {B : CoverOn (chosen K m)} (j : (chosen K m).Ω →+* ℂ)
    {x y : (fibre (chosen K m)).obj B}
    (h : ∀ (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E]
      (i : E →ₐ[K] AlgebraicClosure K) (d : B.A ⊗[K] E), IsIdempotentElem d →
      evaluate j i (specialize j y) d = evaluate j i (specialize j x) d) :
    SameComponent x y := by
  intro E _ _ _ i e he
  have a := h E i _ (he.map (cancel B E))
  rw [← on_product,← on_product,AlgEquiv.symm_apply_apply] at a
  exact j.injective a

end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

open Polynomial
variable (j : U.Ω →+* ℂ) (i : E →ₐ[K] AlgebraicClosure K)
    {ζ : RootIndex.{u} m → ℂ}

omit [NumberField K] in
theorem at_zero (x : Point (ground (U:=U) j) B) (hx : x.coord = 0) :
    ∃ y : B.A →ₐ[K] AlgebraicClosure K, ∀ a, j (U.embed (y a)) = x.value a := by
  let u := U.evaluate (initial K m)
  letI := u.toRingHom.toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq (R:=K) (S:=U.R) (A:=AlgebraicClosure K)
    fun c ↦ (u.commutes c).symm
  have e : x.value.comp (algebraMap U.R B.A) =
      (j.comp U.embed).comp u.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers ((X : K[X])^m - 1))
    apply Polynomial.ringHom_ext
    · intro a
      have t : algebraMap K[X] U.R (C a) = algebraMap K U.R a :=
        (IsScalarTower.algebraMap_apply K K[X] U.R a).symm
      simp only [RingHom.comp_apply,t,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,AlgHom.commutes]
      exact (x.over a).trans (restrict (U:=U) j (AlgHom.id K (AlgebraicClosure K)) a).symm
    · change x.coord = j (U.embed (U.evaluate (initial K m) (algebraMap K[X] U.R X)))
      rw [hx,evaluate_X,map_zero,map_zero,map_zero]
  obtain ⟨y,hy⟩ := descends (R:=U.R) (j.comp U.embed) x.value
    (fun r ↦ DFunLike.congr_fun e r)
  exact ⟨y.restrictScalars K,hy⟩

omit [NumberField K] [NeZero m] [FiniteDimensional K E] in
theorem constant_eval {e : B.A ⊗[K] E} (he : IsIdempotentElem e)
    {C : Set (Point (ground (U:=U) j) B)} (hc : IsPreconnected C)
    {x y : Point (ground (U:=U) j) B} (hx : x ∈ C) (hy : y ∈ C) :
    evaluate j i y e = evaluate j i x e := by
  have h := clopen_eval j i he
  have e₀ : evaluate j i x e = 1 ↔ evaluate j i y e = 1 :=
    ⟨fun he ↦ hc.subset_isClopen h ⟨x,hx,he⟩ hy,fun he ↦ hc.subset_isClopen h ⟨y,hy,he⟩ hx⟩
  by_cases hx' : evaluate j i x e = 1
  · exact (e₀.mp hx').trans hx'.symm
  exact ((IsIdempotentElem.iff_eq_zero_or_one.mp (he.map (evaluate j i y))).resolve_right
    (mt e₀.mpr hx')).trans
      ((IsIdempotentElem.iff_eq_zero_or_one.mp (he.map (evaluate j i x))).resolve_right hx').symm

def Point.asHom {b : K →+* ℂ} (x : Point b B) :
    letI := b.toAlgebra
    B.A →ₐ[K] ℂ :=
  letI := b.toAlgebra
  ⟨x.value,x.over⟩

/-- Analytic clopen subsets of the complex points come from idempotents
after scalar extension to the complex numbers. -/
def Algebraizes (b : K →+* ℂ) (B : CoverOn U) : Prop :=
  letI := b.toAlgebra
  ∀ T : Set (Point b B), IsClopen T → ∃ e : B.A ⊗[K] ℂ, IsIdempotentElem e ∧
    ∀ x, x ∈ T ↔ Descent.value x.asHom e = 1

omit [NumberField K] [NeZero m] [FiniteDimensional K E] in
theorem value_at {x : Point (ground (U:=U) j) B} {y : B.A →ₐ[K] AlgebraicClosure K}
    (hy : ∀ a, j (U.embed (y a)) = x.value a) (d : B.A ⊗[K] E) :
    j (U.embed (Descent.value y (Descent.change i d))) = evaluate j i x d := by
  induction d using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    change j (U.embed (y a * i b)) = _
    rw [map_mul,map_mul,hy,eval_tmul]

omit [NumberField K] in
theorem algebraic_on_zero (ha : Algebraizes (ground (U:=U) j) B)
    {T : Set (Point (ground (U:=U) j) B)} (ht : IsClopen T) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E)
      (d : B.A ⊗[K] E), IsIdempotentElem d ∧
      ∀ x : Point (ground (U:=U) j) B, x.coord = 0 → (x ∈ T ↔ evaluate j E.val x d = 1) := by
  letI := (ground (U:=U) j).toAlgebra
  letI := (j.comp U.embed).toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) ℂ := IsScalarTower.of_algebraMap_eq
    fun a ↦ (restrict (U:=U) j (AlgHom.id K (AlgebraicClosure K)) a).symm
  obtain ⟨e,he,hT⟩ := ha T ht
  obtain ⟨c,hc,hC⟩ := Descent.retract (F:=AlgebraicClosure K) he
  obtain ⟨E,_,d,hd,hD⟩ := Descent.finite_coefficients hc
  refine ⟨E,inferInstance,d,hd,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := at_zero j x hx
  have heq : (IsScalarTower.toAlgHom K (AlgebraicClosure K) ℂ).comp y = x.asHom :=
    AlgHom.ext hy
  have e₁ := hC y
  rw [heq,← hD] at e₁
  rw [hT,← e₁]
  exact iff_of_eq (congrArg (fun v : ℂ ↦ v = 1) (value_at j E.val hy d))

theorem component_clopen {Y : Type u} [TopologicalSpace Y] {S : Set ℂ}
    {p : Y → S} (hp : IsCoveringMap p) {I : Type v} (D : Cuts S I) (x : Y) :
    IsClopen (connectedComponent x) := by
  refine ⟨isClosed_connectedComponent,isOpen_iff_forall_mem_open.mpr ?_⟩
  intro y hy
  obtain ⟨A,hA,h⟩ : ∃ A, Patch S A ∧ (p y).val ∈ A := by
    rcases D.cover _ (p y).prop with h|⟨i,h⟩
    · exact ⟨_,D.main,h⟩
    · exact ⟨_,D.side i,h⟩
  obtain ⟨s,hs⟩ := hA.through hp h
  haveI := hA.simply
  refine ⟨Set.range s.f,?_,s.open_range hp D.opened hA.opened,_,hs⟩
  rw [connectedComponent_eq hy]
  exact (isPreconnected_range s.f.continuous).subset_connectedComponent ⟨_,hs⟩

end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

open Polynomial
variable (j : U.Ω →+* ℂ) (i : E →ₐ[K] AlgebraicClosure K)
    {ζ : RootIndex.{u} m → ℂ}

/-- The coordinates specify an embedding of the geometric generic field
and the labelling of the roots. The last two fields are ordinary comparison
statements for complex points of finite étale covers. -/
structure Comparison (K : Type u) [Field K] [NumberField K] (m : ℕ) [NeZero m] where
  ζ : RootIndex.{u} m → ℂ
  separated : Radial.Points ζ
  roots : ∀ i, ζ i ^ m = 1
  j : (chosen K m).Ω →+* ℂ
  slit : location (U:=chosen K m) j ∈ Radial.slit ζ
  covers : ∀ B : CoverOn (chosen K m),
    IsCoveringMap (Point.project (B:=B) (b:=ground (U:=chosen K m) j) roots)
  clopen : ∀ B : CoverOn (chosen K m), Algebraizes (ground (U:=chosen K m) j) B

namespace Comparison
variable (H : Comparison K m) {B : CoverOn (chosen K m)}

abbrev b := ground (U:=chosen K m) H.j

def sections (B : CoverOn (chosen K m)) :
    (fibre (chosen K m)).obj B ≃
      Sheet (Point.project (B:=B) (b:=H.b) H.roots) (Radial.slit H.ζ) :=
  (labels H.j H.roots B).trans
    (Cuts.evaluate (H.covers B) H.separated.cuts.main H.slit).symm

def origin (B : CoverOn (chosen K m)) :
    (fibre (chosen K m)).obj B ≃ Cuts.Fibre (Point.project (B:=B) (b:=H.b) H.roots) 0 :=
  (H.sections B).trans (Cuts.evaluate (H.covers B) H.separated.cuts.main H.separated.cuts.base)

theorem section_generic (x : (fibre (chosen K m)).obj B) :
    (H.sections B x).f ⟨_,H.slit⟩ = specialize H.j x :=
  congrArg Subtype.val ((Cuts.evaluate (H.covers B) H.separated.cuts.main H.slit).apply_symm_apply
    (labels H.j H.roots B x))

theorem section_zero (x : (fibre (chosen K m)).obj B) :
    (H.sections B x).f ⟨0,H.separated.cuts.base⟩ = (H.origin B x).val := rfl

omit [FiniteDimensional K E] in
theorem constancy (x : (fibre (chosen K m)).obj B)
    (i : E →ₐ[K] AlgebraicClosure K) {d : B.A ⊗[K] E} (hd : IsIdempotentElem d) :
    evaluate H.j i (H.origin B x).val d = evaluate H.j i (specialize H.j x) d := by
  haveI : SimplyConnectedSpace (Radial.slit H.ζ) := H.separated.cuts.main.simply
  exact constant_eval H.j i hd (isPreconnected_range (H.sections B x).f.continuous)
    ⟨_,H.section_generic x⟩ ⟨_,H.section_zero x⟩

end Comparison

end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

namespace Comparison
variable (H : Comparison K m) {B D : CoverOn (chosen K m)}

theorem components (x y : (fibre (chosen K m)).obj B) :
    SameComponent x y ↔ ∃ C : Set (Point H.b B), IsPreconnected C ∧
      (H.origin B x).val ∈ C ∧ (H.origin B y).val ∈ C := by
  constructor
  · intro h
    let C := connectedComponent (H.origin B x).val
    have hc : IsClopen C :=
      component_clopen (H.covers B) H.separated.cuts (H.origin B x).val
    obtain ⟨E,_,d,hd,he⟩ := algebraic_on_zero H.j (H.clopen B) hc
    refine ⟨C,isPreconnected_connectedComponent,mem_connectedComponent,?_⟩
    have ht := (he (H.origin B x).val (H.origin B x).prop).mp mem_connectedComponent
    exact (he (H.origin B y).val (H.origin B y).prop).mpr
      ((H.constancy y E.val hd).trans ((same_value E.val H.j h hd).trans
        ((H.constancy x E.val hd).symm.trans ht)))
  · rintro ⟨C,hc,hx,hy⟩
    apply same_component_of_values H.j
    intro E _ _ _ i d hd
    exact (H.constancy y i hd).symm.trans ((constant_eval H.j i hd hc hx hy).trans
      (H.constancy x i hd))

def model (B : CoverOn (chosen K m)) : AnalyticCover H.ζ B where
  Y := Point H.b B
  p := Point.project H.roots
  cover := H.covers B
  b := H.origin B
  components := H.components

def send (f : B ⟶ D) (x : Point H.b B) : Point H.b D where
  value := x.value.comp (show D.A →ₐ[(chosen K m).R] B.A from f).toRingHom
  over a := by
    let u : D.A →ₐ[(chosen K m).R] B.A := f
    change x.value (u (algebraMap (chosen K m).R D.A (algebraMap K (chosen K m).R a))) = _
    rw [u.commutes]
    exact x.over a

theorem send_cont (f : B ⟶ D) : Continuous (H.send f) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro a
  exact Point.at_element ((show D.A →ₐ[(chosen K m).R] B.A from f) a)

theorem send_over (f : B ⟶ D) (x : Point H.b B) :
    Point.project H.roots (H.send f x) = Point.project H.roots x := by
  apply Subtype.ext
  let u : D.A →ₐ[(chosen K m).R] B.A := f
  exact congrArg x.value (u.commutes (parameter (chosen K m)))

theorem send_sections (f : B ⟶ D) (x : (fibre (chosen K m)).obj B) :
    Cuts.push (H.send f) (H.send_cont f) (H.send_over f) (H.sections B x) =
      H.sections D ((fibre (chosen K m)).map f x) := by
  apply Sheet.unique (H.covers D) H.separated.cuts.main
    (a:=⟨_,H.slit⟩) (b:=⟨_,H.slit⟩)
  change H.send f ((H.sections B x).f ⟨_,H.slit⟩) =
    (H.sections D ((fibre (chosen K m)).map f x)).f ⟨_,H.slit⟩
  rw [H.section_generic,H.section_generic]
  rfl

theorem send_origin (f : B ⟶ D) (x : (fibre (chosen K m)).obj B) :
    H.send f (H.origin B x).val = (H.origin D ((fibre (chosen K m)).map f x)).val :=
  congrArg (fun s ↦ Sheet.f s ⟨0,H.separated.cuts.base⟩) (H.send_sections f x)

def realize : Analytification K m where
  ζ := H.ζ
  separated := H.separated
  roots := H.roots
  model := H.model
  functorial f := ⟨H.send f,H.send_cont f,H.send_over f,H.send_origin f⟩

theorem central_mark (x : (fibre (chosen K m)).obj B) :
    H.separated.cuts.mark (H.covers B) (H.origin B) x = H.sections B x := by
  change (Cuts.evaluate (H.covers B) H.separated.cuts.main H.separated.cuts.base).symm
    (Cuts.evaluate (H.covers B) H.separated.cuts.main H.separated.cuts.base (H.sections B x)) = _
  exact Equiv.symm_apply_apply _ _

theorem crossing_rule (i : RootIndex.{u} m) (x y : (fibre (chosen K m)).obj B) :
    H.realize.act i B x = y ↔ ∃ t : Sheet (Point.project (B:=B) (b:=H.b) H.roots)
        (Radial.cone H.ζ i), Meet (H.sections B x) t (H.separated.cuts.lower i) ∧
          Meet (H.sections B y) t (H.separated.cuts.upper i) := by
  change H.separated.cuts.meridian (H.covers B) (H.origin B) i x = y ↔ _
  rw [Cuts.meridian_iff,H.central_mark,H.central_mark]
  exact Iff.rfl

end Comparison
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

inductive EvenComplex (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K) (H : ComplexPoints.Comparison K m) (b : ZMod m → GL Y.betti.W ℤ)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hd : Circles.BettiTurns (Y.ranked hω) (alongCuts (s₀.line K m) H.realize Y.betti b))
    (s : Circles.full_prime_images hω (Y.ranked hω) (Fintype.card ι) (alongCuts (s₀.line K m) H.realize Y.betti b))
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ Z : EvenValues Y.betti,
        EvenObservedFibre (s₀.line K m) (alongCuts (s₀.line K m) H.realize Y.betti b) p (Y.entire hω) Z ∧
        EvenObservedMoving (s₀.line K m) (alongCuts (s₀.line K m) H.realize Y.betti b) p (Y.entire hω) Z hω ∧
        EvenPointPeriods (s₀.line K m) (alongCuts (s₀.line K m) H.realize Y.betti b) p (Y.entire hω) Z P M hω (Fintype.card ι))

theorem EvenComplex.analytic (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    EvenComplex P s₀ M m K ι ht dim ho he → EvenAnalytic P s₀ M m K ι ht dim ho he := by
  rintro ⟨Y,H,b,hω,hd,h,H'⟩
  exact .sheaves Y H.realize b hω hd h H'

def EvenFromComplex (s₀ : AllPoints.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenComplex Q.family.inertiaSystem s₀ M m K ι ht dim ho he

theorem EvenFromComplex.analytic {s₀ : AllPoints.{u}} {M : Rational.Models}
    (e : EvenFromComplex s₀ M) : EvenFromAnalytic s₀ M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenComplex.analytic _ _ _ _ _ _ _ _ _ _ hQ.2⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

inductive OddComplex (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (H : ComplexPoints.Comparison L D.m) (Y : OnProjective e N) (hb : (Y.ops hz).boundaryInvariants)
    (hp : (Y.ops hz).LocalVariation)
    (hi : oneBasedCircuit Q d (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize))
    (atTwo : ∃ Z : OddValues L (Y.ops hz),
        OddObservedFibre (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize) (Y.ops hz) Q 2 Z ∧
        OddObservedZero (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize) (Y.ops hz) Q 2 Z ∧
        OddObservedMoving (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize) (Y.ops hz) Q 2 Z hn d)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ Z : OddValues L (Y.ops hz),
        OddObservedFibre (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize) (Y.ops hz) Q ℓ Z ∧
        OddObservedZero (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize) (Y.ops hz) Q ℓ Z ∧
        OddObservedMoving (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize) (Y.ops hz) Q ℓ Z hn d ∧
        OddPointPeriods (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize) (Y.ops hz) Q ℓ Z R₀ H₀ h₀ P₀ hn d D₀)

theorem OddComplex.analytic (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddComplex R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
    OddAnalytic R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro ⟨H,Y,hb,hp,hi,h₂,h⟩
  exact .sheaves H.realize Y hb hp hi h₂ h

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromComplex (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddComplex F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e

theorem OddFromComplex.analytic {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromComplex T H) : OddFromAnalytic T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddComplex.analytic _ _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromComplex (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromComplex.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_complex_points : Boston.Inertial.{u,u} :=
  torsion_from_analytic_meridians d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromComplex.analytic g.2⟩ c' a₀ r e.analytic M

theorem away_from_complex_points : Boston.FiniteImage.{u,u} :=
  away_from_analytic_meridians d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromComplex.analytic g.2⟩ c' a₀ r e.analytic M

theorem statements_from_complex_points : Boston.FullResults.{u} :=
  statements_from_analytic_meridians d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromComplex.analytic g.2⟩ c' a₀ r e.analytic M

theorem witt_from_complex_points : Deformation.FullWittCorollary.{u} :=
  witt_from_analytic_meridians d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromComplex.analytic g.2⟩ c' a₀ r e.analytic M
end BUFM.PositiveBG

end



end


-- ExteriorWord
section





/-! # The exterior circuit of the odd pencil as the lifted word at infinity -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped Classical
open Topology Set
universe u v w r
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000
namespace Restriction
variable {Y : Type u} {A : Type v} {Z : Type w} {B : Type r}
    [TopologicalSpace Y] [TopologicalSpace A] [TopologicalSpace Z] [TopologicalSpace B]
    {p : Y → A} {q : Z → B} {f : Z → Y} {b : B → A}

/-- Restriction of a covering along an inclusion of bases. -/
theorem covering (hp : IsCoveringMap p) (hq : Continuous q)
    (hf : IsEmbedding f) (hb : Continuous b) (hi : Function.Injective b)
    (eq : ∀ x, p (f x) = b (q x))
    (full : ∀ (x : B) (y : Y), p y = b x → ∃ z, f z = y) :
    IsCoveringMap q := by
  intro x
  obtain ⟨hd,T,hT⟩ := hp (b x)
  let I := ↥(p ⁻¹' {b x})
  let U := b ⁻¹' T.baseSet
  have hu := T.open_baseSet.preimage hb
  let F (a : B × I) := T.toPartialHomeomorph.symm (b a.1,a.2)
  have exists_lift (a : B × I) (ha : a.1 ∈ U) : ∃ z, f z = F a :=
    full a.1 _ (T.proj_symm_apply' ha)
  have exists_map (a : B × I) : ∃ z, a.1 ∈ U → f z = F a := by
    by_cases ha : a.1 ∈ U
    · obtain ⟨z,hz⟩ := exists_lift a ha
      exact ⟨z,fun _ ↦ hz⟩
    obtain ⟨z,_⟩ := exists_lift (x,a.2) hT
    exact ⟨z,fun h ↦ (ha h).elim⟩
  choose g hg using exists_map
  have val (a : B × I) (ha : a.1 ∈ U) : q (g a) = a.1 := by
    apply hi
    rw [← eq,hg a ha]
    exact T.proj_symm_apply' ha
  have mem (a : B × I) (ha : a ∈ U ×ˢ (Set.univ : Set I)) :
      (b a.1,a.2) ∈ T.target := T.mem_target.mpr ha.1
  have src (z : Z) (hz : z ∈ q ⁻¹' U) : f z ∈ T.source :=
    T.mem_source.mpr (by rw [eq]; exact hz)
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I:=I)
  refine ⟨hd,{
    toFun := fun z ↦ (q z,(T (f z)).2)
    invFun := g
    source := q ⁻¹' U
    target := U ×ˢ Set.univ
    map_source' := fun _ h ↦ ⟨h,Set.mem_univ _⟩
    map_target' := fun a h ↦ show q (g a) ∈ U from (val a h.1).symm ▸ h.1
    left_inv' := ?_
    right_inv' := ?_
    open_source := hu.preimage hq
    open_target := hu.prod isOpen_univ
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
    baseSet := U
    open_baseSet := hu
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ ↦ rfl },hT⟩
  · intro z hz
    apply hf.injective
    rw [hg (q z,(T (f z)).2) hz]
    change T.toPartialHomeomorph.symm (b (q z),(T (f z)).2) = f z
    rw [← eq,T.symm_apply_mk_proj (src z hz)]
  · intro a ha
    apply Prod.ext
    · exact val a ha.1
    · change (T (f (g a))).2 = a.2
      rw [hg a ha.1]
      exact congrArg Prod.snd (T.apply_symm_apply (mem a ha))
  · exact hq.continuousOn.prodMk (continuous_snd.comp_continuousOn
      (T.toPartialHomeomorph.continuousOn.comp hf.continuous.continuousOn src))
  · apply hf.continuousOn_iff.mpr
    have h := T.toPartialHomeomorph.symm.continuousOn.comp
      ((hb.comp continuous_fst).prodMk continuous_snd).continuousOn (fun a ha ↦ mem a ha)
    exact h.congr fun a ha ↦ hg a ha.1

end Restriction
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

open PoleInertia
open scoped unitInterval
namespace Comparison
variable (H : Comparison K m) {B D : CoverOn (chosen K m)}

open scoped Polynomial
abbrev complexUp : ℂ ≃+* ULift.{u} ℂ := ULift.ringEquiv.symm

abbrev Outside (B : CoverOn (chosen K m)) :=
  ExteriorPoint (onLine K (chosen K m).R B.A) (complexUp.{u}.toRingHom.comp H.b)

omit [NumberField K] [NeZero m] in
theorem on_constants {B₀ : CoverOn U} (a : K) :
    onLine K U.R B₀.A (Polynomial.C a) = algebraMap K B₀.A a := by
  rw [IsScalarTower.algebraMap_apply K U.R B₀.A,IsScalarTower.algebraMap_apply K K[X] U.R]
  rfl

def inside (x : H.Outside B) : Point H.b B where
  value := complexUp.symm.toRingHom.comp x.value
  over a := by
    rw [← on_constants]
    exact congrArg ULift.down (x.over a)

def outside (x : Point H.b B) (h : 1 < ‖x.coord‖) : H.Outside B where
  value := complexUp.toRingHom.comp x.value
  over a := by
    rw [on_constants]
    exact congrArg ULift.up (x.over a)
  bound := h

theorem right_inverse (x : Point H.b B) (h : 1 < ‖x.coord‖) :
    H.inside (H.outside x h) = x := Point.ext fun _ ↦ rfl

theorem inside_injective : Function.Injective (H.inside (B:=B)) := by
  intro x y h
  have he : x.value = y.value := RingHom.ext fun a ↦ ULift.ext _ _
    (congrArg (fun z ↦ z.value a) h)
  cases x; cases y; cases he
  rfl

theorem embedding : IsEmbedding (H.inside (B:=B)) := by
  have h : Continuous (H.inside (B:=B)) := continuous_induced_rng.mpr
    (continuous_pi fun a ↦ continuous_uliftDown.comp (ExteriorPoint.coordinate a))
  let u := fun x : Point H.b B ↦ fun a ↦ complexUp.{u} (x.value a)
  have hu : Continuous u := continuous_pi fun a ↦ continuous_uliftUp.comp (Point.at_element a)
  exact ⟨IsInducing.of_comp h hu ⟨rfl⟩,H.inside_injective⟩

def exteriorIn (z : Exterior.{u}) : ↥((Set.range H.ζ)ᶜ) :=
  ⟨z.val.down,fun ⟨i,h⟩ ↦ by
    have hz : 1 < ‖z.val.down‖ := z.prop
    rw [← h,H.separated.2] at hz
    exact (lt_irrefl _) hz⟩

theorem outside_covered :
    IsCoveringMap (ExteriorPoint.proj : H.Outside B → Exterior.{u}) := by
  apply Restriction.covering (H.covers B) ExteriorPoint.proj_cont H.embedding
    (b:=H.exteriorIn)
  · exact (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _
  · exact fun x y he ↦ Subtype.ext (ULift.ext _ _ (congrArg Subtype.val he))
  · intro x
    rfl
  · intro z y hy
    have h : y.coord = z.val.down := congrArg Subtype.val hy
    have hz : 1 < ‖y.coord‖ := by rw [h]; exact z.prop
    exact ⟨_,H.right_inverse y hz⟩

def Adjacent (x y : Point H.b B) : Prop :=
  ∃ a b : H.Outside B, H.inside a = x ∧ H.inside b = y ∧ Joined a b

variable {H} {x y z : Point H.b B}
theorem Adjacent.symm (h : H.Adjacent x y) : H.Adjacent y x := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  exact ⟨b,a,hb,ha,he.symm⟩

theorem Adjacent.trans (h : H.Adjacent x y) (k : H.Adjacent y z) : H.Adjacent x z := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  obtain ⟨c,d,hc,hd,hu⟩ := k
  have hbc := H.inside_injective (hb.trans hc.symm)
  subst c
  exact ⟨a,d,ha,hd,he.trans hu⟩

theorem Adjacent.of_family {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (f : T → Point H.b B) (hf : Continuous f) (h : ∀ t, 1 < ‖(f t).coord‖) (a b : T) :
    H.Adjacent (f a) (f b) := by
  let g (t : T) := H.outside (f t) (h t)
  have e : H.inside ∘ g = f := funext fun t ↦ H.right_inverse _ _
  have hg : Continuous g := H.embedding.continuous_iff.mpr (e.symm ▸ hf)
  exact ⟨g a,g b,congrFun e a,congrFun e b,⟨(PathConnectedSpace.somePath a b).map hg⟩⟩

theorem Adjacent.circuit {x y : (fibre (chosen K m)).obj B}
    (h : H.Adjacent (specialize H.j x) (specialize H.j y)) :
    oneCircuit (L:=K) x.down y.down := by
  obtain ⟨a,b,ha,hb,⟨γ⟩⟩ := h
  refine ⟨_,H.outside_covered,complexUp.toRingHom.comp H.j,γ.toContinuousMap,?_,?_⟩
  · intro t
    change (γ 0).value t = _
    rw [γ.source]
    exact ULift.ext _ _ (congrArg (fun s ↦ s.value t) ha)
  · intro t
    change (γ 1).value t = _
    rw [γ.target]
    exact ULift.ext _ _ (congrArg (fun s ↦ s.value t) hb)

end Comparison
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}
namespace Radial
variable {I : Type v} [Finite I] {ζ : I → ℂ}
variable {i : I} {z : ℂ} {t : ℝ}

structure Front (ζ : I → ℂ) (i : I) (z : ℂ) : Prop where
  height : 1 < (z / ζ i).re
  top : ∀ j, (z / ζ j).re ≤ (z / ζ i).re

omit [Finite I] in
theorem Front.exterior (h : Points ζ) (f : Front ζ i z) : 1 < ‖z‖ := by
  have he := f.height.trans_le (Complex.re_le_norm _)
  rwa [norm_div,h.2,div_one] at he

omit [Finite I] in
theorem front_of_cone (h : z ∈ cone ζ i) : Front ζ i z := by
  refine ⟨h.1,fun j ↦ ?_⟩
  by_cases e : i = j
  · rw [e]
  exact (h.2 ⟨j,e⟩).le

omit [Finite I] in
theorem Front.slit (h : Points ζ) (f : Front ζ i z) (hi : (z / ζ i).im ≠ 0) :
    z ∈ Radial.slit ζ := by
  by_contra hz
  have hu : z ∈ (Set.range ζ)ᶜ := by
    rintro ⟨j,rfl⟩
    exact (f.exterior h).ne (h.2 j).symm
  obtain ⟨j,hj,he⟩ := h.escape hu hz
  by_cases h₀ : j = i
  · exact hi (h₀ ▸ he)
  exact (not_lt_of_ge (f.top j)) (hj.2 ⟨i,h₀⟩)

def moved (ζ : I → ℂ) (i : I) (z : ℂ) (t : ℝ) : ℂ := z + t • ζ i

omit [Finite I] in
theorem along (h : Points ζ) (i : I) (z : ℂ) (t : ℝ) :
    moved ζ i z t / ζ i = z / ζ i + t := by
  rw [moved,add_div,smul_div_assoc,div_self (h.nz i),Complex.real_smul,mul_one]

omit [Finite I] in
theorem Front.moves (h : Points ζ) (f : Front ζ i z) (ht : 0 < t) :
    moved ζ i z t ∈ cone ζ i := by
  constructor
  · rw [along h,Complex.add_re,Complex.ofReal_re]
    exact f.height.trans (lt_add_of_pos_right _ ht)
  intro j
  rw [along h,Complex.add_re,Complex.ofReal_re,moved,add_div,smul_div_assoc,Complex.add_re,
    Complex.smul_re,smul_eq_mul]
  exact add_lt_add_of_le_of_lt (f.top _) ((mul_lt_mul_of_pos_left (h.strict j.prop) ht).trans_eq
    (mul_one t))

omit [Finite I] in
theorem Front.strip (h : Points ζ) (f : Front ζ i z)
    (hi : (z / ζ i).im ≠ 0) (ht : 0 ≤ t) :
    moved ζ i z t ∈ Radial.slit ζ ∧ 1 < ‖moved ζ i z t‖ := by
  rcases ht.eq_or_lt with e|ht
  · rw [← e,moved,zero_smul,add_zero]
    exact ⟨f.slit h hi,f.exterior h⟩
  have g := front_of_cone (f.moves h ht)
  exact ⟨g.slit h (by rw [along h,Complex.add_im,Complex.ofReal_im,add_zero]; exact hi),
    g.exterior h⟩

end Radial
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

open PoleInertia
open scoped unitInterval
namespace Comparison
variable (H : Comparison K m) {B D : CoverOn (chosen K m)}

open Analytic.Radial
variable {H} {i : RootIndex.{u} m} {z : ℂ} {x y : (fibre (chosen K m)).obj B}

def offset (f : Front H.ζ i z) (hi : (z / H.ζ i).im ≠ 0) (t : I) :
    ↥(Radial.slit H.ζ) := ⟨moved H.ζ i z t.val,(f.strip H.separated hi t.prop.1).1⟩

theorem edge (x : (fibre (chosen K m)).obj B) (f : Front H.ζ i z)
    (hi : (z / H.ζ i).im ≠ 0) :
    H.Adjacent ((H.sections B x).f ⟨z,f.slit H.separated hi⟩)
      ((H.sections B x).f (offset f hi 1)) := by
  have hu : Continuous (offset f hi) := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_subtype_val.smul continuous_const)
  have he (t : I) : 1 < ‖((H.sections B x).f (offset f hi t)).coord‖ := by
    have eq : ((H.sections B x).f (offset f hi t)).coord = (offset f hi t).val :=
      (H.sections B x).over _
    rw [eq]
    exact (f.strip H.separated hi t.prop.1).2
  haveI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((show Convex ℝ (Set.Icc (0:ℝ) 1) from convex_Icc _ _).isPathConnected
      ⟨0,le_rfl,zero_le_one⟩)
  have h := Adjacent.of_family (H:=H) (fun t ↦ (H.sections B x).f (offset f hi t))
    ((H.sections B x).f.continuous.comp hu) he 0 1
  have e : offset f hi 0 = ⟨z,f.slit H.separated hi⟩ := by
    apply Subtype.ext
    change moved _ _ _ 0 = _
    rw [moved,zero_smul,add_zero]
  rwa [e] at h

theorem cross_in_cone (s : Sheet (Point.project (B:=B) (b:=H.b) H.roots) (cone H.ζ i))
    (a b : ↥(cone H.ζ i)) : H.Adjacent (s.f a) (s.f b) := by
  haveI : PathConnectedSpace (cone H.ζ i) := isPathConnected_iff_pathConnectedSpace.mp
    ((cone_convex _ _).isPathConnected ⟨a.val,a.prop⟩)
  apply Adjacent.of_family (H:=H) s.f s.f.continuous
  intro t
  have e : (s.f t).coord = t.val := s.over t
  rw [e]
  exact (front_of_cone t.prop).exterior H.separated

theorem step {w : ℂ} (e : H.realize.act i B x = y)
    (f : Front H.ζ i z) (g : Front H.ζ i w)
    (hf : (z / H.ζ i).im < 0) (hg : 0 < (w / H.ζ i).im) :
    H.Adjacent ((H.sections B x).f ⟨z,f.slit H.separated hf.ne⟩)
      ((H.sections B y).f ⟨w,g.slit H.separated hg.ne'⟩) := by
  obtain ⟨t,hl,hu⟩ := (H.crossing_rule i x y).mp e
  have hs : moved H.ζ i z 1 ∈ H.separated.cuts.lower i := by
    refine ⟨f.moves H.separated zero_lt_one,?_⟩
    change (moved H.ζ i z 1 / H.ζ i).im < 0
    rwa [along H.separated,Complex.add_im,Complex.ofReal_im,add_zero]
  have ht : moved H.ζ i w 1 ∈ H.separated.cuts.upper i := by
    refine ⟨g.moves H.separated zero_lt_one,?_⟩
    change 0 < (moved H.ζ i w 1 / H.ζ i).im
    rwa [along H.separated,Complex.add_im,Complex.ofReal_im,add_zero]
  have h₁ := hl.everywhere (H.covers B) (H.separated.cuts.below i).isPreconnected
    (H.separated.cuts.lower_subset i) ⟨_,hs⟩
  have h₂ := hu.everywhere (H.covers B) (H.separated.cuts.above i).isPreconnected
    (H.separated.cuts.upper_subset i) ⟨_,ht⟩
  refine (edge x f hf.ne).trans (Adjacent.trans ?_ (edge y g hg.ne').symm)
  change H.Adjacent ((H.sections B x).f ⟨moved H.ζ i z 1,_⟩)
    ((H.sections B y).f ⟨moved H.ζ i w 1,_⟩)
  erw [h₁,h₂]
  exact cross_in_cone t _ _

structure Polygon (H : Comparison K m) where
  v : ZMod m → ℂ
  start : v 0 = location (U:=chosen K m) H.j
  before : ∀ i, Front H.ζ ⟨i⟩ (v i)
  below : ∀ i, (v i / H.ζ ⟨i⟩).im < 0
  after : ∀ i, Front H.ζ ⟨i⟩ (v (i+1))
  above : ∀ i, 0 < (v (i+1) / H.ζ ⟨i⟩).im

namespace Polygon
variable (A : H.Polygon)
def vertex (i : ZMod m) : ↥(Radial.slit H.ζ) :=
  ⟨A.v i,(A.before i).slit H.separated (A.below i).ne⟩

theorem start_value (x : (fibre (chosen K m)).obj B) :
    (H.sections B x).f (A.vertex 0) = specialize H.j x := by
  rw [show A.vertex 0 = ⟨_,H.slit⟩ from Subtype.ext A.start]
  exact H.section_generic _

theorem clockwise (i : ZMod m) (x : (fibre (chosen K m)).obj B) :
    H.Adjacent ((H.sections B x).f (A.vertex i))
      ((H.sections B ((H.realize.act ⟨i-1⟩ B)⁻¹ x)).f (A.vertex (i-1))) := by
  have h := step (H:=H) (B:=B) (i:=⟨i-1⟩) (y:=x)
    (Equiv.Perm.apply_inv_self _ x) (A.before _) (A.after _) (A.below _) (A.above _)
  have e : (⟨A.v (i-1+1), (A.after (i-1)).slit H.separated (A.above _).ne'⟩ :
      ↥(Radial.slit H.ζ)) = A.vertex i := Subtype.ext (congrArg A.v (sub_add_cancel i 1))
  rw [e] at h
  exact h.symm
end Polygon

end Comparison
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.CharacterPair.CyclicCover
universe u
variable {m : ℕ} {G : Type u} [Group G]

theorem lift_infinity (v : ZMod m → G) (i : ZMod m) (g : G) :
    lift v infinity (i,g) = (i-1,(v (i-1))⁻¹*g) := by
  rw [infinity,map_mul,map_inv,Equiv.Perm.mul_apply]
  apply (lift v atOne).injective
  rw [Equiv.Perm.apply_inv_self]
  have hc : lift v atOne = circle v := read_one _ _
  rw [hc,lift,read_zero]
  exact Prod.ext rfl (mul_inv_cancel_left _ _).symm

end BUFM.PositiveBG.CharacterPair.CyclicCover
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

open PoleInertia
open scoped unitInterval
namespace Comparison
variable (H : Comparison K m) {B D : CoverOn (chosen K m)}

open Analytic.Radial
variable {H} {i : RootIndex.{u} m} {z : ℂ} {x y : (fibre (chosen K m)).obj B}

open BUFM.PositiveBG.CharacterPair.CyclicCover
namespace Polygon
variable (A : H.Polygon) (P : PointedLine K m)

def label (x : (fibre (chosen K m)).obj B) (w : ZMod m × P.pr.ker) : Point H.b B :=
  (H.sections B (P.identify w.2.val • x)).f (A.vertex w.1)

theorem turn (x : (fibre (chosen K m)).obj B) (w : ZMod m × P.pr.ker) :
    H.Adjacent (A.label P x w)
      (A.label P x (lift (H.realize.circles P) infinity w)) := by
  obtain ⟨k,g⟩ := w
  rw [lift_infinity]
  have e : (H.realize.act ⟨k-1⟩ B)⁻¹ (P.identify g.val • x) =
      P.identify (((H.realize.circles P (k-1))⁻¹*g).val) • x := by
    rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,mul_smul]
    rw [show P.identify (H.realize.circles P (k-1)).val = H.realize.loop ⟨k-1⟩
      from P.identify.apply_symm_apply _]
    apply (H.realize.act ⟨k-1⟩ B).injective
    rw [Equiv.Perm.apply_inv_self]
    exact (smul_inv_smul (H.realize.loop ⟨k-1⟩) _).symm
  have h := A.clockwise k (P.identify g.val • x)
  rw [e] at h
  exact h

theorem traversed (x : (fibre (chosen K m)).obj B) (n : ℕ) :
    H.Adjacent (A.label P x (0,1))
      (A.label P x (lift (H.realize.circles P) (infinity^(n+1)) (0,1))) := by
  induction n with
  | zero => rw [pow_one]; exact A.turn P x _
  | succ n h =>
    rw [pow_succ',map_mul,Equiv.Perm.mul_apply]
    exact h.trans (A.turn P x _)

include A in
theorem circuit (x : (fibre (chosen K m)).obj B) :
    oneCircuit (L:=K) x.down
      (P.identify (transport (H.realize.circles P) ⟨infinity^m,closed_after m⟩).val • x).down := by
  have h := A.traversed P x (m-1)
  rw [Nat.sub_add_cancel (NeZero.pos m)] at h
  let w : BUFM.PositiveBG.CharacterPair.CyclicCover.Cover.{u} m := ⟨infinity^m,closed_after m⟩
  have e : lift (H.realize.circles P) (infinity^m) (0,1) =
      (0,transport (H.realize.circles P) w) := by
    have hw := closed_lift (H.realize.circles P) w 1
    rw [mul_one] at hw
    exact hw
  rw [e] at h
  simp only [label,Subgroup.coe_one,map_one,one_smul,A.start_value] at h
  exact Adjacent.circuit h
end Polygon

end Comparison
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

open PoleInertia
open scoped unitInterval
namespace Comparison
variable (H : Comparison K m) {B D : CoverOn (chosen K m)}

open Analytic.Radial
variable {H} {i : RootIndex.{u} m} {z : ℂ} {x y : (fibre (chosen K m)).obj B}

open scoped ComplexConjugate

/-- An enumeration in cyclic order, with the generic coordinate on the exterior
bisector just below the first cut. -/
structure Oriented (H : Comparison K m) where
  ξ : ℂ
  pos : 0 < ξ.im
  next : ∀ i : ZMod m, H.ζ ⟨i+1⟩ / H.ζ ⟨i⟩ = ξ
  nearest : ∀ i j, i ≠ j → (H.ζ i / H.ζ j).re ≤ ξ.re
  T : ℝ
  scale : 0 < T
  far : 1 < T * (1 + ξ.re)
  at_zero : T • (H.ζ ⟨0-1⟩ + H.ζ ⟨0⟩) = location (U:=chosen K m) H.j

namespace Oriented
variable (W : H.Oriented)

def w (i : ZMod m) := W.T • (H.ζ ⟨i⟩ + H.ζ ⟨i+1⟩)

theorem left (i : ZMod m) : W.w i / H.ζ ⟨i⟩ = W.T • (1 + W.ξ) := by
  rw [w,smul_div_assoc,add_div,div_self (H.separated.nz _),W.next]

theorem right (i : ZMod m) : W.w i / H.ζ ⟨i+1⟩ = W.T • (conj W.ξ + 1) := by
  have h : ‖W.ξ‖ = 1 := by
    rw [← W.next i,norm_div,H.separated.2,H.separated.2,div_one]
  rw [w,smul_div_assoc,add_div,div_self (H.separated.nz _),← Complex.inv_eq_conj h,
    ← W.next i,inv_div]
end Oriented

end Comparison
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

open PoleInertia
open scoped unitInterval
namespace Comparison
variable (H : Comparison K m) {B D : CoverOn (chosen K m)}

open Analytic.Radial
variable {H} {i : RootIndex.{u} m} {z : ℂ} {x y : (fibre (chosen K m)).obj B}

open scoped ComplexConjugate
namespace Oriented
variable (W : H.Oriented)

theorem upper (i : ZMod m) (j : RootIndex.{u} m) :
    (W.w i / H.ζ j).re ≤ W.T * (1 + W.ξ.re) := by
  by_cases e : (⟨i⟩ : RootIndex.{u} m) = j
  · rw [← e,W.left,Complex.smul_re,smul_eq_mul,Complex.add_re,Complex.one_re]
  have h : (H.ζ ⟨i+1⟩ / H.ζ j).re ≤ 1 := by
    apply (Complex.re_le_norm _).trans
    rw [norm_div,H.separated.2,H.separated.2,div_one]
  rw [w,smul_div_assoc,add_div,Complex.smul_re,smul_eq_mul,Complex.add_re,add_comm]
  exact mul_le_mul_of_nonneg_left (add_le_add h (W.nearest _ _ e)) W.scale.le

def polygon : H.Polygon where
  v i := W.w (i-1)
  start := by
    dsimp only [w]
    rw [sub_add_cancel,W.at_zero]
  before i := by
    have h := W.right (i-1)
    rw [sub_add_cancel] at h
    have he : (W.w (i-1) / H.ζ ⟨i⟩).re = W.T * (1 + W.ξ.re) := by
      rw [h,Complex.smul_re,smul_eq_mul,Complex.add_re,Complex.one_re,Complex.conj_re,add_comm]
    exact ⟨he.symm ▸ W.far,fun j ↦ (W.upper _ j).trans_eq he.symm⟩
  below i := by
    have h := W.right (i-1)
    rw [sub_add_cancel] at h
    rw [h,Complex.smul_im,smul_eq_mul,Complex.add_im,Complex.one_im,Complex.conj_im,add_zero]
    exact mul_neg_of_pos_of_neg W.scale (neg_lt_zero.mpr W.pos)
  after i := by
    rw [add_sub_cancel_right]
    have he : (W.w i / H.ζ ⟨i⟩).re = W.T * (1 + W.ξ.re) := by
      rw [W.left,Complex.smul_re,smul_eq_mul,Complex.add_re,Complex.one_re]
    exact ⟨he.symm ▸ W.far,fun j ↦ (W.upper i j).trans_eq he.symm⟩
  above i := by
    rw [add_sub_cancel_right,W.left,Complex.smul_im,smul_eq_mul,Complex.add_im,
      Complex.one_im,zero_add]
    exact mul_pos W.scale W.pos
end Oriented

end Comparison
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

inductive OddBoundary (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (H : ComplexPoints.Comparison L D.m) (Y : OnProjective e N) (hb : (Y.ops hz).boundaryInvariants)
    (hp : (Y.ops hz).LocalVariation)
    (hi : H.Oriented)
    (atTwo : ∃ Z : OddValues L (Y.ops hz),
        OddObservedFibre (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize) (Y.ops hz) Q 2 Z ∧
        OddObservedZero (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize) (Y.ops hz) Q 2 Z ∧
        OddObservedMoving (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize) (Y.ops hz) Q 2 Z hn d)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ Z : OddValues L (Y.ops hz),
        OddObservedFibre (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize) (Y.ops hz) Q ℓ Z ∧
        OddObservedZero (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize) (Y.ops hz) Q ℓ Z ∧
        OddObservedMoving (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize) (Y.ops hz) Q ℓ Z hn d ∧
        OddPointPeriods (s₀.line L D.m) (alongCuts (s₀.line L D.m) H.realize) (Y.ops hz) Q ℓ Z R₀ H₀ h₀ P₀ hn d D₀)

theorem OddBoundary.complex (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddBoundary R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
    OddComplex R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro ⟨H,Y,hb,hp,hi,h₂,h⟩
  refine .sheaves H Y hb hp ?_ h₂ h
  intro B x
  exact hi.polygon.circuit (s₀.line L D.m) (B:=B) x

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromBoundary (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddBoundary F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e

theorem OddFromBoundary.complex {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromBoundary T H) : OddFromComplex T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddBoundary.complex _ _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromBoundary (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromComplex.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_exterior_word : Boston.Inertial.{u,u} :=
  torsion_from_complex_points d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromBoundary.complex g.2⟩ c' a₀ r e M

theorem away_from_exterior_word : Boston.FiniteImage.{u,u} :=
  away_from_complex_points d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromBoundary.complex g.2⟩ c' a₀ r e M

theorem statements_from_exterior_word : Boston.FullResults.{u} :=
  statements_from_complex_points d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromBoundary.complex g.2⟩ c' a₀ r e M

theorem witt_from_exterior_word : Deformation.FullWittCorollary.{u} :=
  witt_from_complex_points d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromBoundary.complex g.2⟩ c' a₀ r e M
end BUFM.PositiveBG

end



end
