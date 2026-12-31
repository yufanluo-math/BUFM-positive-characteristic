import CoreBatch10021
import CoreBatch00331
import CoreBatch00477
import CoreBatch00487


-- Positive.CompatibleEmbeddingsDefineAnActionOnEveryAlgebraicConstant
section


/-! # Agreement of the values obtained using distinct fields of definition -/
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

local instance generatorFinite (x : AlgebraicClosure K) : FiniteDimensional K K⟮x⟯ :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)

def onConstant (g : Aut (fibre U)) (x : AlgebraicClosure K) : AlgebraicClosure K :=
  onField g K⟮x⟯.val ⟨x,mem_adjoin_simple_self K x⟩

omit [CharZero K] [FiniteDimensional K E] in
theorem through_generator (i : E →ₐ[K] AlgebraicClosure K) (x : E) :
    ∃ j : K⟮i x⟯ →ₐ[K] E, i.comp j = K⟮i x⟯.val ∧
      j ⟨i x,mem_adjoin_simple_self K _⟩ = x := by
  let a := AlgEquiv.ofInjectiveField i
  have h : K⟮i x⟯ ≤ i.fieldRange :=
    adjoin_simple_le_iff.mpr (AlgHom.mem_fieldRange.mpr ⟨x,rfl⟩)
  let l : K⟮i x⟯ →ₐ[K] i.range := inclusion h
  let j := a.symm.toAlgHom.comp l
  have h₁ (y : K⟮i x⟯) : i (j y) = y.val :=
    congrArg Subtype.val (a.apply_symm_apply (l y))
  exact ⟨j,AlgHom.ext h₁,i.injective (h₁ ⟨i x,mem_adjoin_simple_self K _⟩)⟩

theorem field_value (g : Aut (fibre U)) (i : E →ₐ[K] AlgebraicClosure K) (x : E) :
    onConstant g (i x) = onField g i x := by
  obtain ⟨j,hj,hx⟩ := through_generator i x
  unfold onConstant
  rw [← hj,compatible,AlgHom.comp_apply,hx]

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheAlgebraEndomorphismOnTheUnionOfTheConstantExtensions
section


/-! # The induced algebra endomorphism of the algebraic closure -/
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

variable (g : Aut (fibre U))

theorem ground (x : K) :
    onConstant g (algebraMap K _ x) = algebraMap K (AlgebraicClosure K) x :=
  (field_value g (Algebra.ofId K (AlgebraicClosure K)) x).trans ((onField g
    (Algebra.ofId K (AlgebraicClosure K))).commutes x)

theorem operate (x y : AlgebraicClosure K) :
    onConstant g (x+y) = onConstant g x + onConstant g y ∧
    onConstant g (x*y) = onConstant g x * onConstant g y := by
  let S : Set (AlgebraicClosure K) := {x,y}
  haveI : Finite S := ((Set.finite_singleton y).insert x).to_subtype
  let T := adjoin K S
  letI : FiniteDimensional K T := finiteDimensional_adjoin
    (fun z _ ↦ Algebra.IsIntegral.isIntegral z)
  let a : T := ⟨x,subset_adjoin K S (by simp [S])⟩
  let b : T := ⟨y,subset_adjoin K S (by simp [S])⟩
  have H (z : T) : onConstant g (T.val z) = onField g T.val z := field_value g T.val z
  change onConstant g (T.val (a+b)) = onConstant g (T.val a) + onConstant g (T.val b) ∧
    onConstant g (T.val (a*b)) = onConstant g (T.val a) * onConstant g (T.val b)
  rw [H,H,H,H,map_add,map_mul]
  exact ⟨rfl,rfl⟩

def onClosure : AlgebraicClosure K →ₐ[K] AlgebraicClosure K where
  toFun := onConstant g
  map_zero' := by simpa only [map_zero] using ground g 0
  map_one' := by simpa only [map_one] using ground g 1
  map_add' x y := (operate g x y).1
  map_mul' x y := (operate g x y).2
  commutes' := ground g

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheCanonicalProjectionFromTheGeometricFibreAutomorphisms
section


/-! # The restriction homomorphism to the absolute Galois group -/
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

attribute [local instance] generatorFinite

theorem identity (x : AlgebraicClosure K) : onConstant (1 : Aut (fibre U)) x = x := by
  unfold onConstant onField
  rw [one_smul,Equiv.symm_apply_apply]
  rfl

theorem compose (g h : Aut (fibre U)) (x : AlgebraicClosure K) :
    onConstant (g*h) x = onConstant g (onConstant h x) := by
  have he : onField (g*h) K⟮x⟯.val = onField g (onField h K⟮x⟯.val) := by
    apply (chart U K⟮x⟯).injective
    rw [chart_action,chart_action,chart_action,mul_smul]
  exact (congrArg (fun t : K⟮x⟯ →ₐ[K] AlgebraicClosure K ↦ t ⟨x,mem_adjoin_simple_self K _⟩)
    he).trans (field_value g (onField h K⟮x⟯.val) _).symm

def projection (U : Base K m) : Aut (fibre U) →* GK K where
  toFun g := AlgEquiv.ofBijective (onClosure g) (Algebra.IsAlgebraic.algHom_bijective _)
  map_one' := AlgEquiv.ext fun x ↦ identity x
  map_mul' g h := AlgEquiv.ext fun x ↦ compose g h x

theorem projection_on (g : Aut (fibre U)) (i : E →ₐ[K] AlgebraicClosure K) (x : E) :
    actOn (projection U g) (i x) = onField g i x := field_value g i x

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheKrullContinuityOfTheCanonicalProjection
section


/-! # Open stabilizers on the constant objects give the Krull topology -/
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

attribute [local instance] generatorFinite

theorem projection_continuous (U : Base K m) : Continuous (projection U) := by
  haveI := top_group (K:=K)
  apply continuous_of_continuousAt_one (projection U)
  rw [ContinuousAt,map_one,Filter.tendsto_def]
  intro S hS
  obtain ⟨T,hT,hfix⟩ := (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) S).mp hS
  let z := chart U T T.val
  have h : Continuous (fun g : Aut (fibre U) ↦ g • z) := continuous_id.smul continuous_const
  have he : ∀ᶠ g : Aut (fibre U) in nhds 1, g • z = z := by
    have H := h.continuousAt (x:=1)
    rw [ContinuousAt,one_smul,nhds_discrete ((fibre U).obj (constant U T))] at H
    exact Filter.tendsto_pure.mp H
  filter_upwards [he] with g hg
  apply hfix
  apply (IntermediateField.mem_fixingSubgroup_iff T _).mpr
  intro x hx
  have hh : onField g T.val = T.val := (chart U T).injective ((chart_action g T.val).trans hg)
  exact (projection_on g T.val ⟨x,hx⟩).trans (DFunLike.congr_fun hh ⟨x,hx⟩)

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.GaloisPermutationsOfTheActualFibreAboveASection
section


/-! # Specialization of the arithmetic action at a section -/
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

attribute [local instance] generatorFinite

variable {t : H} {ht : t^m ≠ 1} {W : FieldView K H} {B C : CoverOn U}

omit [CharZero K] in
theorem fixed_base (ht : t^m ≠ 1) (g : GK H) (x : U.R) :
    actOn g (U.evaluate ht x) = U.evaluate ht x := by
  have eq : ((actOn g).toAlgHom.restrictScalars K).comp (U.evaluate ht) = U.evaluate ht := by
    apply determined_by_X
    rw [AlgHom.comp_apply,U.evaluate_X]
    exact (actOn g).commutes t
  exact DFunLike.congr_fun eq x

def move (g : GK H) (x : C.fibre ht) : C.fibre ht := by
  letI := (U.evaluate ht).toRingHom.toAlgebra
  refine ⟨(actOn g).toRingEquiv.toRingHom.comp x.toRingHom,?_⟩
  intro a
  change actOn g (x (algebraMap U.R C.A a)) = U.evaluate ht a
  rw [AlgHom.commutes]
  exact fixed_base ht g a

omit [CharZero K] in
theorem points_equal {x y : C.fibre ht} (h : ∀ a, x a = y a) : x = y := by
  letI := (U.evaluate ht).toRingHom.toAlgebra
  exact AlgHom.ext h

def push (f : B ⟶ C) (x : B.fibre ht) : C.fibre ht := by
  letI := (U.evaluate ht).toRingHom.toAlgebra
  exact x.comp f

def permutation (C : CoverOn U) (ht : t^m ≠ 1) (g : GK H) : Equiv.Perm (C.fibre ht) where
  toFun := move g
  invFun := move g⁻¹
  left_inv x := points_equal fun a ↦ (actOn g).symm_apply_apply (x a)
  right_inv x := points_equal fun a ↦ (actOn g).apply_symm_apply (x a)

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.APathBetweenTheGeometricGenericPointAndASection
section


/-! # Paths on the finite étale site and their restriction to constants -/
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

attribute [local instance] generatorFinite

variable {t : H} {ht : t^m ≠ 1} {W : FieldView K H} {B C : CoverOn U}

structure Path (U : Base K m) (ht : t^m ≠ 1) where
  atPoint : ∀ C : CoverOn U, (fibre U).obj C ≃ C.fibre ht
  natural : ∀ {B C : CoverOn U} (f : B ⟶ C) x,
    atPoint C ((fibre U).map f x) = push f (atPoint B x)

namespace Path
variable (p : Path U ht)

def Over (p : Path U ht) (W : FieldView K H) : Prop :=
  ∀ (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E]
    (i : E →ₐ[K] AlgebraicClosure K) (x : E),
    p.atPoint (constant U E) (chart U E i) ((1:U.R) ⊗ₜ[K] x) = W.e (i x)

def localAction (g : GK H) (C : CoverOn U) : Equiv.Perm ((fibre U).obj C) :=
  ((p.atPoint C).trans (permutation C ht g)).trans (p.atPoint C).symm

omit [CharZero K] in
theorem transported (g : GK H) (x : (fibre U).obj C) :
    p.atPoint C (p.localAction g C x) = move g (p.atPoint C x) :=
  (p.atPoint C).apply_symm_apply _

def automorphism (g : GK H) : Aut (fibre U) :=
  NatIso.ofComponents (fun C ↦ FintypeCat.equivEquivIso (p.localAction g C)) (by
    intro B C f
    apply FintypeCat.hom_ext
    intro x
    apply (p.atPoint C).injective
    change p.atPoint C (p.localAction g C ((fibre U).map f x)) =
      p.atPoint C ((fibre U).map f (p.localAction g B x))
    rw [p.transported,p.natural,p.natural,p.transported]
    rfl)

end Path

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.ConjugatingTheActionOfTheSectionFieldByAnEtalePath
section


/-! # The section homomorphism into the automorphism group of the generic fibre -/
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

attribute [local instance] generatorFinite

variable {t : H} {ht : t^m ≠ 1} {W : FieldView K H} {B C : CoverOn U}

namespace Path
variable (p : Path U ht)

omit [CharZero K] in
theorem acting (g : GK H) (x : (fibre U).obj C) :
    p.atPoint C (p.automorphism g • x) = move g (p.atPoint C x) :=
  p.transported g x

def sectionMap : GK H →* Aut (fibre U) where
  toFun := p.automorphism
  map_one' := by
    ext C x
    change p.automorphism 1 • x = x
    apply (p.atPoint C).injective
    rw [p.acting]
    exact points_equal fun _ ↦ rfl
  map_mul' g h := by
    ext C x
    change p.automorphism (g*h) • x = (p.automorphism g * p.automorphism h) • x
    apply (p.atPoint C).injective
    rw [mul_smul,p.acting,p.acting,p.acting]
    exact points_equal fun _ ↦ rfl

omit [CharZero K] in
theorem evaluate (g : GK H) (x : (fibre U).obj C) (b : C.A) :
    (p.atPoint C (p.sectionMap g • x)) b = actOn g ((p.atPoint C x) b) :=
  DFunLike.congr_fun (p.acting g x) b

end Path
end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.LocalConstancyOfTheTransportAlongTheSectionAtFiniteLevel
section



/-! # Local constancy on a finite fibre from the individual algebraic values -/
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

attribute [local instance] generatorFinite

variable {t : H} {ht : t^m ≠ 1} {W : FieldView K H} {B C : CoverOn U}

namespace Path
variable (p : Path U ht)

open Filter

theorem constant_if_separated {X Y I A : Type*} [TopologicalSpace X] [Finite Y] (f : X → Y)
    (v : Y → I → A) (h : Function.Injective v)
    (hf : ∀ i, IsLocallyConstant fun x ↦ v (f x) i) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have H (y : Y) : ∀ᶠ z in nhds x, f z = y → f x = y := by
    by_cases e : f x = y
    · exact Eventually.of_forall fun _ _ ↦ e
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (h.ne e)
    filter_upwards [(hf i).eventually_eq x] with z hz
    intro he
    exact (hi (hz.symm.trans (congrFun (congrArg v he) i))).elim
  filter_upwards [eventually_all.mpr H] with z hz
  exact (hz _ rfl).symm

omit [CharZero K] in
theorem orbit (C : CoverOn U) (x : (fibre U).obj C) :
    IsLocallyConstant (fun g ↦ p.sectionMap g • x) := by
  apply constant_if_separated _ (fun y : (fibre U).obj C ↦ fun a ↦ p.atPoint C y a)
  · exact fun _ _ h ↦ (p.atPoint C).injective (points_equal (congrFun h))
  · intro b
    simp only [p.evaluate]
    exact Primes.NormSymbol.radical_lc _

end Path
end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.ContinuityAndRestrictionOfASectionInducedByAPath
section


/-! # The compact-open topology and the square on the constant extensions -/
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

attribute [local instance] generatorFinite

variable {t : H} {ht : t^m ≠ 1} {W : FieldView K H} {B C : CoverOn U}

namespace Path
variable (p : Path U ht)

omit [CharZero K] in
theorem continuous : Continuous p.sectionMap := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro C
  have h : IsLocallyConstant (fun g ↦ autEmbedding (fibre U) (p.sectionMap g) C) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [Filter.eventually_all.mpr fun x ↦ (p.orbit C x).eventually_eq g] with b hb
    exact Iso.ext (FintypeCat.hom_ext _ _ hb)
  exact h.continuous

theorem restrict (h : p.Over W) (g : GK H) :
    projection U (p.sectionMap g) = W.emb g := by
  apply AlgEquiv.ext (f:=actOn (projection U (p.sectionMap g))) (g:=actOn (W.emb g))
  intro x
  let T := K⟮x⟯
  let z : T := ⟨x,mem_adjoin_simple_self K x⟩
  apply W.e.injective
  change W.e (actOn (projection U (p.sectionMap g)) (T.val z)) = W.e (actOn (W.emb g) (T.val z))
  rw [projection_on,W.compat,← h T _ z,chart_action,p.evaluate,h T]

end Path
end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheArithmeticFundamentalGroupWithItsSpecializationsFromPaths
section



/-! # Specializations of the arithmetic fundamental group induced by the chosen paths -/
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
variable [NumberField K] {E L : Type u} [Field E] [Field L] [Algebra K E] [Algebra K L]
   [FiniteDimensional K E] [FiniteDimensional K L]

attribute [local instance] generatorFinite

variable [NeZero m] [TopologicalSpace Γ] (a : Γ ≃ₜ* Aut (fibre U))
variable {t : H} {ht : t^m ≠ 1} {W : FieldView K H} {B C : CoverOn U}

def mapToConstants : Γ →* GK K :=
  (projection U).comp a.toMulEquiv.toMonoidHom

omit [NeZero m] in
theorem continuous_mapToConstants : Continuous (mapToConstants a) :=
  (projection_continuous U).comp a.continuous

def selfView (K : Type u) [Field K] : FieldView K K :=
  ⟨AlgEquiv.refl⟩

structure Paths (U : Base K m) where
  along : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H] (_ : FieldView K H)
    (t : H) (ht : t^m ≠ 1), Path U ht
  compatible : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H] (W : FieldView K H)
    (t : H) (ht : t^m ≠ 1), (along W t ht).Over W

namespace Paths
variable (P : Paths U)

def zero : Path U (initial K m) := P.along (selfView K) 0 (initial K m)

def via (p : Path U ht) : GK H →* Γ :=
  a.symm.toMulEquiv.toMonoidHom.comp p.sectionMap

omit [NumberField K] [NeZero m] in
theorem along_path (p : Path U ht) (g : GK H) :
    a (via a p g) = p.sectionMap g := a.apply_symm_apply _

def sections : LinePaths (mapToConstants a) m where
  zero := via a P.zero
  proj x := by
    change projection U (a (via a P.zero x)) = x
    rw [along_path,P.zero.restrict (P.compatible _ _ _)]
    rfl
  cont := a.symm.continuous.comp P.zero.continuous
  path W t ht := via a (P.along W t ht)
  continuous W t ht := a.symm.continuous.comp (P.along W t ht).continuous
  square W t ht g := by
    change projection U (a (via a (P.along W t ht) g)) = W.emb g
    rw [along_path,(P.along W t ht).restrict (P.compatible W t ht)]

end Paths

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheZeroFibreAndEverySectionThroughTheSameNaturalActions
section


/-! # The action on the zero fibre and its evaluations via the chosen paths -/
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
variable [NumberField K] {E L : Type u} [Field E] [Field L] [Algebra K E] [Algebra K L]
   [FiniteDimensional K E] [FiniteDimensional K L]

attribute [local instance] generatorFinite

variable [NeZero m] [TopologicalSpace Γ] (a : Γ ≃ₜ* Aut (fibre U))
variable {t : H} {ht : t^m ≠ 1} {W : FieldView K H} {B C : CoverOn U}

namespace Paths
variable (P : Paths U)

def fromZero (C : CoverOn U) : C.atZero ≃ (fibre U).obj C := (P.zero.atPoint C).symm

def tower (C : CoverOn U) : Fibres (P.sections a) C where
  action := pullback (fibre U) a (P.fromZero C)
  zero g x b := by
    change actOn g (x b) = P.zero.atPoint C
      (a (via a P.zero g) • (P.zero.atPoint C).symm x) b
    rw [along_path,P.zero.evaluate,Equiv.apply_symm_apply]
  generic := (P.fromZero C).trans Equiv.ulift
  lc x := locallyConstant (fibre U) a (P.fromZero C) x
  path W t ht := (P.fromZero C).trans ((P.along W t ht).atPoint C)
  atSection W t ht g x b := by
    simp only [Equiv.trans_apply,transform]
    change actOn g _ = (P.along W t ht).atPoint C
      (a (via a (P.along W t ht) g) • P.fromZero C x) b
    rw [along_path,(P.along W t ht).evaluate]

end Paths
end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheConstantCoverWitnessIsDeterminedByTheCanonicalProjection
section


/-! # The constant generated by a single element and its orbit on the generic fibre -/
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
variable [NumberField K] {E L : Type u} [Field E] [Field L] [Algebra K E] [Algebra K L]
   [FiniteDimensional K E] [FiniteDimensional K L]

attribute [local instance] generatorFinite

variable [NeZero m] [TopologicalSpace Γ] (a : Γ ≃ₜ* Aut (fibre U))
variable {t : H} {ht : t^m ≠ 1} {W : FieldView K H} {B C : CoverOn U}

namespace Paths
variable (P : Paths U)

theorem constant_value (c : AlgebraicClosure K) :
    ∃ (C : CoverOn U) (x : C.atZero) (b : C.A),
      ∀ g : Γ, (P.tower a C).generic ((P.tower a C).action g x) b =
        U.embed (actOn (mapToConstants a g) c) := by
  let T := K⟮c⟯
  let z : T := ⟨c,mem_adjoin_simple_self K c⟩
  let C := constant U T
  let y := chart U T T.val
  let x := (P.fromZero C).symm y
  refine ⟨C,x,(1:U.R) ⊗ₜ[K] z,fun g ↦ ?_⟩
  have he : P.fromZero C ((P.tower a C).action g x) = chart U T (onField (a g) T.val) := by
    rw [chart_action]
    exact (transform (fibre U) a (P.fromZero C) g x).trans
      (congrArg (fun w : (fibre U).obj C ↦ a g • w) ((P.fromZero C).apply_symm_apply y))
  change Equiv.ulift (P.fromZero C ((P.tower a C).action g x)) ((1:U.R) ⊗ₜ[K] z) =
    U.embed (actOn (projection U (a g)) (T.val z))
  rw [he,projection_on]
  exact common_apply (onField (a g) T.val) z

end Paths
end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheFibreFunctorTheoremForTheAffineLineWithoutTheRootsOfUnity
section


/-! # The Galois category and geometric paths give all finite continuous actions -/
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
variable [NumberField K] {E L : Type u} [Field E] [Field L] [Algebra K E] [Algebra K L]
   [FiniteDimensional K E] [FiniteDimensional K L]

attribute [local instance] generatorFinite

variable [NeZero m] [TopologicalSpace Γ] (a : Γ ≃ₜ* Aut (fibre U))
variable {t : H} {ht : t^m ≠ 1} {W : FieldView K H} {B C : CoverOn U}

namespace Paths
variable (P : Paths U)

structure Site (U : Base K m) : Prop where
  category : GaloisCategory (CoverOn U)
  geometric : letI := category
              FiberFunctor (fibre U)

def equivalence (s : Site U) : Equivalence U (P.sections a) where
  T := P.tower a
  fullFaithful C D f := by
    letI := s.category
    letI : FiberFunctor (fibre U) := s.geometric
    refine (path_graph (fibre U) a (P.fromZero C) (P.fromZero D) f).trans ?_
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨j,fun x ↦ ?_⟩
      exact congrArg (fun w : (fibre U).obj D ↦
        (show ULift.{u+1} (D.A →ₐ[U.R] U.Ω) from w).down) (hj x)
    · rintro ⟨j,hj⟩
      exact ⟨j,fun x ↦ ULift.ext _ _ (hj x)⟩
  essential Y _ _ ρ h := by
    letI := s.category
    letI : FiberFunctor (fibre U) := s.geometric
    exact path_image (fibre U) a (X:=fun C ↦ C.atZero) P.fromZero ρ h
  constants := P.constant_value a

end Paths
end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheMarkedFundamentalGroupOfTheOpenLineOverANumberField
section


/-! # The geometric point used by both pencils -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ]
    {U : Base K m}

namespace GeometricPoint

def AffineSites : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (m : ℕ) [NeZero m], Paths.Site (chosen K m)

structure PointedLine (K : Type u) [Field K] [NumberField K] (m : ℕ) [NeZero m] where
  Γ : Type u
  [group : Group Γ]
  [space : TopologicalSpace Γ]
  [top : IsTopologicalGroup Γ]
  [compact : CompactSpace Γ]
  [disconnected : TotallyDisconnectedSpace Γ]
  identify : Γ ≃ₜ* Aut (fibre (chosen K m))
  paths : Paths (chosen K m)

attribute [instance] PointedLine.group PointedLine.space PointedLine.top PointedLine.compact
  PointedLine.disconnected

namespace PointedLine
variable [NumberField K] [NeZero m] (R : PointedLine K m)

def pr : R.Γ →* GK K := mapToConstants R.identify
theorem cont : Continuous R.pr := continuous_mapToConstants R.identify
def sections : LinePaths R.pr m := R.paths.sections R.identify

def equivalence (s : AffineSites.{u}) : Equivalence (chosen K m) R.sections :=
  R.paths.equivalence R.identify (s K m)

end PointedLine

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheGeometricFibreFunctorAtASectionOfThePuncturedLine
section



/-! # Special fibres on the category of finite étale algebras -/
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

attribute [local instance] generatorFinite

variable {t : H} {ht : t^m ≠ 1} {W : FieldView K H} {B C : CoverOn U}

omit [CharZero K] in
theorem finite_section (C : CoverOn U) (ht : t^m ≠ 1) : Finite (C.fibre ht) := by
  letI := (U.evaluate ht).toRingHom.toAlgebra
  let j : C.fibre ht → ((AlgebraicClosure H ⊗[U.R] C.A) →ₐ[AlgebraicClosure H]
      AlgebraicClosure H) :=
    fun x ↦ Algebra.TensorProduct.lift (AlgHom.id _ _) x (fun _ _ ↦ Commute.all _ _)
  refine Finite.of_injective j ?_
  intro x y h
  apply points_equal
  intro b
  have q := DFunLike.congr_fun h ((1 : AlgebraicClosure H) ⊗ₜ[U.R] b)
  simpa only [j,Algebra.TensorProduct.lift_tmul,map_one,one_mul] using q

def sectionFibre (U : Base K m) (ht : t^m ≠ 1) : CoverOn U ⥤ FintypeCat.{u+1} where
  obj C := by
    letI := finite_section C ht
    letI := Fintype.ofFinite (C.fibre ht)
    exact FintypeCat.of (ULift.{u+1} (C.fibre ht))
  map {C D} f := fun x : ULift.{u+1} (C.fibre ht) ↦ ULift.up (push f x.down)
  map_id _ := rfl
  map_comp _ _ := rfl

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.UnmarkedPathsForThePuncturedLineByTheFibreFunctorAxioms
section


/-! # An isomorphism of the geometric functors gives a path with no prescribed marking -/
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

attribute [local instance] generatorFinite

variable {t : H} {ht : t^m ≠ 1} {W : FieldView K H} {B C : CoverOn U}

def pathOfIso (i : fibre U ≅ sectionFibre U ht) : Path U ht where
  atPoint C := (FintypeCat.equivEquivIso.symm (i.app C)).trans Equiv.ulift
  natural f x := congrArg ULift.down
    (congr_fun (i.hom.naturality f) x)

structure GeometricFibres (U : Base K m) : Prop where
  generic : Paths.Site U
  closed : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
    (t : H) (ht : t^m ≠ 1),
    letI := generic.category
    FiberFunctor (sectionFibre U ht)

omit [CharZero K] in
theorem GeometricFibres.join [NumberField H] (h : GeometricFibres U) (ht : t^m ≠ 1) :
    Nonempty (Path U ht) := by
  letI := h.generic.category
  letI : FiberFunctor (fibre U) := h.generic.geometric
  letI : FiberFunctor (sectionFibre U ht) := h.closed t ht
  obtain ⟨i⟩ := path_exists (fibre U) (sectionFibre U ht)
  exact ⟨pathOfIso i⟩

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end
