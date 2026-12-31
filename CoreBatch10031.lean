import CoreBatch10025


-- Positive.RestrictionOfAnUnmarkedPathToFiniteConstantExtensions
section


/-! # Comparing the two labellings of the constant fibre -/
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
variable (p : Path U ht) (V : FieldView K H)

def embedding (i : E →ₐ[K] AlgebraicClosure K) : E →ₐ[K] AlgebraicClosure K := by
  letI := (U.evaluate ht).toRingHom.toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq (R:=K) (S:=U.R) (A:=AlgebraicClosure H)
    fun c ↦ ((U.evaluate ht).commutes c).symm
  let f : U.R ⊗[K] E →ₐ[U.R] AlgebraicClosure H := p.atPoint (constant U E) (chart U E i)
  exact V.e.symm.toAlgHom.comp ((f.restrictScalars K).comp Algebra.TensorProduct.includeRight)

theorem embedding_apply (i : E →ₐ[K] AlgebraicClosure K) (x : E) :
    p.embedding V i x = V.e.symm
      ((p.atPoint (constant U E) (chart U E i)) ((1:U.R) ⊗ₜ[K] x)) := rfl

theorem embedding_natural (i : L →ₐ[K] AlgebraicClosure K) (j : E →ₐ[K] L) :
    p.embedding V (i.comp j) = (p.embedding V i).comp j := by
  apply AlgHom.ext
  intro x
  rw [AlgHom.comp_apply,embedding_apply,embedding_apply,chart_map,p.natural]
  rfl

end Path
end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheDiscrepancyOfAnEtalePathIsAFieldAutomorphism
section


/-! # Gluing the discrepancies of a path over finite subfields -/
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
variable (p : Path U ht) (V : FieldView K H)

def read (x : AlgebraicClosure K) : AlgebraicClosure K :=
  p.embedding V K⟮x⟯.val ⟨x,mem_adjoin_simple_self K x⟩

theorem read_value (i : E →ₐ[K] AlgebraicClosure K) (x : E) :
    p.read V (i x) = p.embedding V i x := by
  obtain ⟨j,hj,hx⟩ := through_generator i x
  unfold read
  rw [← hj,embedding_natural,AlgHom.comp_apply,hx]

theorem ground (x : K) :
    read p V (algebraMap K _ x) = algebraMap K (AlgebraicClosure K) x :=
  (read_value p V (Algebra.ofId K (AlgebraicClosure K)) x).trans ((embedding p V
    (Algebra.ofId K (AlgebraicClosure K))).commutes x)

theorem operate (x y : AlgebraicClosure K) :
    read p V (x+y) = read p V x + read p V y ∧
    read p V (x*y) = read p V x * read p V y := by
  let S : Set (AlgebraicClosure K) := {x,y}
  haveI : Finite S := ((Set.finite_singleton y).insert x).to_subtype
  let T := adjoin K S
  letI : FiniteDimensional K T := finiteDimensional_adjoin
    (fun z _ ↦ Algebra.IsIntegral.isIntegral z)
  let a : T := ⟨x,subset_adjoin K S (by simp [S])⟩
  let b : T := ⟨y,subset_adjoin K S (by simp [S])⟩
  have H (z : T) : read p V (T.val z) = embedding p V T.val z := read_value p V T.val z
  change read p V (T.val (a+b)) = read p V (T.val a) + read p V (T.val b) ∧
    read p V (T.val (a*b)) = read p V (T.val a) * read p V (T.val b)
  rw [H,H,H,H,map_add,map_mul]
  exact ⟨rfl,rfl⟩

def deviation : AlgebraicClosure K →ₐ[K] AlgebraicClosure K where
  toFun := read p V
  map_zero' := by simpa only [map_zero] using ground p V 0
  map_one' := by simpa only [map_one] using ground p V 1
  map_add' x y := (operate p V x y).1
  map_mul' x y := (operate p V x y).2
  commutes' := ground p V


def marking : GK K := AlgEquiv.ofBijective (p.deviation V)
  (Algebra.IsAlgebraic.algHom_bijective _)

theorem on_constant (i : E →ₐ[K] AlgebraicClosure K) (x : E) :
    p.atPoint (GeometricPoint.constant U E) (chart U E i) ((1:U.R) ⊗ₜ[K] x) =
      V.e (actOn (p.marking V) (i x)) := by
  change _ = V.e (p.read V (i x))
  rw [p.read_value,p.embedding_apply,V.e.apply_symm_apply]

end Path
end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheZeroSectionSplitsTheProjectionUpToTheComputedConjugation
section


/-! # Surjectivity on constants from an unmarked path to zero -/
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
variable (p : Path U ht) (V : FieldView K H)

theorem conjugate (g : GK H) (c : AlgebraicClosure K) :
    actOn (p.marking V) (actOn (projection U (p.sectionMap g)) c) =
      actOn (V.emb g) (actOn (p.marking V) c) := by
  let T := K⟮c⟯
  let z : T := ⟨c,mem_adjoin_simple_self K c⟩
  apply V.e.injective
  change V.e (actOn (p.marking V) (actOn (projection U (p.sectionMap g)) (T.val z))) =
    V.e (actOn (V.emb g) (actOn (p.marking V) (T.val z)))
  rw [projection_on,V.compat,← p.on_constant V _ z,chart_action,p.evaluate,p.on_constant V]

theorem projection_surjective [NeZero m] (q : Path U (initial K m)) :
    Function.Surjective (projection U) := by
  intro b
  let β := q.marking (selfView K)
  let g := β * b * β⁻¹
  refine ⟨q.sectionMap g,?_⟩
  apply AlgEquiv.ext (f:=actOn _) (g:=actOn b)
  intro c
  apply (actOn β).injective
  refine (q.conjugate (selfView K) g c).trans ?_
  change actOn β (actOn b ((actOn β).symm (actOn β c))) = actOn β (actOn b c)
  rw [AlgEquiv.symm_apply_apply]

end Path
end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.CorrectionByALoopToRealizeAnyGivenPathOnConstants
section


/-! # Correcting a geometric path by a loop at the generic point -/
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
variable (p : Path U ht) (V : FieldView K H)

def turn (g : Aut (fibre U)) : Path U ht where
  atPoint C := (MulAction.toPermHom (Aut (fibre U)) ((fibre U).obj C) g).trans (p.atPoint C)
  natural f x := by
    change p.atPoint _ (g • (fibre U).map f x) = push f (p.atPoint _ (g • x))
    have he := FunctorToFintypeCat.naturality (fibre U) (fibre U) g.hom f x
    exact (congrArg (p.atPoint _) he).trans (p.natural _ _)

theorem over_of_projection (g : Aut (fibre U)) (h : projection U g = (p.marking V)⁻¹) :
    (p.turn g).Over V := by
  intro M _ _ _ i x
  change p.atPoint (constant U M) (g • chart U M i) ((1 : U.R) ⊗ₜ[K] x) = _
  rw [← chart_action,p.on_constant V,← projection_on,h]
  exact congrArg V.e ((actOn (p.marking V)).apply_symm_apply _)

include p in
theorem prescribed [NeZero m] (q : Path U (initial K m)) :
    ∃ b : Path U ht, b.Over V := by
  obtain ⟨g,hg⟩ := q.projection_surjective (p.marking V)⁻¹
  exact ⟨p.turn g,p.over_of_projection V g hg⟩

end Path
end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.GeometricPathsAboveThePrescribedMapsOfConstants
section


/-! # A system of normalized paths at all the sections -/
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

namespace GeometricFibres
variable [NumberField K] [NeZero m] (s : GeometricFibres U)

include s in
theorem sectionPath [NumberField H] (W : FieldView K H) (ht : t^m ≠ 1) :
    ∃ p : Path U ht, p.Over W := by
  obtain ⟨q⟩ := s.join (initial K m)
  obtain ⟨p⟩ := s.join ht
  exact p.prescribed W q

def normalized : Paths U where
  along W _ ht := (s.sectionPath W ht).choose
  compatible W _ ht := (s.sectionPath W ht).choose_spec

end GeometricFibres

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.AnIndexForTheFiniteEtaleAlgebrasOfThePuncturedLine
section


/-! # A small family meeting every isomorphism class of covers -/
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

namespace Representatives

structure Index (U : Base K m) where
  n : ℕ
  I : Ideal (MvPolynomial (Fin n) U.R)
  realizes : ∃ C : CoverOn U, Nonempty ((MvPolynomial (Fin n) U.R ⧸ I) ≃ₐ[U.R] C.A)

def rep (i : Index U) : CoverOn U := i.realizes.choose

theorem exists_index (C : CoverOn U) : ∃ i : Index U, Nonempty ((rep i).A ≃ₐ[U.R] C.A) := by
  obtain ⟨n,I,e,_⟩ := (Algebra.FinitePresentation.iff (R:=U.R) (A:=C.A)).mp inferInstance
  let i : Index U := ⟨n,I,C,⟨e⟩⟩
  obtain ⟨q⟩ := i.realizes.choose_spec
  exact ⟨i,⟨q.symm.trans e⟩⟩

end Representatives
end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.NaturalAutomorphismsAreDetectedOnTheSmallFamilyOfCovers
section


/-! # The profinite group has the same universe level as the base field -/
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

namespace Representatives

def record (σ : Aut (fibre U)) :
    ∀ i : Index U, ((rep i).A →ₐ[U.R] U.Ω) → ((rep i).A →ₐ[U.R] U.Ω) :=
  fun i x ↦ Equiv.ulift (σ.hom.app (rep i) (ULift.up x))

theorem separates : Function.Injective (record (U:=U)) := by
  intro σ τ h
  ext C x
  obtain ⟨i,⟨e⟩⟩ := exists_index C
  let f : C ⟶ rep i := e.toAlgHom
  let g : rep i ⟶ C := e.symm.toAlgHom
  have hh (y : (fibre U).obj (rep i)) : σ.hom.app (rep i) y = τ.hom.app (rep i) y :=
    ULift.ext _ _ (congrFun (congrFun h i) (Equiv.ulift y))
  have hj : f ≫ g = 𝟙 C := AlgHom.ext fun a ↦ e.apply_symm_apply a
  have hx : (fibre U).map g ((fibre U).map f x) = x := by
    rw [← FintypeCat.comp_apply ((fibre U).map f) ((fibre U).map g),← Functor.map_comp,hj,(fibre U).map_id,FintypeCat.id_apply]
  conv_lhs => rw [← hx]
  conv_rhs => rw [← hx]
  rw [FunctorToFintypeCat.naturality,FunctorToFintypeCat.naturality _ _ τ.hom,hh]

theorem small (U : Base K m) : Small.{u} (Aut (fibre U)) :=
  small_of_injective (separates (U:=U))

end Representatives
end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheSmallFundamentalGroupAndTheCanonicalSpecializations
section


/-! # A small model of the chosen pointed line from the geometric functors -/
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

namespace Representatives

def pointed (K : Type u) [Field K] [NumberField K] (m : ℕ) [NeZero m]
    (s : GeometricFibres (chosen K m)) : PointedLine K m := by
  let A := Aut (fibre (chosen K m))
  haveI : Small.{u} A := small (chosen K m)
  let G := Shrink.{u} A
  let i : G ≃ A := (equivShrink.{u} A).symm
  letI : Group G := i.group
  letI : TopologicalSpace G := TopologicalSpace.induced i inferInstance
  have hi : Topology.IsInducing i := ⟨rfl⟩
  let j : G ≃* A := i.mulEquiv
  let h := i.toHomeomorphOfIsInducing hi
  letI : ContinuousMul G := Topology.IsInducing.continuousMul j hi
  letI : ContinuousInv G := hi.continuousInv (fun x ↦ map_inv j x)
  letI : IsTopologicalGroup G := ⟨⟩
  letI : CompactSpace G := h.symm.compactSpace
  letI : TotallyDisconnectedSpace G := h.symm.totallyDisconnectedSpace
  exact ⟨G,⟨j,h.continuous,h.symm.continuous⟩,s.normalized⟩

end Representatives
end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheGeometricFibreAxiomsAtAllPointsOfTheOpenLine
section


/-! # The Galois category and its fibre functors on the punctured line -/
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

def AllPoints : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (m : ℕ) [NeZero m], GeometricFibres (chosen K m)

theorem AllPoints.generic (s : AllPoints.{u}) : AffineSites.{u} :=
  fun K _ _ m _ ↦ (s K m).generic

def AllPoints.line (s : AllPoints.{u}) (K : Type u) [Field K] [NumberField K]
    (m : ℕ) [NeZero m] : PointedLine K m := Representatives.pointed K m (s K m)

end GeometricPoint
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end
