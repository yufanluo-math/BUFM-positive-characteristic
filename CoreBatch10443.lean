import CoreBatch10441
import CoreBatch10429
import CoreBatch00513
import CoreBatch10365


-- Positive.DerivingTheLocalRingStatementWithGaloisCharacters
section


/-! # The framed theorem with Galois characters from its unit formulation -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 270000

namespace FixedResidue
open Primes NormSymbol PositiveBG.PlaceRing.DirectArtin
attribute [local instance] local_top

namespace UnitType
variable {A R ι : Type u} [CommRing A] [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R]
    {ψ : ι → LocalGroup R →* Aˣ}
    (hψ : ∀ i, IsLocallyConstant (ψ i)) (C : CompleteSymbol R)

theorem Theorem.oneRing {P : LocalSymbols.{u}} {p : ℕ} [Fact p.Prime]
    (H : Theorem P p) : Yoneda.OneRing.{u} p := by
  intro A ι _ _ _ _ _ _ _ _ _ _ ℓ _ V _ a q hA hV hn ha hq hqp hc ψ hψ h
  obtain ⟨D⟩ := PositiveBG.Coefficient.comparison_exists V.D
  letI := Valued.mk' D.A.valuation
  letI := TopologicalSpace.induced (algebraMap V.D (PositiveBG.Coefficient.Closure V.D)) inferInstance
  obtain ⟨h₀,h₁,h₂,_⟩ := D.topology
  let C := P.localMap V.D
  have hψ' : ∀ i, IsLocallyConstant (ψ i) := fun i ↦ (hψ i).1
  obtain ⟨X,hX,hw,hu,hd⟩ := H hA hV hn ha hq hqp hc (character C hψ')
    (fun i ↦ ⟨smooth hψ' C i,residual hψ' C i (hψ i).2.1,finite hψ' C i (hψ i).2.2⟩)
    (h.imp (trivial hψ' C) (distinct hψ' C))
  exact ⟨X,presented hψ' C hX,hw,fun t ↦ hu (trivial hψ' C t),
    fun t ↦ hd (distinct hψ' C t)⟩

end UnitType
end FixedResidue
end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.ArithmeticWithTheUnitCharacterVersionOfTheTameLiftingTheorem
section


/-! # Arithmetic with tame deformation types on units -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ArithmeticUnitTypes.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.FiniteTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.AllPairings P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Theorem P p
  products : TensorCompletion.TensorStatements.{a}

theorem ArithmeticUnitTypes.represented {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : ArithmeticUnitTypes P) : ArithmeticRepresented P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,
    fun p _ ↦ MatrixTheorem.FixedResidue.UnitType.Theorem.oneRing (E.old p),E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticWithTheCompletedProductsOfGeometricallyIntegralAlgebras
section



/-! # Arithmetic with the completed tensor product lemma -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ArithmeticWithProducts.{a} (P : PlaceRing.DirectArtin.LocalSymbols.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], IntegralLevels.InfiniteFrobenius F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.FiniteTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.AllPairings P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.Components.StructuralTheorems.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : Fibres.Change.ClassicalMaps.{a}
  cohomology : Geometry.Parameters.Punctured.Cohomology.ClassicalResults.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Theorem P p
  products : TensorCompletion.LemmaThree.{a}

theorem ArithmeticWithProducts.unitTypes {P : PlaceRing.DirectArtin.LocalSymbols.{u}}
    (E : ArithmeticWithProducts P) : ArithmeticUnitTypes P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,
    E.series,E.cohomology,E.normalize,
    E.old,E.products.stated⟩

end BUFM.PositiveBG

end
end


-- Positive.TheFiveDualityStatementsWithLimsOriginalMiddleArrow
section



/-! # Arithmetic duality with the middle arrow of the shifted cone -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

namespace PlaceRing.DirectArtin
open Primes Primes.Catalogue
variable {P : LocalSymbols.{u}} {K : Type u} [Field K] [NumberField K]

open Sites Completions
structure ComplexPairings (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  finite : ∀ (p : ℕ) [Fact p.Prime], CompletedEuler K p
  global : ∀ (p : ℕ) [Fact p.Prime], ArchEuler K p
  three : RealBase K → ∀ (p : ℕ) [Fact p.Prime], RealLocalization K p
  exactness : ∃ I : P.ClassTraces K, RealBase K →
    ∀ (p : ℕ) [Fact p.Prime], FinalArrow.ExactAtTwo I.finite.withReal.assembled.invariants p
  cups : RealBase K → ∀ (p : ℕ) [Fact p.Prime], CompactSecond.Infinite.MiddleMap K p

theorem ComplexPairings.cohomology (H : ComplexPairings P K) : AllPairings P K :=
  ⟨H.finite,H.global,H.three,H.exactness,fun h p _ ↦ (H.cups h p).full⟩

end PlaceRing.DirectArtin
end BUFM.PositiveBG

end
end


-- Positive.SelectingIndependentColumnsFromEachMemberOfAFamilyOfProjectors
section


/-! # Independent representatives of prescribed subspaces by multilinearity -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
namespace Descent
variable {F V I : Type u} [Field F] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {U : Matrix V I F} {L : Matrix I V F}

omit [DecidableEq V] in
theorem selection (w : I → V → (I → F)) (c : I → V → F)
    (h : (fun i ↦ ∑ j, c i j • w i j) = (1 : Matrix I I F)) :
    ∃ a : I → V, (Matrix.of fun i ↦ w i (a i)).det ≠ 0 := by
  let d := (detRowAlternating (R:=F) (n:=I)).toMultilinearMap
  have he : d (fun i ↦ ∑ j, c i j • w i j) ≠ 0 := by
    rw [h]
    change (1 : Matrix I I F).det ≠ 0
    rw [det_one];exact one_ne_zero
  rw [d.map_sum (α:=fun _ ↦ V) (fun i j ↦ c i j • w i j)] at he
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [d.map_smul_univ (fun i ↦ c i (a i)) (fun i ↦ w i (a i))] at ha
  exact ⟨a,right_ne_zero_of_mul ha⟩

end Descent
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.AFullFrameOfColumnsInTheSpecifiedImages
section


/-! # An invertible family of projected columns without a multiplicity restriction -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
namespace Descent
variable {F V I : Type u} [Field F] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {U : Matrix V I F} {L : Matrix I V F}

omit [DecidableEq V] in
theorem select (hl : L * U = 1) (P : I → Matrix V V F)
    (hp : ∀ i j, (P i * U) j i = U j i) :
    ∃ a : I → V, (L * Matrix.of fun j i ↦ P i j (a i)).det ≠ 0 := by
  let w := fun i t k ↦ (L * P i) k t
  let c := fun i t ↦ U t i
  have he : (fun i ↦ ∑ t, c i t • w i t) = (1 : Matrix I I F) := by
    funext i k
    rw [Finset.sum_apply]
    change (∑ t, U t i * (L * P i) k t) = _
    rw [show (∑ t, U t i * (L * P i) k t) = ((L * P i) * U) k i by
        rw [Matrix.mul_apply];exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      Matrix.mul_assoc,Matrix.mul_apply]
    simp_rw [hp]
    rw [← Matrix.mul_apply,hl,Matrix.one_apply,Matrix.one_apply]
    simp only [eq_comm (a:=k)]
  obtain ⟨a,ha⟩ := selection w c he
  refine ⟨a,?_⟩
  have hx : (Matrix.of fun i ↦ w i (a i)) =
      (L * Matrix.of fun j i ↦ P i j (a i))ᵀ := by
    ext i j
    rfl
  rwa [hx,det_transpose] at ha

theorem choose_frame (hu : U * L = 1) (hl : L * U = 1)
    (P : I → Matrix V V F) (hp : ∀ i j, (P i * U) j i = U j i) :
    ∃ (a : I → V) (R : Matrix I V F),
      let B := Matrix.of fun j i ↦ P i j (a i)
      B * R = 1 ∧ R * B = 1 := by
  obtain ⟨a,ha⟩ := select hl P hp
  let B := Matrix.of fun j i ↦ P i j (a i)
  have he : IsUnit (L*B).det := isUnit_iff_ne_zero.mpr ha
  refine ⟨a,(L*B)⁻¹*L,?_,?_⟩
  · change B * ((L * B)⁻¹ * L) = 1
    have hB : U * (L * B) = B := by rw [← Matrix.mul_assoc,hu,Matrix.one_mul]
    conv_lhs => lhs; rw [← hB]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (L * B),Matrix.mul_nonsing_inv _ he,Matrix.one_mul,hu]
  · change (L*B)⁻¹ * L * B = 1
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ he]

end Descent
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.ProjectingOntoOneCharacterAndOneHodgeDegree
section


/-! # Projection to one simultaneous character and Hodge degree -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
namespace Descent
variable {F V I : Type u} [Field F] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {U : Matrix V I F} {L : Matrix I V F}

variable {H : Type u} [CommGroup H] [Fintype H] [CharZero F]
    {a : H → Matrix V V F} {b : I → H →* Fˣ} {d : ℤ → Matrix V V F} {w : I → ℤ}

def piece (a : H → Matrix V V F) (d : ℤ → Matrix V V F) (χ : H →* Fˣ) (j : ℤ) :=
  ((↑(Fintype.card H) : F)⁻¹ • ∑ g, (χ g⁻¹).val • a g) * d j

structure Splitting (a : H → Matrix V V F) (d : ℤ → Matrix V V F)
    (b : I → H →* Fˣ) (w : I → ℤ) extends Eigenframe a (RingHom.id F) b where
  grade : ∀ j, d j * U = U * diagonal (fun i ↦ if w i = j then (1:F) else 0)

namespace Splitting
variable (X : Splitting a d b w)

def hit (b : I → H →* Fˣ) (w : I → ℤ) (χ : H →* Fˣ) (j : ℤ) (i : I) : F :=
  if b i = χ ∧ w i = j then 1 else 0

theorem on_frame (χ : H →* Fˣ) (j : ℤ) :
    piece a d χ j * X.U = X.U * diagonal (hit b w χ j) := by
  have hc : (Fintype.card H : F)⁻¹ * (Fintype.card H : F) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have he := X.toEigenframe.projector χ hc
  simp only [RingHom.id_apply] at he
  rw [piece,Matrix.mul_assoc,X.grade,← Matrix.mul_assoc,he,Matrix.mul_assoc,
    Matrix.diagonal_mul_diagonal]
  apply congrArg (fun z : I → F ↦ X.U * diagonal z)
  funext i
  by_cases hi : b i = χ <;> simp [hit,hi]

theorem on_column (i : I) (j : V) :
    (piece a d (b i) (w i) * X.U) j i = X.U j i := by
  rw [X.on_frame,Matrix.mul_diagonal]
  simp [hit]
end Splitting

end Descent
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.EachProjectedColumnBelongsToTheRequiredSimultaneousSubspace
section


/-! # The projected coordinate columns are simultaneous eigenvectors -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
namespace Descent
variable {F V I : Type u} [Field F] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {U : Matrix V I F} {L : Matrix I V F}

variable {H : Type u} [CommGroup H] [Fintype H] [CharZero F]
    {a : H → Matrix V V F} {b : I → H →* Fˣ} {d : ℤ → Matrix V V F} {w : I → ℤ}

namespace Splitting
variable (X : Splitting a d b w)

include X

theorem acts (χ : H →* Fˣ) (j : ℤ) (T : Matrix V V F) (vals : I → F) (z : F)
    (ht : T * X.U = X.U * diagonal vals) (hz : ∀ i, b i = χ → w i = j → vals i = z) :
    T * piece a d χ j = z • piece a d χ j := by
  have he : T * piece a d χ j * X.U = z • piece a d χ j * X.U := by
    rw [Matrix.mul_assoc,Matrix.smul_mul,X.on_frame,← Matrix.mul_assoc,ht,
      Matrix.mul_assoc,Matrix.diagonal_mul_diagonal,← Matrix.mul_smul,← Matrix.diagonal_smul]
    apply congrArg (fun v : I → F ↦ X.U * diagonal v)
    funext i
    by_cases hi : b i = χ ∧ w i = j
    · rw [hz i hi.1 hi.2,Pi.smul_apply,smul_eq_mul]
    · simp only [hit,if_neg hi,Pi.smul_apply,smul_zero,mul_zero]
  have hx := congrArg (· * X.L) he
  simpa only [Matrix.mul_assoc,X.ul,Matrix.mul_one] using hx

theorem eigen_piece (χ : H →* Fˣ) (j : ℤ) (g : H) :
    a g * piece a d χ j = (χ g).val • piece a d χ j :=
  X.acts χ j _ _ _ (X.eigen g) (by intro i hi _;simp [hi])

theorem grade_piece (χ : H →* Fˣ) (j : ℤ) :
    d j * piece a d χ j = piece a d χ j := by
  have h := X.acts χ j _ _ 1 (X.grade j) (by intro i _ hi;simp [hi])
  rwa [one_smul] at h
end Splitting

end Descent
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.AFrameFixedByAllAutomorphismsFixingTheSymmetriesAndGrades
section


/-! # A common basis fixed by the automorphisms of the graded data -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
namespace Descent
variable {F V I : Type u} [Field F] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {U : Matrix V I F} {L : Matrix I V F}

variable {H : Type u} [CommGroup H] [Fintype H] [CharZero F]
    {a : H → Matrix V V F} {b : I → H →* Fˣ} {d : ℤ → Matrix V V F} {w : I → ℤ}

structure Defined (a : H → Matrix V V F) (d : ℤ → Matrix V V F)
    (b : I → H →* Fˣ) (α : F ≃+* F) : Prop where
  symmetry : ∀ g, α.toRingHom.mapMatrix (a g) = a g
  grade : ∀ j, α.toRingHom.mapMatrix (d j) = d j
  characters : ∀ i g, α (b i g).val = (b i g).val

omit [Fintype I] [DecidableEq I] [CharZero F] in
theorem Defined.fixed {α : F ≃+* F} (h : Defined a d b α) (i : I) (j : ℤ) :
    α.toRingHom.mapMatrix (piece a d (b i) j) = piece a d (b i) j := by
  have hh (r : F) (B : Matrix V V F) :
      α.toRingHom.mapMatrix (r • B) = α r • α.toRingHom.mapMatrix B := by
    ext v z
    simp only [RingHom.mapMatrix_apply,map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
    rfl
  rw [piece,map_mul,h.grade,hh,map_inv₀,map_natCast,map_sum]
  simp_rw [hh,h.characters,h.symmetry]

structure Model (a : H → Matrix V V F) (d : ℤ → Matrix V V F)
    (b : I → H →* Fˣ) (w : I → ℤ) extends Eigenframe a (RingHom.id F) b where
  degree : ∀ i, d (w i) *ᵥ U.col i = U.col i
  fixed : ∀ α : F ≃+* F, Defined a d b α → ∀ i x, α (U x i) = U x i

theorem Splitting.fixedBasis (X : Splitting a d b w) : Nonempty (Model a d b w) := by
  obtain ⟨s,R,hr,hr'⟩ := choose_frame X.ul X.lu (fun i ↦ piece a d (b i) (w i)) X.on_column
  refine ⟨⟨⟨_,R,hr,hr',?_⟩,?_,?_⟩⟩
  · intro g
    ext v i
    rw [Matrix.mul_diagonal,mul_comm]
    exact congrFun (congrFun (X.eigen_piece (b i) (w i) g) v) (s i)
  · intro i
    funext v
    exact congrFun (congrFun (X.grade_piece (b i) (w i)) v) (s i)
  · intro α h i x
    exact congrFun (congrFun (h.fixed i (w i)) x) (s i)

end Descent
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.TransportOfAnInvariantFrameToEtaleCohomology
section


/-! # Transport through a linear comparison without a chosen target basis -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
namespace Descent
variable {F V I : Type u} [Field F] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {U : Matrix V I F} {L : Matrix I V F}

variable {H : Type u} [CommGroup H] 
    {a : H → Matrix V V F} {b : I → H →* Fˣ} {d : ℤ → Matrix V V F} {w : I → ℤ}

namespace Model
variable {W : Type u} [Fintype W] [DecidableEq W] (X : Model a d b w)
    (T : (V → F) ≃ₗ[F] (W → F))

def columns : Matrix W I F := LinearMap.toMatrix' T.toLinearMap * X.U

def rows : Matrix I W F := X.L * LinearMap.toMatrix' T.symm.toLinearMap

omit [Fintype W] [DecidableEq W] in
theorem column (i : I) :
    (X.columns T).col i = T (X.U.col i) := by
  change LinearMap.toMatrix' T.toLinearMap *ᵥ (X.U.col i) = _
  rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  rfl

theorem inverse (A : (V → F) ≃ₗ[F] (W → F)) :
    LinearMap.toMatrix' A.toLinearMap * LinearMap.toMatrix' A.symm.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix'_comp,show A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id by
    apply LinearMap.ext; exact A.apply_symm_apply,LinearMap.toMatrix'_id]

theorem ul' : X.columns T * X.rows T = 1 := by
  rw [columns,rows,Matrix.mul_assoc,← Matrix.mul_assoc X.U,X.ul,Matrix.one_mul,inverse]

theorem lu' : X.rows T * X.columns T = 1 := by
  rw [columns,rows,Matrix.mul_assoc,← Matrix.mul_assoc (LinearMap.toMatrix' T.symm.toLinearMap),
    show LinearMap.toMatrix' T.symm.toLinearMap * LinearMap.toMatrix' T.toLinearMap = 1 from
      inverse T.symm,Matrix.one_mul,X.lu]

end Model

end Descent
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.TheSymmetryAndGaloisEquationsInTheTransportedColumns
section


/-! # Columnwise symmetry and cyclotomic equations from functoriality -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
namespace Descent
variable {F V I : Type u} [Field F] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {U : Matrix V I F} {L : Matrix I V F}

variable {H : Type u} [CommGroup H] 
    {a : H → Matrix V V F} {b : I → H →* Fˣ} {d : ℤ → Matrix V V F} {w : I → ℤ}

namespace Model
variable {W : Type u} [Fintype W] [DecidableEq W] (X : Model a d b w)
    (T : (V → F) ≃ₗ[F] (W → F))

omit [DecidableEq W] in
theorem transport (g : H) (R : Matrix W W F)
    (he : ∀ x, R *ᵥ T x = T (a g *ᵥ x)) :
    R * X.columns T = X.columns T * diagonal (fun i ↦ (b i g).val) := by
  ext y i
  have hx : a g *ᵥ X.U.col i = (b i g).val • X.U.col i := by
    funext z
    rw [Pi.smul_apply,smul_eq_mul,mul_comm]
    exact X.toEigenframe.value g z i
  rw [Matrix.mul_diagonal]
  change (R *ᵥ (X.columns T).col i) y = (X.columns T).col i y * _
  rw [X.column,he,hx,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

omit [DecidableEq W] in
theorem equation (α : F ≃+* F) (ha : Defined a d b α) (R : Matrix W W F)
    (c : ℤ → F) (he : ∀ j v, d j *ᵥ v = v → R *ᵥ (α ∘ T v) = c j • T (α ∘ v)) :
    R * (X.columns T).map α.toRingHom =
    X.columns T * diagonal (fun i ↦ c (w i)) := by
  ext y i
  have hi : α ∘ X.U.col i = X.U.col i := funext (X.fixed α ha i)
  rw [Matrix.mul_diagonal]
  change (R *ᵥ (α ∘ (X.columns T).col i)) y = (X.columns T).col i y * _
  rw [X.column,he (w i) _ (X.degree i),hi,Pi.smul_apply,smul_eq_mul,mul_comm]

end Model

end Descent
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.ExtendingAGradedFibreToTheCompletedAlgebraicClosure
section


/-! # Extending the symmetry operators, degree projectors and characters together -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 450000
namespace Descent
variable {F V I : Type u} [Field F] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {U : Matrix V I F} {L : Matrix I V F}

variable {A E O H : Type u} [CommRing A] [Field E] [CommRing O] [CommGroup H]
    {B : HodgeAction H V A} {g : A →+* E} {f : O →+* E} {b : I → H →* Oˣ} {w : I → ℤ}

def push (f : O →+* F) (b : I → H →* Oˣ) (i : I) : H →* Fˣ :=
  (Units.map f.toMonoidHom).comp (b i)

def extendSplit (S : Split B g f b w) (k : E →+* F) :
    Splitting (fun z ↦ (k.comp g).mapMatrix (B.a z))
      (fun j ↦ (k.comp g).mapMatrix (B.d j)) (push (k.comp f) b) w where
  U := S.U.map k
  L := S.L.map k
  ul := by rw [← Matrix.map_mul,S.ul,Matrix.map_one _ (map_zero k) (map_one k)]
  lu := by rw [← Matrix.map_mul,S.lu,Matrix.map_one _ (map_zero k) (map_one k)]
  eigen z := by
    change (g.mapMatrix (B.a z)).map k * S.U.map k = _
    rw [← Matrix.map_mul,S.eigen,Matrix.map_mul]
    have he : (diagonal (fun i ↦ f (b i z).val)).map k =
        diagonal (fun i ↦ k (f (b i z).val)) := Matrix.diagonal_map (map_zero k)
    rw [he]
    rfl
  grade j := by
    change (g.mapMatrix (B.d j)).map k * S.U.map k = _
    rw [← Matrix.map_mul,S.degrees,Matrix.map_mul]
    congr 1
    rw [Matrix.diagonal_map (map_zero k)]
    simp

end Descent
end BUFM.Dwork.DualPair.Integral.Bundle

end
end


-- Positive.AComparisonOfTheGradedHodgeSpaceWithTheEtaleStalk
section


/-! # The Hodge–Tate comparison on the whole graded fibre -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

structure GradedComparison (T : IntegralStalk X δ p) (J : Path δ pr Q') (β : K)
    (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m)
    (Z : CompletionData ((localMap V).comp κ.toRingHom)) (τ : AlgebraicClosure K →+* Closure V.D) where
  variation : Diagonal.Variation (labels D e) (localMap V)
    (Hodge.label (RingHom.id (Closure V.D)) τ β) (localMap V ξ.val)
  overK : ∀ z i j, ∃ x : K, variation.point (variation.B.a z i j) = τ (algebraMap K _ x)
  degrees : ∀ m i j, ∃ x : K, variation.point (variation.B.d m i j) = τ (algebraMap K _ x)
  period : (variation.V → Z.C) ≃ₗ[Z.C] (X.W → Z.C)
  natural : ∀ (z : symmetry (labels D e) N) v,
    (Int.castRingHom Z.C).mapMatrix (X.a z.val) *ᵥ period v =
      period (((Z.i.comp variation.point).mapMatrix
        (variation.B.a (matchGroup (labels D e) hz hx z))) *ᵥ v)
  comparison : ∀ (α : Z.C ≃+* Z.C), Continuous α →
    (∀ z : ℤ_[p], α (Z.i (localMap V (κ z))) = Z.i (localMap V (κ z))) →
    ∀ g : GK K, (∀ x, α (Z.i (τ x)) = Z.i (τ (actOn g x))) →
    ∀ (j : ℤ) (v : variation.V → Z.C),
      (Z.i.comp variation.point).mapMatrix (variation.B.d j) *ᵥ v = v →
      (Z.i.comp (intoClosure (V:=V) κ.toRingHom)).mapMatrix (T.matrixAt (J.inside g)) *ᵥ
        (α ∘ period v) = Z.i (localMap V (κ (((epsilon K p g)^(-j)).val))) • period (α ∘ v)

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.GaloisInvarianceOfTheGradedOperatorsOverTheFieldOfTheSection
section


/-! # Galois fixes the operators defined over the field of the section -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

namespace GradedComparison
variable {T J κ hx}
    {Z : CompletionData ((localMap V).comp κ.toRingHom)}
    {τ : AlgebraicClosure K →+* Closure V.D}
    (Y : T.GradedComparison J β κ hx Z τ)

def split :=
  Bundle.Descent.extendSplit Y.variation.fibre Z.i

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in
theorem defined (α : Z.C ≃+* Z.C)
    (hα : ∀ z : ℤ_[p], α (Z.i (localMap V (κ z))) = Z.i (localMap V (κ z)))
    (g : GK K) (hg : ∀ x, α (Z.i (τ x)) = Z.i (τ (actOn g x))) :
    Bundle.Descent.Defined
      (fun z ↦ (Z.i.comp Y.variation.point).mapMatrix (Y.variation.B.a z))
      (fun j ↦ (Z.i.comp Y.variation.point).mapMatrix (Y.variation.B.d j))
      (Bundle.Descent.push (Z.i.comp (localMap V)) Y.variation.b) α := by
  constructor
  · intro z
    ext i j
    obtain ⟨x,hx⟩ := Y.overK z i j
    simp only [RingHom.mapMatrix_apply,map_apply,RingHom.comp_apply,hx]
    change α (Z.i (τ (algebraMap K _ x))) = _
    rw [hg,AlgEquiv.commutes]
  · intro m
    ext i j
    obtain ⟨x,hx⟩ := Y.degrees m i j
    simp only [RingHom.mapMatrix_apply,map_apply,RingHom.comp_apply,
      hx]
    change α (Z.i (τ (algebraMap K _ x))) = _
    rw [hg,AlgEquiv.commutes]
  · intro i z
    change α (Z.i (localMap V (Y.variation.b i z).val)) = _
    obtain ⟨x,he⟩ := κ.surjective (Y.variation.b i z).val
    exact (show α (Z.i (localMap V (Y.variation.b i z).val)) =
      Z.i (localMap V (Y.variation.b i z).val) by rw [← he,hα])

end GradedComparison

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TheRationalHodgeTateMatrixFromTheFullGradedComparison
section


/-! # One simultaneous comparison for all Galois elements and all the graded pieces -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

namespace GradedComparison
variable {T J κ hx}
    {Z : CompletionData ((localMap V).comp κ.toRingHom)}
    {τ : AlgebraicClosure K →+* Closure V.D}
    (Y : T.GradedComparison J β κ hx Z τ)

include Y

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in
theorem recover : Nonempty (T.RationalHT J β κ hx Z τ) := by
  haveI : CharZero Z.C := charZero_of_injective_ringHom Z.i.injective
  obtain ⟨M⟩ := Y.split.fixedBasis
  let A : basisOnBetti X hx (Z.i.comp (localMap V)) Y.variation.b := {
    U := M.columns Y.period
    L := M.rows Y.period
    ul := M.ul' Y.period
    lu := M.lu' Y.period
    eigen := fun z ↦ M.transport Y.period (matchGroup (labels D e) hz hx z)
      _ (Y.natural z) }
  refine ⟨Y.variation,A,?_⟩
  intro α hc hα g hg
  exact M.equation Y.period α (Y.defined α hα g hg)
    ((Z.i.comp (intoClosure (V:=V) κ.toRingHom)).mapMatrix (T.matrixAt (J.inside g)))
    (fun j ↦ Z.i (localMap V (κ (((epsilon K p g)^(-j)).val)))) (Y.comparison α hc hα g hg)

end GradedComparison

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TheLabelledHodgeTateComparisonsWithoutAChosenEtaleBasis
section


/-! # The comparison at every embedding without a selected period frame -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def gradedHodge (β : K) (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) : Prop :=
  ∃ Z : CompletionData ((localMap V).comp κ.toRingHom),
    ∀ τ : AlgebraicClosure K →+* Closure V.D, Nonempty (T.GradedComparison J β κ hx Z τ)

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in
theorem gradedHodge.rational (h : T.gradedHodge J β κ hx) : T.rationalHodge J β κ hx := by
  obtain ⟨Z,hZ⟩ := h
  refine ⟨Z,fun τ ↦ ?_⟩
  obtain ⟨Y⟩ := hZ τ
  exact Y.recover

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end
