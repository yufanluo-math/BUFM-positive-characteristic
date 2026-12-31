import CoreBatch10327
import Mathlib.FieldTheory.Galois.Basic
import CoreBatch10377
import Mathlib.LinearAlgebra.TensorProduct.Pi
import CoreBatch00331
import CoreBatch10294
import CoreBatch10301
import CoreBatch10358
import CoreBatch10410
import CoreBatch10405
import CoreBatch10326
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra


-- Positive.OneFiniteGaloisCoefficientFieldForAnInvertibleMatrix
section



/-! # A common finite normal extension for an invertible matrix and given scalars -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.ScalarExtension
open Matrix Module IntermediateField Filter Topology
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 300000

variable {k : Type v} [Field k] {F R : Type u} [Field F] [Algebra k F]
    [CommRing R] [Algebra k R] {E : IntermediateField k F} {ι : Type w}
    [Fintype ι] [DecidableEq ι]

theorem invertible_support (X : GL ι (F ⊗[k] R)) :
    ∃ S : Finset F, ∀ E : IntermediateField k F, (∀ a ∈ S, a ∈ E) →
      ∃ Y : GL ι (E ⊗[k] R), (includeField E R).mapMatrix Y.val = X.val := by
  obtain ⟨S,hS⟩ := finite_matrix_support X.val
  obtain ⟨T,hT⟩ := finite_matrix_support X⁻¹.val
  refine ⟨S ∪ T,?_⟩
  intro E h
  obtain ⟨M,hM⟩ := hS E (fun i hi ↦ h i (Finset.mem_union_left T hi))
  obtain ⟨N,hN⟩ := hT E (fun i hi ↦ h i (Finset.mem_union_right S hi))
  have hi : Function.Injective ((includeField E R).mapMatrix (m:=ι)) :=
    Matrix.map_injective (includeField_injective _ _)
  refine ⟨⟨M,N,hi ?_,hi ?_⟩,hM⟩
  · rw [map_mul,hM,hN,Units.mul_inv,map_one]
  · rw [map_mul,hN,hM,Units.inv_mul,map_one]

theorem finite_galois [CharZero k] [IsAlgClosure k F] (S : Finset F)
    (L : IntermediateField k F) [FiniteDimensional k L] :
    ∃ E : IntermediateField k F, FiniteDimensional k E ∧ IsGalois k E ∧
      L ≤ E ∧ ∀ a ∈ S, a ∈ E := by
  let D := IntermediateField.adjoin k (↑S : Set F)
  haveI : FiniteDimensional k D := IntermediateField.finiteDimensional_adjoin
    (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  let T := L ⊔ D
  haveI : FiniteDimensional k T := by unfold T; infer_instance
  refine ⟨normalClosure k T F,inferInstance,inferInstance,
    le_trans le_sup_left (le_normalClosure T),?_⟩
  intro a ha
  exact (le_normalClosure T) ((show D ≤ T from le_sup_right) (subset_adjoin k _ ha))

end BUFM.PositiveBG.Crystalline.ScalarExtension

end
end


-- Positive.DescendingThePeriodEquationToAFiniteCoefficientField
section


/-! # Equivariance under passage to a finite field of definition -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.ScalarExtension
open Matrix Module IntermediateField Filter Topology
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 300000

variable {k : Type v} [Field k] {F R : Type u} [Field F] [Algebra k F]
    [CommRing R] [Algebra k R] {E : IntermediateField k F} {ι : Type w}
    [Fintype ι] [DecidableEq ι]

def fixedBasis (σ : R →ₐ[k] R) (M : Matrix ι ι F)
    (X : GL ι (F ⊗[k] R)) :=
  (algebraMap F (F ⊗[k] R)).mapMatrix M *
    (extend F σ).toRingHom.mapMatrix X.val = X.val

theorem include_extend (σ : R →ₐ[k] R) (x : E ⊗[k] R) :
    includeField E R (extend E σ x) = extend F σ (includeField E R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a r =>
    rw [includeField_tmul,extend,extend,Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul,includeField_tmul]
    rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy,← map_add,← map_add]

theorem fixedBasis.descend {σ : R →ₐ[k] R} {M : Matrix ι ι F} {N : Matrix ι ι E}
    {X : GL ι (F ⊗[k] R)} {Y : GL ι (E ⊗[k] R)}
    (h : fixedBasis σ M X) (hm : E.val.toRingHom.mapMatrix N = M)
    (hy : (includeField E R).mapMatrix Y.val = X.val) :
    fixedBasis σ N Y := by
  have he : (includeField E R).comp (algebraMap E (E ⊗[k] R)) =
      (algebraMap F (F ⊗[k] R)).comp E.val.toRingHom :=
    RingHom.ext fun a ↦ includeField_tmul a 1
  have ha : (includeField E R).comp (extend E σ).toRingHom =
      (extend F σ).toRingHom.comp (includeField E R) :=
    RingHom.ext fun x ↦ include_extend σ x
  have hi : Function.Injective ((includeField E R).mapMatrix (m:=ι)) :=
    Matrix.map_injective (includeField_injective _ _)
  unfold fixedBasis
  apply hi
  rw [map_mul,← RingHom.comp_apply,RingHom.mapMatrix_comp,he,
    ← RingHom.comp_apply (includeField E R).mapMatrix,RingHom.mapMatrix_comp,ha,
    ← RingHom.mapMatrix_comp,← RingHom.mapMatrix_comp,RingHom.comp_apply,
    RingHom.comp_apply,hm,hy]
  exact h

end BUFM.PositiveBG.Crystalline.ScalarExtension

end
end


-- Positive.ACommonFiniteModelOfTheLocalActionAndItsPeriodBasis
section


/-! # The coefficient model of a locally trivialized representation -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.ScalarExtension
open Matrix Module IntermediateField Filter Topology
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 300000

variable {k : Type v} [Field k] {F R : Type u} [Field F] [Algebra k F]
    [CommRing R] [Algebra k R] {E : IntermediateField k F} {ι : Type w}
    [Fintype ι] [DecidableEq ι]

variable {H : Type u} [Group H]

theorem matrix_model (s : H →* Matrix ι ι F) (h : ∀ g i j, s g i j ∈ E) :
    ∃ r : H →* Matrix ι ι E, ∀ g, E.val.toRingHom.mapMatrix (r g) = s g := by
  let r (g : H) : Matrix ι ι E := Matrix.of fun i j ↦ ⟨s g i j,h g i j⟩
  have hi : Function.Injective (E.val.toRingHom.mapMatrix (m:=ι)) :=
    Matrix.map_injective E.val.injective
  have he (g : H) : E.val.toRingHom.mapMatrix (r g) = s g := rfl
  refine ⟨⟨⟨r,hi ?_⟩,fun g a ↦ hi ?_⟩,he⟩
  · rw [he,map_one,map_one]
  · rw [map_mul,he,he,he,map_mul]

theorem common_model [CharZero k] [IsAlgClosure k F]
    (s : H →* Matrix ι ι F) (L : IntermediateField k F) [FiniteDimensional k L]
    (hs : ∀ g i j, s g i j ∈ L) (X : GL ι (F ⊗[k] R)) :
    ∃ E : IntermediateField k F, FiniteDimensional k E ∧ IsGalois k E ∧ L ≤ E ∧
      ∃ (r : H →* Matrix ι ι E) (Y : GL ι (E ⊗[k] R)),
        (∀ g, E.val.toRingHom.mapMatrix (r g) = s g) ∧
        (includeField E R).mapMatrix Y.val = X.val ∧
        ∀ g (σ : R →ₐ[k] R), fixedBasis σ (s g) X → fixedBasis σ (r g) Y := by
  obtain ⟨S,hS⟩ := invertible_support X
  obtain ⟨E,hd,hg,hl,he⟩ := finite_galois S L
  obtain ⟨Y,hY⟩ := hS E he
  obtain ⟨r,hr⟩ := matrix_model s (fun g i j ↦ hl (hs g i j))
  exact ⟨E,hd,hg,hl,r,Y,hr,hY,fun g _ h ↦ h.descend (hr g) hY⟩

end BUFM.PositiveBG.Crystalline.ScalarExtension

end
end


-- Positive.InterchangingThePeriodAndCoefficientFactors
section




/-! # The trivializing matrix after reversing the tensor factors -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.ScalarExtension
open Matrix Module IntermediateField Filter Topology
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 300000

variable {k : Type v} [Field k] {F R : Type u} [Field F] [Algebra k F]
    [CommRing R] [Algebra k R] {E : IntermediateField k F} {ι : Type u}
    [Fintype ι] [DecidableEq ι]

open BUFM.Periods.Weil.RationalDescent
variable {L : Type u} [Field L] [Algebra k L] {H : Type u} [Group H]
  {M : Matrix ι ι L} {X : GL ι (L ⊗[k] R)} {σ : R →ₐ[k] R}

def flip (k : Type v) [Field k] (L R : Type u) [Field L] [CommRing R]
    [Algebra k L] [Algebra k R] : L ⊗[k] R →+* R ⊗[k] L :=
  (Algebra.TensorProduct.comm k L R).toRingEquiv.toRingHom

def coefficients (k : Type v) [Field k] (L R : Type u) [Field L] [CommRing R]
    [Algebra k L] [Algebra k R] : L →+* R ⊗[k] L :=
  Algebra.TensorProduct.includeRight.toRingHom

def raw (L : Type u) [Field L] [Algebra k L] (σ : R →ₐ[k] R) :
    R ⊗[k] L →+* R ⊗[k] L :=
  (Algebra.TensorProduct.map σ (AlgHom.id k L)).toRingHom

theorem flip_tensor (x : L) (a : R) :
    flip k L R (x ⊗ₜ[k] a) = a ⊗ₜ[k] x := Algebra.TensorProduct.comm_tmul k x a

theorem raw_tensor (x : L) (a : R) :
    raw L σ (a ⊗ₜ[k] x) = σ a ⊗ₜ[k] x := Algebra.TensorProduct.map_tmul _ _ _ _

theorem flip_equivariant (σ : R →ₐ[k] R) :
    (flip k L R).comp (extend L σ).toRingHom = (raw L σ).comp (flip k L R) := by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x a =>
    change flip k L R (Algebra.TensorProduct.map (AlgHom.id L L) σ (x ⊗ₜ[k] a)) =
      raw L σ (flip k L R (x ⊗ₜ[k] a))
    rw [Algebra.TensorProduct.map_tmul,flip_tensor,flip_tensor,raw_tensor]
    rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy]

def reverseBasis (X : GL ι (L ⊗[k] R)) : GL ι (R ⊗[k] L) :=
  GeneralLinearGroup.map (flip k L R) X

theorem fixedBasis.reverse (h : fixedBasis σ M X) :
    (coefficients k L R).mapMatrix M * (raw L σ).mapMatrix (reverseBasis X).val =
      (reverseBasis X).val := by
  have he : (flip k L R).comp (algebraMap L (L ⊗[k] R)) = coefficients k L R :=
    RingHom.ext fun x ↦ flip_tensor x 1
  have hh := congrArg (flip k L R).mapMatrix h
  rw [map_mul,← RingHom.comp_apply,RingHom.mapMatrix_comp,he,
    ← RingHom.comp_apply (flip k L R).mapMatrix,RingHom.mapMatrix_comp,
    flip_equivariant,← RingHom.mapMatrix_comp,RingHom.comp_apply] at hh
  exact hh

end BUFM.PositiveBG.Crystalline.ScalarExtension

end
end


-- Positive.TheRationalActionOnAColumnOfPeriods
section


/-! # The action on the restriction of scalars of the representation -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.ScalarExtension
open Matrix Module IntermediateField Filter Topology
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 300000

variable {k : Type v} [Field k] {F R : Type u} [Field F] [Algebra k F]
    [CommRing R] [Algebra k R] {E : IntermediateField k F} {ι : Type u}
    [Fintype ι] [DecidableEq ι]

open BUFM.Periods.Weil.RationalDescent
variable {L : Type u} [Field L] [Algebra k L] {H : Type u} [Group H]
  {M : Matrix ι ι L} {X : GL ι (L ⊗[k] R)} {σ : R →ₐ[k] R}

def splitColumn (k : Type v) [Field k] (L R ι : Type u) [Field L] [CommRing R]
    [Algebra k L] [Algebra k R] [Fintype ι] [DecidableEq ι] :
    R ⊗[k] (ι → L) ≃ₗ[R] (ι → R ⊗[k] L) :=
  TensorProduct.piRight k R R (fun _ : ι ↦ L)

theorem splitColumn_pure (a : R) (y : ι → L) :
    splitColumn k L R ι (a ⊗ₜ[k] y) = (fun j ↦ a ⊗ₜ[k] y j) :=
  TensorProduct.piRightHom_tmul k R R (fun _ : ι ↦ L) a y

theorem coefficient_action (M : Matrix ι ι L) (a : R) (y : ι → L) :
    (coefficients k L R).mapMatrix M *ᵥ (fun j ↦ a ⊗ₜ[k] y j) =
      (fun i ↦ a ⊗ₜ[k] (M *ᵥ y) i) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  change (1 : R) ⊗ₜ[k] M i j * (a ⊗ₜ[k] y j) = a ⊗ₜ[k] (M i j * y j)
  rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]

theorem splitColumn_op (σ : R →ₐ[k] R) (M : Matrix ι ι L) (x : R ⊗[k] (ι → L)) :
    splitColumn k L R ι (operate σ (M.mulVecLin.restrictScalars k) x) =
      (coefficients k L R).mapMatrix M *ᵥ (raw L σ ∘ splitColumn k L R ι x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    rw [operate_tmul,splitColumn_pure,splitColumn_pure]
    rw [show raw L σ ∘ (fun j ↦ a ⊗ₜ[k] y j) = fun j ↦ σ a ⊗ₜ[k] y j from
      funext (fun j ↦ raw_tensor _ _),coefficient_action]
    rfl
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,← mulVec_add,map_add]
    apply congrArg (fun w ↦ (coefficients k L R).mapMatrix M *ᵥ w)
    exact funext fun i ↦ (map_add (raw L σ) _ _).symm

theorem splitColumn_scalar (σ : R →ₐ[k] R) (x : R ⊗[k] (ι → L)) :
    splitColumn k L R ι (operate σ LinearMap.id x) = raw L σ ∘ splitColumn k L R ι x := by
  have h := splitColumn_op σ (1 : Matrix ι ι L) x
  have he : (1 : Matrix ι ι L).mulVecLin.restrictScalars k = LinearMap.id :=
    LinearMap.ext fun y ↦ one_mulVec y
  rw [he,map_one,one_mulVec] at h
  exact h

end BUFM.PositiveBG.Crystalline.ScalarExtension

end
end


-- Positive.AFullRationalPeriodBasisByRestrictionOfScalars
section


/-! # Trivializing the entire rational representation at once -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.ScalarExtension
open Matrix Module IntermediateField Filter Topology
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 300000

variable {k : Type v} [Field k] {F R : Type u} [Field F] [Algebra k F]
    [CommRing R] [Algebra k R] {E : IntermediateField k F} {ι : Type u}
    [Fintype ι] [DecidableEq ι]

open BUFM.Periods.Weil.RationalDescent
variable {L : Type u} [Field L] [Algebra k L] {H : Type u} [Group H]
  {M : Matrix ι ι L} {X : GL ι (L ⊗[k] R)} {σ : R →ₐ[k] R}

def rationalMap (X : GL ι (L ⊗[k] R)) : R ⊗[k] (ι → L) ≃ₗ[R] R ⊗[k] (ι → L) :=
  (splitColumn k L R ι).trans
    (((GeneralLinearGroup.toLin (reverseBasis X)).toLinearEquiv.restrictScalars R).trans
      (splitColumn k L R ι).symm)

theorem rationalMap_split (X : GL ι (L ⊗[k] R)) (x : R ⊗[k] (ι → L)) :
    splitColumn k L R ι (rationalMap X x) =
      (reverseBasis X).val *ᵥ splitColumn k L R ι x := by
  rw [rationalMap,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem fixedBasis.rational (h : fixedBasis σ M X) (x : R ⊗[k] (ι → L)) :
    operate σ (M.mulVecLin.restrictScalars k) (rationalMap X x) =
      rationalMap X (operate σ LinearMap.id x) := by
  apply (splitColumn k L R ι).injective
  rw [splitColumn_op,rationalMap_split,rationalMap_split,splitColumn_scalar]
  have hm (v : ι → R ⊗[k] L) :
      raw L σ ∘ ((reverseBasis X).val *ᵥ v) =
        (raw L σ).mapMatrix (reverseBasis X).val *ᵥ (raw L σ ∘ v) :=
    funext fun i ↦ RingHom.map_mulVec _ _ _ i
  rw [hm,mulVec_mulVec,h.reverse]

theorem fixedBasis.all_periods (h : fixedBasis σ M X) (x : ι → L) :
    operate σ (M.mulVecLin.restrictScalars k) (rationalMap X (1 ⊗ₜ[k] x)) =
      rationalMap X (1 ⊗ₜ[k] x) := by
  rw [h.rational,operate_tmul,map_one,LinearMap.id_apply]

end BUFM.PositiveBG.Crystalline.ScalarExtension

end
end


-- Positive.ChangingTheIndexTypeOfAFullInvariantPeriodBasis
section


/-! # An invariant trivialization on a larger universe of indices -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.ScalarExtension
open Matrix Module IntermediateField Filter Topology
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 300000

variable {k : Type v} [Field k] {F R : Type u} [Field F] [Algebra k F]
    [CommRing R] [Algebra k R] {E : IntermediateField k F} {ι : Type w}
    [Fintype ι] [DecidableEq ι]

variable {J : Type u} [Fintype J] [DecidableEq J]

def along (e : ι ≃ J) (X : GL ι (F ⊗[k] R)) : GL J (F ⊗[k] R) :=
  Units.map (Matrix.reindexAlgEquiv F (F ⊗[k] R) e).toMulEquiv.toMonoidHom X

theorem fixedBasis.along {X : GL ι (F ⊗[k] R)} {σ : R →ₐ[k] R}
    {M : Matrix ι ι F} (h : fixedBasis σ M X) (e : ι ≃ J) :
    fixedBasis σ (Matrix.reindexAlgEquiv F F e M) (ScalarExtension.along e X) := by
  have he := congrArg (Matrix.reindexAlgEquiv F (F ⊗[k] R) e) h
  rw [map_mul] at he
  exact he

end BUFM.PositiveBG.Crystalline.ScalarExtension

end
end


-- Positive.TheRationalCrystallineInvariantSpaceOverTheUnramifiedField
section



/-! # The fixed vectors in an invariant period basis -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline
open Matrix Module Reduction Primes OrderedFlag ScalarExtension BUFM.Periods.Weil.RationalDescent
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000

namespace RationalPeriods
variable {k : Type v} [Field k] {G W : Type u} {I : Type w} [Group G]
  [AddCommGroup W] [Module k W] (D : RationalPeriods k G)
  (A : G → W →ₗ[k] W) [Fintype I]
local notation "T" => D.R ⊗[k] W

scoped instance scalarsOnTensor : Module D.F T := Module.compHom T D.j.toRingHom

def invariantsUnder : Submodule D.F T where
  carrier := {x | ∀ g, operate (D.σ g).toAlgHom (A g) x = x}
  zero_mem' g := map_zero _
  add_mem' {x y} hx hy g := by rw [map_add,hx g,hy g]
  smul_mem' a x hx g := by
    change operate _ _ (D.j a • x) = D.j a • x
    rw [operate_semi,hx g,show (D.σ g).toAlgHom (D.j a) = D.j a from
      (D.fixed _).mpr ⟨a,rfl⟩ g]

variable (b : Basis I D.R (D.R ⊗[k] W)) (h : ∀ i, b i ∈ D.invariantsUnder A)
include h

theorem coordinates_action (g : G) (f : I → D.R) :
    operate (D.σ g).toAlgHom (A g) (b.equivFun.symm f) =
      b.equivFun.symm ((D.σ g) ∘ f) := by
  rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [operate_semi,h i g]
  rfl

theorem coefficients_fixed (f : I → D.R) :
    b.equivFun.symm f ∈ D.invariantsUnder A ↔ ∃ a : I → D.F, D.j ∘ a = f := by
  constructor
  · intro hf
    have fix (i : I) : ∀ g, D.σ g (f i) = f i := by
      intro g
      have e := (D.coordinates_action A b h g f).symm.trans (hf g)
      exact congrFun (b.equivFun.symm.injective e) i
    choose a ha using fun i ↦ (D.fixed (f i)).mp (fix i)
    exact ⟨a,funext ha⟩
  rintro ⟨a,rfl⟩ g
  rw [D.coordinates_action A b h]
  exact congrArg b.equivFun.symm (funext fun i ↦ (D.fixed _).mpr ⟨a i,rfl⟩ g)

end RationalPeriods

end BUFM.PositiveBG.Crystalline

end
end


-- Positive.DimensionOfTheFixedSpaceInARationalPeriodBasis
section


/-! # Descent of an invariant basis and the dimension of the crystalline period space -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline
open Matrix Module Reduction Primes OrderedFlag ScalarExtension BUFM.Periods.Weil.RationalDescent
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000

namespace RationalPeriods
variable {k : Type v} [Field k] {G W : Type u} {I : Type w} [Group G]
  [AddCommGroup W] [Module k W] (D : RationalPeriods k G)
  (A : G → W →ₗ[k] W) [Fintype I]

variable (b : Basis I D.R (D.R ⊗[k] W)) (h : ∀ i, b i ∈ D.invariantsUnder A)
include h

theorem dimension_of_fixed_basis :
    finrank D.F (D.invariantsUnder A) = Fintype.card I := by
  let e : (I → D.F) →ₗ[D.F] D.invariantsUnder A := {
    toFun := fun a ↦ ⟨b.equivFun.symm (D.j ∘ a),
      (D.coefficients_fixed A b h _).mpr ⟨a,rfl⟩⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      change b.equivFun.symm (D.j ∘ (x+y)) =
        b.equivFun.symm (D.j ∘ x) + b.equivFun.symm (D.j ∘ y)
      rw [← map_add]
      exact congrArg b.equivFun.symm (funext fun i ↦ map_add D.j (x i) (y i))
    map_smul' := by
      intro c x
      apply Subtype.ext
      change b.equivFun.symm (D.j ∘ (c • x)) = D.j c • b.equivFun.symm (D.j ∘ x)
      rw [← map_smul]
      exact congrArg b.equivFun.symm (funext fun i ↦ map_mul D.j c (x i)) }
  have bij : Function.Bijective e := by
    constructor
    · intro x y he
      have eq : b.equivFun.symm (D.j ∘ x) = b.equivFun.symm (D.j ∘ y) := congrArg Subtype.val he
      exact funext fun i ↦ D.j.injective (congrFun (b.equivFun.symm.injective eq) i)
    intro x
    have hx : b.equivFun.symm (b.equivFun x.val) ∈ D.invariantsUnder A := by
      rw [LinearEquiv.symm_apply_apply]
      exact x.prop
    obtain ⟨a,ha⟩ := (D.coefficients_fixed A b h _).mp hx
    refine ⟨a,Subtype.ext ?_⟩
    change b.equivFun.symm (D.j ∘ a) = x.val
    rw [ha,LinearEquiv.symm_apply_apply]
  exact (LinearEquiv.ofBijective e bij).finrank_eq.symm.trans (Module.finrank_pi _)

end RationalPeriods

end BUFM.PositiveBG.Crystalline

end
end


-- Positive.CrystallineDimensionAfterForgettingTheCoefficientField
section



/-! # Crystallinity on the full restriction of scalars -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline
open Matrix Module Reduction Primes OrderedFlag ScalarExtension BUFM.Periods.Weil.RationalDescent
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K] [NumberField K]

open RationalPeriods

def crystallineDimension (B : RationalTheory.{u}) (κ : ℤ_[p] →+* V.D)
    (r : GK K → Matrix ι ι V.D) : Prop :=
  letI := (rationalScalar κ).toAlgebra
  ∀ (v : atPrime K p) (w : RootIdeal K) (hw : Above w v.val),
    let D := B.atPlace v w hw
    finrank D.F (D.invariantsUnder (fun g ↦
      ((inc V).mapMatrix (r g.val)).mulVecLin.restrictScalars ℚ_[p])) =
    finrank ℚ_[p] (ι → FractionRing V.D)

theorem rationalComparison.dimension {B : RationalTheory.{u}} {κ : ℤ_[p] →+* V.D}
    {r : GK K → Matrix ι ι V.D}
    (hf : letI := (rationalScalar κ).toAlgebra
          Module.Finite ℚ_[p] (FractionRing V.D))
    (h : rationalComparison B κ r) : crystallineDimension B κ r := by
  letI := (rationalScalar κ).toAlgebra
  haveI : Module.Finite ℚ_[p] (FractionRing V.D) := hf
  intro v w hw
  let D := B.atPlace v w hw
  obtain ⟨X,hX⟩ := h v w hw
  let b := Module.finBasis ℚ_[p] (ι → FractionRing V.D)
  let b' := (b.baseChange D.R).map (rationalMap X)
  let A := fun g : decomp w ↦ ((inc V).mapMatrix (r g.val)).mulVecLin.restrictScalars ℚ_[p]
  have he : ∀ i, b' i ∈ D.invariantsUnder A := by
    intro i g
    have hfix : fixedBasis (D.σ g).toAlgHom ((inc V).mapMatrix (r g.val)) X := hX g
    unfold b'
    rw [Basis.map_apply, Basis.baseChange_apply]
    exact hfix.all_periods (b i)
  have eq := D.dimension_of_fixed_basis A b' he
  rw [Fintype.card_fin] at eq
  exact eq

end BUFM.PositiveBG.Crystalline

end
end


-- Positive.TheAdequacyBoundWithItsMaximumDimension
section


/-! # Adequacy with the numerical hypothesis of BLGGT, Proposition 2.1.2 -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual
open Matrix Module SingleBlock
universe u v
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000
variable {ι F : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {H N : Subgroup (GL ι F)} {U V W Z : Submodule F (ι → F)}
    {ℓ : ℕ}


/-- The maximum is taken over irreducible submodules on restriction
to the subgroup generated by elements of ℓ-power order. -/
def WithMaximum.{a} : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {ι F : Type a} [Fintype ι] [LinearOrder ι]
    [Field F] [CharP F ℓ] [IsAlgClosed F] [Algebra (ZMod ℓ) F]
    [Algebra.IsAlgebraic (ZMod ℓ) F] {H : Subgroup (GL ι F)}, Finite H →
    0 < Fintype.card ι → Simple H → ∀ d : ℕ,
    IsGreatest (submoduleSizes (powerSubgroup H ℓ)) d →
      2*(d + 1) ≤ ℓ → Adequate H ℓ

theorem WithMaximum.all (h : WithMaximum.{u}) : LargePrimeTheorem.{u} := by
  intro ℓ _ ι F _ _ _ _ _ _ _ H hf hn hs hb
  obtain ⟨Z,hZ⟩ := irreducible_below (generated H ℓ) hn
  have hm := greatest_sizes hs (normalize_generated H ℓ) hZ
  refine h hf hn hs _ ?_ (hb Z (bottom_section.mp hZ))
  rw [← generated_eq]
  exact hm.1
end BUFM.PositiveBG.SinglePlace.LargeResidual

end
end


-- Positive.TheImageOfTheSubgroupGeneratedByAllSylows
section



/-! # The image of the closed subgroup generated by all Sylow pro-ℓ subgroups -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual
open Matrix Module SingleBlock
universe u v
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000
variable {ι F : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {H N : Subgroup (GL ι F)} {U V W Z : Submodule F (ι → F)}
    {ℓ : ℕ}

namespace CompactSylow
variable {G T D : Type u} [Group G] [Group T] [Group D]
    [TopologicalSpace G] [IsTopologicalGroup G] {f : G →* T} {g : G →* D}
    {x y : G} {P : Subgroup G}

def unionOfSylows (G : Type u) [Group G] [TopologicalSpace G] (ℓ : ℕ) : Set G :=
  {x | ∃ P : Subgroup G, Maximal (Pro ℓ) P ∧ x ∈ P}

def sylowPart (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ℓ : ℕ) := (Subgroup.closure (unionOfSylows G ℓ)).topologicalClosure

theorem map_closed (P : Subgroup G) (hf : IsLocallyConstant f) :
    P.topologicalClosure.map f = P.map f := by
  refine le_antisymm ?_ (Subgroup.map_mono P.le_topologicalClosure)
  rintro _ ⟨x,hx,rfl⟩
  exact pick hf (show x ∈ closure (P : Set G) from hx)

theorem image_union [CompactSpace G] [Fact ℓ.Prime] (hf : IsLocallyConstant f) :
    f '' unionOfSylows G ℓ = {y | y ∈ f.range ∧ ∃ r : ℕ, y ^ (ℓ^r) = 1} := by
  ext y
  constructor
  · rintro ⟨x,⟨P,hP,hx⟩,rfl⟩
    exact ⟨⟨x,rfl⟩,hP.1.2 x hx f hf⟩
  · rintro ⟨⟨x,rfl⟩,h⟩
    obtain ⟨z,he,hz⟩ := lift_primary hf h
    exact ⟨z,extend_primary hz,he⟩

theorem image_generated [CompactSpace G] [Fact ℓ.Prime] {r : G →* GL ι F}
    (hr : IsLocallyConstant r) :
    (sylowPart G ℓ).map r = generated r.range ℓ := by
  rw [sylowPart,map_closed _ hr,MonoidHom.map_closure,image_union hr]
  rfl

end CompactSylow
end BUFM.PositiveBG.SinglePlace.LargeResidual

end
end


-- Positive.ThePresentationOnTheMaximalProPQuotient
section


/-! # Lifting a pro-p presentation to tests of the absolute group -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Demushkin.Primary
open Ordinary Primes Module
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
variable {p : ℕ} [Fact p.Prime] {G H : Type u} [Group G] [TopologicalSpace G]
    {r : Relation H} {x : H → G}

variable {T : Type u} [Group T] [Finite T]

omit [Fact p.Prime] in
theorem through_maximal (hp : IsPGroup p T) (f : G →* T) (hf : IsLocallyConstant f) :
    ∃ b : Q p G →* T, IsLocallyConstant b ∧ ∀ g, b (π p G g) = f g := by
  have h := max_pro (p:=p) (G:=G)
  let b := QuotientGroup.lift (N p G) f (by
    have hk := h.ker hp f hf
    rwa [QuotientGroup.ker_mk'] at hk)
  refine ⟨b,?_,fun _ ↦ rfl⟩
  apply Tame.open_iff.mp
  intro u
  apply h.onto.isOpen_preimage.mp
  exact hf.isOpen_fiber (b u)

omit [Fact p.Prime] in
theorem relator_of_presentation (h : Presented p r (π p G ∘ x)) : Relator p r x := by
  constructor
  · intro t
    obtain ⟨b,_,hb⟩ := through_maximal t.primary t.f t.locally
    have e : t.f ∘ x = b ∘ (π p G ∘ x) := funext fun j ↦ (hb (x j)).symm
    rw [e,← r.word_map,h.rel,map_one]
  intro U _ _ hp y hy
  obtain ⟨a,ha,he⟩ := h.lift hp y hy
  refine ⟨a.comp (π p G),⟨ha.comp_continuous max_pro.onto.continuous,he⟩,?_⟩
  rintro f ⟨hf,ef⟩
  obtain ⟨b,hb,hbe⟩ := through_maximal hp f hf
  have e : b = a := Marked.determined h.dense hb ha fun j ↦
    (hbe (x j)).trans ((ef j).trans (he j).symm)
  exact MonoidHom.ext fun g ↦ (hbe g).symm.trans (DFunLike.congr_fun e _)

omit [Fact p.Prime] in
theorem choose_representatives {u : H → Q p G} (h : Presented p r u) :
    ∃ x : H → G, Relator p r x := by
  choose x hx using fun j ↦ (max_pro (p:=p) (G:=G)).onto.surjective (u j)
  exact ⟨x,relator_of_presentation (by rwa [show π p G ∘ x = u from funext hx])⟩
end BUFM.PositiveBG.AtCoefficient.Demushkin.Primary

end
end


-- Positive.LabutesPresentationWithTheOrderOfTheRoots
section



/-! # The stated relation of Labute's Theorem 7 and its finite quotient formulation -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Demushkin.Primary
open Ordinary Primes Module
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
open Polynomial IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]

/-- Labute, Theorem 7, in the notation of Section 5. The type H indexes
the last d/2 pairs in the relation. Presented expresses the one-relator
presentation by its universal property on finite p-groups. -/
def LocalPresentation.{a} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type a) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F],
    (∃ z : F, IsPrimitiveRoot z p) → ∀ m : ℕ, (∃ z : F, IsPrimitiveRoot z (p^m)) →
    (∀ n, (∃ z : F, IsPrimitiveRoot z (p^n)) → n ≤ m) → p^m ≠ 2 →
    ∀ (H : Type a) [Fintype H], Fintype.card H * 2 = finrank ℚ_[p] F →
      ∃ x : Letters H → Q p (GK F), Presented p (relation H (p^m)) x

theorem LocalPresentation.labute (h : LocalPresentation.{u}) : Labute.{u} := by
  intro p _ F _ _ _ hz
  have hp : ∃ z : F, IsPrimitiveRoot z p :=
    ⟨hz.choose ^ p,hz.choose_spec.pow (pow_pos (Fact.out : p.Prime).pos 2) (pow_two p)⟩
  obtain ⟨d,hd⟩ := local_even hz
  have hdim : 2 ≤ finrank ℚ_[p] F := exponent_bound hz.choose_spec
  haveI : NeZero d := ⟨by omega⟩
  let H := ULift.{u} (Fin d)
  have hcard : Fintype.card H * 2 = finrank ℚ_[p] F := by
    rw [Fintype.card_ulift,Fintype.card_fin,hd,mul_two]
  obtain ⟨m,_,hm,hroot,hmax⟩ := local_primary hz
  have hne : p^m ≠ 2 := by rw [← hm]; exact (rootCount_gt_two hz).ne'
  obtain ⟨x,hx⟩ := h p F hp m hroot hmax hne H hcard
  rw [← hm] at hx
  obtain ⟨y,hy⟩ := choose_representatives hx
  exact ⟨H,inferInstance,inferInstance,rootCount p F,y,hcard,⟨m,hm.dvd⟩,hy⟩
end BUFM.PositiveBG.AtCoefficient.Demushkin.Primary

end
end


-- Positive.ThePrimeToPPartOfTheRootsOfUnityDetectsRationalInertia
section



/-! # Detecting the entire rational inertia group on roots of unity -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
namespace OverUnramified

open Filter Topology

def onIntegral (g : G p) : Inertial.O p ≃+* Inertial.O p where
  toFun := integralMap g
  invFun := integralMap g⁻¹
  left_inv x := Subtype.ext (g.symm_apply_apply x.val)
  right_inv x := Subtype.ext (g.apply_symm_apply x.val)
  map_add' _ _ := Subtype.ext (map_add g _ _)
  map_mul' _ _ := Subtype.ext (map_mul g _ _)

def torsionLift (x : maximalUnramified p) : Prop :=
  ∃ a : Inertial.O p, a.val = x.val ∧
    ∃ n : ℕ, 0 < n ∧ (n : residueClosure p) ≠ 0 ∧ a^n = 1

theorem root_lift {x : residueClosure p} (h : x ≠ 0) :
    ∃ a : Inertial.O p, ∃ y : maximalUnramified p, torsionLift y ∧
      a.val = y.val ∧ residue _ a = x := by
  obtain ⟨n,hn,hc,he⟩ := residue_exponent h
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,hz⟩ := rootsInTheIntegers p n hn
  obtain ⟨i,_,hi⟩ := (primitiveReduction hn hc hz).eq_pow_of_pow_eq_one he
  have ha : (z^i)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  exact ⟨z^i,⟨_,fixesRoot hn hc ha⟩,⟨_,rfl,n,hn,hc,ha⟩,rfl,(map_pow _ _ _).trans hi⟩

theorem inertia_on_roots {g : G p} (h : ∀ x : maximalUnramified p, torsionLift x → g x.val = x.val) :
    Inertia g := by
  intro a
  let e := onIntegral g
  have hu : ∀ b, e b ∈ maximalIdeal (Inertial.O p) ↔ b ∈ maximalIdeal (Inertial.O p) :=
    fun b ↦ not_congr (isUnit_map_iff e b)
  have ha : e a - a ∈ maximalIdeal (Inertial.O p) := by
    by_cases he : residue _ a = 0
    · have hz := (residue_eq_zero_iff a).mp he
      exact (maximalIdeal (Inertial.O p)).sub_mem ((hu a).mpr hz) hz
    obtain ⟨b,y,hy,by',hb⟩ := root_lift he
    have hf : e b = b := Subtype.ext (show g b.val = b.val by rw [by',h y hy])
    have hx : a - b ∈ maximalIdeal _ :=
      (residue_eq_zero_iff _).mp (by rw [map_sub,hb,sub_self])
    have hr := (hu _).mpr hx
    rw [map_sub,hf] at hr
    simpa only [sub_sub_sub_cancel_right] using (maximalIdeal (Inertial.O p)).sub_mem hr hx
  exact ⟨_,ha,rfl⟩

end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.UnramifiedScalarsAreGeneratedByTorsionLifts
section



/-! # Extending equalities from the prime-to-residue torsion lifts -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
namespace OverUnramified

open Filter Topology

theorem root_generation (x : maximalUnramified p) :
    x ∈ IntermediateField.adjoin ℚ_[p] {z : maximalUnramified p | torsionLift z} := by
  let U := maximalUnramified p
  let S := {z : U | torsionLift z}
  let D := IntermediateField.adjoin ℚ_[p] S
  let L := D.map U.val
  have h : x.val ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    apply (mem_fixedField_iff _ _).mpr
    intro g hg
    apply (inertia_iff g).mp _ x
    apply inertia_on_roots
    intro a ha
    exact (mem_fixingSubgroup_iff L g).mp hg _
      ⟨a,IntermediateField.subset_adjoin ℚ_[p] S ha,rfl⟩
  obtain ⟨y,hy,he⟩ := h
  exact (show y = x from Subtype.ext he) ▸ hy

theorem agree_on_roots {R : Type u} [CommRing R] [Algebra ℚ_[p] R]
    (a b : maximalUnramified p →ₐ[ℚ_[p]] R)
    (h : ∀ x, torsionLift x → a x = b x) (x : maximalUnramified p) :
    a x = b x := by
  have ha : x ∈ Algebra.adjoin ℚ_[p] {z : maximalUnramified p | torsionLift z} := by
    rw [← IntermediateField.adjoin_algebraic_toSubalgebra
      (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z)]
    exact root_generation x
  exact (show Algebra.adjoin ℚ_[p] {z : maximalUnramified p | torsionLift z} ≤
    AlgHom.equalizer a b from Algebra.adjoin_le (fun y hy ↦ h y hy)) ha

end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end
