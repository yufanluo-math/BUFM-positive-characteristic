import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CoreBatch10186
import CoreBatch00197
import BUFM.TraceDescent
import CoreBatch00757
import Mathlib.RingTheory.WittVector.Frobenius
import CoreBatch00711
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Ring.Aut
import MatrixInertia
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Log


-- InvertSolutionRows
section


/-! # Inverting a matrix of solution vectors inside a submodule -/

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization.FilteredTest.Operators
open scoped Classical
open Matrix Module
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

theorem solved_coordinates {R M ι : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (hA : IsUnit A.det)
    (U : Submodule R M) (x : ι → M) (hx : ∀ i, (∑ j, A i j • x j) ∈ U) :
    ∀ j, x j ∈ U := by
  intro j
  have he : (∑ i, A⁻¹ j i • ∑ a, A i a • x a) = x j := by
    simp only [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul,← Matrix.mul_apply,Matrix.nonsing_inv_mul A hA]
    simp [Matrix.one_apply]
  rw [← he]
  exact U.sum_mem (fun i _ ↦ U.smul_mem _ (hx i))

end BUFM.Periods.Weil.RationalDescent.Trivialization.FilteredTest.Operators
end

end


-- UniversalFiniteTest
section




/-! # Deriving the finite strict test and absolute irreducibility from the universal object -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {π : W →+* k} {r₀ : G →* GLn n k}
    {w : W →+* A} {q : A →+* k} {r s t : G →* GLn n A}

variable [TopologicalSpace G]
namespace Lift

theorem residual_map (X : Lift π r₀) [IsLocalRing B] (f : X.R →+* B)
    (hf : Function.Surjective f) : ∃ d : B →+* k, d.comp f = X.red := by
  have h : RingHom.ker f ≤ RingHom.ker X.red := by
    intro x hx
    by_contra he
    exact (IsUnit.map f (isUnit_of_map_unit X.red x (isUnit_iff_ne_zero.mpr he))).ne_zero hx
  exact ⟨_,congrArg Subtype.val ((f.liftOfSurjective hf).symm_apply_apply ⟨X.red,h⟩)⟩

theorem residual_strict [IsLocalRing B] (d : B →+* k) [IsLocalHom d] (U : GLn n B)
    (h : GeneralLinearGroup.map (residue B) U = 1) :
    GeneralLinearGroup.map d U = 1 := by
  rw [← map_one (GeneralLinearGroup.map (n:=Fin n) (R:=B) d)]
  apply Units.ext
  ext i j
  have he : residue B (U.val i j) = residue B ((1 : GLn n B).val i j) :=
    congrArg (fun v : GLn n (ResidueField B) ↦ v.val i j)
      (h.trans (map_one (GeneralLinearGroup.map (n:=Fin n) (residue B))).symm)
  change d (U.val i j) = d ((1 : GLn n B).val i j)
  rw [← sub_eq_zero,← map_sub]
  by_contra hn
  exact ((residue_eq_zero_iff _).mp ((map_sub _ _ _).trans (sub_eq_zero.mpr he)))
    (isUnit_of_map_unit d _ (isUnit_iff_ne_zero.mpr hn))

theorem Universal.finite_test [Finite k] {X : Lift π r₀} (hX : X.Universal) :
    UniqueOnFinite X.base X.rep := by
  intro D _ _ _ q hq f g _ _ hf hg _ _ U hu hU
  haveI := IsLocalHom.of_surjective _ hq
  obtain ⟨d,hd⟩ := X.residual_map _ hq
  haveI := Polar.to_finite d
  have h (a : X.R →+* D) [IsLocalHom a] (ha : ∀ x, a (X.base x) = q (X.base x)) :
      d.comp a = X.red := same_residue X.over (by
    rw [← hd,RingHom.comp_assoc,RingHom.comp_assoc,show a.comp X.base = q.comp X.base
      from RingHom.ext ha])
  let Y : Lift π r₀ :=
    { R := D
      base := q.comp X.base
      red := d
      over := X.over.quotient hq
      triangle := by rw [← RingHom.comp_assoc,hd,X.triangle]
      rep := change g X.rep
      continuous := by
        letI := (maximalIdeal X.R).adicTopology
        letI := (maximalIdeal D).adicTopology
        have hc : Continuous (GeneralLinearGroup.map (n:=Fin n) g) :=
          Continuous.units_map _ (continuous_id.matrix_map (local_map _))
        exact hc.comp X.continuous
      reduces := by
        change change (d.comp g) X.rep = _
        rw [h g hg,X.reduces] }
  exact (hX Y).unique
    ⟨⟨inferInstance,RingHom.ext hf,h f hf⟩,U,residual_strict d U hu,hU⟩
    ⟨⟨inferInstance,RingHom.ext hg,h g hg⟩,StrictEq.refl _ _⟩

theorem irreducible (X : Lift π r₀) (hi : Absolute r₀) (hπ : Function.Surjective π) :
    ResiduallyAbsolutelyIrreducible X.rep := by
  let r := reduct X.rep
  obtain ⟨d,hd⟩ := X.residual_map (residue X.R) residue_surjective
  have hr : change d r = r₀ := by
    change change (d.comp (residue X.R)) X.rep = _
    rw [hd,X.reduces]
  have hs : Function.Surjective d := by
    have he : (d.comp (residue X.R)).comp X.base = π := hd ▸ X.triangle
    rw [← he] at hπ
    exact Function.Surjective.of_comp (Function.Surjective.of_comp hπ)
  have hu : matrixSpan (matrices r) = ⊤ := by
    apply top_unique
    intro M _
    obtain ⟨Y,hy,e⟩ := lift_span (ρ:=r) d hs (M:=d.mapMatrix M)
      (by rw [hr,Density.absolute r₀ hi];trivial)
    have he : Y = M := Matrix.ext fun i j ↦ d.injective (congrFun (congrFun e i) j)
    exact he ▸ hy
  exact simple_of_full (change_full
    (algebraMap (ResidueField X.R) (AlgebraicClosure (ResidueField X.R))) hu)

end Lift

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- WittRepresentability
section



/-! # Witt deformations with fixed residual representation and no uniqueness hypothesis -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}
open TameGeometry Boston Primes Topology
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    {π : W →+* k} {r₀ : GKS K S →* GLn n k} [Fact p.Prime] [CharP k p]

open LocalTensor
attribute [local instance] WittVector.isDiscreteValuationRing
variable [Finite k]

abbrev WittLifts (p : ℕ) [Fact p.Prime] [CharP k p] (r₀ : GKS K S →* GLn n k) :=
  Lift (WittVector.constantCoeff : WittVector p k →+* k) r₀

theorem representable (H : AbelianExponent.{u}) (hS : S.Finite)
    (hn : 0 < n) (hr : IsLocallyConstant r₀) (hi : Absolute r₀) :
    ∃ X : WittLifts p r₀, X.Universal := by
  let q : WittVector p k →+* k := WittVector.constantCoeff
  have hs : Function.Surjective q := fun a ↦ ⟨WittVector.mk p (fun _ ↦ a),rfl⟩
  haveI := IsLocalHom.of_surjective q hs
  haveI := wittAdic (p:=p) (k:=k)
  haveI := wittResidueFinite (p:=p) (k:=k)
  obtain ⟨I,fi,b,hb⟩ := detect (p:=p) q H hS hr
  exact universal_of_detected hs hn hi hr hb

def Conclusions (X : WittLifts p r₀) : Prop :=
  WittConsequences X.base X.rep ∧ FramedConclusion X.base X.rep ∧
    CompletedLocalConclusion X.base X.rep ∧ ∀ Z : Prolongations S p,
    AtChosenPlaces Z X.base X.rep ∧ AtChosenPlaces.framedMap Z X.base X.rep

def UniversalWitt.{a} : Prop :=
  ∀ {K k : Type a} [Field K] [NumberField K] [Field k] [Finite k]
    {n p : ℕ} [Fact p.Prime] [CharP k p] {S : Set (Place K)} {r₀ : GKS K S →* GLn n k},
    S.Finite → 0 < n → IsLocallyConstant r₀ → Absolute r₀ →
    (∃ X : WittLifts p r₀, X.Universal) ∧
      ∀ X : WittLifts p r₀, X.Universal → Conclusions X

theorem universal (H : AbelianExponent.{u}) (F : FullWittCorollary.{u}) :
    UniversalWitt.{u} := by
  intro K k _ _ _ _ n p _ _ S r₀ hS hn hr hi
  refine ⟨representable H hS hn hr hi,fun X hX ↦ ?_⟩
  exact F X.over hn hS X.continuous
    (X.irreducible hi fun a ↦ ⟨WittVector.mk p (fun _ ↦ a),rfl⟩) hX.finite_test

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- FramedTestObject
section


/-! # The framed test with the original coefficient basis -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {π : W →+* k} {r₀ : G →* GLn n k}
    {w : W →+* A} {q : A →+* k} {r s t : G →* GLn n A}

open TameGeometry
variable [TopologicalSpace G] {I : Type u} {b : I → G}

theorem fixed_fiber [IsLocalHom π] [IsLocalRing A] (hw : OverRing w) :
    ∃ d : A →+* k, d.comp w = π := by
  let s := (residue A).comp w
  have h : RingHom.ker s ≤ RingHom.ker π := by
    intro x hx
    by_contra e
    exact (IsUnit.map s (isUnit_of_map_unit π x (isUnit_iff_ne_zero.mpr e))).ne_zero hx
  let d := s.liftOfSurjective hw.onto ⟨π,h⟩
  exact ⟨d.comp (residue A),congrArg Subtype.val ((s.liftOfSurjective hw.onto).symm_apply_apply
    ⟨π,h⟩)⟩

theorem compare_fiber [IsLocalRing A] (q : A →+* k) [IsLocalHom q] {x y : A} :
    residue A x = residue A y ↔ q x = q y := by
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,← sub_eq_zero,← map_sub]
  constructor
  · exact fun h ↦ by_contra (fun e ↦ h (isUnit_of_map_unit q _ (isUnit_iff_ne_zero.mpr e)))
  exact fun h u ↦ (IsUnit.map q u).ne_zero h

variable [IsLocalRing W] [Finite k] [IsLocalHom π] [IsTopologicalGroup G]

theorem framed_test (X : Lift π r₀) (hX : Condition.framed.Represents X) :
    letI := X.base.toAlgebra
    FramesAll W X.rep := by
  letI := X.base.toAlgebra
  intro T _ _ _ _ hT s hs he
  obtain ⟨d,hd⟩ := fixed_fiber (π:=π) hT
  haveI := Polar.to_finite d
  have hr : change d s = r₀ := by
    rw [← X.reduces]
    apply MonoidHom.ext
    intro g
    apply Units.ext
    ext i j
    obtain ⟨a,ha,hb⟩ := he g i j
    change d ((s g).val i j) = X.red ((X.rep g).val i j)
    exact ((compare_fiber d).mp hb).trans
      ((DFunLike.congr_fun hd a).trans ((DFunLike.congr_fun X.triangle a).symm.trans
        ((compare_fiber X.red).mp ha).symm))
  let Y : Lift π r₀ :=
    ⟨T,algebraMap W T,d,hT,hd,s,(Boston.adic_iff s).mpr hs,hr⟩
  obtain ⟨f,⟨⟨hf,hb,_⟩,hu⟩,un⟩ := hX.2 Y trivial
  let l : X.R →ₐ[W] T := ⟨f,DFunLike.congr_fun hb⟩
  refine ⟨l,⟨hf,DFunLike.congr_fun hu⟩,?_⟩
  rintro g ⟨hg,hs'⟩
  have h : g.toRingHom.comp X.base = algebraMap W T := RingHom.ext g.commutes
  have hv : d.comp g.toRingHom = X.red :=
    same_residue X.over (by rw [RingHom.comp_assoc,h,hd,X.triangle])
  have h₁ : g.toRingHom = f := un g.toRingHom ⟨⟨hg,h,hv⟩,MonoidHom.ext hs'⟩
  exact AlgHom.ext fun x ↦ congrArg (fun a : X.R →+* T ↦ a x) h₁


end BUFM.PositiveBG.Deformation.Mazur
end
end


-- FramedWittExistence
section


/-! # Unrestricted framed deformation rings over Witt vectors for a finitely generated group -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

variable {π : W →+* k} {r₀ : G →* GLn n k}
    {w : W →+* A} {q : A →+* k} {r s t : G →* GLn n A}

open TameGeometry
variable [TopologicalSpace G] {I : Type u} {b : I → G}

attribute [local instance] WittVector.isDiscreteValuationRing

theorem framed [IsTopologicalGroup G] [Fact p.Prime] [CharP k p] [Finite k]
    [Fintype I] (hb : Marked.Generates b) (hr : IsLocallyConstant r₀) :
    ∃ X : Lift (WittVector.constantCoeff : WittVector p k →+* k) r₀,
      (letI := X.base.toAlgebra
       FramesAll (WittVector p k) X.rep) := by
  let q : WittVector p k →+* k := WittVector.constantCoeff
  have hs : Function.Surjective q := fun a ↦ ⟨WittVector.mk p (fun _ ↦ a),rfl⟩
  haveI := IsLocalHom.of_surjective q hs
  haveI := wittAdic (p:=p) (k:=k)
  haveI := wittResidueFinite (p:=p) (k:=k)
  have hd : Detected q r₀ b :=
    ⟨G,inferInstance,inferInstance,inferInstance,id,hb,fun L ↦ ⟨L.rep,L.continuous,fun _ ↦ rfl⟩⟩
  obtain ⟨X,hX⟩ := represent .framed hs hr hd
  exact ⟨X,framed_test X hX⟩

theorem common (X Y : Lift π r₀) :
    letI := X.base.toAlgebra
    letI := Y.base.toAlgebra
    SameReduction W X.rep Y.rep := by
  letI := X.base.toAlgebra
  letI := Y.base.toAlgebra
  intro x i j
  obtain ⟨a,ha⟩ := X.over.onto (residue X.R ((X.rep x).val i j))
  refine ⟨a,ha.symm,(compare_fiber Y.red).mpr ?_⟩
  have e : Y.red ((Y.rep x).val i j) = X.red ((X.rep x).val i j) :=
    congrArg (fun v : GLn n k ↦ v.val i j) (DFunLike.congr_fun
      (Y.reduces.trans X.reduces.symm) x)
  exact e.trans (((compare_fiber X.red).mp ha.symm).trans
    ((DFunLike.congr_fun X.triangle a).trans (DFunLike.congr_fun Y.triangle a).symm))


end BUFM.PositiveBG.Deformation.Mazur
end
end


-- FramedPlaces
section


/-! # Local universal objects at the prescribed decomposition groups in arbitrary bases -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}
open TameGeometry Boston Primes Topology
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    {r₀ : GKS K S →* GLn n k} [Fact p.Prime] [CharP k p]
open LocalTensor
variable [Finite k]
attribute [local instance] WittVector.isDiscreteValuationRing localIndex

omit [NumberField K] [Finite k] in
theorem residual_continuous (hr : IsLocallyConstant r₀) (z : RootIdeal K) (U : GLn n k) :
    IsLocallyConstant (inFrame r₀ z U) :=
  (hr.comp_continuous ((restricted S).quotient.continuous.comp
    (continuous_subtype_val (p:=fun x ↦ x ∈ decomp z)))).comp (MulAut.conj U⁻¹)

abbrev LocalLift (X : WittLifts p r₀) (z : RootIdeal K) (U : GLn n X.R) :=
  Lift (WittVector.constantCoeff : WittVector p k →+* k)
    (inFrame r₀ z (GeneralLinearGroup.map X.red U))

def restrict (X : WittLifts p r₀) (z : RootIdeal K) (U : GLn n X.R) :
    LocalLift X z U where
  R := X.R
  base := X.base
  red := X.red
  over := X.over
  triangle := X.triangle
  rep := inFrame X.rep z U
  continuous := (adic_iff _).mpr (inFrame_continuous X.continuous _ _)
  reduces := by
    apply MonoidHom.ext
    intro g
    let q := GeneralLinearGroup.map (n:=Fin n) X.red
    change q (U⁻¹ * X.rep (projection S g) * U⁻¹⁻¹) = (q U)⁻¹ * r₀ (projection S g) * (q U)⁻¹⁻¹
    rw [map_mul,map_mul,map_inv,map_inv,map_inv,
      show q (X.rep (projection S g)) = _ from DFunLike.congr_fun X.reduces (projection S g)]

omit [NumberField K] in
theorem local_factors (A : LocalGeneration K) (hr : IsLocallyConstant r₀)
    (X : WittLifts p r₀) (Z : LocalPlaces K p) (U : atPrime K p → GLn n X.R) :
    ∃ D : ∀ i, LocalLift X (Z.place i) (U i), ∀ i,
      letI := (D i).base.toAlgebra
      FramesAll (WittVector p k) (D i).rep := by
  have h (i) : ∃ D : LocalLift X (Z.place i) (U i),
      letI := D.base.toAlgebra
      FramesAll (WittVector p k) D.rep := by
    obtain ⟨Y,fy,b,hb⟩ := A _ _ (Z.above i)
    letI := Fintype.ofFinite Y
    exact framed hb (residual_continuous hr _ _)
  choose D hD using h
  exact ⟨D,hD⟩

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- InstantiatedTensor
section


/-! # Existence of the completed tensor and its unique finite classifying map -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}
open TameGeometry Boston Primes Topology
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    {r₀ : GKS K S →* GLn n k} [Fact p.Prime] [CharP k p]
open LocalTensor
variable [Finite k]
attribute [local instance] WittVector.isDiscreteValuationRing localIndex

def HasTensor (X : WittLifts p r₀) : Prop :=
  letI := X.base.toAlgebra
  ∀ (Z : LocalPlaces K p) (U : atPrime K p → GLn n X.R),
  ∃ D : ∀ i, LocalLift X (Z.place i) (U i),
    letI : ∀ i, Algebra (WittVector p k) (D i).R := fun i ↦ (D i).base.toAlgebra
    (∀ i, FramesAll (WittVector p k) (D i).rep) ∧
    (∃! l : completed (WittVector p k) (fun i ↦ (D i).R) →+* X.R,
      TensorMap X.rep Z U (fun i ↦ (D i).rep) l) ∧
    ∀ l : completed (WittVector p k) (fun i ↦ (D i).R) →+* X.R,
      TensorMap X.rep Z U (fun i ↦ (D i).rep) l → l.Finite

theorem tensor (A : LocalGeneration K) (hr : IsLocallyConstant r₀)
    {X : WittLifts p r₀} (h : CompletedLocalConclusion X.base X.rep) :
    HasTensor X := by
  letI := X.base.toAlgebra
  intro Z U
  obtain ⟨D,hD⟩ := local_factors A hr X Z U
  letI : ∀ i, Algebra (WittVector p k) (D i).R := fun i ↦ (D i).base.toAlgebra
  refine ⟨D,hD,?_⟩
  exact h Z (fun i ↦ (D i).R) (fun i ↦ (D i).rep) (fun i ↦ (D i).over)
    hD U (fun i ↦ common (D i) (restrict X (Z.place i) (U i)))

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- GhostDescent
section



/-! # Descent of Witt ghost components to finite adic quotients -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}
open WittVector MvPolynomial Polar
namespace Scalars
variable [Fact p.Prime] [IsLocalRing A] {q : A →+* k}

def twist (q : A →+* k) : ℕ → WittVector p A →+* WittVector p k
  | 0 => WittVector.map q
  | m + 1 => WittVector.frobenius.comp (twist q m)

omit [IsLocalRing A] in
theorem twisted (q : A →+* k) (m : ℕ) (x : WittVector p A) :
    twist q m (WittVector.frobenius x) = twist q (m+1) x := by
  induction m with
  | zero =>
    change WittVector.map q (WittVector.frobenius x) = WittVector.frobenius (WittVector.map q x)
    ext n
    simp_rw [map_coeff,coeff_frobenius,map_aeval,funext (map_coeff q _),
      RingHom.ext_int _ (algebraMap ℤ k),aeval_eq_eval₂Hom]
  | succ n ih =>
    change WittVector.frobenius (twist q n (WittVector.frobenius x)) =
      WittVector.frobenius (twist q (n+1) x)
    rw [ih]

omit [IsLocalRing A] in
theorem onto [CharP k p] [Finite k] (hq : Function.Surjective q) (m : ℕ) :
    Function.Surjective (twist (p:=p) q m) := by
  induction m with
  | zero => exact WittVector.map_surjective q hq
  | succ m ih => exact (WittVector.frobenius_bijective p k).2.comp ih

theorem ghost_kernel [CharP k p] [Finite k] (m : ℕ) {x : WittVector p A}
    (hx : twist q m x = 0) : ghostComponent m x ∈ maximalIdeal A ^ m := by
  have hx' : WittVector.map q x = 0 := by
    induction m with
    | zero => exact hx
    | succ m ih =>
      apply ih
      apply (WittVector.frobenius_bijective p k).1
      rw [map_zero]
      exact hx
  have hv (i) : x.coeff i ∈ maximalIdeal A := by
    intro hu
    exact (hu.map q).ne_zero ((WittVector.map_coeff q x i).symm.trans
      ((congrArg (fun a : WittVector p k ↦ a.coeff i) hx').trans (WittVector.zero_coeff p k i)))
  have hp : (p : A) ∈ maximalIdeal A := by
    intro hu
    exact (hu.map q).ne_zero (by rw [map_natCast,CharP.cast_eq_zero _ p])
  rw [ghostComponent_apply,aeval_wittPolynomial]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  have hle : m ≤ i + p^(m-i) :=
    Nat.sub_le_iff_le_add'.mp (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  apply Ideal.pow_le_pow_right hle
  rw [pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hp _) (Ideal.pow_mem_pow (hv i) _)

end Scalars

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- WittScalarExistence
section


/-! # Compatible Frobenius descent and existence of Witt scalars -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}
open WittVector MvPolynomial Polar
namespace Scalars
variable [Fact p.Prime] [IsLocalRing A] {q : A →+* k}

omit [IsLocalRing A] in
theorem shift (q : A →+* k) {m n : ℕ} (h : m ≤ n) (x : WittVector p A) :
    ∃ y : WittVector p A, twist q m y = twist q n x ∧ ghostComponent m y = ghostComponent n x := by
  induction h generalizing x with
  | refl => exact ⟨x,rfl,rfl⟩
  | @step n h ih =>
    obtain ⟨y,hy,he⟩ := ih (WittVector.frobenius x)
    exact ⟨y,hy.trans (twisted q _ _),he.trans (ghostComponent_frobenius _ _)⟩

theorem level [CharP k p] [Finite k] (hq : Function.Surjective q) (m : ℕ) :
    ∃ d : WittVector p k →+* Lower (maximalIdeal A) m,
      ∀ x, d (twist q m x) = πn (maximalIdeal A) m (ghostComponent m x) := by
  let g := (πn (maximalIdeal A) m).comp (ghostComponent (p:=p) m)
  have h : RingHom.ker (twist (p:=p) q m) ≤ RingHom.ker g :=
    fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (ghost_kernel (q:=q) m hx)
  let d := (twist (p:=p) q m).liftOfSurjective (onto hq m) ⟨g,h⟩
  have e : d.comp (twist q m) = g := congrArg Subtype.val
    (((twist (p:=p) q m).liftOfSurjective (onto hq m)).symm_apply_apply ⟨g,h⟩)
  exact ⟨d,DFunLike.congr_fun e⟩

theorem exists_map [CharP k p] [Finite k] [IsLocalHom q]
    [IsAdicComplete (maximalIdeal A) A] (hq : Function.Surjective q) :
    ∃ f : WittVector p k →+* A, q.comp f = WittVector.constantCoeff := by
  choose d hd using level (p:=p) hq
  let I := maximalIdeal A
  have h {m n} (hmn : m ≤ n) : (lower I hmn).comp (d n) = d m := by
    apply RingHom.ext
    intro z
    obtain ⟨x,rfl⟩ := onto (p:=p) hq n z
    obtain ⟨y,hy,he⟩ := shift q hmn x
    rw [RingHom.comp_apply,hd,← hy,hd,he]
    exact Ideal.Quotient.factor_mk _ _
  obtain ⟨f,hf⟩ := Series.assemble I d h
  refine ⟨f,RingHom.ext fun x ↦ ?_⟩
  obtain ⟨y,rfl⟩ := onto (p:=p) hq 1 x
  have he : πn I 1 (f (twist q 1 y)) = πn I 1 (ghostComponent 0 (WittVector.frobenius y)) :=
    (hf _ _).trans ((hd 1 y).trans (congrArg (πn I 1) (ghostComponent_frobenius 0 y).symm))
  have hv := Ideal.Quotient.eq.mp he
  rw [pow_one] at hv
  have hh := (compare_fiber q).mp (sub_eq_zero.mp ((map_sub _ _ _).symm.trans
    ((residue_eq_zero_iff _).mpr hv)))
  rw [ghostComponent_apply,aeval_wittPolynomial,Finset.range_one,Finset.sum_singleton,
    pow_zero,one_mul,tsub_zero,pow_zero,pow_one] at hh
  rw [RingHom.comp_apply,hh,← twisted q 0 y]
  rfl

end Scalars

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- WittScalarUniqueness
section


/-! # The prescribed Witt structure is unique, even with torsion and nilpotents -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}
open WittVector MvPolynomial Polar
namespace Scalars
variable [Fact p.Prime] [IsLocalRing A] {q : A →+* k}

variable [Finite k] [CharP k p]
attribute [local instance] WittVector.isDiscreteValuationRing

omit [IsLocalRing A] in
theorem expansion (x : WittVector p k) :
    ∃ a b : WittVector p k, x = a^p + p*b := by
  let c : WittVector p k →+* k := WittVector.constantCoeff
  obtain ⟨y,hy⟩ := (_root_.frobeniusEquiv k p).surjective (c x)
  let a := WittVector.mk p (fun _ ↦ y)
  have e : c (x - a^p) = 0 := by
    rw [map_sub,map_pow,sub_eq_zero]
    exact hy.symm
  have hm : x - a^p ∈ maximalIdeal (WittVector p k) :=
    fun u ↦ (u.map c).ne_zero e
  rw [(WittVector.irreducible (k:=k) p).maximalIdeal_eq,Ideal.mem_span_singleton] at hm
  obtain ⟨b,hb⟩ := hm
  exact ⟨a,b,sub_eq_iff_eq_add'.mp hb⟩

theorem unique [IsHausdorff (maximalIdeal A) A]
    {f g : WittVector p k →+* A}
    (hf : q.comp f = WittVector.constantCoeff) (hg : q.comp g = WittVector.constantCoeff) :
    f = g := by
  have hp : (p : A) ∈ maximalIdeal A :=
    fun u ↦ (u.map q).ne_zero (by rw [map_natCast,CharP.cast_eq_zero _ p])
  have step (m : ℕ) (x : WittVector p k) : f x - g x ∈ maximalIdeal A ^ m := by
    induction m generalizing x with
    | zero => simp
    | succ m ih =>
      obtain ⟨a,b,rfl⟩ := expansion x
      have he : q (f a) = q (g a) := DFunLike.congr_fun (hf.trans hg.symm) a
      have hs : (∑ i ∈ Finset.range p, f a ^ i * g a ^ (p-1-i)) ∈ maximalIdeal A := by
        intro u
        apply (u.map q).ne_zero
        simp only [map_sum,map_mul,map_pow,he,geom_sum₂_self,CharP.cast_eq_zero _ p,zero_mul]
      rw [map_add,map_add,map_mul,map_mul,map_natCast,map_natCast,map_pow,map_pow,
        add_sub_add_comm,← geom_sum₂_mul,← mul_sub,pow_succ']
      exact Ideal.add_mem _ (Ideal.mul_mem_mul hs (ih a)) (Ideal.mul_mem_mul hp (ih b))
  exact RingHom.ext fun x ↦ Patch.eq_of_precisions (maximalIdeal A)
    fun m ↦ Ideal.Quotient.eq.mpr (step m x)

theorem canonical [IsAdicComplete (maximalIdeal A) A] (hq : Function.Surjective q) :
    ∃! f : WittVector p k →+* A, q.comp f = WittVector.constantCoeff := by
  haveI := IsLocalHom.of_surjective _ hq
  obtain ⟨f,hf⟩ := exists_map (p:=p) hq
  exact ⟨f,hf,fun _ h ↦ unique h hf⟩

end Scalars

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- IntrinsicClassifying
section


/-! # Classifying over a specified quotient to the residue field without any chosen scalars -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}
open TameGeometry
variable [TopologicalSpace G] [Finite k] [Fact p.Prime] [CharP k p]
attribute [local instance] WittVector.isDiscreteValuationRing
abbrev initial (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] :=
  (WittVector.constantCoeff : WittVector p k →+* k)
variable {r₀ : G →* GLn n k} {X : Lift (initial p k) r₀}

theorem fiber_finite [IsLocalRing A] (q : A →+* k) [IsLocalHom q] :
    Finite (ResidueField A) := by
  haveI : Finite (ResidueField k) := Finite.of_surjective _ residue_surjective
  exact Finite.of_injective (ResidueField.map q) (ResidueField.map q).injective

omit [CharP k p] in
theorem scalar_over [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] {q : A →+* k} [IsLocalHom q]
    {w : WittVector p k →+* A} (hw : q.comp w = initial p k) : OverRing w := by
  refine ⟨inferInstance,inferInstance,fiber_finite q,?_⟩
  intro x
  obtain ⟨a,rfl⟩ := residue_surjective x
  let b := WittVector.mk p (fun _ ↦ q a)
  exact ⟨b,(compare_fiber q).mpr (DFunLike.congr_fun hw b)⟩

def Classifies (X : Lift (initial p k) r₀) : Prop :=
  ∀ {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] (q : A →+* k), Function.Surjective q →
    ∀ r : G →* GLn n A,
      (letI := (maximalIdeal A).adicTopology
       Continuous r) → change q r = r₀ →
      ∃! f : X.R →+* A, q.comp f = X.red ∧ StrictEq q (change f X.rep) r

theorem Lift.Universal.intrinsic (hX : X.Universal) : Classifies X := by
  intro A _ _ _ _ q hq r hr he
  haveI := IsLocalHom.of_surjective _ hq
  haveI := fiber_finite q
  obtain ⟨w,hw,hu⟩ := Scalars.canonical (p:=p) hq
  haveI := Series.toward_finite w
  let Y : Lift (initial p k) r₀ := ⟨A,w,q,scalar_over hw,hw,r,hr,he⟩
  obtain ⟨f,⟨⟨_,_,e⟩,h⟩,un⟩ := hX Y
  refine ⟨f,⟨e,h⟩,?_⟩
  rintro g ⟨hg,hg'⟩
  have hc : g.comp X.base = w := hu _ (by dsimp only; rw [← RingHom.comp_assoc,hg]; exact X.triangle)
  exact un g ⟨⟨Series.toward_finite g,hc,hg⟩,hg'⟩

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- IntrinsicLifts
section


/-! # The fixed-residual positive characteristic problem over arbitrary local targets -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}
open TameGeometry
variable [TopologicalSpace G] [Finite k] [Fact p.Prime] [CharP k p]
attribute [local instance] WittVector.isDiscreteValuationRing
variable {r₀ : G →* GLn n k} {X : Lift (initial p k) r₀}

omit [Finite k] [CharP k p] in
theorem residue_onto (X : Lift (initial p k) r₀) : Function.Surjective X.red := by
  intro x
  exact ⟨X.base (WittVector.mk p (fun _ ↦ x)),DFunLike.congr_fun X.triangle _⟩

theorem intrinsic_iff : Classifies X ↔ X.Universal := by
  refine ⟨?_,Lift.Universal.intrinsic⟩
  intro h Y
  obtain ⟨f,⟨hf,hs⟩,hu⟩ := h Y.red (residue_onto Y) Y.rep Y.continuous Y.reduces
  have hc : f.comp X.base = Y.base := Scalars.unique (q:=Y.red)
    (by rw [← RingHom.comp_assoc,hf];exact X.triangle) Y.triangle
  exact ⟨f,⟨⟨Series.toward_finite _,hc,hf⟩,hs⟩,fun g hg ↦ hu g ⟨hg.1.2.2,hg.2⟩⟩

def FiniteLifts (r₀ : G →* GLn n k) : Prop :=
  ∀ {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] (q : A →+* k), Function.Surjective q →
    ringChar A ≠ 0 → ∀ (r : G →* GLn n A),
      (letI := (maximalIdeal A).adicTopology
       Continuous r) → change q r = r₀ → (Set.range r).Finite

omit [Finite k] [Fact p.Prime] in
theorem residue_char [IsLocalRing A] (q : A →+* k) [IsLocalHom q] :
    ringChar (ResidueField A) = p := by
  haveI : CharP (ResidueField A) p := by
    constructor
    intro m
    rw [← map_natCast (residue A),← map_zero (residue A),compare_fiber q,map_natCast,
      map_zero,CharP.cast_eq_zero_iff k p]
  exact ringChar.eq _ _

theorem to_finite_lifts (hX : X.Universal) (hw : X.base.Finite) :
    FiniteLifts r₀ := by
  intro A _ _ _ _ q hq hA r hr he
  obtain ⟨f,⟨_,U,_,h⟩,_⟩ := hX.intrinsic q hq r hr he
  haveI := IsLocalHom.of_surjective _ hq
  haveI := fiber_finite q
  have hc := Boston.coefficients_of_positive hA
  rw [residue_char (p:=p) q] at hc
  obtain ⟨e,_,ha⟩ := hc.positive
  haveI := wittResidueFinite (p:=p) (k:=k)
  exact finite_specialization (WittVector.irreducible (k:=k) p).maximalIdeal_eq
    hw f ha X.rep U (fun x ↦ (h x).symm)

omit [Finite k] [CharP k p] in
theorem continuous_change {D : Type u} [CommRing D] [IsLocalRing D]
    (X : Lift (initial p k) r₀) (s : X.R →+* D) [IsLocalHom s] :
    letI := (maximalIdeal D).adicTopology
    Continuous (change s X.rep) := by
  letI := (maximalIdeal X.R).adicTopology
  letI := (maximalIdeal D).adicTopology
  have hc : Continuous (GeneralLinearGroup.map (n:=Fin n) s) :=
    Continuous.units_map _ (continuous_id.matrix_map (local_map _))
  exact hc.comp X.continuous

omit [Finite k] in
theorem mod_p (h : FiniteLifts r₀) (X : Lift (initial p k) r₀) :
    (Set.range (change (Ideal.Quotient.mk (Ideal.span {(p : X.R)})) X.rep)).Finite := by
  let J := Ideal.span {(p : X.R)}
  let D := X.R ⧸ J
  let s := Ideal.Quotient.mk J
  have hj : J ≤ RingHom.ker X.red := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_natCast,CharP.cast_eq_zero _ p]
  haveI := Ideal.Quotient.nontrivial (ne_top_of_le_ne_top (RingHom.ker_ne_top _) hj)
  haveI := IsLocalRing.of_surjective' s Ideal.Quotient.mk_surjective
  haveI := IsLocalHom.of_surjective s Ideal.Quotient.mk_surjective
  have ho := X.over.quotient (s:=s) Ideal.Quotient.mk_surjective
  haveI := ho.noeth
  haveI := ho.complete
  obtain ⟨d,hd⟩ := X.residual_map s Ideal.Quotient.mk_surjective
  have hs : Function.Surjective d := Function.Surjective.of_comp
    (show Function.Surjective (d.comp s) by rw [hd];exact residue_onto X)
  have hp : (p : D) = 0 := by
    rw [← map_natCast s]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hD : ringChar D ≠ 0 := by
    have hdv := (ringChar.spec D p).mp hp
    intro hz
    rw [hz,zero_dvd_iff] at hdv
    exact (Fact.out : p.Prime).ne_zero hdv
  refine h d hs hD (change s X.rep) ?_ ?_
  · exact continuous_change X s
  change change (d.comp s) X.rep = _
  rw [hd,X.reduces]

theorem finite_iff (hX : X.Universal) (hn : 0 < n) (hi : Absolute r₀) :
    X.base.Finite ↔ FiniteLifts r₀ :=
  ⟨to_finite_lifts hX,fun h ↦ (finite_iff_mod_p X.over hn
    (X.irreducible hi fun a ↦ ⟨WittVector.mk p (fun _ ↦ a),rfl⟩) hX.finite_test).mpr
      (mod_p h X)⟩

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- CompleteUniversalWitt
section


/-! # The fixed residual statement with existence of the global and local rings -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.Mazur
open Matrix Module IsLocalRing Reduction
open scoped Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 380000
variable {k W A B G : Type u} [Field k] [CommRing W] [CommRing A] [CommRing B] [Group G]
    {n p : ℕ}

open Boston Primes

/-- The finite image assertion for all lifts, the finite inertia algebra
and the map from an actual completed tensor of framed deformation rings. -/
def CompleteWitt.{a} : Prop :=
  ∀ {K k : Type a} [Field K] [NumberField K] [Field k] [Finite k]
    {n p : ℕ} [Fact p.Prime] [CharP k p] {S : Set (Place K)} {r₀ : GKS K S →* GLn n k},
    S.Finite → 0 < n → IsLocallyConstant r₀ → Absolute r₀ →
    (∃ X : WittLifts p r₀, X.Universal) ∧
    ∀ X : WittLifts p r₀, (Classifies X ↔ X.Universal) ∧
      (X.Universal → Conclusions X ∧ HasTensor X ∧ (X.base.Finite ↔ FiniteLifts r₀))

theorem complete_witt (H : AbelianExponent.{u})
    (A : ∀ (K : Type u) [Field K] [NumberField K], LocalGeneration K)
    (F : FullWittCorollary.{u}) : CompleteWitt.{u} := by
  intro K k _ _ _ _ n p _ _ S r₀ hS hn hr hi
  obtain ⟨hex,h⟩ := universal H F (p:=p) hS hn hr hi
  refine ⟨hex,fun X ↦ ⟨intrinsic_iff,fun hX ↦ ?_⟩⟩
  have e := h X hX
  exact ⟨e,tensor (A K) hr e.2.2.1,finite_iff hX hn hi⟩

end BUFM.PositiveBG.Deformation.Mazur
end
end


-- OrbitNorm
section




/-! # Products of conjugates under an open-subgroup transversal -/

noncomputable section
namespace BUFM.Sen
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {G : Type v} [Group G] [TopologicalSpace G]
variable {U V W : OpenSubgroup G} {g h x y : G}

variable {L : Type u} [Field L]

theorem product_fixed (S : Sheet U ⊤) (D : G →* (L ≃+* L)) (z : L)
    (hz : ∀ i ∈ U, D i z = z) (g : G) :
    D g (∏ t ∈ S.pts, D t z) = ∏ t ∈ S.pts, D t z := by
  have he : ∀ t u, q U t = q U u → D t z = D u z := by
    intro t u h
    have he' : D (t*(t⁻¹*u)) z = D t z := by
      rw [map_mul]
      exact congrArg (D t) (hz _ (qe.mp h))
    rw [mul_inv_cancel_left] at he'
    exact he'.symm
  rw [map_prod]
  have e : ∀ t, D g (D t z) = D (g*t) z := fun t ↦ by rw [map_mul];rfl
  simp only [e]
  exact S.prod_translate (g:=g) (by simp) (fun i ↦ D i z) he

end BUFM.Sen
end

end


-- TensorCoefficients
section




/-! # The period matrix equation for a basis of invariant tensors -/

noncomputable section
namespace BUFM.Sen.Tensor
open Module TensorProduct
open scoped TensorProduct Classical
universe v w u
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 160000
variable {K E V ι κ : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (e : Basis ι K V)

theorem expansion (t : Module.End K V) (y : V) (i : ι) :
    ∑ j, (LinearMap.toMatrixAlgEquiv e t i j)*(e.repr y j) = e.repr (t y) i := by
  exact congrFun (LinearMap.toMatrix_mulVec_repr e e t y) i

theorem identity (t r : Module.End K V) (h : t*r = 1)
    (τ : E →ₐ[K] E) (x : E ⊗[K] V) (i : ι) :
    τ ((e.baseChange E).repr x i) =
    ∑ j, algebraMap K E (LinearMap.toMatrixAlgEquiv e t i j) *
      (e.baseChange E).repr (TensorProduct.map τ.toLinearMap r x) j := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,Finsupp.add_apply,mul_add,Finset.sum_add_distrib,hu,hv]
  | tmul c v =>
    rw [TensorProduct.map_tmul, Basis.baseChange_repr_tmul, map_smul]
    have hv : t (r v) = v := DFunLike.congr_fun h v
    have h₀ := expansion e t (r v) i
    rw [hv] at h₀
    simp only [Basis.baseChange_repr_tmul,AlgHom.toLinearMap_apply]
    rw [← h₀, Finset.sum_smul]
    exact Finset.sum_congr rfl (fun j _ ↦ by rw [mul_smul,Algebra.smul_def])

theorem period (t r : Module.End K V) (h : t*r = 1)
    (τ : E →ₐ[K] E) (b : Basis κ E (E ⊗[K] V))
    (hb : ∀ j, TensorProduct.map τ.toLinearMap r (b j) = b j) :
    ((e.baseChange E).toMatrix b).map τ =
      (algebraMap K E).mapMatrix (LinearMap.toMatrixAlgEquiv e t) *
        (e.baseChange E).toMatrix b := by
  ext i j
  have h₀ := identity e t r h τ (b j) i
  rw [hb] at h₀
  exact h₀

end BUFM.Sen.Tensor
end

end


-- FiniteResidueLabels
section



/-! # Frobenius labels for two embeddings of a finite field -/

noncomputable section
namespace BUFM.CoefficientLabels
universe u v
open Module FiniteField
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Finite F] [CharP F p]
    {E : Type v} [Field E]

/-- The two maps may have arbitrary common target. They come from two
reductions into the residue field of an algebraic closure. -/
theorem residue_exponent (i s : F →+* E) :
    ∃ j : Fin (Nat.log p (Nat.card F)), ∀ x : F, s x = i x ^ (p ^ j.val) := by
  letI : Algebra (ZMod p) F := ZMod.algebra _ _
  letI := i.toAlgebra
  letI := (i.comp (algebraMap (ZMod p) F)).toAlgebra
  letI : IsScalarTower (ZMod p) F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let a : F →ₐ[ZMod p] E := { s with
    commutes' := fun r ↦ DFunLike.congr_fun (RingHom.ext_zmod
      (s.comp (algebraMap (ZMod p) F)) (algebraMap (ZMod p) E)) r }
  have hdeg : finrank (ZMod p) F = Nat.log p (Nat.card F) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F),
      Nat.card_eq_fintype_card,ZMod.card,Nat.log_pow (Fact.out (p := p.Prime)).one_lt]
  obtain ⟨j,hj⟩ := (bijective_frobeniusAlgHom_pow (ZMod p) F).surjective
    (a.restrictNormal F)
  refine ⟨Fin.cast hdeg j, fun x ↦ ?_⟩
  have he := a.restrictNormal_commutes F x
  change i (a.restrictNormal F x) = s x at he
  change s x = i x ^ (p ^ j.val)
  rw [← he,← hj,AlgHom.coe_pow,coe_frobeniusAlgHom,pow_iterate,ZMod.card,map_pow]

end BUFM.CoefficientLabels
end

end
