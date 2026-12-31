import CoreBatch00480
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic


-- Positive.SimultaneousActionsOnAComparisonMatrix
section


/-! # The period equations before taking Hodge and Weil invariants -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}

def scalar (i : F →+* R) (T : R →+* R) (a : F) (b : R) (x : Rˣ) :=
  i a * T x.val = x.val * b

def comparison (i : F →+* R) (T : R →+* R)
    (M : Matrix (Fin n) (Fin n) F) (N : Matrix (Fin n) (Fin n) R) (X : GL (Fin n) R) :=
  i.mapMatrix M * T.mapMatrix X.val = X.val * N

variable {i : F →+* R} {T : R →+* R} {a b : F} {c t : R} {x y : Rˣ}
    {M : Matrix (Fin n) (Fin n) F} {N : Matrix (Fin n) (Fin n) R} {X : GL (Fin n) R}

theorem scalar.one (i : F →+* R) (T : R →+* R) : scalar i T 1 1 1 := by
  simp [scalar]

theorem scalar.mul (h : scalar i T a c x) (k : scalar i T b t y) :
    scalar i T (a*b) (c*t) (x*y) := by
  unfold scalar at *
  rw [map_mul,Units.val_mul,map_mul,mul_mul_mul_comm,h,k,mul_mul_mul_comm]

theorem scalar.inverse (h : scalar i T a c x) (ha : a ≠ 0) (ht : c*t = 1) :
    scalar i T a⁻¹ t x⁻¹ := by
  have hh : i a * T x.val * (i a⁻¹ * T (x⁻¹).val) = 1 := by
    rw [mul_mul_mul_comm,← map_mul,← map_mul,Units.mul_inv, mul_inv_cancel₀ ha,
      map_one,map_one,mul_one]
  rw [h] at hh
  unfold scalar
  symm
  apply left_inv_eq_right_inv _ hh
  rw [mul_mul_mul_comm,Units.inv_mul,mul_comm t,ht,mul_one]

theorem comparison.twist (h : comparison i T M N X) (k : scalar i T a c x) :
    comparison i T (a • M) (c • N) (scaled x X) := by
  change i.mapMatrix (a • M) * T.mapMatrix (x.val • X.val) =
    x.val • X.val * (c • N)
  rw [scale,scale,Matrix.smul_mul,Matrix.mul_smul,smul_smul,k,h,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem comparison.sum (e : Fin n ≃ Index d)
    {M : Blocks d F} {N : Blocks d R} {X : ∀ j, GL (Fin (d j)) R}
    (h : ∀ j, comparison i T (M j) (N j) (X j)) :
    comparison i T (sumMap F e M) (block e R N) (sumBasis e X) := by
  change i.mapMatrix (sumMap F e M) * T.mapMatrix (block e R (fun j ↦ (X j).val)) =
    block e R (fun j ↦ (X j).val) * block e R N
  rw [change_source,change,← map_mul,← map_mul]
  exact congrArg (block e R) (funext h)

end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.ThePeriodEquationsForInertiaAndOneFrobenius
section


/-! # Period matrices for an open subgroup, inertia and one geometric Frobenius -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}

/-- The first operator acts on the semistable period ring with the
coefficient field held fixed. The second operator is a chosen geometric
Frobenius followed by the residue degree power of crystalline Frobenius. -/
structure Semistable (H G F : Type u) [Group H] [Group G] [Field F] where
  R : Type v
  [ring : CommRing R]
  [nontriv : Nontrivial R]
  i : F →+* R
  action : H → R →+* R
  lift : G → H
  frobenius : G → R →+* R

attribute [instance] Semistable.ring Semistable.nontriv

namespace Semistable
variable (D : Semistable.{u,v} H G F)

def onLine (l : I →* H) (j : I →* G) (g : G) (χ : H →* Fˣ) (ω : G →* F) :=
  ∃ x : D.Rˣ,
    (∀ᶠ h in 𝓝 (1 : H), scalar D.i (D.action h) (χ h).val 1 x) ∧
    (∀ t, scalar D.i (D.action (l t)) (χ (l t)).val (D.i (ω (j t))) x) ∧
    scalar D.i (D.frobenius g) (χ (D.lift g)).val (D.i (ω g)) x

def onSpace (l : I →* H) (j : I →* G) (g : G)
    (s : H →* Matrix (Fin n) (Fin n) F) (ρ : G →* Matrix (Fin n) (Fin n) F) :=
  ∃ X : GL (Fin n) D.R,
    (∀ᶠ h in 𝓝 (1 : H), comparison D.i (D.action h) (s h) 1 X) ∧
    (∀ t, comparison D.i (D.action (l t)) (s (l t)) (D.i.mapMatrix (ρ (j t))) X) ∧
    comparison D.i (D.frobenius g) (s (D.lift g)) (D.i.mapMatrix (ρ g)) X

theorem one (l : I →* H) (j : I →* G) (g : G) : D.onLine l j g 1 1 := by
  refine ⟨1,Eventually.of_forall (fun h ↦ scalar.one _ _),fun t ↦ ?_,?_⟩
  · rw [MonoidHom.one_apply,MonoidHom.one_apply,map_one]
    exact scalar.one _ _
  rw [MonoidHom.one_apply,MonoidHom.one_apply,map_one]
  exact scalar.one _ _

variable {D} {χ ψ : H →* Fˣ} {ω η : G →* F}

theorem onLine.mul (h : D.onLine l j g χ ω) (k : D.onLine l j g ψ η) :
    D.onLine l j g (χ*ψ) (ω*η) := by
  obtain ⟨x,hu,hi,hf⟩ := h
  obtain ⟨y,ku,ki,kf⟩ := k
  refine ⟨x*y,?_,fun t ↦ ?_,?_⟩
  · filter_upwards [hu,ku] with _ hs ks
    simpa only [one_mul] using hs.mul ks
  · rw [MonoidHom.mul_apply,MonoidHom.mul_apply,map_mul]
    exact (hi t).mul (ki t)
  rw [MonoidHom.mul_apply,MonoidHom.mul_apply,map_mul]
  exact hf.mul kf

end Semistable
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.WeightMultiplicitiesFromCompletedComparisonMatrices
section


/-! # Hodge multiplicities from comparison matrices on a neighborhood of one -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}

/-- One embedding of the coefficient closure into a completion. -/
structure Completed (H F : Type u) [Group H] [Field F] where
  C : Type v
  [field : Field C]
  i : F →+* C
  action : H → C →+* C
  cyc : H → Cˣ

attribute [instance] Completed.field

namespace Completed
variable (D : Completed.{u,v} H F)

def factor (t : H) (k : ℤ) : D.C := (D.cyc t ^ (-k)).val

omit [TopologicalSpace H] in
theorem factor_add (t : H) (a b : ℤ) :
    D.factor t (a+b) = D.factor t a * D.factor t b := by
  simp only [factor,neg_add,zpow_add,Units.val_mul]

omit [TopologicalSpace H] in
theorem cancel (t : H) (a : ℤ) : D.factor t a * D.factor t (-a) = 1 := by
  rw [← D.factor_add,add_neg_cancel]
  simp [factor]

def onLine (χ : H →* Fˣ) (k : ℤ) :=
  ∃ x : D.Cˣ, ∀ᶠ h in 𝓝 (1 : H), scalar D.i (D.action h) (χ h).val (D.factor h k) x

def onSpace (s : H →* Matrix (Fin n) (Fin n) F) (c : ℤ → ℕ) :=
  ∃ b : Fin n → ℤ, DeRhamData.counts b = c ∧ ∃ X : GL (Fin n) D.C,
    ∀ᶠ h in 𝓝 (1 : H), comparison D.i (D.action h) (s h)
      (diagonal (fun j ↦ D.factor h (b j))) X

theorem one : D.onLine 1 0 := by
  refine ⟨1,Eventually.of_forall fun t ↦ ?_⟩
  simp [scalar,factor]

variable {D} {χ ψ : H →* Fˣ} {a b : ℤ}

theorem onLine.mul (h : D.onLine χ a) (k : D.onLine ψ b) :
    D.onLine (χ*ψ) (a+b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  refine ⟨x*y,?_⟩
  filter_upwards [hx,hy] with t ex ey
  rw [factor_add]
  exact ex.mul ey

theorem onLine.inverse (h : D.onLine χ a) : D.onLine χ⁻¹ (-a) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x⁻¹,?_⟩
  filter_upwards [hx] with t he
  rw [MonoidHom.inv_apply,Units.val_inv_eq_inv_val]
  exact he.inverse (χ t).ne_zero (D.cancel _ _)

end Completed
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.SimultaneousSpecializationOfAFiniteSetOfScalars
section




/-! # Specialization of finitely many period coefficients over an algebraically closed field -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}



namespace Specialization
variable [IsAlgClosed F] [Algebra F R] [Nontrivial R]

theorem at_closed_point [Algebra.FiniteType F R] :
    Nonempty (R →ₐ[F] F) := by
  obtain ⟨M,hM⟩ := Ideal.exists_maximal R
  letI := Ideal.Quotient.field M
  have hf : (algebraMap F (R ⧸ M)).Finite :=
    RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr
      (algebraMap_finiteType_iff_algebra_finiteType.mpr (Algebra.FiniteType.quotient F M))
  haveI : Algebra.IsIntegral F (R ⧸ M) := ⟨hf.to_isIntegral⟩
  exact ⟨(IsAlgClosed.lift (R:=F) (S:=R ⧸ M) (M:=F)).comp (Ideal.Quotient.mkₐ F M)⟩

theorem for_pair (A B : Matrix (Fin n) (Fin n) R) :
    ∃ D : Subalgebra F R, Nonempty (D →ₐ[F] F) ∧
      (∀ i j, A i j ∈ D) ∧ (∀ i j, B i j ∈ D) := by
  let f (p : Bool × Fin n × Fin n) := if p.1 then A p.2.1 p.2.2 else B p.2.1 p.2.2
  let U := Finset.univ.image f
  let D := Algebra.adjoin F (U : Set R)
  haveI : Algebra.FiniteType F D := D.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset U)
  refine ⟨D,at_closed_point,?_,?_⟩
  · exact fun i j ↦ Algebra.subset_adjoin (Finset.mem_image.mpr
      ⟨(true,i,j),Finset.mem_univ _,rfl⟩)
  · exact fun i j ↦ Algebra.subset_adjoin (Finset.mem_image.mpr
      ⟨(false,i,j),Finset.mem_univ _,rfl⟩)

end Specialization
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.OneSpecializationForArbitrarilyManyIntertwinings
section


/-! # One matrix realizes every intertwining relation over the ground field -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}



namespace Specialization
variable [IsAlgClosed F] [Nontrivial R]

theorem descend (i : F →+* R) (S : GL (Fin n) R) :
    ∃ P : GL (Fin n) F, ∀ A B : Matrix (Fin n) (Fin n) F,
      i.mapMatrix A * S.val = S.val * i.mapMatrix B → A * P.val = P.val * B := by
  letI := i.toAlgebra
  obtain ⟨D,⟨f⟩,hu,hv⟩ := for_pair (F:=F) S.val S.inv
  let j := D.val.toRingHom
  let u : Matrix (Fin n) (Fin n) D := fun a b ↦ ⟨_,hu a b⟩
  let v : Matrix (Fin n) (Fin n) D := fun a b ↦ ⟨_,hv a b⟩
  have ju : j.mapMatrix u = S.val := rfl
  have jv : j.mapMatrix v = S.inv := rfl
  have hj : Function.Injective (j.mapMatrix (m:=Fin n)) :=
    Matrix.map_injective (show Function.Injective j from Subtype.val_injective)
  have h₁ : u * v = 1 := by
    apply hj
    rw [map_mul,ju,jv,map_one,S.val_inv]
  have h₂ : v * u = 1 := by
    apply hj
    rw [map_mul,ju,jv,map_one,S.inv_val]
  let g := f.toRingHom.mapMatrix (m:=Fin n)
  refine ⟨⟨g u,g v,by rw [← map_mul,h₁,map_one],by rw [← map_mul,h₂,map_one]⟩,?_⟩
  have hf : ∀ A : Matrix (Fin n) (Fin n) F, g ((algebraMap F D).mapMatrix A) = A := by
    intro A
    ext a b
    exact f.commutes (A a b)
  intro A B h
  have hD : (algebraMap F D).mapMatrix A * u = u * (algebraMap F D).mapMatrix B := by
    apply hj
    rw [map_mul,map_mul,ju]
    exact h
  have h' := congrArg g hD
  rw [map_mul,map_mul,hf,hf] at h'
  exact h'

end Specialization
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.OperationsOnTheLabelledHodgeTateMatrices
section


/-! # Tensoring and adding the labelled Hodge–Tate matrices -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}

namespace Completed
variable {D : Completed.{u,v} H F} {χ : H →* Fˣ} {a : ℤ}
    {s : H →* Matrix (Fin n) (Fin n) F} {c : ℤ → ℕ}

theorem onSpace.twist (h : D.onSpace s c) (k : D.onLine χ a) :
    D.onSpace (tensor (values χ) s) (fun b ↦ c (b-a)) := by
  obtain ⟨b,rfl,X,hX⟩ := h
  obtain ⟨x,hx⟩ := k
  refine ⟨fun i ↦ a + b i,?_,scaled x X,?_⟩
  · funext j
    simp only [DeRhamData.counts,eq_sub_iff_add_eq']
  filter_upwards [hX,hx] with t hu hv
  have he : (fun i ↦ D.factor t (a + b i)) =
      D.factor t a • (fun i ↦ D.factor t (b i)) :=
    funext fun i ↦ D.factor_add t a (b i)
  rw [he,diagonal_smul]
  exact hu.twist hv

theorem onSpace.direct (e : Fin n ≃ Index d)
    {r : ∀ i, H →* Matrix (Fin (d i)) (Fin (d i)) F} {c : A → ℤ → ℕ}
    (h : ∀ i, D.onSpace (r i) (c i)) :
    D.onSpace (orthogonal e r) (fun k ↦ ∑ i, c i k) := by
  choose b hb X hX using h
  refine ⟨fun j ↦ b (e j).1 (e j).2,?_,sumBasis e X,?_⟩
  · funext k
    let f : Index d → ℕ := fun i ↦ if b i.1 i.2 = k then 1 else 0
    exact ((e.sum_comp f).trans (Fintype.sum_sigma f)).trans
      (Finset.sum_congr rfl (fun i _ ↦ congrFun (hb i) k))
  filter_upwards [eventually_all.mpr hX] with t ht
  rw [diagonal_blocks e (fun i j ↦ D.factor t (b i j))]
  exact comparison.sum e ht

end Completed
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.TheMatrixRelatingTwoSemistablePeriodBases
section


/-! # Comparing two period bases without a choice of eigenvectors -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}



variable {i : F →+* R} {T : R →+* R} {A B : Matrix (Fin n) (Fin n) R}
    {M : Matrix (Fin n) (Fin n) F} {X Y : GL (Fin n) R}

theorem comparison.ratio (h : comparison i T M A X) (k : comparison i T M B Y) :
    A * T.mapMatrix (X⁻¹ * Y).val = (X⁻¹ * Y).val * B := by
  apply X.isUnit.mul_left_cancel
  unfold comparison at h k
  rw [← mul_assoc,← h,mul_assoc,← map_mul,← Units.val_mul,mul_inv_cancel_left,
    ← mul_assoc,← Units.val_mul,mul_inv_cancel_left,k]

theorem comparison.fixed (h : comparison i T M 1 X) (k : comparison i T M 1 Y) :
    T.mapMatrix (X⁻¹ * Y).val = (X⁻¹ * Y).val := by
  simpa only [one_mul,mul_one] using h.ratio k

theorem comparison.intertwine (h : comparison i T M A X) (k : comparison i T M B Y)
    (e : ∀ a b, T ((X⁻¹ * Y).val a b) = (X⁻¹ * Y).val a b) :
    A * (X⁻¹ * Y).val = (X⁻¹ * Y).val * B := by
  have ht : T.mapMatrix (X⁻¹ * Y).val = (X⁻¹ * Y).val := Matrix.ext e
  rw [← h.ratio k,ht]

end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.FieldsOfDefinitionOfTheLocalMatrices
section


/-! # Continuous matrices with entries in one finite coefficient field -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}
variable (k : Type w) [Field k] [Algebra k F] [TopologicalSpace F]

def finiteLine (χ : H →* Fˣ) : Prop :=
  Continuous (values χ) ∧ ∃ E : IntermediateField k F, FiniteDimensional k E ∧
    ∀ h, (χ h).val ∈ E

def finiteSpace (s : H →* Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i j, Continuous (fun h ↦ s h i j)) ∧
    ∃ E : IntermediateField k F, FiniteDimensional k E ∧ ∀ h i j, s h i j ∈ E

omit [TopologicalSpace F] in
theorem common_field {ι : Type u} [Fintype ι] (D : ι → IntermediateField k F)
    (hf : ∀ i, FiniteDimensional k (D i)) :
    ∃ M : IntermediateField k F, FiniteDimensional k M ∧ ∀ i, D i ≤ M := by
  suffices h : ∀ s : Finset ι, ∃ M : IntermediateField k F,
      FiniteDimensional k M ∧ ∀ i ∈ s, D i ≤ M by
    obtain ⟨M,hm,hM⟩ := h Finset.univ
    exact ⟨M,hm,fun i ↦ hM i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥,inferInstance,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨M,hm,hM⟩ := ih
    letI := hf i
    refine ⟨D i ⊔ M,IntermediateField.finiteDimensional_sup _ _,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact le_sup_left
    exact le_sup_of_le_right (hM k hk)

theorem finiteLine.one : finiteLine k (1 : H →* Fˣ) :=
  ⟨continuous_const,⊥,inferInstance,fun _ ↦ one_mem _⟩

variable {k} {χ ψ : H →* Fˣ} {s : H →* Matrix (Fin n) (Fin n) F}

theorem finiteLine.mul [ContinuousMul F] (h : finiteLine k χ) (h' : finiteLine k ψ) :
    finiteLine k (χ*ψ) := by
  obtain ⟨hc,E,he,hm⟩ := h
  obtain ⟨hc',E',he',hm'⟩ := h'
  refine ⟨hc.mul hc',E ⊔ E',IntermediateField.finiteDimensional_sup _ _,fun g ↦ ?_⟩
  exact (E ⊔ E').mul_mem
    ((show E ≤ E ⊔ E' from le_sup_left) (hm g))
    ((show E' ≤ E ⊔ E' from le_sup_right) (hm' g))

theorem finiteLine.inverse [HasContinuousInv₀ F] (h : finiteLine k χ) :
    finiteLine k χ⁻¹ := by
  obtain ⟨hc,E,he,hm⟩ := h
  refine ⟨?_,E,he,fun g ↦ ?_⟩
  · refine (hc.inv₀ (fun g ↦ (χ g).ne_zero)).congr (fun g ↦ ?_)
    exact (Units.val_inv_eq_inv_val _).symm
  rw [MonoidHom.inv_apply,Units.val_inv_eq_inv_val]
  exact E.inv_mem (hm g)

theorem finiteSpace.twist [ContinuousMul F] (h : finiteSpace k s) (h' : finiteLine k χ) :
    finiteSpace k (tensor (values χ) s) := by
  obtain ⟨hc,E,he,hm⟩ := h'
  obtain ⟨hc',E',he',hm'⟩ := h
  refine ⟨fun i j ↦ hc.mul (hc' i j), E ⊔ E',IntermediateField.finiteDimensional_sup _ _,
    fun g i j ↦ ?_⟩
  exact (E ⊔ E').mul_mem
    ((show E ≤ E ⊔ E' from le_sup_left) (hm g))
    ((show E' ≤ E ⊔ E' from le_sup_right) (hm' g i j))

end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.WeilMatricesFromDifferentPeriodBasesAreConjugate
section



/-! # Independence of the period basis by simultaneous specialization -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}



namespace Semistable
variable {D : Semistable.{u,v} H G F}
    {s : H →* Matrix (Fin n) (Fin n) F} {ρ τ : G →* Matrix (Fin n) (Fin n) F}

def onConstants (D : Semistable.{u,v} H G F) (l : I →* H) (g : G) : Prop :=
  ∀ x : D.R, (∀ᶠ h in 𝓝 (1 : H), D.action h x = x) →
    (∀ t, D.action (l t) x = x) ∧ D.frobenius g x = x

theorem onSpace.conjugate [IsAlgClosed F]
    (hc : D.onConstants l g) (hρ : D.onSpace l j g s ρ) (hτ : D.onSpace l j g s τ) :
    ∃ P : GL (Fin n) F, (∀ t, ρ (j t) * P.val = P.val * τ (j t)) ∧
      ρ g * P.val = P.val * τ g := by
  obtain ⟨X,hX,iX,fX⟩ := hρ
  obtain ⟨Y,hY,iY,fY⟩ := hτ
  let S := X⁻¹ * Y
  have hs (a b : Fin n) : ∀ᶠ h in 𝓝 (1 : H), D.action h (S.val a b) = S.val a b := by
    filter_upwards [hX,hY] with h hx hy
    exact congrArg (fun M ↦ M a b) (hx.fixed hy)
  obtain ⟨P,hP⟩ := Specialization.descend D.i S
  refine ⟨P,fun t ↦ hP _ _ ?_,hP _ _ ?_⟩
  · exact (iX t).intertwine (iY t) (fun a b ↦ (hc _ (hs a b)).1 t)
  · exact fX.intertwine fY (fun a b ↦ (hc _ (hs a b)).2)

end Semistable
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.AChangeOfCompletedFrameWithoutAnOrderOnTheIndices
section


/-! # The nonzero transversal for a change of frame on an unordered finite set -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}


namespace Completed
variable (D : Completed.{u,0} H F)

variable {ι : Type v} [Fintype ι] [DecidableEq ι]

theorem transversal {C : Type u} [Field C] (X : GL ι C) :
    ∃ σ : Equiv.Perm ι, ∀ i, X.val (σ i) i ≠ 0 := by
  have h : X.val.det ≠ 0 := (GeneralLinearGroup.det X).ne_zero
  rw [Matrix.det_apply'] at h
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ,fun i ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ _)⟩

theorem between {C : Type u} [Field C] (X Y : GL ι C) (R : Matrix ι ι C)
    (α : C →+* C) (d e : ι → C)
    (hx : R * α.mapMatrix X.val = X.val * Matrix.diagonal d)
    (hy : R * α.mapMatrix Y.val = Y.val * Matrix.diagonal e) (i j : ι) :
    d i * α ((X⁻¹ * Y).val i j) = (X⁻¹ * Y).val i j * e j := by
  let P := (X⁻¹ * Y).val
  have he : X.val * P = Y.val := by
    change X.val * (X.inv * Y.val) = _
    rw [← Matrix.mul_assoc,X.val_inv,one_mul]
  have h : Matrix.diagonal d * α.mapMatrix P = P * Matrix.diagonal e := by
    apply X.isUnit.mul_right_inj.mp
    rw [← Matrix.mul_assoc,← hx,Matrix.mul_assoc,← map_mul,he,hy,← Matrix.mul_assoc,he]
  simpa only [diagonal_mul,mul_diagonal,RingHom.mapMatrix_apply,Matrix.map_apply] using
    congrArg (fun M : Matrix ι ι C ↦ M i j) h

end Completed
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.DualsAndTwistsOfTheSemistablePeriodMatrices
section


/-! # Tensoring period bases with characters and their inverses -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}

namespace Semistable
variable {D : Semistable.{u,v} H G F} {χ ψ : H →* Fˣ} {ω η : G →* F}
    {s : H →* Matrix (Fin n) (Fin n) F} {ρ : G →* Matrix (Fin n) (Fin n) F}

theorem onLine.inverse (h : D.onLine l j g χ ω) (he : ∀ t, ω t * η t = 1) :
    D.onLine l j g χ⁻¹ η := by
  have hi (t : G) : D.i (ω t) * D.i (η t) = 1 := by rw [← map_mul,he,map_one]
  obtain ⟨x,hu,ha,hf⟩ := h
  refine ⟨x⁻¹,?_,fun t ↦ ?_,?_⟩
  · filter_upwards [hu] with t ht
    rw [MonoidHom.inv_apply,Units.val_inv_eq_inv_val]
    exact ht.inverse (χ t).ne_zero (one_mul 1)
  · rw [MonoidHom.inv_apply,Units.val_inv_eq_inv_val]
    exact (ha t).inverse (χ (l t)).ne_zero (hi _)
  rw [MonoidHom.inv_apply,Units.val_inv_eq_inv_val]
  exact hf.inverse (χ _).ne_zero (hi _)

theorem onSpace.twist (h : D.onSpace l j g s ρ) (k : D.onLine l j g χ ω) :
    D.onSpace l j g (tensor (values χ) s) (tensor ω ρ) := by
  obtain ⟨X,hu,ha,hf⟩ := h
  obtain ⟨x,ku,ka,kf⟩ := k
  refine ⟨scaled x X,?_,fun t ↦ ?_,?_⟩
  · filter_upwards [hu,ku] with t ht kt
    simpa only [one_smul] using ht.twist kt
  · change comparison _ _ _ (D.i.mapMatrix (ω (j t) • ρ (j t))) _
    rw [scale]
    exact (ha t).twist (ka t)
  change comparison _ _ _ (D.i.mapMatrix (ω g • ρ g)) _
  rw [scale]
  exact hf.twist kf

theorem onSpace.direct (e : Fin n ≃ Index d)
    {r : ∀ i, H →* Matrix (Fin (d i)) (Fin (d i)) F}
    {w : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) F}
    (h : ∀ i, D.onSpace l j g (r i) (w i)) :
    D.onSpace l j g (orthogonal e r) (orthogonal e w) := by
  choose X hu ha hf using h
  refine ⟨sumBasis e X,?_,fun t ↦ ?_,?_⟩
  · filter_upwards [eventually_all.mpr hu] with t ht
    have h₁ : block e D.R (fun i ↦ (1 : Matrix (Fin (d i)) (Fin (d i)) D.R)) = 1 :=
      map_one (block e D.R)
    rw [← h₁]
    exact comparison.sum e ht
  · change comparison _ _ _ (D.i.mapMatrix (sumMap F e (fun a ↦ w a (j t)))) _
    rw [change_source]
    exact comparison.sum e (fun a ↦ ha a t)
  change comparison _ _ _ (D.i.mapMatrix (sumMap F e (fun a ↦ w a g))) _
  rw [change_source]
  exact comparison.sum e hf

end Semistable
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.FinitenessOfWeilInertiaFromThePeriodBasis
section


/-! # Finite Weil inertia from the same period basis -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}

namespace Semistable
variable {D : Semistable.{u,v} H G F} {χ ψ : H →* Fˣ} {ω η : G →* F}
    {s : H →* Matrix (Fin n) (Fin n) F} {ρ : G →* Matrix (Fin n) (Fin n) F}

variable [TopologicalSpace I] [IsTopologicalGroup I]

omit [IsTopologicalGroup I] in
theorem onSpace.trivial_near_one (h : D.onSpace l j g s ρ) (hl : Continuous l) :
    ∀ᶠ t in 𝓝 (1 : I), ρ (j t) = 1 := by
  obtain ⟨X,hu,hi,_⟩ := h
  have hc : Tendsto l (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using hl.tendsto 1
  filter_upwards [hc.eventually hu] with t ht
  have he : D.i.mapMatrix (ρ (j t)) = 1 :=
    X.mul_right_inj.mp ((hi t).symm.trans ht)
  apply Matrix.map_injective D.i.injective
  exact he.trans (map_one D.i.mapMatrix).symm

theorem onSpace.locally_constant (h : D.onSpace l j g s ρ) (hl : Continuous l) :
    IsLocallyConstant (ρ.comp j) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  have hc : Tendsto (fun x ↦ t⁻¹*x) (𝓝 t) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuous_mul_left t⁻¹).tendsto t
  filter_upwards [hc.eventually (h.trivial_near_one hl)] with x hx
  change ρ (j x) = ρ (j t)
  have he := congrArg (fun z ↦ ρ (j t) * z) hx
  dsimp only at he
  rw [← map_mul,← map_mul,mul_inv_cancel_left,mul_one] at he
  exact he

theorem onSpace.finite [CompactSpace I] (h : D.onSpace l j g s ρ) (hl : Continuous l) :
    (Set.range (ρ.comp j)).Finite :=
  (h.locally_constant hl).range_finite

end Semistable
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.TheMultisetOfWeightsOverAnOpenDecompositionSubgroup
section


/-! # The multiset of weights for completed comparison matrices on open subgroups -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}


namespace Completed
variable (D : Completed.{u,0} H F)

def separates : Prop :=
  ∀ a b : ℤ, ∀ x : D.C, x ≠ 0 → (∀ᶠ t in 𝓝 (1 : H),
    D.factor t a * D.action t x = x * D.factor t b) → a = b

variable {D} {s : H →* Matrix (Fin n) (Fin n) F}

theorem match_matrices (hv : D.separates) (a b : Fin n → ℤ)
    (X Y : GL (Fin n) D.C)
    (hx : ∀ᶠ t in 𝓝 (1 : H), comparison D.i (D.action t) (s t)
        (Matrix.diagonal (fun i ↦ D.factor t (a i))) X)
    (hy : ∀ᶠ t in 𝓝 (1 : H), comparison D.i (D.action t) (s t)
        (Matrix.diagonal (fun i ↦ D.factor t (b i))) Y) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, a (π i) = b i := by
  obtain ⟨π,hπ⟩ := transversal (ι:=Fin n) (C:=D.C) (X⁻¹ * Y)
  refine ⟨π,fun i ↦ hv _ _ _ (hπ i) ?_⟩
  filter_upwards [hx,hy] with t ht hu
  exact between (ι:=Fin n) (C:=D.C) X Y (D.i.mapMatrix (s t))
    (D.action t) (fun j ↦ D.factor t (a j)) (fun j ↦ D.factor t (b j)) ht hu (π i) i

theorem unique (hv : D.separates) {a b : ℤ → ℕ}
    (ha : D.onSpace s a) (hb : D.onSpace s b) : a = b := by
  obtain ⟨x,rfl,X,hx⟩ := ha
  obtain ⟨y,rfl,Y,hy⟩ := hb
  obtain ⟨π,hπ⟩ := match_matrices hv x y X Y hx hy
  rw [← DeRhamData.counts_reindex π x, show x ∘ π = y from funext hπ]

end Completed
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.OneFieldForEveryBlockOfThePeriodProblem
section


/-! # A finite coefficient field for the direct sum -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}
variable (k : Type w) [Field k] [Algebra k F] [TopologicalSpace F]

variable {k}

theorem finiteSpace.direct (e : Fin n ≃ Index d)
    {r : ∀ i, H →* Matrix (Fin (d i)) (Fin (d i)) F}
    (h : ∀ i, finiteSpace k (r i)) :
    finiteSpace k (orthogonal e r) := by
  choose E he hm using fun i ↦ (h i).2
  obtain ⟨M,hM,inc⟩ := common_field k E he
  refine ⟨fun i j ↦ ?_,M,hM,fun g i j ↦ ?_⟩
  · change Continuous (fun g ↦ (blockDiagonal' (fun a ↦ r a g)) (e i) (e j))
    by_cases eq : (e i).1 = (e j).1
    · simp only [blockDiagonal'_apply,dif_pos eq]
      exact (h _).1 _ _
    · simp only [blockDiagonal'_apply,dif_neg eq]
      exact continuous_const
  change (blockDiagonal' (fun a ↦ r a g)) (e i) (e j) ∈ M
  rw [blockDiagonal'_apply]
  split
  · exact inc _ (hm _ _ _ _)
  exact zero_mem M

end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.ComparingOneCompletedPeriodWithAFullFrame
section


/-! # One homogeneous period against a full comparison matrix -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
variable {H G I : Type u} [Group H] [Group G] [Group I] [TopologicalSpace H]
    {l : I →* H} {j : I →* G} {g : G}


namespace Completed
variable {D : Completed.{u,0} H F} {s : H →* Matrix (Fin n) (Fin n) F}


theorem one_column {C : Type v} [Field C] (X : GL (Fin n) C)
    (R : Matrix (Fin n) (Fin n) C) (α : C →+* C) (d : Fin n → C)
    (e : C) (x : Fin n → C)
    (hx : R * α.mapMatrix X.val = X.val * Matrix.diagonal d)
    (hy : R *ᵥ (α ∘ x) = e • x) (i : Fin n) :
    d i * α ((X.inv *ᵥ x) i) = (X.inv *ᵥ x) i * e := by
  let y := X.inv *ᵥ x
  have h₁ : X.val *ᵥ y = x := by
    rw [show y = _ from rfl,mulVec_mulVec,X.val_inv,one_mulVec]
  have h₂ : α.mapMatrix X.val *ᵥ (α ∘ y) = α ∘ x := by
    funext k
    exact (α.map_mulVec X.val y k).symm.trans (congrArg α (congrFun h₁ k))
  have h₃ : Matrix.diagonal d *ᵥ (α ∘ y) = e • y := by
    apply mulVec_injective_of_isUnit X.isUnit
    rw [mulVec_mulVec,← hx,← mulVec_mulVec,h₂,hy,mulVec_smul,h₁]
  exact ((mulVec_diagonal d (α ∘ y) i).symm.trans
    (congrFun h₃ i)).trans (mul_comm e (y i))

end Completed
end PeriodEquation
end BUFM.Periods.LocalComparison

end
end


-- Positive.TransportOfAComparisonMatrixThroughARingMap
section


/-! # Transport of a period matrix through a coefficient preserving map -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Module Jacquet Isobaric Filter Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 450000
namespace PeriodEquation
variable {F : Type u} [Field F] {R : Type v} [CommRing R]
    {R' : Type w} [CommRing R'] {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}

variable {i : F →+* R} {T U a : R →+* R}
    {M : Matrix (Fin n) (Fin n) F} {N : Matrix (Fin n) (Fin n) R} {X : GL (Fin n) R}

variable {f : R →+* R'} {j : F →+* R'} {T' : R' →+* R'}

theorem transport_coeff (h : f.comp i = j) (M : Matrix (Fin n) (Fin n) F) :
    f.mapMatrix (i.mapMatrix M) = j.mapMatrix M := by
  rw [← RingHom.comp_apply, RingHom.mapMatrix_comp, h]

theorem comparison.transport (e : comparison i T M N X)
    (h : f.comp i = j) (k : f.comp T = T'.comp f) :
    comparison j T' M (f.mapMatrix N) (GeneralLinearGroup.map f X) := by
  have he := congrArg (fun Y ↦ f.mapMatrix Y) e
  change f.mapMatrix (i.mapMatrix M * T.mapMatrix X.val) = f.mapMatrix (X.val * N) at he
  rw [map_mul, map_mul, transport_coeff h, ← RingHom.comp_apply f.mapMatrix T.mapMatrix,
    RingHom.mapMatrix_comp, k, ← RingHom.mapMatrix_comp, RingHom.comp_apply] at he
  exact he

theorem comparison.transport_one (e : comparison i T M 1 X)
    (h : f.comp i = j) (k : f.comp T = T'.comp f) :
    comparison j T' M 1 (GeneralLinearGroup.map f X) := by
  simpa only [map_one] using e.transport h k

theorem comparison.transport_action (L : Matrix (Fin n) (Fin n) F)
    (e : comparison i T M (i.mapMatrix L) X)
    (h : f.comp i = j) (k : f.comp T = T'.comp f) :
    comparison j T' M (j.mapMatrix L) (GeneralLinearGroup.map f X) := by
  rw [← transport_coeff h L]
  exact e.transport h k

end PeriodEquation
end BUFM.Periods.LocalComparison

end
end
