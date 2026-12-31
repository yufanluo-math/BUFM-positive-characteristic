import CoreBatch10377
import CoreBatch10307
import CoreBatch10294
import CoreBatch10321


-- Positive.TheOrderIsomorphismAfterFiniteDescent
section


/-! # The order isomorphism after descent and restoration of coefficients -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Fintype ι] [DecidableEq ι] [Group G] [Group H]

namespace Rational
variable {f : E → V → V} {d : H → V → V} {r : G →* Matrix ι ι E}
    {weak : Submodule K V → Prop} (D : Rational k R f d r weak)
    [Nontrivial R] {M : Submodule k (ι → E)}

abbrev filtered (f : E → V → V) (d : H → V → V) (weak : Submodule K V → Prop) :=
  {C : Submodule K V // invariant f d C ∧ weak C}

abbrev subreps (r : G →* Matrix ι ι E) :=
  {U : Submodule E (ι → E) // Stable r U}

theorem forward (C : filtered f d weak) :
    ∃ U : subreps r, Matched D.e C.val (U.val.restrictScalars k) := by
  obtain ⟨M,h⟩ := D.admissible C.val C.prop.2
  obtain ⟨U,hu,rfl⟩ := D.descend h C.prop.1
  exact ⟨⟨U,hu⟩,h⟩

theorem backward (U : subreps r) :
    ∃ C : filtered f d weak, Matched D.e C.val (U.val.restrictScalars k) := by
  obtain ⟨C,hc,h⟩ := D.subrepresentation (U.val.restrictScalars k) (fun g _ ↦ U.prop g)
  exact ⟨⟨C,D.ascend h U.prop,hc⟩,h⟩

def objects : filtered f d weak ≃o subreps r where
  toFun C := (D.forward C).choose
  invFun U := (D.backward U).choose
  left_inv C := by
    have h := (D.forward C).choose_spec
    have m := (D.backward (D.forward C).choose).choose_spec
    exact Subtype.ext (le_antisymm ((m.order h).mpr le_rfl) ((h.order m).mpr le_rfl))
  right_inv U := by
    have h := (D.backward U).choose_spec
    have m := (D.forward (D.backward U).choose).choose_spec
    exact Subtype.ext (Submodule.restrictScalars_injective k E _
      (le_antisymm ((m.order h).mp le_rfl) ((h.order m).mp le_rfl)))
  map_rel_iff' := fun {C C'} ↦
    ((D.forward C).choose_spec.order (D.forward C').choose_spec).symm

theorem match_objects (C : filtered f d weak) :
    Matched D.e C.val ((D.objects C).val.restrictScalars k) :=
  (D.forward C).choose_spec

theorem dimension (C : filtered f d weak) :
    finrank K C.val = finrank k E * finrank E (D.objects C).val := by
  rw [(D.match_objects C).dimension,Module.finrank_mul_finrank]
  rfl

end Rational
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.RecoveringTheFullCoefficientAlgebraOfACrystallineSubobject
section




/-! # Recovering the action of the coefficient tensor product from the coefficient field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates
namespace Component
variable (X : Component P D)
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F}


variable {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] P.K] [Algebra ℚ_[p] X.E]


theorem smul_on_source (c : P.K) (r : X.R) (x : P.V) :
    (c • r) • x = c • (r • x) := by
  apply X.basis.injective
  rw [X.action_apply,map_smul,X.action_apply]
  ext i
  exact Algebra.smul_mul_assoc c r (X.basis x i)

variable (η : P.K ⊗[ℚ_[p]] X.E ≃ₐ[P.K] X.R)

def coefficientAction (a : X.E) (x : P.V) := η (1 ⊗ₜ[ℚ_[p]] a) • x

theorem by_coefficients (C : Submodule P.K P.V) :
    X.invariant C ↔ RationalDescent.invariant (X.coefficientAction η)
      (fun (_ : PUnit.{u+1}) x ↦ x) C := by
  constructor
  · intro h
    exact ⟨fun a ↦ h _,fun _ _ hx ↦ hx⟩
  intro h r x hx
  obtain ⟨w,rfl⟩ := η.surjective r
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero,zero_smul]; exact C.zero_mem
  | add y z hy hz => rw [map_add,add_smul]; exact C.add_mem hy hz
  | tmul c a =>
    have he : (c ⊗ₜ[ℚ_[p]] a) = c • ((1 : P.K) ⊗ₜ[ℚ_[p]] a) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [he,map_smul,X.smul_on_source]
    exact C.smul_mem c (h.1 a x hx)

omit [Fintype S] in
include η in
theorem coefficient_degree : finrank P.K X.R = finrank ℚ_[p] X.E :=
  η.toLinearEquiv.finrank_eq.symm.trans Module.finrank_baseChange

end Component
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheUnderlyingOrderOfCrystallineCoefficientSubspaces
section


/-! # The order on the weakly admissible subspaces before and after restriction of scalars -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates
namespace Component
variable (X : Component P D)
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F}


variable {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] P.K] [Algebra ℚ_[p] X.E]


def underlying (η : P.K ⊗[ℚ_[p]] X.E ≃ₐ[P.K] X.R) :
    X.gradedAdmissible p ≃o RationalDescent.Rational.filtered (X.coefficientAction η)
      (fun (_ : PUnit.{u+1}) x ↦ x) (P.weakAt p) where
  toFun C := ⟨C.val,(X.by_coefficients η _).mp C.prop.1,C.prop.2⟩
  invFun C := ⟨C.val,(X.by_coefficients η _).mpr C.prop.1,C.prop.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Component
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheRationalComparisonDiagramAtTheSplitPrime
section


/-! # The rational comparison in the common crystalline period ring -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates
namespace Component
variable (X : Component P D)
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F}


variable {p : ℕ} [Fact p.Prime]
open BUFM.PositiveBG.Crystalline RationalDescent

/-- Comparison of a rational crystalline representation, its rational
subrepresentations and the weakly admissible subspaces of its filtered
isocrystal. Only the ambient comparison needs the endomorphisms from
the coefficient field. -/
structure Diagram (X : Component P D) [Algebra ℚ_[p] P.K] [Algebra ℚ_[p] X.E]
    (η : P.K ⊗[ℚ_[p]] X.E ≃ₐ[P.K] X.R)
    (Z : RationalPeriods ℚ_[p] G) [Algebra P.K Z.R] (s : G →* Matrix ι ι X.E) where
  e : (Z.R ⊗[P.K] P.V) ≃ₗ[Z.R] (Z.R ⊗[ℚ_[p]] (ι → X.E))
  coefficients : ∀ a x, operate (AlgHom.id ℚ_[p] Z.R) (scalarOp ℚ_[p] ι a) (value e x) =
    value e (X.coefficientAction η a x)
  galois : ∀ g x, operate (Z.σ g).toAlgHom (matrixOp ℚ_[p] s g) (value e x) = value e x
  admissible : ∀ C, P.weakAt p C → ∃ U : Submodule ℚ_[p] (ι → X.E), RationalDescent.Matched e C U
  subrepresentation : ∀ U : Submodule ℚ_[p] (ι → X.E), (∀ g, ∀ y ∈ U, s g *ᵥ y ∈ U) →
    ∃ C, P.weakAt p C ∧ RationalDescent.Matched e C U

def Diagram.rational {X : Component P D} [Algebra ℚ_[p] P.K] [Algebra ℚ_[p] X.E]
    {η : P.K ⊗[ℚ_[p]] X.E ≃ₐ[P.K] X.R}
    {Z : RationalPeriods ℚ_[p] G} [Algebra P.K Z.R] {s : G →* Matrix ι ι X.E}
    (D₁ : X.Diagram η Z s) :
    Rational ℚ_[p] Z.R (X.coefficientAction η) (fun (_ : PUnit.{u+1}) x ↦ x) s
      (P.weakAt p) where
  π := 1
  onto _ := ⟨1,Subsingleton.elim _ _⟩
  σ g := (Z.σ g).toAlgHom
  e := D₁.e
  coefficients := D₁.coefficients
  descent := D₁.galois
  admissible := D₁.admissible
  subrepresentation U h := D₁.subrepresentation U (fun g ↦ h g rfl)

end Component
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheOrderAndDegreeFormulaFromRationalCrystallineComparison
section


/-! # Crystalline subobjects with coefficients from rational comparison -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates
namespace Component
variable (X : Component P D)
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F}


variable {p : ℕ} [Fact p.Prime]
open BUFM.PositiveBG.Crystalline RationalDescent

structure RationalCrystal (X : Component P D) (Z : RationalPeriods ℚ_[p] G)
    (r : G →* Matrix ι ι F) where
  [base : Algebra ℚ_[p] P.K]
  [coeff : Algebra ℚ_[p] X.E]
  [finite : FiniteDimensional ℚ_[p] X.E]
  [inc : Algebra X.E F]
  η : P.K ⊗[ℚ_[p]] X.E ≃ₐ[P.K] X.R
  ι₀ : P.K ≃ₐ[ℚ_[p]] Z.F
  s : G →* Matrix ι ι X.E
  realizes : ∀ g, (algebraMap X.E F).mapMatrix (s g) = r g
  diagram :
    letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
    X.Diagram η Z s

def RationalCrystal.graded {X : Component P D} {Z : RationalPeriods ℚ_[p] G}
    (W : X.RationalCrystal Z r) : X.Graded p r := by
  letI := W.base
  letI := W.coeff
  letI := W.inc
  letI := (Z.j.comp W.ι₀.toAlgHom).toRingHom.toAlgebra
  exact {
    s := W.s
    realizes := W.realizes
    objects := (X.underlying W.η).trans W.diagram.rational.objects
    dimension C := by
      rw [X.coefficient_degree W.η]
      exact W.diagram.rational.dimension (X.underlying W.η C)
  }

end Component
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ComputingTheFullCrystalFromItsFiltrationCoordinates
section


/-! # Frobenius on the scalar extension defined by the filtration -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

def coord (C : Period B ν) [IsScalarTower C.K C.L F] :
    (F ⊗[C.K] C.V) ≃ₗ[F] (S × C.J) → Fin n → F :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange C.K C.L F F C.V).symm.trans C.H.split

variable [IsScalarTower P.K P.L F]

theorem coord_pure (x : P.V) :
    coord P (1 ⊗ₜ[P.K] x) = P.H.split (1 ⊗ₜ[P.L] (1 ⊗ₜ[P.K] x)) := by
  rw [coord,LinearEquiv.trans_apply,TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]

theorem action
    (h : ∀ x i j, coord P (1 ⊗ₜ[P.K] P.t x) i j =
      P.H.τ i (a j.val) * coord P (1 ⊗ₜ[P.K] x) i j)
    (x : F ⊗[P.K] P.V) (i : S × P.J) (j : Fin n) :
    coord P (P.t.baseChange F x) i j = P.H.τ i (a j.val) * coord P x i j := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, mul_add, hx, hy]
  | tmul c v =>
    rw [show c ⊗ₜ[P.K] v = c • (1 ⊗ₜ[P.K] v) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]]
    simp only [map_smul, LinearMap.baseChange_tmul, Pi.smul_apply, smul_eq_mul, h]
    exact mul_left_comm _ _ _

def build (hk : P.k = 1) (hi : ∀ i x, ν.val (P.H.τ i x) = ν.val x)
    (h : ∀ x i j, coord P (1 ⊗ₜ[P.K] P.t x) i j =
      P.H.τ i (a j.val) * coord P (1 ⊗ₜ[P.K] x) i j) :
    P.Compatible (diag n a) where
  X :=
    { τ := P.H.τ
      isometric := hi
      c := coord P
      action := by
        intro x i
        rw [hk,pow_one]
        funext j
        rw [Matrix.toLin'_apply, diag, Matrix.mulVec_diagonal]
        change (P.H.τ i).symm (coord P (P.t.baseChange F x) i j) =
          a j.val * (P.H.τ i).symm (coord P x i j)
        rw [action h, map_mul, RingEquiv.symm_apply_apply] }
  same := rfl
  basis := fun x ↦ (coord_pure x).symm

end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.OneResidualDegreePowerOfCrystallineFrobenius
section


/-! # Crystalline coordinates and eigenvalues at one embedding of the unramified field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

structure SingleComponent (C : Period B ν) (b : ℕ → F) where
  [tower : IsScalarTower C.K C.L F]
  R : Type u
  [ring : CommRing R]
  [alg : Algebra C.K R]
  [finite : FiniteDimensional C.K R]
  [action : Module R C.V]
  E : Type u
  [field : Field E]
  θ : R ≃+* (Fin C.f → E)
  z : C.V → Fin n → E
  eval : S × C.J → R →+* F
  split : (F ⊗[C.K] R) ≃ₗ[F] (S × C.J) → F
  pure : ∀ y i, split (1 ⊗ₜ[C.K] y) i = eval i y
  coordinates : ∀ x i j,
    C.H.split (1 ⊗ₜ[C.L] (1 ⊗ₜ[C.K] x)) i j = eval i (tuple θ C.φ z x j)
  one : C.k = 1
  monodromy : C.monodromy = 0
  isometric : ∀ i x, ν.val (C.H.τ i x) = ν.val x
  eig : Fin n → E
  labels : ∀ i j, eval i (θ.symm (fun _ ↦ eig j)) = C.H.τ i (b j.val)
  residue : ∀ x j, z (C.φ^[C.f] x) j = eig j * z x j
  scalar : ∀ (r : R) x j, z (r • x) j = θ r ⟨0,C.residue⟩ * z x j
  semilinear :
    letI : NeZero C.f := ⟨C.residue.ne'⟩
    ∀ (r : R) x, C.φ (r • x) = rotate θ r • C.φ x

attribute [instance] SingleComponent.ring SingleComponent.alg SingleComponent.finite
  SingleComponent.action SingleComponent.field

namespace SingleComponent
variable (Y : SingleComponent P a)

theorem iterate (x : P.V) (j : Fin n) :
    tuple Y.θ P.φ Y.z (P.t x) j =
      Y.θ.symm (fun _ ↦ Y.eig j) * tuple Y.θ P.φ Y.z x j := by
  apply Y.θ.injective
  funext i
  rw [tuple_apply, map_mul, Pi.mul_apply, Y.θ.apply_symm_apply, tuple_apply, P.power, Y.one,
    mul_one, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, Y.residue]

theorem scalarPower (k : ℕ) (r : Y.R) (x : P.V) (j : Fin n) :
    letI : NeZero P.f := ⟨P.residue.ne'⟩
    Y.z (P.φ^[k] (r • x)) j = Y.θ r (k : Fin P.f) * Y.z (P.φ^[k] x) j := by
  letI : NeZero P.f := ⟨P.residue.ne'⟩
  induction k generalizing r x with
  | zero => simpa using Y.scalar r x j
  | succ k ih =>
    rw [Function.iterate_succ_apply, Y.semilinear, ih, rotate_apply,
      Function.iterate_succ_apply, Nat.cast_succ]

theorem linearTuple (r : Y.R) (x : P.V) (j : Fin n) :
    tuple Y.θ P.φ Y.z (r • x) j = r * tuple Y.θ P.φ Y.z x j := by
  letI : NeZero P.f := ⟨P.residue.ne'⟩
  apply Y.θ.injective
  funext i
  rw [tuple_apply, Y.scalarPower, map_mul, Pi.mul_apply, tuple_apply, Fin.cast_val_eq_self]

end SingleComponent
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.FromOneResidualDegreePowerToTheRationalCrystal
section


/-! # Construction of all labelled operators from the single residue action -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

namespace SingleComponent
variable (Y : SingleComponent P a)

theorem allLabels (x : P.V) (i : S × P.J) (j : Fin n) :
    letI := Y.tower
    coord P (1 ⊗ₜ[P.K] P.t x) i j = P.H.τ i (a j.val) * coord P (1 ⊗ₜ[P.K] x) i j := by
  letI := Y.tower
  rw [coord_pure,coord_pure,Y.coordinates,Y.coordinates,Y.iterate,map_mul,Y.labels]

def compatible : P.Compatible (diag n a) :=
  letI := Y.tower
  build Y.one Y.isometric Y.allLabels

def assembled : Component P Y.compatible where
  R := Y.R
  E := Y.E
  θ := Y.θ
  z := Y.z
  eval := Y.eval
  split := Y.split
  pure := Y.pure
  coordinates := by
    intro x i j
    letI := Y.tower
    exact (congrFun (congrFun (coord_pure x) i) j).trans (Y.coordinates x i j)
  scalars := by
    intro r x i j
    letI := Y.tower
    change coord P (1 ⊗ₜ[P.K] (r • x)) i j = Y.eval i r * coord P (1 ⊗ₜ[P.K] x) i j
    rw [coord_pure, coord_pure, Y.coordinates, Y.coordinates, Y.linearTuple, map_mul]
  one := Y.one
  monodromy := Y.monodromy

end SingleComponent
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheCoefficientCoordinatesByInterpolationAfterBaseChange
section



/-! # Interpolation for the coefficient algebra after cancelling the unramified extension -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

namespace Interpolation
variable {k : Type v} {E K R I : Type u} [Field k] [Field E] [Field K] [CommRing R]
  [Algebra k K] [Algebra k F] [Algebra k E] [Algebra K F] [Algebra K R]
  [IsScalarTower k K F] [FiniteDimensional k E] [Algebra.IsSeparable k E] [IsAlgClosed F]
  (η : K ⊗[k] E ≃ₐ[K] R) (σ : I ≃ (E →ₐ[k] F))

def lift (F : Type u) [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F]
    [IsAlgClosed F] (η : K ⊗[k] E ≃ₐ[K] R) :
    F ⊗[K] R ≃ₐ[F] ((E →ₐ[k] F) → F) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) η.symm).trans
    ((Algebra.TensorProduct.cancelBaseChange k K F F E).trans (LubinTate.coordinates k E F))

def split : (F ⊗[K] R) ≃ₗ[F] I → F :=
  (lift F η).toLinearEquiv.trans (LinearEquiv.funCongrLeft F F σ)

def eval (i : I) : R →+* F :=
  (Pi.evalRingHom (fun _ : E →ₐ[k] F ↦ F) (σ i)).comp
    ((lift F η).toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)

theorem pure (y : R) (i : I) :
    split η σ (1 ⊗ₜ[K] y) i = eval η σ i y := rfl

theorem coefficient (i : I) (a : E) :
    eval η σ i (η (1 ⊗ₜ[k] a)) = σ i a := by
  change lift F η (1 ⊗ₜ[K] η (1 ⊗ₜ[k] a)) (σ i) = _
  rw [lift,AlgEquiv.trans_apply,AlgEquiv.trans_apply]
  change LubinTate.evaluate k E F ((Algebra.TensorProduct.cancelBaseChange k K F F E)
    (1 ⊗ₜ[K] η.symm (η (1 ⊗ₜ[k] a)))) (σ i) = _
  rw [AlgEquiv.symm_apply_apply,Algebra.TensorProduct.cancelBaseChange_tmul,
    LubinTate.eval_tmul,one_smul,one_mul]

end Interpolation
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheUnramifiedProductDecompositionFromItsEmbeddings
section


/-! # Interpolation over the coefficient field at the Frobenius orbit of an embedding -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

namespace Unramified
variable {k : Type v} {E K : Type u} [Field k] [Field E] [Field K] [Algebra k K] [Algebra k E]
  [FiniteDimensional k K] {f : ℕ}
  (hf : finrank k K = f) (ρ : Fin f ≃ (K →ₐ[k] E))

def algebraEquiv (hf : finrank k K = f) (ρ : Fin f ≃ (K →ₐ[k] E)) :
    E ⊗[k] K ≃ₐ[E] ((K →ₐ[k] E) → E) := by
  have h : finrank E (E ⊗[k] K) = finrank E ((K →ₐ[k] E) → E) := by
    rw [finrank_baseChange,finrank_pi,← Fintype.card_congr ρ,Fintype.card_fin,hf]
  refine AlgEquiv.ofBijective (LubinTate.evaluate k K E) ⟨?_,LubinTate.onto⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
    (f := (LubinTate.evaluate k K E).toLinearMap)).mpr LubinTate.onto

def factors (hf : finrank k K = f) (ρ : Fin f ≃ (K →ₐ[k] E)) :
    K ⊗[k] E ≃+* (Fin f → E) :=
  (Algebra.TensorProduct.comm k K E).toRingEquiv.trans
    ((algebraEquiv hf ρ).toRingEquiv.trans (RingEquiv.piCongrLeft' (fun _ ↦ E) ρ.symm))

theorem factors_apply (x : K) (y : E) (i : Fin f) :
    factors hf ρ (x ⊗ₜ[k] y) i = y * ρ i x := by
  change LubinTate.evaluate k K E ((Algebra.TensorProduct.comm k K E) (x ⊗ₜ[k] y)) (ρ i) = _
  rw [Algebra.TensorProduct.comm_tmul, LubinTate.eval_tmul]

theorem constant (x : E) :
    (factors hf ρ).symm (fun _ ↦ x) = 1 ⊗ₜ[k] x := by
  apply (factors hf ρ).injective
  rw [RingEquiv.apply_symm_apply]
  funext i
  rw [factors_apply,map_one,mul_one]

variable [NeZero f] (φ : K ≃ₐ[k] K)

def frobenius (E : Type u) [Field E] [Algebra k E] (φ : K ≃ₐ[k] K) :
    K ⊗[k] E ≃ₐ[k] K ⊗[k] E :=
  Algebra.TensorProduct.congr φ (AlgEquiv.refl : E ≃ₐ[k] E)

theorem rotation (h : ∀ i x, ρ (i+1) x = ρ i (φ x)) (r : K ⊗[k] E) :
    frobenius E φ r = rotate (factors hf ρ) r := by
  induction r using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul x y =>
    apply (factors hf ρ).injective
    funext i
    change factors hf ρ (φ x ⊗ₜ[k] y) i = _
    rw [rotate_apply,factors_apply,factors_apply,h]

end Unramified
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.OrbitOfOneEmbeddingUnderTheUnramifiedFrobenius
section


/-! # The powers of Frobenius enumerate the embeddings into the coefficient field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

namespace Unramified
variable {k : Type v} {E K : Type u} [Field k] [Field E] [Field K] [Algebra k K] [Algebra k E]
  [FiniteDimensional k K] {f : ℕ}
  (hf : finrank k K = f) (ρ : Fin f ≃ (K →ₐ[k] E))

variable (φ : K ≃ₐ[k] K) (o : orderOf φ = f) (ι : K →ₐ[k] E)

def power (φ : K ≃ₐ[k] K) (ι : K →ₐ[k] E) (i : Fin f) : K →ₐ[k] E :=
  ι.comp (φ ^ i.val).toAlgHom

omit [FiniteDimensional k K] in
include o in
theorem power_injective : Function.Injective (power (f := f) φ ι) := by
  intro i j h
  have e : φ ^ i.val = φ ^ j.val := AlgEquiv.ext fun x ↦
    ι.injective (congrArg (fun u : K →ₐ[k] E ↦ u x) h)
  exact Fin.ext (pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, o]; exact i.isLt)
    (by rw [Set.mem_Iio, o]; exact j.isLt) e)

def orbit (hf : finrank k K = f) (φ : K ≃ₐ[k] K) (o : orderOf φ = f)
    (ι : K →ₐ[k] E) : Fin f ≃ (K →ₐ[k] E) := by
  refine Equiv.ofBijective (power φ ι)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨power_injective φ o ι,?_⟩)
  refine le_antisymm (Fintype.card_le_of_injective _ (power_injective φ o ι)) ?_
  have h := LinearMap.finrank_range_le (LubinTate.evaluate k K E).toLinearMap
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective
      (LubinTate.evaluate k K E).toLinearMap from LubinTate.onto),
    finrank_top,finrank_pi,finrank_baseChange,hf] at h
  rwa [Fintype.card_fin]

variable [NeZero f]

theorem successor (i : Fin f) (x : K) :
    orbit hf φ o ι (i+1) x = orbit hf φ o ι i (φ x) := by
  change ι ((φ ^ (i+1).val) x) = ι ((φ ^ i.val) (φ x))
  have h : φ ^ (i+1).val = φ ^ (i.val+1) := by
    rw [CyclicCoordinates.index]
    split
    · next he => rw [he,← o,pow_orderOf_eq_one,pow_zero]
    · rfl
  rw [h,pow_succ]
  rfl

theorem origin (x : K) : orbit hf φ o ι ⟨0,NeZero.pos f⟩ x = ι x := by
  change ι ((φ ^ (0 : ℕ)) x) = ι x
  rw [pow_zero]
  rfl

end Unramified
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.AResidueOperatorOverAFiniteFieldOfCoefficients
section


/-! # The rational and finite coefficient fields at the Fermat reduction -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

variable {p : ℕ} [Fact p.Prime] [IsAlgClosed F]
open Unramified BUFM.PositiveBG.Crystalline

structure ResidueData (p : ℕ) [Fact p.Prime] (C : Period B ν) (b : ℕ → F) where
  [tower : IsScalarTower C.K C.L F]
  [base : Algebra ℚ_[p] C.K]
  [finiteK : FiniteDimensional ℚ_[p] C.K]
  [target : Algebra ℚ_[p] F]
  [extendsBase : IsScalarTower ℚ_[p] C.K F]
  degree : finrank ℚ_[p] C.K = C.f
  φ : C.K ≃ₐ[ℚ_[p]] C.K
  order : orderOf φ = C.f
  E : Type u
  [field : Field E]
  [coeff : Algebra ℚ_[p] E]
  [finite : FiniteDimensional ℚ_[p] E]
  [inc : Algebra E F]
  ι : C.K →ₐ[ℚ_[p]] E
  σ : S × C.J ≃ (E →ₐ[ℚ_[p]] F)
  extend : ∀ i x, σ i x = C.H.τ i (algebraMap E F x)
  [action : Module (C.K ⊗[ℚ_[p]] E) C.V]
  z : C.V →+ (Fin n → E)
  coordinates : ∀ x i j,
    C.H.split (1 ⊗ₜ[C.L] (1 ⊗ₜ[C.K] x)) i j =
    Interpolation.eval (k := ℚ_[p]) (K := C.K) (E := E) (F := F)
      (AlgEquiv.refl : (C.K ⊗[ℚ_[p]] E) ≃ₐ[C.K] (C.K ⊗[ℚ_[p]] E)) σ i
      (tuple (factors degree (orbit degree φ order ι)) C.φ z x j)
  one : C.k = 1
  monodromy : C.monodromy = 0
  isometric : ∀ i x, ν.val (C.H.τ i x) = ν.val x
  eig : Fin n → E
  eigenvalues : ∀ j, algebraMap E F (eig j) = b j.val
  residue : ∀ x j, z (C.φ^[C.f] x) j = eig j * z x j
  scalar : ∀ (t : C.K) (u : E) x j, z ((t ⊗ₜ[ℚ_[p]] u) • x) j = (u * ι t) * z x j
  add : ∀ x y, C.φ (x+y) = C.φ x + C.φ y
  semilinear : ∀ (t : C.K) (u : E) x,
    C.φ ((t ⊗ₜ[ℚ_[p]] u) • x) = (φ t ⊗ₜ[ℚ_[p]] u) • C.φ x

attribute [instance] ResidueData.field ResidueData.coeff ResidueData.finite
  ResidueData.inc ResidueData.action

end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TensorSemilinearityFromTheCoefficientAndBaseFields
section


/-! # Semilinearity and the chosen coordinate on the tensor product -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

variable {p : ℕ} [Fact p.Prime] [IsAlgClosed F]
open Unramified BUFM.PositiveBG.Crystalline

namespace ResidueData
variable (Y : ResidueData p P a)

theorem scalarTensor :
    letI := Y.base
    letI := Y.finiteK
    ∀ (r : P.K ⊗[ℚ_[p]] Y.E) x j, Y.z (r • x) j =
      factors Y.degree (orbit Y.degree Y.φ Y.order Y.ι) r ⟨0,P.residue⟩ * Y.z x j := by
  letI := Y.base
  letI := Y.finiteK
  letI : NeZero P.f := ⟨P.residue.ne'⟩
  intro r x j
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add r s hr hs => rw [add_smul,map_add,Pi.add_apply,hr,hs,map_add,Pi.add_apply,add_mul]
  | tmul t u => rw [Y.scalar,factors_apply,origin]

theorem semiTensor :
    letI := Y.base
    letI := Y.finiteK
    letI : NeZero P.f := ⟨P.residue.ne'⟩
    ∀ (r : P.K ⊗[ℚ_[p]] Y.E) x,
      P.φ (r • x) = rotate (factors Y.degree (orbit Y.degree Y.φ Y.order Y.ι)) r • P.φ x := by
  letI := Y.base
  letI := Y.finiteK
  letI : NeZero P.f := ⟨P.residue.ne'⟩
  intro r x
  rw [← rotation Y.degree _ Y.φ (successor Y.degree Y.φ Y.order Y.ι)]
  induction r using TensorProduct.induction_on with
  | zero =>
    have h := Y.add 0 0
    rw [add_zero] at h
    have hz : P.φ 0 = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    rw [zero_smul,hz,map_zero,zero_smul]
  | add r s hr hs => rw [add_smul,Y.add,hr,hs,map_add,add_smul]
  | tmul t u => exact Y.semilinear t u x

end ResidueData
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.DeductionOfTheOneComponentModelOverFiniteCoefficients
section


/-! # The single-component comparison from the fields and their embeddings -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

variable {p : ℕ} [Fact p.Prime] [IsAlgClosed F]
open Unramified BUFM.PositiveBG.Crystalline

namespace ResidueData
variable (Y : ResidueData p P a)

def asSingle : SingleComponent P a := by
  letI := Y.base
  letI := Y.finiteK
  letI := Y.target
  letI := Y.extendsBase
  let η : (P.K ⊗[ℚ_[p]] Y.E) ≃ₐ[P.K] (P.K ⊗[ℚ_[p]] Y.E) := AlgEquiv.refl
  exact
    { tower := Y.tower
      R := P.K ⊗[ℚ_[p]] Y.E
      E := Y.E
      θ := factors Y.degree (orbit Y.degree Y.φ Y.order Y.ι)
      z := Y.z
      eval := Interpolation.eval η Y.σ
      split := Interpolation.split η Y.σ
      pure := Interpolation.pure η Y.σ
      coordinates := Y.coordinates
      one := Y.one
      monodromy := Y.monodromy
      isometric := Y.isometric
      eig := Y.eig
      labels := by
        intro i j
        rw [constant]
        exact (Interpolation.coefficient η Y.σ i (Y.eig j)).trans
          ((Y.extend i _).trans (congrArg _ (Y.eigenvalues j)))
      residue := Y.residue
      scalar := Y.scalarTensor
      semilinear := Y.semiTensor }

end ResidueData
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.RationalCrystalOfAResidueOperatorOverFiniteCoefficients
section


/-! # Restriction of scalars with its original coefficient field and canonical tensor algebra -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

variable {p : ℕ} [Fact p.Prime] [IsAlgClosed F]
open Unramified BUFM.PositiveBG.Crystalline

namespace ResidueData
variable (Y : ResidueData p P a)

variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F} {Z : RationalPeriods ℚ_[p] G}

def realizes (Z : RationalPeriods ℚ_[p] G) (r : G →* Matrix ι ι F) : Prop :=
  letI := Y.base
  ∃ (ι₀ : P.K ≃ₐ[ℚ_[p]] Z.F) (s : G →* Matrix ι ι Y.E),
    (∀ g, (algebraMap Y.E F).mapMatrix (s g) = r g) ∧
    letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
    letI : Algebra ℚ_[p] Y.asSingle.assembled.E := Y.coeff
    Nonempty (Y.asSingle.assembled.Diagram AlgEquiv.refl Z s)

theorem crystal (h : Y.realizes Z r) :
    Nonempty (Y.asSingle.assembled.RationalCrystal Z r) := by
  letI := Y.base
  obtain ⟨ι₀,s,hs,⟨h₀⟩⟩ := h
  exact ⟨{ base := Y.base
           coeff := Y.coeff
           finite := Y.finite
           inc := Y.inc
           η := AlgEquiv.refl
           ι₀ := ι₀
           s := s
           realizes := hs
           diagram := h₀ }⟩

end ResidueData
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ComparisonOverTheFixedRationalPeriodsAtTheFermatFibre
section



/-! # Rational crystalline comparison for a projected Fermat fibre -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
def rationalAtFermat (Z : Crystalline.RationalPeriods ℚ_[p] G) (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
  ∀ {J : Type u} [Fintype J] [DecidableEq J]
    (P : Dwork.DualPair.Integral.Frame (combination u c l) J)
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (V : G →* GL J E), (∀ g, r g * P.U = P.U * (V g).val) →
  ∀ (d : J ≃ Fin (Fintype.card J)) (k : ℤ) (a : ℕ → E),
    ((X.q : E) ^ k) • X.full.Φ.val * F.U = F.U * diagonal (fun i ↦ a (d i).val) →
  ∀ B : X.S → Filtration E (Fintype.card J),
    (∀ x j, (B x).D j = (Graded.filtration (X.lift x) (X.hodge x).w F.U d).D (j-k)) →
    ∃ (C : Period B X.ν) (D₀ : C.Compatible (Periods.diag _ a))
      (Y : Weil.Splitting.Component C D₀), X.q = p ^ C.f ∧ C.weakAt p ⊤ ∧
      Nonempty (Y.RationalCrystal Z
        (Isobaric.tensor ((Units.coeHom E).comp (ε ^ (-k))) ((Units.coeHom _).comp V)))

theorem rationalAtFermat.graded {Z : Crystalline.RationalPeriods ℚ_[p] G} {X : CommonFibre p e E} (h : X.rationalAtFermat Z u r ε) :
    X.gradedAtFermat u r ε := by
  intro c l J _ _ P F V hV d k a ha B hB
  obtain ⟨C,D₀,Y,hq,hw,⟨Z⟩⟩ := h c l P F V hV d k a ha B hB
  exact ⟨C,D₀,Y,hq,hw,⟨Z.graded⟩⟩

end CommonFibre

end AtCoefficient
end BUFM.PositiveBG

end
end
