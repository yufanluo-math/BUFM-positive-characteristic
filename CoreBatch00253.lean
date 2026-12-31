import CoreBatch00244
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import BUFM.DiagonalGroup
import CoreBatch00118
import CoreBatch00103
import CoreBatch00104


-- Positive.ExtendedSubspaceCoordinates
section


/-! # The coordinate projections on an extended subspace -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Jacquet
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {A : Submodule K V} {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000


variable {c : (F ⊗[K] V) ≃ₗ[F] I → Fin n → F}

def extended (F : Type u) [Field F] [Algebra K F] (A : Submodule K V) :
    (F ⊗[K] A) ≃ₗ[F] (A.baseChange F) := by
  have hi : Function.Injective (A.subtype.baseChange F) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Flat.lTensor_preserves_injective_linearMap _ A.subtype_injective
  exact (LinearEquiv.ofInjective (A.subtype.baseChange F) hi).trans
    (LinearEquiv.ofEq _ _ (scalar_range F A).symm)

def splitSubspace (h : (A.baseChange F).map c.toLinearMap = transported τ (fun _ ↦ U)) :
    (F ⊗[K] A) ≃ₗ[F] (∀ i, U.map (onEntries (τ i)).toLinearMap) :=
  (extended F A).trans ((c.submoduleMap _).trans
    ((LinearEquiv.ofEq _ _ h).trans (pieces _)))

omit [Fintype I] in
theorem split_apply (h : (A.baseChange F).map c.toLinearMap = transported τ (fun _ ↦ U))
    (x : F ⊗[K] A) (i : I) :
    (splitSubspace h x i).val = c (A.subtype.baseChange F x) i := rfl

def returnFactor (σ : F ≃+* F) (U : Submodule F (Fin n → F)) :
    ↥(U.map (onEntries σ).toLinearMap) ≃ₛₗ[(σ.symm : F →+* F)] U :=
  (Submodule.equivMapOfInjective (onEntries σ).toLinearMap (onEntries σ).injective U).symm

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.LabelledPeriodCoordinates
section


/-! # Undoing coefficient conjugation in a fixed period splitting -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Jacquet
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {A : Submodule K V} {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000


variable {c : (F ⊗[K] V) ≃ₗ[F] I → Fin n → F}

def coordinates (h : (A.baseChange F).map c.toLinearMap = transported τ (fun _ ↦ U)) :
    Factors F I (F ⊗[K] A) U τ where
  e := (splitSubspace h).toEquiv.trans (Equiv.piCongrRight fun i ↦ (returnFactor (τ i) U).toEquiv)
  add x y i := by
    change returnFactor (τ i) U (splitSubspace h (x+y) i) = _
    rw [map_add,Pi.add_apply,map_add]
    rfl
  smul a x i := by
    change returnFactor (τ i) U (splitSubspace h (a • x) i) = _
    rw [map_smul,Pi.smul_apply,map_smulₛₗ]
    rfl

omit [Fintype I] in
theorem undo_entry (σ : F ≃+* F) (x : U.map (onEntries σ).toLinearMap) :
    (returnFactor σ U x).val = onEntries σ.symm x.val := by
  let e := Submodule.equivMapOfInjective (onEntries σ).toLinearMap (onEntries σ).injective U
  obtain ⟨y,rfl⟩ := e.surjective x
  change (e.symm (e y)).val = onEntries σ.symm (onEntries σ y.val)
  rw [e.symm_apply_apply]
  funext i
  exact (σ.symm_apply_apply _).symm

omit [Fintype I] in
theorem coordinates_apply (h : (A.baseChange F).map c.toLinearMap = transported τ (fun _ ↦ U))
    (x : F ⊗[K] A) (i : I) :
    ((coordinates h).e x i).val = onEntries (τ i).symm (c (A.subtype.baseChange F x) i) :=
  undo_entry (τ i) (splitSubspace h x i)

end BUFM.Periods.Weil.Splitting

end
end


-- Positive.WeilLine
section


/-! # The induced filtration, inertia and monodromy on a line subquotient -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Weil
variable {U V : Submodule F (Fin n → F)} {x : Fin n → F}

/-- An invariant line in a quotient with the induced filtration. -/
structure LineLayer (B : S → Filtration F n) (Φ M : Matrix (Fin n) (Fin n) F)
    (θ : Fin n → I → F) (U V : Submodule F (Fin n → F)) (z : F) (τ : I → F) (b : ℕ) :
    Prop where
  inc : U ≤ V
  one : finrank F V = finrank F U + 1
  monodromy : ∀ x ∈ V, M *ᵥ x ∈ U
  frobenius : ∀ x ∈ V, Φ *ᵥ x - z • x ∈ U
  units : ∀ t, ∀ x ∈ V, inertiaMatrix θ t *ᵥ x - τ t • x ∈ U
  filtration : ∀ s j, depth (B s) V j = depth (B s) U j + if j ≤ b then 1 else 0

theorem drop_coordinate {i : Fin n} (hC : C = insert i A)
    (x : Fin n → F) (y : Fin n → F) (hy : y ∈ coordinate F C) :
    diagonal x *ᵥ y - x i • y ∈ coordinate F A := by
  refine supported_iff.mpr fun j hj ↦ ?_
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_diagonal]
  by_cases h : j = i
  · rw [h,sub_self]
  have hz := supported_iff.mp hy j (by rw [hC,mem_insert];exact not_or.mpr ⟨h,hj⟩)
  rw [hz,mul_zero,mul_zero,sub_self]

theorem drop_nil {i : Fin n} (hA : Preserves M A) (hC : Preserves M C)
    (he : C = insert i A) (hz : M i i = 0)
    (x : Fin n → F) (hx : x ∈ coordinate F C) :
    M *ᵥ x ∈ coordinate F A := by
  refine supported_iff.mpr fun j hj ↦ ?_
  change ∑ k, M j k * x k = 0
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k ∈ C
  · apply mul_eq_zero_of_left
    have h₀ : k = i ∨ k ∈ A := mem_insert.mp (he ▸ hk)
    rcases h₀ with rfl|h
    · by_cases hjk : j = k
      · rwa [hjk]
      exact hC j (by rw [he,mem_insert];exact not_or.mpr ⟨hjk,hj⟩) k hk
    exact hA j hj k h
  exact mul_eq_zero_of_right _ (supported_iff.mp hx k hk)

end Weil

end BUFM.Periods

end
end


-- Positive.CoordinateSubobjects
section


/-! # The finite set of subspaces needed for period comparison -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Weil
variable {U V : Submodule F (Fin n → F)} {x : Fin n → F}


/-- The comparison will be used over a single sufficiently large finite
coefficient field. Only the invariant coordinate subspaces need to be
defined over this field, including when Frobenius has repeated roots. -/
structure CoordinateStable (Φ M : Matrix (Fin n) (Fin n) F) (θ : Fin n → I → F)
    (U : Submodule F (Fin n → F)) : Prop extends Invariant Φ M θ U where
  selected : ∃ A : Finset (Fin n), coordinate F A = U

omit [Group I] in
theorem CoordinateStable.finite (Φ M : Matrix (Fin n) (Fin n) F) (θ : Fin n → I → F) :
    {U | CoordinateStable Φ M θ U}.Finite :=
  (Set.finite_range (coordinate F : Finset (Fin n) → Submodule F (Fin n → F))).subset
    fun _ h ↦ h.selected

omit [Group I] in
theorem CoordinateStable.all (Φ M : Matrix (Fin n) (Fin n) F) (θ : Fin n → I → F) :
    CoordinateStable Φ M θ ⊤ := by
  refine ⟨⟨fun _ _ ↦ trivial,fun _ _ ↦ trivial,fun _ _ _ ↦ trivial⟩,univ,?_⟩
  exact top_unique (fun _ _ ↦ supported_iff.mpr fun i hi ↦ (hi (mem_univ i)).elim)

omit [Group I] in
theorem CoordinateStable.of_preserves (h : Preserves M A) (a : ℕ → F) (θ : Fin n → I → F) :
    CoordinateStable (diag n a) M θ (coordinate F A) :=
  ⟨invariant h a θ,A,rfl⟩

end Weil

end BUFM.Periods

end
end


-- Positive.WeakSubobjects
section


/-! # Equality of total numbers and weak admissibility for subobjects -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Weil
variable {U V : Submodule F (Fin n → F)} {x : Fin n → F}

def WeakOnCoordinates (B : S → Filtration F n) (ν : Slope F q) (Φ M : Matrix (Fin n) (Fin n) F)
    (θ : Fin n → I → F) (U : Submodule F (Fin n → F)) :=
  balanced B ν Φ M θ U ∧ ∀ V ≤ U, ∀ h : CoordinateStable Φ M θ V,
    hodge B V ≤ newtonNumber S ν h.frob

omit [Group I] in
theorem inherited (h : WeakOnCoordinates B ν Φ M θ ⊤) (hu : balanced B ν Φ M θ U) :
    WeakOnCoordinates B ν Φ M θ U :=
  ⟨hu,fun V _ hv ↦ h.2 V le_top hv⟩

variable (ha : ∀ i : Fin n, a i.val ≠ 0) (ht : WeakOnCoordinates B ν (diag n a) M θ ⊤)
include ha ht

omit [Group I] in
theorem inequality (hp : Preserves M A) :
    total B A ≤ expected S ν a A := by
  have h := ht.2 _ le_top (CoordinateStable.of_preserves hp a θ)
  rwa [hodge_value,newton_value S ν a ha] at h

omit [Group I] in
theorem isWeak (he : Eligible B M ν a A) :
    WeakOnCoordinates B ν (diag n a) M θ (coordinate F A) := by
  apply inherited ht
  refine ⟨invariant he.1 a θ, ?_⟩
  rw [newton_value S ν a ha, hodge_value,he.2]

omit [Group I] [Fintype S] ha ht in
theorem graded {i : Fin n} (θ : Fin n → I → F)
    (hA : Preserves M A) (hC : Preserves M C)
    (hi : i ∉ A) (he : C = insert i A) (hz : M i i = 0)
    (hj : Split.Jump B A C j) :
    LineLayer B (diag n a) M θ (coordinate F A) (coordinate F C) (a i.val) (θ i) j :=
  ⟨coordinate_le _ (he.symm ▸ Finset.subset_insert i A),
    by rw [dimension,dimension,he,card_insert_of_not_mem hi],
    drop_nil hA hC he hz,drop_coordinate he (fun l ↦ a l.val),
    fun t ↦ drop_coordinate he (fun l ↦ θ l t),hj⟩

end Weil

end BUFM.Periods

end
end


-- Positive.FinitePeriodDiagram
section



/-! # Simultaneous finite fields of definition for the period diagrams -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Weil
variable {U V : Submodule F (Fin n → F)} {x : Fin n → F}


variable {K : Type u} [Field K] [Algebra K F]

def Descends (D : IntermediateField K F) (V : Submodule F (Fin n → F)) : Prop :=
  Submodule.span F {x | x ∈ V ∧ ∀ i : Fin n, x i ∈ D} = V

theorem finite_diagram [Algebra.IsAlgebraic K F] (X : Set F) (hx : X.Finite)
    (A : Set (Submodule F (Fin n → F))) (hA : A.Finite) :
    ∃ D : IntermediateField K F, FiniteDimensional K D ∧ X ⊆ D ∧ ∀ U ∈ A, Descends D U := by
  classical
  have h : ∀ U : Submodule F (Fin n → F),
      ∃ Y, Y.Finite ∧ Submodule.span F Y = U := fun U ↦
    Submodule.fg_def.mp ((Submodule.fg_iff_finiteDimensional U).mpr inferInstance)
  choose Y hy hY using h
  let Z := X ∪ ⋃ U ∈ A, ⋃ x ∈ Y U, Set.range x
  have hz : Z.Finite :=
    hx.union (hA.biUnion fun U _ ↦ (hy U).biUnion fun x _ ↦ Set.finite_range x)
  letI : Finite Z := hz
  let D := IntermediateField.adjoin K Z
  have hZ : Z ⊆ D := IntermediateField.subset_adjoin K Z
  refine ⟨D,IntermediateField.finiteDimensional_adjoin
    (fun x _ ↦ isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic x)),
    Set.Subset.trans Set.subset_union_left hZ,fun U hu ↦ ?_⟩
  refine le_antisymm (Submodule.span_le.mpr fun x hh ↦ hh.1) ?_
  refine (hY U).ge.trans (Submodule.span_mono ?_)
  intro x hx
  have hm : x ∈ U := by rw [← hY U]; exact Submodule.subset_span hx
  refine ⟨hm,fun i ↦ hZ (.inr ?_)⟩
  exact Set.mem_iUnion₂.mpr ⟨U,hu,Set.mem_iUnion₂.mpr ⟨x,hx,i,rfl⟩⟩

end Weil

end BUFM.Periods

end
end


-- Positive.FilteredFieldOfDefinition
section


/-! # One coefficient extension for the filtrations and selected subobjects -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Weil
variable {U V : Submodule F (Fin n → F)} {x : Fin n → F}


variable {K : Type u} [Field K] [Algebra K F] [Algebra.IsAlgebraic K F]

theorem filtered_range (C : Filtration F n) : (Set.range C.D).Finite := by
  refine ((Set.finite_Iic n).image C.D).subset ?_
  rintro _ ⟨j,rfl⟩
  rcases le_total j n with hj | hj
  · exact ⟨j,hj,rfl⟩
  refine ⟨n,Set.mem_Iic.mpr le_rfl,?_⟩
  apply Eq.symm
  exact Submodule.eq_of_le_of_finrank_eq (C.mono hj) (by rw [C.dim,C.dim];omega)

def testSpaces (B : S → Filtration F n) (Φ M : Matrix (Fin n) (Fin n) F)
    (θ : Fin n → I → F) : Set (Submodule F (Fin n → F)) :=
  {U | CoordinateStable Φ M θ U} ∪ (⋃ s, Set.range (B s).D)

omit [Group I] in
theorem tests_finite (B : S → Filtration F n) (Φ M : Matrix (Fin n) (Fin n) F)
    (θ : Fin n → I → F) : (testSpaces B Φ M θ).Finite :=
  (CoordinateStable.finite Φ M θ).union (Set.finite_iUnion fun s ↦ filtered_range (B s))

omit [Group I] in
theorem finite_filtered_diagram (X : Set F) (hx : X.Finite)
    (B : S → Filtration F n) (Φ M : Matrix (Fin n) (Fin n) F) (θ : Fin n → I → F) :
    ∃ D : IntermediateField K F, FiniteDimensional K D ∧ X ⊆ D ∧
      (∀ i j, Φ i j ∈ D ∧ M i j ∈ D) ∧
      (∀ s j, Descends D ((B s).D j)) ∧
      (∀ U, CoordinateStable Φ M θ U → Descends D U ∧
        ∀ s j, Descends D (U ⊓ (B s).D j)) := by
  let A := testSpaces B Φ M θ
  let Y := ⋃ U ∈ A, (fun V ↦ U ⊓ V) '' A
  have ha : A.Finite := tests_finite B Φ M θ
  have hy : Y.Finite := ha.biUnion fun U _ ↦ ha.image _
  let Z := X ∪ (⋃ i, Set.range (Φ i)) ∪ (⋃ i, Set.range (M i))
  have hz : Z.Finite := (hx.union (Set.finite_iUnion fun _ ↦ Set.finite_range _)).union
    (Set.finite_iUnion fun _ ↦ Set.finite_range _)
  obtain ⟨D,hd,hZ,hs⟩ := finite_diagram (K:=K) Z hz (A ∪ Y) (ha.union hy)
  have hb (s : S) (j : ℕ) : (B s).D j ∈ A :=
    Or.inr (Set.mem_iUnion.mpr ⟨s,j,rfl⟩)
  refine ⟨D,hd,fun _ h ↦ hZ (.inl (.inl h)),fun i j ↦ ?_,
    fun s j ↦ hs _ (.inl (hb s j)),fun U h ↦ ⟨hs _ (.inl (.inl h)),fun s j ↦ ?_⟩⟩
  · exact ⟨hZ (.inl (.inr (Set.mem_iUnion.mpr ⟨i,j,rfl⟩))),
      hZ (.inr (Set.mem_iUnion.mpr ⟨i,j,rfl⟩))⟩
  exact hs _ (.inr (Set.mem_iUnion₂.mpr ⟨U,.inl h,_,hb s j,rfl⟩))

end Weil

end BUFM.Periods

end
end


-- Positive.GeneratedWeights
section


/-! # Surjectivity on finite weight quotients -/
noncomputable section
namespace BUFM.Diagonal
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {α G : Type u} [Fintype α] [DecidableEq α] [Group G]
    {m : ℕ} [NeZero m]

theorem generators_prod (x : GroupOf α m) :
    ∏ i, generator m i ^ (x i).toAdd.val = x := by
  funext j
  rw [Finset.prod_apply,Finset.prod_eq_single j]
  · simp only [Pi.pow_apply,generator,ite_true,← ofAdd_nsmul,nsmul_eq_mul,mul_one,
      ZMod.natCast_zmod_val]
    rfl
  · intro i _ h
    rw [Pi.pow_apply,generator,if_neg (Ne.symm h)]
    exact one_pow _
  simp

theorem onto_from_generators (t : G →* GroupOf α m)
    (h : ∀ i, ∃ g, t g = generator m i) : Function.Surjective t := by
  intro x
  apply MonoidHom.mem_range.mp
  rw [← generators_prod x]
  exact t.range.prod_mem (fun i _ ↦ t.range.pow_mem (MonoidHom.mem_range.mpr (h i)) _)

end BUFM.Diagonal

end
end


-- Positive.EigenFromKernel
section


/-! # Extending a diagonal eigenvalue identity from a set of generators -/
noncomputable section
namespace BUFM.Diagonal
open Module
universe u v w
set_option maxHeartbeats 1200000

variable {I ι E W : Type u} [Group I] [Fintype ι] [DecidableEq ι]
    [Field E] [AddCommGroup W] [Module E W]
    {m : ℕ} [NeZero m]

def correct (r : I →* Module.End E W) (v : W) (χ : I →* E) : Subgroup I where
  carrier := {i | r i v = χ i • v}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change r x v = χ x • v at hx
    change r y v = χ y • v at hy
    change r (x*y) v = χ (x*y) • v
    rw [map_mul,Module.End.mul_apply,hy,map_smul,hx,smul_smul,map_mul,mul_comm]
  inv_mem' := by
    intro x hx
    change r x v = χ x • v at hx
    change r x⁻¹ v = χ x⁻¹ • v
    calc
      _ = χ x⁻¹ • r x⁻¹ (r x v) := by
        rw [hx,map_smul,smul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]
      _ = _ := by rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]

theorem extend_eigen (r : I →* Module.End E W) (v : W) (χ : I →* E)
    (d : I →* GroupOf ι m) (s : GroupOf ι m →* GroupOf ι m)
    (fix : ∀ x, s (d x) = d x) (ker : ∀ x, d x = 1 → r x v = χ x • v)
    (basis : ∀ i, ∃ y, d y = s (generator m i) ∧ r y v = χ y • v) :
    ∀ x, r x v = χ x • v := by
  let h := correct r v χ
  have hi : ∀ y, s y ∈ h.map d := by
    intro y
    rw [← generators_prod y,map_prod]
    refine Subgroup.prod_mem _ fun i _ ↦ ?_
    rw [map_pow]
    obtain ⟨t,ht,hv⟩ := basis i
    exact (h.map d).pow_mem (show s (generator m i) ∈ h.map d from ⟨t,hv,ht⟩) _
  intro x
  have hx := hi (d x)
  rw [fix] at hx
  obtain ⟨y,hy,he⟩ := hx
  have hm : x*y⁻¹ ∈ h := ker _ (by rw [map_mul,map_inv,he,mul_inv_cancel])
  exact show x ∈ h from inv_mul_cancel_right x y ▸ h.mul_mem hm hy

end BUFM.Diagonal

end
end


-- Positive.GridLowering
section


/-! # Lowering by successive changes in the lower triangular congruences -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

open RawHecke
variable {H : RawHecke I O (X → O)} {H' : RawHecke I O (Y → O)}
    {R : Representatives A I}

open Matrix

namespace Grid
variable {C : Grid.{u}} [MulAction C.GroupAt A] {Δ : Type u}
    [CommGroup Δ] [MulAction Δ X] {U₀ : J → Translates A}

variable {W W' : C.Shape}

/-- Keep the diagonal subgroup unchanged, and increase the lower
triangular depth by at most one at each place. -/
def Step (W W' : C.Shape) : Prop :=
  W'.D = W.D ∧ ∀ v, ∃ l ≤ 1, W'.b v = W.b v + l

theorem Step.local (e : Step W W') :
    PositiveStep (allFactors C.N) (allFactors W.K) (allFactors W'.K) C.s := by
  apply PositiveStep.family
  intro v
  obtain ⟨l,h,hl⟩ := e.2 v
  have q := W'.atPlace v
  rw [e.1,hl] at q
  exact (W.atPlace v).oneStep q (C.regular v) h

inductive Path (C : Grid.{u}) [MulAction C.GroupAt A] (R : Representatives A I) :
    {X Y : Type u} → Level A X → Level A Y → Prop
  | one {X Y : Type u} {P : Level A X} {Q : Level A Y} {f : Y → X}
      {W W' : C.Shape}
      (comp : P.Compatible Q f) (change : Step W W')
      (orbit : P.Orbit Q (allFactors W.K)) (fixed : Q.Fixed (allFactors W'.K)) :
      Path C R P Q
  | join {X Y Z : Type u} [Fintype Y] {P : Level A X} {Q : Level A Y} {S : Level A Z}
      {W : C.Shape} (a : Path C R P Q) (b : Path C R Q S) (h : AtLevel W R Q) :
      Path C R P S

theorem Path.lower (d : Lists (allFactors C.N) C.s R.positive) (h : C.Path R P Q) :
    Lowering R P Q := by
  induction h with
  | one comp change orbit fixed => exact .one comp (d.matching change.local orbit fixed)
  | join _ _ h ia ib => exact .join ia ib (h.effective d)

end Grid

end Adeles


end BUFM.Control

end
end


-- Positive.RelativeCosets
section



/-! # Coarsening a double quotient in one local factor -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}

def Relative (P : Level A X) (Q : Level A Y) (K : Subgroup G) :=
  ∀ a b, P.π a = P.π b ↔ ∃ u : K, ∀ g : G, Q.π (g • b) = Q.π (g • u.val⁻¹ • a)

theorem relative_of (h : P.Orbit Q K) (hK : P.Fixed K)
    (hf : ∀ a b, Q.π a = Q.π b → P.π a = P.π b) : Relative P Q K := by
  refine fun a b ↦ ⟨h a b,?_⟩
  rintro ⟨u,hu⟩
  have he := hf _ _ (hu 1)
  rw [one_smul,one_smul,hK a u] at he
  exact he.symm

theorem RightLevel.relative (h : RightLevel P K) : Relative P P K :=
  relative_of h.2 h.1 (fun _ _ ↦ id)

namespace Relative

theorem forget (h : Relative P Q K) (a b) (he : Q.π a = Q.π b)
    (hQ : RightLevel Q L) (hle : L ≤ K) : P.π a = P.π b := by
  obtain ⟨u,hu⟩ := hQ.2 _ _ he
  exact (h a b).mpr ⟨⟨u.val,hle u.prop⟩,hu⟩

theorem fixed (h : Relative P Q K) : P.Fixed K :=
  fun a u ↦ ((h a _).mpr ⟨u,fun _ ↦ rfl⟩).symm

theorem step (h : Relative P Q K) (l : Relative D Q L) (hle : L ≤ K) :
    P.Compatible D (P.π ∘ D.sectionAt) := by
  apply Level.factors
  intro a b he
  obtain ⟨u,hu⟩ := (l a b).mp he
  exact (h a b).mpr ⟨⟨u.val,hle u.prop⟩,hu⟩

theorem orbit (h : Relative P Q K) (l : Relative D Q L) : P.Orbit D K := by
  intro a b he
  obtain ⟨u,hu⟩ := (h a b).mp he
  refine ⟨u,fun g ↦ (l _ _).mpr ⟨1,fun t ↦ ?_⟩⟩
  rw [Subgroup.coe_one,inv_one,one_smul]
  simpa only [MulAction.mul_smul] using (hu (t*g)).symm

theorem right (h : Relative P Q K) : RightLevel P K := ⟨h.fixed,h.orbit h⟩

end Relative

end BUFM.Control.Adeles

end
end


-- Positive.CoarsenedLevel
section


/-! # The finite double quotient at each intermediate depth -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}

namespace Relative

def relation (Q : Level A Y) (K : Subgroup G) : Setoid A where
  r a b := ∃ u : K, ∀ g : G, Q.π (g • b) = Q.π (g • u.val⁻¹ • a)
  iseqv := by
    constructor
    · intro a
      exact ⟨1,fun g ↦ by simp⟩
    · rintro a b ⟨u,hu⟩
      refine ⟨u⁻¹,fun g ↦ ?_⟩
      simpa only [Subgroup.coe_inv,inv_inv,MulAction.mul_smul,smul_inv_smul] using
        (hu (g*u.val)).symm
    rintro a b c ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u*v,fun g ↦ ?_⟩
    rw [hv]
    simpa only [Subgroup.coe_mul,mul_inv_rev,MulAction.mul_smul] using hu (g*v.val⁻¹)

def coarsen (Q : Level A Y) (K : Subgroup G) : Level A (Quotient (relation Q K)) :=
  ⟨Quotient.mk _,Quotient.mk_surjective⟩

theorem coarse (Q : Level A Y) (K : Subgroup G) : Relative (coarsen Q K) Q K :=
  fun _ _ ↦ Quotient.eq

theorem finite [Finite Y] (h : Relative P Q K) (hQ : RightLevel Q L) (hle : L ≤ K) :
    Finite X := by
  have hf := h.step hQ.relative hle
  refine Finite.of_surjective (P.π ∘ Q.sectionAt) ?_
  intro x
  obtain ⟨a,rfl⟩ := P.onto x
  exact ⟨Q.π a,hf a⟩

end Relative

end BUFM.Control.Adeles

end
end


-- Positive.ProductCosets
section


/-! # The quotient by a product of commuting subgroups -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}

variable {H : Type u} [Group H] [MulAction H A] {U : Subgroup H}

/-- The two factors are the level at one set of places and the
level at its complement. -/
structure ProductCosets (P : Level A X) (K : Subgroup G) (U : Subgroup H) : Prop where
  commute : ∀ (g : G) (u : U) (a : A), g • u.val • a = u.val • g • a
  equal : ∀ a b, P.π a = P.π b ↔ ∃ (g : K) (u : U), u.val • g.val⁻¹ • a = b

namespace ProductCosets

theorem fixed (h : ProductCosets P K U) : P.Fixed K :=
  fun a k ↦ ((h.equal a _).mpr ⟨k,1,by simp⟩).symm

theorem away (h : ProductCosets P K U) (u : U) (a : A) : P.π (u.val • a) = P.π a :=
  ((h.equal a _).mpr ⟨1,u,by simp⟩).symm

theorem orbit (h : ProductCosets P K U) (l : ProductCosets Q L U) : P.Orbit Q K := by
  intro a b he
  obtain ⟨g,u,rfl⟩ := (h.equal a b).mp he
  exact ⟨g,fun t ↦ by rw [l.commute,l.away]⟩

theorem right (h : ProductCosets P K U) : RightLevel P K := ⟨h.fixed,h.orbit h⟩

theorem relative (h : ProductCosets P K U) (l : ProductCosets Q L U)
    (hle : L ≤ K) : Relative P Q K := by
  refine relative_of (h.orbit l) h.fixed fun a b he ↦ ?_
  obtain ⟨g,u,hu⟩ := (l.equal a b).mp he
  exact (h.equal a b).mpr ⟨⟨g.val,hle g.prop⟩,u,hu⟩

end ProductCosets

end BUFM.Control.Adeles

end
end


-- Positive.GoodOutside
section


/-! # Retention of spherical Hecke representatives away from the varying local level -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}

def GoodOutside (Q : Level A Y) (G : Type u) [Group G] [MulAction G A] (T : Translates A) :
    Prop :=
  ∃ (B : Type u) (_ : Group B) (_ : MulAction B A) (H : Subgroup B) (s : B),
    RightLevel Q H ∧ Lists H s T ∧ ∀ (g : G) (t : B) (a : A), t • g • a = g • t • a

namespace Relative
variable {B : Type u} [Group B] [MulAction B A] {H : Subgroup B} {T : Translates A}

theorem other (h : Relative P Q K) (q : RightLevel Q L) (hle : L ≤ K)
    (r : RightLevel Q H) (e : ∀ (g : G) (t : B) (a : A), t • g • a = g • t • a) :
    RightLevel P H := by
  constructor
  · exact fun a t ↦ h.forget _ _ (r.1 a t) q hle
  intro a b he
  obtain ⟨u,hu⟩ := (h a b).mp he
  have hq := (hu 1).symm
  rw [one_smul,one_smul] at hq
  obtain ⟨t,ht⟩ := r.2 _ _ hq
  refine ⟨t,fun z ↦ (h.forget _ _ (ht z) q hle).trans ?_⟩
  rw [e,e _ z,h.fixed]

theorem good (h : Relative P Q K) (q : RightLevel Q L) (hle : L ≤ K)
    (a : GoodOutside Q G T) : AtGood P T := by
  obtain ⟨B,i,j,U,s,r,k,e⟩ := a
  exact ⟨B,i,j,U,s,h.other q hle r e,k⟩

end Relative

theorem GoodOutside.good {T : Translates A} (h : GoodOutside Q G T) : AtGood Q T := by
  obtain ⟨B,i,j,U,s,r,k,_⟩ := h
  exact ⟨B,i,j,U,s,r,k⟩

end BUFM.Control.Adeles

end
end


-- Positive.DepthInterval
section



/-! # Interpolation of ordinary levels with fixed diagonal conditions -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open TriangularLevel
namespace Grid
variable {C : Grid.{u}} [MulAction C.GroupAt A] {W W' W₀ : C.Shape}

structure Deeper (W W' : C.Shape) : Prop where
  diagonal : W'.D = W.D
  le : ∀ v, W.b v ≤ W'.b v

theorem Deeper.inclusion (h : Deeper W W') : allFactors W'.K ≤ allFactors W.K := by
  intro g hg
  intro v hv
  have ha := ((W'.atPlace v).level _).mp (hg v hv)
  rw [h.diagonal] at ha
  exact ((W.atPlace v).level _).mpr (ha.lower (C.regular v).mem (h.le v))

theorem Deeper.start (h : Deeper W W') (hd : ∀ v, W'.b v ≤ W.b v + 1) : Step W W' := by
  refine ⟨h.diagonal,fun v ↦ ⟨W'.b v - W.b v,?_,?_⟩⟩ <;>
    have := hd v <;> have := h.le v <;> omega

theorem Deeper.intermediate (h : Deeper W W') {n : ℕ}
    (hd : ∀ v, W'.b v ≤ W.b v + (n+1)) :
    ∃ M : C.Shape, Deeper W M ∧ Step W M ∧ Deeper M W' ∧
      ∀ v, W'.b v ≤ M.b v + n := by
  let b := fun v ↦ min (W.b v + 1) (W'.b v)
  have hl (v) : W.b v ≤ b v := le_min (Nat.le_succ _) (h.le v)
  let M : C.Shape :=
    ⟨fun v ↦ increase (W.atPlace v) (C.regular v).mem (hl v),b,W.D,
      fun v ↦ increase_shape (W.atPlace v) (C.regular v).mem (hl v)⟩
  have hW : Deeper W M := ⟨rfl,hl⟩
  refine ⟨M,hW,hW.start (fun v ↦ min_le_left _ _),
    ⟨h.diagonal,fun v ↦ min_le_right _ _⟩,fun v ↦ ?_⟩
  change W'.b v ≤ min (W.b v + 1) (W'.b v) + n
  have := hd v
  omega

end Grid

end BUFM.Control.Adeles

end
end


-- Positive.OrdinaryPath
section


/-! # The full ordinary control path from the two endpoint levels -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open TriangularLevel
namespace Grid
variable {C : Grid.{u}} [MulAction C.GroupAt A] {W W' W₀ : C.Shape}

structure Endpoints (W W' : C.Shape) (R : Representatives A I)
    (P : Level A X) (Q : Level A Y) : Prop where
  depth : Deeper W W'
  change : Relative P Q (allFactors W.K)
  fine : RightLevel Q (allFactors W'.K)
  away : ∀ i j, GoodOutside Q C.GroupAt (R.good i j)

namespace Endpoints

theorem level (h : Endpoints W W' R P Q) : AtLevel W' R Q :=
  ⟨h.fine,fun i j ↦ (h.away i j).good⟩

theorem initial (h : Endpoints W W' R P Q) : AtLevel W R P :=
  ⟨h.change.right,fun i j ↦ h.change.good h.fine h.depth.inclusion (h.away i j)⟩

theorem path_bound [Finite Y] (h : Endpoints W W' R P Q) (n : ℕ)
    (hn : ∀ v, W'.b v ≤ W.b v + n) : Path C R P Q := by
  induction n generalizing W X with
  | zero =>
    exact .one (h.change.step h.fine.relative h.depth.inclusion)
      (h.depth.start (fun v ↦ (hn v).trans (Nat.add_le_add_left (by decide) _)))
      (h.change.orbit h.fine.relative) h.fine.1
  | succ n ih =>
    obtain ⟨M,h₁,e,h₂,hd⟩ := h.depth.intermediate hn
    let S := Relative.coarsen Q (allFactors M.K)
    have l : Relative S Q (allFactors M.K) := Relative.coarse Q _
    haveI := l.finite h.fine h₂.inclusion
    letI := Fintype.ofFinite (Quotient (Relative.relation Q (allFactors M.K)))
    have b : Endpoints M W' R S Q := ⟨h₂,l,h.fine,h.away⟩
    exact .join (.one (h.change.step l h₁.inclusion) e (h.change.orbit l) l.fixed)
      (ih b hd) b.initial

theorem path [Fintype C.V] [Finite Y] (h : Endpoints W W' R P Q) : Path C R P Q := by
  apply h.path_bound (univ.sup W'.b)
  intro v
  exact (le_sup (f := W'.b) (mem_univ v)).trans (Nat.le_add_left _ _)

end Endpoints

end Grid

end BUFM.Control.Adeles

end
end
