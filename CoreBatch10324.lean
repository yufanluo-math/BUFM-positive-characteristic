import CoreBatch10319
import CoreBatch00338


-- Positive.TheDimensionOfTheInducedQuotientFiltration
section


/-! # Dimension of an induced filtration on a subquotient -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {C D H : Submodule K V}

theorem quotient_filtration (h : C ≤ D) (H : Submodule K V) :
    finrank K (D ⊓ H : Submodule K V) = finrank K (C ⊓ H : Submodule K V) +
      finrank K ((D ⊓ H : Submodule K V).map C.mkQ) := by
  let B := D ⊓ H
  have h₀ := LinearMap.finrank_range_add_finrank_ker (C.mkQ.comp B.subtype)
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,Submodule.ker_mkQ,
    (Submodule.equivMapOfInjective B.subtype B.subtype_injective (C.comap B.subtype)).finrank_eq,
    Submodule.map_comap_subtype] at h₀
  have hi : B ⊓ C = C ⊓ H := by
    change D ⊓ H ⊓ C = _
    rw [inf_comm _ C,← inf_assoc,inf_eq_left.mpr h]
  rw [hi,add_comm] at h₀
  exact h₀.symm

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.PeriodQuotientsBeforeTakingTheGeometricFibre
section



/-! # Exactness and inertia on the coefficient module before taking the geometric fibre -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
open Isobaric
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F] [Normal ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    (Y : Description κ ν Φ M)

abbrev subobjects :=
  {C : Submodule Y.X.K Y.X.V // Y.X.invariant C ∧ Y.period.forget.WeaklyAdmissible C}

def onQuotient (C D : Submodule Y.X.K Y.X.V) (j : ℕ) :=
  (D.baseChange Y.X.L ⊓ Y.X.fil j : Submodule Y.X.L _).map (C.baseChange Y.X.L).mkQ

omit [Normal ℚ_[p] F]
theorem add_on_quotient {C D : Submodule Y.X.K Y.X.V} (h : C ≤ D) (j : ℕ) :
    Y.dimension D j = Y.dimension C j + finrank Y.X.L (Y.onQuotient C D j) :=
  quotient_filtration
    (show C.baseChange Y.X.L ≤ D.baseChange Y.X.L from
      Submodule.span_mono (Submodule.map_mono h)) _

theorem project_action {C : Submodule Y.X.K Y.X.V} (x : Y.X.V)
    (a : Y.X.E) (b : Y.X.H)
    (ha : Y.X.op b x - Y.X.act a x ∈ C) :
    Y.X.read (Y.X.op b x) - algebraMap Y.X.E F a • Y.X.read x ∈ Y.projected C := by
  rw [← Y.X.linear,← map_sub]
  exact Submodule.subset_span ⟨_,ha,rfl⟩

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.SemistableEquivalenceWithFiniteDescent
section


/-! # The semistable equivalence and its one-dimensional quotients over finite coefficients -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
open Isobaric
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F] [Normal ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    (Y : Description κ ν Φ M)

abbrev Numbered (n : ℕ) := ULift.{u} (Fin n)

/-- Restriction of the comparison functor to subobjects over the
finite coefficient field. Inertia acts on the quotient before
projection to any embedding of the unramified extension. -/
structure Correspondence (Y : Description κ ν Φ M)
    (s : G →* Matrix (Fin n) (Fin n) F) (u₁ : I →* G) (ε : I → F) where
  characters : CharacterPeriods.Data ℚ_[p] u₁ ε (finrank ℚ_[p] Y.X.E)
  restrict : I → Y.X.H
  model : G →* Matrix (Numbered.{u} n) (Numbered.{u} n) Y.X.E
  realizes : ∀ g, (algebraMap Y.X.E F).mapMatrix (model g) = reorder Equiv.ulift.{u}.symm s g
  objects : Y.subobjects ≃o {V : Submodule Y.X.E (Numbered.{u} n → Y.X.E) // Weil.Stable model V}
  dimension : ∀ C : Y.subobjects, finrank Y.X.K C.val =
    finrank ℚ_[p] Y.X.E * finrank Y.X.E (objects C).val
  line : ∀ (C D : Y.subobjects) (δ : G →* Y.X.E), C ≤ D →
    finrank Y.X.E (objects D).val = finrank Y.X.E (objects C).val + 1 →
    Weil.ByScalar model (objects C).val (objects D).val δ →
    let χ := (algebraMap Y.X.E F).toMonoidHom.comp δ
    characters.recorded χ ∧
    (∀ j : ℕ, finrank Y.X.L (Y.onQuotient C.val D.val j) = characters.level χ j) ∧
    ∀ t, ∃ a : Y.X.E, algebraMap Y.X.E F a = characters.weil χ t ∧
      ∀ x ∈ D.val, Y.X.op (restrict t) x - Y.X.act a x ∈ C.val

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.LineQuotientsInTheOriginalIndexing
section


/-! # The line comparison after extension and change of coordinates -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
open Isobaric
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F] [Normal ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    (Y : Description κ ν Φ M)
namespace Correspondence
open FiniteCoefficients
variable {Y} (e : ι ≃ Fin n) (Z : Y.Correspondence (reorder e r) u₁ ε)

abbrev back (e : ι ≃ Fin n) := e.trans Equiv.ulift.{u}.symm

theorem on_entries (g : G) :
    (algebraMap Y.X.E F).mapMatrix (Z.model g) = reorder (back e) r g := Z.realizes g

def space (C : Y.subobjects) : Submodule F (ι → F) :=
  original F (back e) (Z.objects C).val

theorem rank (C : Y.subobjects) :
    finrank Y.X.K C.val = finrank ℚ_[p] Y.X.E * finrank F (Z.space e C) := by
  rw [space,original_rank,Z.dimension]

theorem line_character (C D : Y.subobjects) (χ : G →* F) (h : C ≤ D)
    (h₁ : finrank F (Z.space e D) = finrank F (Z.space e C) + 1)
    (hχ : Weil.ByScalar r (Z.space e C) (Z.space e D) χ) :
    Z.characters.recorded χ ∧
    (∀ j : ℕ, Y.dimension D.val j = Y.dimension C.val j + Z.characters.level χ j) ∧
    ∀ t, ∀ x ∈ D.val,
      Y.X.read (Y.X.op (Z.restrict t) x) - Z.characters.weil χ t • Y.X.read x ∈ Y.projected C.val := by
  obtain ⟨δ,hδ,rfl⟩ := descend (back e) (Z.on_entries e)
    (Z.objects C).property (Z.objects D).property (Z.objects.monotone h) h₁ hχ
  rw [space,space,original_rank,original_rank] at h₁
  obtain ⟨h₀,hf,hi⟩ := Z.line C D δ h h₁ hδ
  refine ⟨h₀,fun j ↦ ?_,fun t x hx ↦ ?_⟩
  · rw [Y.add_on_quotient (show C.val ≤ D.val from h),hf]
  obtain ⟨a,ha,ht⟩ := hi t
  rw [← ha]
  exact Y.project_action _ _ _ (ht x hx)

end Correspondence

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.InverseComparisonFromFiniteCoefficients
section


/-! # The inverse comparison for the given representation -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
open Isobaric
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F] [Normal ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    (Y : Description κ ν Φ M)
namespace Correspondence
open FiniteCoefficients
variable {Y} (e : ι ≃ Fin n) (Z : Y.Correspondence (reorder e r) u₁ ε)

def withDescent : Y.ExactWithDescent r u₁ ε where
  characters := Z.characters
  restrict := Z.restrict
  image C a b := Z.space e ⟨C,a,b⟩
  rank C a b := Z.rank e ⟨C,a,b⟩
  stable C a b := original_stable (back e) (Z.on_entries e) (Z.objects ⟨C,a,b⟩).property
  mono C a b D a' b' h := original_mono (back e)
    (show Z.objects ⟨C,a,b⟩ ≤ Z.objects ⟨D,a',b'⟩ from Z.objects.monotone h)
  quotient C a b D a' b' χ h h₁ hχ :=
    Z.line_character e ⟨C,a,b⟩ ⟨D,a',b'⟩ χ h h₁ hχ

end Correspondence

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheActualGradedSpacesOfAFilteredSubquotient
section


/-! # The graded spaces of a filtered subquotient before choosing representatives -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    {C : Type v} [Field C] [Algebra L C]
    {Z : Type w} [AddCommGroup Z] [Module C Z] [Module L Z] [IsScalarTower L C Z]
    {n : ℕ} {M N : Submodule L V} {A : ℕ → Submodule L V}

def layer (M N : Submodule L V) (A : ℕ → Submodule L V) (j : ℕ) :=
  (N ⊓ A j : Submodule L V).map M.mkQ

def gr (M N : Submodule L V) (A : ℕ → Submodule L V) (j : ℕ) :=
  (layer M N A j).map (layer M N A (j+1)).mkQ

def classOf (M N : Submodule L V) (A : ℕ → Submodule L V) (j : ℕ) :=
  (layer M N A (j+1)).mkQ.comp M.mkQ

theorem member (j : ℕ) (x : V) (hx : x ∈ N ⊓ A j) :
    classOf M N A j x ∈ gr M N A j :=
  ⟨_,⟨x,hx,rfl⟩,rfl⟩

theorem representative (j : ℕ) (x : gr M N A j) :
    ∃ y ∈ N ⊓ A j, classOf M N A j y = x.val := by
  obtain ⟨y,⟨z,hz,rfl⟩,he⟩ := x.prop
  exact ⟨z,hz,he⟩

theorem degree [FiniteDimensional L V] (M N : Submodule L V)
    (ha : Antitone A) (j : ℕ) :
    finrank L (layer M N A j) = finrank L (layer M N A (j+1)) + finrank L (gr M N A j) := by
  have h : layer M N A (j+1) ≤ layer M N A j :=
    Submodule.map_mono (inf_le_inf_left _ (ha (Nat.le_succ j)))
  have he := Splitting.Spectral.Description.quotient_filtration h ⊤
  rw [inf_top_eq,inf_top_eq] at he
  exact he

end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.LiftingBasesOfAllTheFilteredQuotients
section


/-! # Lifts of the graded basis vectors and their expansion modulo the lower filtration -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    {C : Type v} [Field C] [Algebra L C]
    {Z : Type w} [AddCommGroup Z] [Module C Z] [Module L Z] [IsScalarTower L C Z]
    {n : ℕ} {M N : Submodule L V} {A : ℕ → Submodule L V}

variable [FiniteDimensional L V]

abbrev size (M N : Submodule L V) (A : ℕ → Submodule L V) (j : ℕ) :=
  finrank L (gr M N A j)

def vector (M N : Submodule L V) (A : ℕ → Submodule L V)
    (j : ℕ) (i : Fin (size M N A j)) :=
  (representative j (Module.finBasis L (gr M N A j) i)).choose

theorem vector_mem (M N : Submodule L V) (A : ℕ → Submodule L V)
    (j : ℕ) (i : Fin (size M N A j)) : vector M N A j i ∈ N ⊓ A j :=
  (representative j (Module.finBasis L (gr M N A j) i)).choose_spec.1

theorem vector_eq (M N : Submodule L V) (A : ℕ → Submodule L V)
    (j : ℕ) (i : Fin (size M N A j)) :
    classOf M N A j (vector M N A j i) = (Module.finBasis L (gr M N A j) i).val :=
  (representative j (Module.finBasis L (gr M N A j) i)).choose_spec.2

theorem expand (M : Submodule L V) (j : ℕ) (x : V) (hx : x ∈ N ⊓ A j) :
    ∃ l : Fin (size M N A j) → L,
      classOf M N A j (∑ i, l i • vector M N A j i) = classOf M N A j x := by
  let y : gr M N A j := ⟨_,member j x hx⟩
  let b := Module.finBasis L (gr M N A j)
  refine ⟨b.equivFun y,?_⟩
  have h := congrArg (gr M N A j).subtype (b.sum_equivFun y)
  simp only [map_sum,map_smul,vector_eq]
  simp only [map_sum,map_smul] at h
  exact h

end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.TheImagesOfTheLiftedRepresentativesSpanEachGrade
section


/-! # Images of the lifted representatives span the image of each grade -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    {C : Type v} [Field C] [Algebra L C]
    {Z : Type w} [AddCommGroup Z] [Module C Z] [Module L Z] [IsScalarTower L C Z]
    {n : ℕ} {M N : Submodule L V} {A : ℕ → Submodule L V}

variable [FiniteDimensional L V]

variable {f : ℕ → V →ₗ[L] Z} (ha : Antitone A)
    (hn : ∀ j, ∀ x ∈ A (j+1), f j x = 0)
    (hm : ∀ j, ∀ x ∈ M ⊓ A j, f j x = 0)

include ha hn hm in
omit [FiniteDimensional L V] [Module C Z] [IsScalarTower L C Z] in
theorem zero_of_class (j : ℕ) (x : V) (hx : x ∈ A j)
    (he : classOf M N A j x = 0) : f j x = 0 := by
  have hv : M.mkQ x ∈ layer M N A (j+1) :=
    (Submodule.Quotient.mk_eq_zero (layer M N A (j+1))).mp he
  obtain ⟨y,hy,hyx⟩ := hv
  have h₁ : y - x ∈ M := (Submodule.Quotient.eq M).mp hyx
  have hz := hm j _ ⟨h₁,(A j).sub_mem (ha (Nat.le_succ j) hy.2) hx⟩
  rw [map_sub,hn j y hy.2,zero_sub,neg_eq_zero] at hz
  exact hz

include ha hn hm in
theorem on_one_grade (j : ℕ) (x : V) (hx : x ∈ N ⊓ A j)
    (B : Submodule C Z)
    (h : ∀ i, f j (vector M N A j i) ∈ B) : f j x ∈ B := by
  obtain ⟨l,hl⟩ := expand M j x hx
  have hy : ∑ i, l i • vector M N A j i ∈ A j :=
    (A j).sum_mem fun i _ ↦ (A j).smul_mem _ (vector_mem M N A j i).2
  have hz := zero_of_class ha hn hm (N:=N) j _ ((A j).sub_mem hy hx.2)
    (by rw [map_sub,hl,sub_self])
  rw [map_sub,sub_eq_zero] at hz
  rw [← hz,map_sum]
  exact B.sum_mem fun i _ ↦ by rw [map_smul]; exact B.smul_of_tower_mem _ (h i)

end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.AWeightedFamilyInTheActualUpperSubobject
section


/-! # One weighted family of representatives in the actual upper subobject -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    {C : Type v} [Field C] [Algebra L C]
    {Z : Type w} [AddCommGroup Z] [Module C Z] [Module L Z] [IsScalarTower L C Z]
    {n : ℕ} {M N : Submodule L V} {A : ℕ → Submodule L V}

variable [FiniteDimensional L V]

variable {f : ℕ → V →ₗ[L] Z} (ha : Antitone A)
    (hn : ∀ j, ∀ x ∈ A (j+1), f j x = 0)
    (hm : ∀ j, ∀ x ∈ M ⊓ A j, f j x = 0)

abbrev Index (M N : Submodule L V) (A : ℕ → Submodule L V) (n : ℕ) :=
  Σ j : Fin n, Fin (size M N A j)

def lifts (i : Index M N A n) := vector M N A i.1 i.2

def wt (i : Index M N A n) : ℤ := i.1.val

theorem lifts_mem (i : Index M N A n) : lifts i ∈ N ⊓ A i.1 :=
  vector_mem M N A i.1 i.2

def values (f : ℕ → V →ₗ[L] Z) (i : Index M N A n) : Z := f i.1 (lifts i)

include ha hn hm in
theorem all_grades (N : Submodule L V) (hend : A n = ⊥) :
    Submodule.span C (⋃ j, f j '' ((N ⊓ A j : Submodule L V) : Set V)) =
      Submodule.span C (Set.range (values (M:=M) (N:=N) (A:=A) (n:=n) f)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨j,x,hx,rfl⟩ := Set.mem_iUnion.mp hz
    by_cases hj : j < n
    · apply on_one_grade (M:=M) (N:=N) ha hn hm j x hx
      exact fun i ↦ Submodule.subset_span ⟨⟨⟨j,hj⟩,i⟩,rfl⟩
    have hx' : x ∈ A n := ha (le_of_not_gt hj) hx.2
    rw [hend,Submodule.mem_bot] at hx'
    rw [hx',map_zero]
    exact zero_mem _
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact Set.mem_iUnion.mpr ⟨i.1,_,lifts_mem i,rfl⟩

end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.CountingFilteredRepresentativesInAllDegrees
section


/-! # Counts of the representatives above every degree of a finite filtration -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    {C : Type v} [Field C] [Algebra L C]
    {Z : Type w} [AddCommGroup Z] [Module C Z] [Module L Z] [IsScalarTower L C Z]
    {n : ℕ} {M N : Submodule L V} {A : ℕ → Submodule L V}

theorem sum_after (d m : ℕ → ℕ) (h : ∀ j, m j = m (j+1) + d j) (j n : ℕ) :
    (∑ i ∈ range n, if j ≤ i then d i else 0) + m (max j n) = m j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    by_cases hn : j ≤ n
    · rw [if_pos hn,max_eq_right (by omega : j ≤ n+1)]
      rw [max_eq_right hn] at ih
      have he := h n
      omega
    rw [if_neg hn,max_eq_left (by omega : n+1 ≤ j)]
    rwa [max_eq_left (by omega : n ≤ j),← add_zero (∑ i ∈ range n,
      if j ≤ i then d i else 0)] at ih

theorem count_sigma (M N : Submodule L V) (A : ℕ → Submodule L V) (j n : ℕ) :
    (univ.filter (fun i : Index M N A n ↦ (j:ℤ) ≤ wt i)).card =
      ∑ i ∈ range n, if j ≤ i then size M N A i else 0 := by
  rw [Finset.card_filter,Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ if j ≤ i then size M N A i else 0)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : j ≤ i.val <;> simp [wt,h]

theorem above [FiniteDimensional L V] (M N : Submodule L V)
    (ha : Antitone A) (hend : A n = ⊥) (j : ℕ) :
    finrank L (layer M N A j) =
      (univ.filter (fun i : Index M N A n ↦ (j:ℤ) ≤ wt i)).card := by
  have h := sum_after (size M N A) (fun i ↦ finrank L (layer M N A i)) (degree M N ha) j n
  have hv : A (max j n) = ⊥ := le_bot_iff.mp ((ha (le_max_right j n)).trans_eq hend)
  have hz : layer M N A (max j n) = ⊥ := by rw [layer,hv,inf_bot_eq,Submodule.map_bot]
  rw [hz,finrank_bot,add_zero] at h
  rw [count_sigma]
  exact h.symm

end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.TheSizeOfTheSpanningFamilyInAFilteredQuotient
section


/-! # The precise size of the spanning family in a filtered quotient -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    {C : Type v} [Field C] [Algebra L C]
    {Z : Type w} [AddCommGroup Z] [Module C Z] [Module L Z] [IsScalarTower L C Z]
    {n : ℕ} {M N : Submodule L V} {A : ℕ → Submodule L V}

variable [FiniteDimensional L V]

variable {f : ℕ → V →ₗ[L] Z} (ha : Antitone A)
    (hn : ∀ j, ∀ x ∈ A (j+1), f j x = 0)
    (hm : ∀ j, ∀ x ∈ M ⊓ A j, f j x = 0)

include ha in
theorem total (h : M ≤ N) (h₀ : A 0 = ⊤) (hend : A n = ⊥) :
    finrank L M + Fintype.card (Index M N A n) = finrank L N := by
  have ht := above M N ha hend 0
  have hall : univ.filter (fun i : Index M N A n ↦ ((0:ℕ):ℤ) ≤ wt i) = univ :=
    Finset.filter_true_of_mem (fun _ _ ↦ Int.ofNat_nonneg _)
  rw [hall,card_univ,layer,h₀,inf_top_eq] at ht
  have hq := Splitting.Spectral.Description.quotient_filtration h ⊤
  rw [inf_top_eq,inf_top_eq,ht] at hq
  exact hq.symm

def space (C : Type v) [Field C] [Module C Z]
    (A : ℕ → Submodule L V) (f : ℕ → V →ₗ[L] Z) (N : Submodule L V) :=
  Submodule.span C (⋃ j, f j '' ((N ⊓ A j : Submodule L V) : Set V))

include ha hn hm in
theorem upper (h : M ≤ N) (h₀ : A 0 = ⊤) (hend : A n = ⊥) :
    finrank L M + finrank C (space C A f N) ≤ finrank L N := by
  rw [space,all_grades (C:=C) ha hn hm N hend]
  exact (Nat.add_le_add_left (finrank_range_le_card _)
    (finrank L M)).trans_eq (total ha h h₀ hend)

end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.TheImageOfAllFilteredPeriodsUnderALinearMap
section


/-! # The image of all filtered periods under a linear map on the target -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    {C : Type v} [Field C] [Algebra L C]
    {Z : Type w} [AddCommGroup Z] [Module C Z] [Module L Z] [IsScalarTower L C Z]
    {n : ℕ} {M N : Submodule L V} {A : ℕ → Submodule L V}

variable [FiniteDimensional L V]

variable {f : ℕ → V →ₗ[L] Z} (ha : Antitone A)
    (hn : ∀ j, ∀ x ∈ A (j+1), f j x = 0)
    (hm : ∀ j, ∀ x ∈ M ⊓ A j, f j x = 0)

variable {Y : Type w} [AddCommGroup Y] [Module C Y] [Module L Y] [IsScalarTower L C Y]

omit [FiniteDimensional L V] in
theorem space_map (A : ℕ → Submodule L V) (f : ℕ → V →ₗ[L] Z)
    (N : Submodule L V) (φ : Z →ₗ[C] Y) :
    space C A (fun j ↦ (φ.restrictScalars L).comp (f j)) N =
      (space C A f N).map φ := by
  rw [space,space,Submodule.map_span,Set.image_iUnion]
  simp only [Set.image_image]
  rfl

omit [FiniteDimensional L V] [IsScalarTower L C Z] [Algebra L C] in
theorem mem_space {j : ℕ} {x : V} (hx : x ∈ N ⊓ A j) :
    f j x ∈ space C A f N :=
  Submodule.subset_span (Set.mem_iUnion.mpr ⟨j,x,hx,rfl⟩)

end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.SpanningOnEverySubobjectByCountingTheComplement
section


/-! # Spanning on every subobject by counting the complement in the full representation -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    {C : Type v} [Field C] [Algebra L C]
    {Z : Type w} [AddCommGroup Z] [Module C Z] [Module L Z] [IsScalarTower L C Z]
    {n : ℕ} {M N : Submodule L V} {A : ℕ → Submodule L V}

variable [FiniteDimensional L V]

variable {f : ℕ → V →ₗ[L] Z} (ha : Antitone A)
    (hn : ∀ j, ∀ x ∈ A (j+1), f j x = 0)
    (hm : ∀ j, ∀ x ∈ M ⊓ A j, f j x = 0)

include ha hn in
theorem lower [FiniteDimensional C Z] (h₀ : A 0 = ⊤) (hend : A n = ⊥)
    (hd : finrank C Z = finrank L V) (hs : space C A f ⊤ = ⊤)
    (M : Submodule L V) : finrank L M ≤ finrank C (space C A f M) := by
  let Q := space C A f M
  let u : ℕ → V →ₗ[L] (Z ⧸ Q) :=
    fun j ↦ (Q.mkQ.restrictScalars L).comp (f j)
  have h₁ : ∀ j, ∀ x ∈ A (j+1), u j x = 0 := by
    intro j x hx
    change Q.mkQ (f j x) = 0
    rw [hn j x hx,map_zero]
  have h₂ : ∀ j, ∀ x ∈ M ⊓ A j, u j x = 0 :=
    fun _ _ hx ↦ (Submodule.Quotient.mk_eq_zero Q).mpr (mem_space hx)
  have hu : space C A u ⊤ = ⊤ := by
    unfold u
    rw [space_map,hs,Submodule.map_top,LinearMap.range_eq_top.mpr Q.mkQ_surjective]
  have he := upper (C:=C) ha h₁ h₂ le_top h₀ hend
  rw [hu,finrank_top,finrank_top] at he
  have hq := Q.finrank_quotient_add_finrank
  rw [hd] at hq
  change finrank L M ≤ finrank C Q
  omega

end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.SpanningOnEveryMatchedSubobjectByNaturality
section


/-! # The graded images fill every matched subobject -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    {C : Type v} [Field C] [Algebra L C]
    {Z : Type w} [AddCommGroup Z] [Module C Z] [Module L Z] [IsScalarTower L C Z]
    {n : ℕ} {M N : Submodule L V} {A : ℕ → Submodule L V}

variable [FiniteDimensional L V]

variable {f : ℕ → V →ₗ[L] Z} (ha : Antitone A)
    (hn : ∀ j, ∀ x ∈ A (j+1), f j x = 0)
    (hm : ∀ j, ∀ x ∈ M ⊓ A j, f j x = 0)

include ha hn in
theorem space_eq [FiniteDimensional C Z] (h₀ : A 0 = ⊤) (hend : A n = ⊥)
    (hd : finrank C Z = finrank L V) (hs : space C A f ⊤ = ⊤)
    {P : Submodule C Z} (hp : finrank C P = finrank L M)
    (hc : ∀ j, ∀ x ∈ M ⊓ A j, f j x ∈ P) : space C A f M = P := by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
  · intro y hy
    obtain ⟨j,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
    exact hc j x hx
  · rw [hp]
    exact lower ha hn h₀ hend hd hs M
end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.TheProjectedFilteredRepresentativesGiveABasis
section


/-! # Projected filtered representatives give a basis in the quotient -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    {C : Type v} [Field C] [Algebra L C]
    {Z : Type w} [AddCommGroup Z] [Module C Z] [Module L Z] [IsScalarTower L C Z]
    {n : ℕ} {M N : Submodule L V} {A : ℕ → Submodule L V}

variable [FiniteDimensional L V]

variable {f : ℕ → V →ₗ[L] Z} (ha : Antitone A)
    (hn : ∀ j, ∀ x ∈ A (j+1), f j x = 0)
    (hm : ∀ j, ∀ x ∈ M ⊓ A j, f j x = 0)

variable {Y : Type w} [AddCommGroup Y] [Module C Y] [Module L Y] [IsScalarTower L C Y]

include ha hn in
theorem projected (h : M ≤ N) (h₀ : A 0 = ⊤) (hend : A n = ⊥)
    (φ : Z →ₗ[C] Y) (h₁ : (space C A f M).map φ = ⊥)
    (h₂ : (space C A f N).map φ = ⊤)
    (hd : finrank C Y + finrank L M = finrank L N) :
    ∃ b : Basis (Index M N A n) C Y, ∀ i, b i = φ (values f i) := by
  let u : ℕ → V →ₗ[L] Y := fun j ↦ (φ.restrictScalars L).comp (f j)
  have hz : ∀ j, ∀ x ∈ A (j+1), u j x = 0 := by
    intro j x hx
    change φ (f j x) = 0
    rw [hn j x hx,map_zero]
  have hk : ∀ j, ∀ x ∈ M ⊓ A j, u j x = 0 := by
    intro j x hx
    apply (Submodule.mem_bot C).mp
    rw [← h₁]
    exact ⟨_,mem_space hx,rfl⟩
  have hu : space C A u N = ⊤ := (space_map A f N φ).trans h₂
  rw [space,all_grades ha hz hk N hend] at hu
  have he : Fintype.card (Index M N A n) = finrank C Y := by
    have ht := total ha h h₀ hend
    omega
  refine ⟨basisOfTopLeSpanOfCardEqFinrank _ hu.ge he,fun i ↦ ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  rfl
end BUFM.Periods.Weil.RationalDescent.Stages

end
end


-- Positive.DimensionsInTheRationalQuotientAndItsScalarExtension
section


/-! # Dimensions in the rational quotient and its scalar extension -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Stages
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
open TensorProduct
variable {k C : Type v} [Field k] [Field C] [Algebra k C]
    {W : Type u} [AddCommGroup W] [Module k W]
    {M N : Submodule k W}

theorem absolute_rank (R : Type w) [CommRing R] [Nontrivial R] [Algebra k R]
    (U : Submodule k W) : finrank R (U.baseChange R) = finrank k U := by
  have hi : Function.Injective (U.subtype.baseChange R) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Flat.lTensor_preserves_injective_linearMap _ U.subtype_injective
  have he : U.baseChange R = LinearMap.range (U.subtype.baseChange R) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨1 ⊗ₜ[k] (⟨x,hx⟩ : U),LinearMap.baseChange_tmul _ _ _⟩
    rintro _ ⟨x,rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul a b =>
      rw [LinearMap.baseChange_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem a b.property
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  rw [he,LinearMap.finrank_range_of_inj hi,Module.finrank_baseChange]

abbrev slice (M N : Submodule k W) := N ⧸ M.comap N.subtype

def proj (M N : Submodule k W) : N →ₗ[k] slice M N := (M.comap N.subtype).mkQ

theorem slice_rank [FiniteDimensional k W] (h : M ≤ N) :
    finrank k (slice M N) + finrank k M = finrank k N := by
  have he := (Submodule.equivMapOfInjective N.subtype
    N.subtype_injective (M.comap N.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype,inf_eq_right.mpr h] at he
  rw [← he]
  exact (M.comap N.subtype).finrank_quotient_add_finrank
end BUFM.Periods.Weil.RationalDescent.Stages

end
end
