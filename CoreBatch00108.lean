import BUFM.SeriesModel
import BUFM.PeriodOrder
import BUFM.PairedMatrices
import BUFM.GradedChart
import BUFM.ContinuousEigenvalues
import BUFM.ScalarCompact
import BUFM.AdicLimit
import BUFM.DvrOrder
import BUFM.IntegralCoordinates
import Positive.DescendFormulas
import BUFM.ClearKernel
import Mathlib.LinearAlgebra.Basis.VectorSpace
import BUFM.SphericalParameter
import BUFM.DecomposedRows
import BUFM.ProjectedSums
import CoreBatch00103
import CoreBatch00104


-- BUFM.InducedSummand
section


/-! # Direct use of the geometric lemma on a subquotient of a principal series -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Jacquet
open Matrix
universe u
variable {G ι J L Y K : Type u} [Group G] [Field K] [Fintype ι]
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] [Fintype Y] [DecidableEq Y]
    {X D : ι → Matrix Y Y K} {x d : ι → K}

structure Summand (X D : ι → Matrix Y Y K) (x d : ι → K) where
  H : Type u
  [gH : Group H]
  I : Type u
  [fI : Fintype I]
  [dI : DecidableEq I]
  Z : Type u
  [fZ : Fintype Z]
  [dZ : DecidableEq Z]
  C : Compact H ι I K
  T : (ι → K) → ι → Matrix I I K
  B : (ι → K) → ι → Matrix I I K
  U : ι → Matrix I I K
  ξ : K
  formula : C.formula
  next : ∀ i, C.cosets (fun y ↦ T y i)
  prev : ∀ i, C.cosets (fun y ↦ B y i)
  twist : ξ ≠ 0
  nonzero : ∀ i, x i ≠ 0
  units : ∀ i, d i ≠ 0
  units_op : ∀ i, IsUnit (U i)
  translations : ∀ z, (∀ i, z i ≠ 0) → ∀ i, IsUnit (T z i) ∧ IsUnit (B z i)
  geometric : ∀ z, (∀ i, z i ≠ 0) → Function.Injective z → Geometric (T z) (B z) U ξ z d
  R : ι → Matrix Z Z K
  S : ι → Matrix Z Z K
  P : Matrix I Z K
  Q : Matrix Y Z K
  link : Compatible P R S (translate ξ (T x) (B x)) U
  quot : Compatible Q R S X D
  emb : Function.Injective P.mulVec
  onto : Function.Surjective Q.mulVec

attribute [instance] Summand.gH Summand.fI Summand.dI Summand.fZ Summand.dZ

theorem Summand.mixed [Infinite K] (h : Summand X D x d) : Mixed X D x d :=
  (principal h.formula h.next h.prev h.twist h.units h.units_op h.translations h.geometric).subquotient
    h.nonzero h.link h.quot h.emb h.onto

end BUFM.Jacquet

end
end


-- BUFM.IsotypicSummand
section


/-! # Mixed identities in the presence of arbitrary multiplicities -/
noncomputable section
namespace BUFM.Jacquet
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

variable {F I J Y ι : Type u} [Field F] [Fintype J] [DecidableEq J]
    [Fintype ι] [Fintype Y] [DecidableEq Y] {P : I → Matrix Y J F}
    {A : Matrix J J F} {B : Matrix Y Y F} {a : F}
    {U V : ι → Matrix J J F} {X D : ι → Matrix Y Y F} {x d : ι → F}

def Spans (P : I → Matrix Y J F) :=
  Submodule.span F {v | ∃ i w, (P i).mulVec w = v} = ⊤

theorem Spans.scalar (h : Spans P) (g : ∀ i, Link (P i) A B)
    (e : A = a • (1 : Matrix J J F)) : B = a • (1 : Matrix Y Y F) := by
  have all (v : Y → F) : B *ᵥ v = a • v := by
    have hv : v ∈ Submodule.span F {v | ∃ i w, (P i).mulVec w = v} := by rw [h];trivial
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,w,rfl⟩ := hy
      rw [mulVec_mulVec,← show P i * A = B * P i from g i,e,
        ← mulVec_mulVec,smul_mulVec_assoc,one_mulVec,mulVec_smul]
    | zero => rw [mulVec_zero,smul_zero]
    | add y z _ _ hy hz => rw [mulVec_add,hy,hz,smul_add]
    | smul c y _ hy => rw [mulVec_smul,hy,smul_comm]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [all,smul_mulVec_assoc,one_mulVec]

theorem Spans.descend (h : Spans P) (g : ∀ i, Compatible (P i) U V X D)
    (m : Mixed U V x d) : Mixed X D x d :=
  ⟨fun r s ↦ h.scalar (fun i ↦ Link.sum ((g i).integer r s)) (m.sums r s),
   fun r s z ↦ h.scalar (fun i ↦ Link.prod
      (fun a ↦ (Link.const z).sub ((g i).integer r s a)) _) (m.product r s z)⟩

/-- The local copy may occur with multiplicity in the automorphic space. -/
structure Isotypic (X D : ι → Matrix Y Y F) (x d : ι → F) where
  J : Type u
  [fin : Fintype J]
  [dec : DecidableEq J]
  U : ι → Matrix J J F
  V : ι → Matrix J J F
  localCopy : Summand U V x d
  I : Type u
  P : I → Matrix Y J F
  compatible : ∀ i, Compatible (P i) U V X D
  spans : Spans P

attribute [instance] Isotypic.fin Isotypic.dec

theorem Isotypic.mixed [Infinite F] (h : Isotypic X D x d) : Mixed X D x d :=
  h.spans.descend h.compatible h.localCopy.mixed

def Summand.isotypic (h : Summand X D x d) : Isotypic X D x d where
  J := Y
  U := X
  V := D
  localCopy := h
  I := ULift.{u} Unit
  P _ := 1
  compatible _ :=
    ⟨fun i ↦ ⟨by simp [Link],(h.quot.uniformizer i).2.2,(h.quot.uniformizer i).2.2⟩,
     fun i ↦ ⟨by simp [Link],(h.quot.diagonal i).2.2,(h.quot.diagonal i).2.2⟩⟩
  spans := top_unique fun v _ ↦ Submodule.subset_span ⟨⟨()⟩,v,one_mulVec _⟩


end BUFM.Jacquet

end
end


-- Positive.SimultaneousBlock
section


/-! # A simultaneous diagonal type and its stable translations -/
noncomputable section
namespace BUFM.Jacquet
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

variable {F I J Y ι : Type u} [Field F] [Fintype J] [DecidableEq J]
    [Fintype Y] [DecidableEq Y] {P : I → Matrix Y J F}
    {A : Matrix J J F} {B : Matrix Y Y F} {a : F}
    {U V : ι → Matrix J J F} {X D : ι → Matrix Y Y F} {x d : ι → F}

variable {B : Matrix Y J F} {v : Y → F}

variable {B₀ : Matrix Y Y F}

def diagonalType (D : ι → Matrix Y Y F) (d : ι → F) : Submodule F (Y → F) where
  carrier := {v | ∀ i, D i *ᵥ v = d i • v}
  zero_mem' _ := by rw [mulVec_zero, smul_zero]
  add_mem' := by
    intro a b ha hb i
    rw [mulVec_add,ha i,hb i,smul_add]
  smul_mem' := by
    intro k a ha i
    simp only [RingHom.id_apply,mulVec_smul,ha i,smul_comm k]

omit [DecidableEq Y] in
theorem diagonalType.stable (h : ∀ i, Commute (D i) B₀)
    (hv : v ∈ diagonalType D d) : B₀ *ᵥ v ∈ diagonalType D d := by
  intro i
  rw [mulVec_mulVec,(h i).eq,← mulVec_mulVec,hv i,mulVec_smul]

theorem Link.restrict_unit (h : Link B A B₀) (hi : Function.Injective B.mulVec)
    (hu : IsUnit B₀) : IsUnit A := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  apply hi
  apply mulVec_injective_iff_isUnit.mpr hu
  rw [mulVec_mulVec,mulVec_mulVec,← show B * A = B₀ * B from h,
    ← mulVec_mulVec,← mulVec_mulVec,he]

end BUFM.Jacquet

end
end


-- Positive.TypeCoordinates
section


/-! # Coordinates on the old diagonal character -/
noncomputable section
namespace BUFM.Jacquet
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

variable {F I J Y ι : Type u} [Field F] [Fintype J] [DecidableEq J]
    [Fintype Y] [DecidableEq Y] {P : I → Matrix Y J F}
    {A : Matrix J J F} {B : Matrix Y Y F} {a : F}
    {U V : ι → Matrix J J F} {X D : ι → Matrix Y Y F} {x d : ι → F}

variable {B : Matrix Y J F} {v : Y → F}

open LinearMap

omit [DecidableEq Y] in
theorem diagonalType.chart (hv : v ∈ diagonalType D d) (hn : v ≠ 0) :
    ∃ (Z : Type u) (_ : Fintype Z) (_ : DecidableEq Z) (_ : Nonempty Z)
      (C : Matrix Y Z F), Function.Injective C.mulVec ∧
        ∀ w, w ∈ diagonalType D d ↔ ∃ z, C *ᵥ z = w := by
  classical
  let R := diagonalType D d
  let Z := Free.ChooseBasisIndex F R
  let e := Free.chooseBasis F R
  letI : Fintype Z := FiniteDimensional.fintypeBasisIndex e
  let t : (Z → F) ≃ₗ[F] R := e.equivFun.symm
  obtain ⟨z,hz⟩ := t.surjective ⟨v,hv⟩
  have ne : Nonempty Z := by
    by_contra h
    have he : z = 0 := funext fun i ↦ (h ⟨i⟩).elim
    rw [he,map_zero] at hz
    exact hn (congrArg Subtype.val hz.symm)
  let C := toMatrix' (R.subtype.comp t.toLinearMap)
  have ht (x : Z → F) : C *ᵥ x = (t x).val := by
    rw [← toLin'_apply,show C = _ from rfl,toLin'_toMatrix']
    rfl
  refine ⟨Z,inferInstance,inferInstance,ne,C,?_,fun w ↦ ⟨fun hw ↦ ?_,?_⟩⟩
  · intro x y h
    rw [ht,ht] at h
    exact t.injective (Subtype.ext h)
  · obtain ⟨x,hx⟩ := t.surjective ⟨w,hw⟩
    exact ⟨x,(ht x).trans (congrArg Subtype.val hx)⟩
  · rintro ⟨x,rfl⟩
    rw [ht]
    exact (t x).property

end BUFM.Jacquet

end
end


-- Positive.TypeRestriction
section


/-! # Restricting the normalized operators to a nonzero diagonal type -/
noncomputable section
namespace BUFM.Jacquet
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

variable {F I J Y ι : Type u} [Field F] [Fintype J] [DecidableEq J]
    [Fintype Y] [DecidableEq Y] {P : I → Matrix Y J F}
    {A : Matrix J J F} {B : Matrix Y Y F} {a : F}
    {U V : ι → Matrix J J F} {X D : ι → Matrix Y Y F} {x d : ι → F}

variable {B : Matrix Y J F} {v : Y → F}

open LinearMap
variable {A₀ : Matrix Y Y F}

theorem diagonalType.restriction (hi : Function.Injective B.mulVec)
    (hb : ∀ w, w ∈ diagonalType D d ↔ ∃ z, B *ᵥ z = w)
    (h : ∀ i, Commute (D i) A₀) : ∃ T : Matrix J J F, Link B T A₀ := by
  have hB : Function.Injective (toLin' B) := hi
  let q := ((toLin' A₀).comp (toLin' B)).codRestrict (range (toLin' B)) (fun z ↦
    (hb _).mp (stable h ((hb _).mpr ⟨z,rfl⟩)))
  let t := (LinearEquiv.ofInjective (toLin' B) hB).symm.toLinearMap.comp q
  refine ⟨toMatrix' t,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro a
  rw [← mulVec_mulVec,← mulVec_mulVec,← toLin'_apply (toMatrix' t),toLin'_toMatrix']
  exact LinearEquiv.ofInjective_symm_apply (toLin' B) (h := hB) (q _)

theorem diagonalType.compatible (hv : v ∈ diagonalType D d) (hn : v ≠ 0)
    (hc : ∀ i j, Commute (D j) (X i)) (hu : ∀ i, IsUnit (D i))
    (ht : ∀ i, IsUnit (X i)) :
    ∃ (Z : Type u) (_ : Fintype Z) (_ : DecidableEq Z) (_ : Nonempty Z)
      (C : Matrix Y Z F) (T : ι → Matrix Z Z F),
      Compatible C T (fun i ↦ d i • 1) X D ∧ Function.Injective C.mulVec := by
  obtain ⟨Z,fZ,dZ,nZ,C,hi,hc'⟩ := chart hv hn
  choose T h using fun i ↦ restriction hi hc' (hc i)
  have g (i : ι) : Link C (d i • 1) (D i) := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec,← mulVec_mulVec,smul_mulVec_assoc,one_mulVec,mulVec_smul,
      (hc' _).mpr ⟨_,rfl⟩ i]
  exact ⟨Z,fZ,dZ,nZ,C,T,⟨fun i ↦ ⟨h i,(h i).restrict_unit hi (ht i),ht i⟩,
    fun i ↦ ⟨g i,(g i).restrict_unit hi (hu i),hu i⟩⟩,hi⟩

end BUFM.Jacquet

end
end


-- BUFM.JacquetPeriods
section


/-! # Matching a Jacquet system with its filtered Weil--Deligne module -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Periods
open Module Finset Jacquet Matrix Ordinary Pattern
universe u
variable {F ι G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G]
    {I : Type u} [Group I] {σ : I →* G} {R : G →* Matrix ι ι F}
    {n p : ℕ} {θ : Fin n → I → F} {ε : I → F} {ξ : G → F}

structure Matched (R : G →* Matrix ι ι F) (σ : I →* G) (θ : Fin n → I → F)
    (ε : I → F) where
  q : ℕ
  ν : Slope F q
  J : Type u
  [group : Group J]
  W : Type u
  [addW : AddCommGroup W]
  [modW : Module F W]
  V : Type u
  [addV : AddCommGroup V]
  [modV : Module F V]
  r : J →* Module.End F W
  v : W
  proj : W →ₗ[F] V
  w : F
  N : Subgroup J
  H : Subgroup J
  U : ℕ → F
  ψ : ℕ → F
  joint : Joint q n N H r v proj w U ψ
  a : ℕ → F
  twist : ∀ i < n, a i = w^(n-1)*ψ i
  ordinary : ∀ j ≤ n, ν.unit (U j)
  M : Matrix (Fin n) (Fin n) F
  Φ : Matrix (Fin n) (Fin n) F
  comm : Φ * diag n a = diag n a * Φ
  nil : IsNilpotent (Φ - diag n a)
  monodromy : M * Φ = (q : F) • (Φ * M)
  S : Type u
  [embeddings : Fintype S]
  [hasEmbedding : Nonempty S]
  B : S → Filtration F n
  L : Lines G I F
  period : Φ = diag n a → Comparison B M ν a θ R L
  rankOne : RankOne σ ε L

attribute [instance] Matched.group Matched.addW Matched.modW Matched.addV Matched.modV
  Matched.embeddings Matched.hasEmbedding

theorem Matched.ordered [CharZero F] (D : Matched R σ θ ε) (o : ι ≃ Fin n) (ξ : G → F) :
    ∃ P : GL ι F, (∀ g, On (upper fun j ↦ (o j).val) (P.inv * (ξ g • R g) * P.val)) ∧
      ∀ t i, (P.inv * (ξ (σ t) • R (σ t)) * P.val) i i =
        ξ (σ t) * (θ (o i) t * ε t ^ (o i).val) :=
  Periods.ordered D.joint D.twist D.ordinary D.comm D.nil D.monodromy D.period D.rankOne o ξ

end BUFM.Periods

end
end


-- BUFM.JoinedFrames
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {ι R O : Type u} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {P : ι → ι → Prop}
set_option maxHeartbeats 850000
namespace PairedModel
open FlagSum


omit [DecidableEq ι] in
theorem blocks_mul (A B X Y : Matrix ι ι R) :
    blocks O A B * blocks O X Y = blocks O (A * X) (B * Y) := by
  simp only [blocks,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,mul_one]

omit [Fintype ι] [Fintype O] in
theorem blocks_one : blocks O (1 : Matrix ι ι R) 1 = 1 := by
  rw [blocks,fromBlocks_one,fromBlocks_one]

def join (O : Type u) [Fintype O] [DecidableEq O] (A B : GL ι R) : GL (Rows ι O) R :=
  ⟨blocks O A.val B.val,blocks O A.inv B.inv,
    by rw [blocks_mul,A.val_inv,B.val_inv,blocks_one],
    by rw [blocks_mul,A.inv_val,B.inv_val,blocks_one]⟩

theorem join_conj (A B : GL ι R) (X Y : Matrix ι ι R) :
    (join O A B).inv * blocks O X Y * (join O A B).val =
      blocks O (A.inv * X * A.val) (B.inv * Y * B.val) := by
  change blocks O _ _ * blocks O _ _ * blocks O _ _ = _
  rw [blocks_mul,blocks_mul]

omit [Fintype ι] [DecidableEq ι] [Fintype O] in
theorem blocks_on {X Y : Matrix ι ι R} (hx : On P X) (hy : On P Y) :
    On (parts P) (blocks O X Y) := by
  rintro (i|o|i) (j|q|j) h <;> simp only [blocks,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,zero_apply]
  · exact hx _ _ h
  · exact one_apply_ne h
  exact hy _ _ h

omit [Fintype ι] [DecidableEq ι] [Fintype O] in
theorem blocks_diag {X Y : Matrix ι ι R} (hx : ∀ i, X i i = 1) (hy : ∀ i, Y i i = 1) :
    ∀ i, blocks O X Y i i = 1 := by
  rintro (i|o|i)
  · exact hx _
  · exact Matrix.one_apply_eq _
  exact hy _

omit [Fintype ι] [DecidableEq ι] [Fintype O] in
theorem blocks_fit {X Y : Matrix ι ι R} {d e : ι → ℕ}
    (hx : On (grades d) X) (hy : On (grades e) Y)
    (o : Rows ι O → ℕ)
    (hl : ∀ i j, d i < d j → o (left i) < o (left j))
    (hr : ∀ i j, e i < e j → o (right i) < o (right j)) :
    On (grades o) (blocks O X Y) := by
  rintro (i|a|i) (j|b|j) h <;> simp only [blocks,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,zero_apply]
  · exact hx _ _ fun u ↦ h (u.imp (congrArg left) (hl i j))
  · exact one_apply_ne fun he ↦ h (Or.inl (congrArg mid he))
  exact hy _ _ fun u ↦ h (u.imp (congrArg right) (hr i j))

end PairedModel
end BUFM.Reduction

end
end


-- BUFM.LiftCompact
section


/-! # Extending joint eigenvalues by density, and extending off a clopen subgroup -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch
open Filter Matrix Topology
universe u
variable {G L E K : Type u} [TopologicalSpace G] [TopologicalSpace L]
    [TopologicalSpace K] {S : Set G}

theorem extend_subspace [Zero L] (hs : IsClopen S) (a : S → L) (ha : Continuous a) :
    ∃ b : G → L, Continuous b ∧ (∀ x : S, b x = a x) ∧ ∀ x ∉ S, b x = 0 := by
  classical
  let b (x : G) := if h : x ∈ S then a ⟨x,h⟩ else 0
  have h (x : S) : b x = a x := dif_pos x.property
  have e (x : G) (hx : x ∉ S) : b x = 0 := dif_neg hx
  refine ⟨b,continuous_iff_continuousAt.mpr fun x ↦ ?_,h,e⟩
  by_cases hx : x ∈ S
  · have hc : ContinuousOn b S :=
      continuousOn_iff_continuous_restrict.mpr (by rw [show S.restrict b = a from funext h]; exact ha)
    exact hs.isOpen.continuousOn_iff.mp hc hx
  refine (continuousAt_const (y := (0:L))).congr ?_
  filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact (e y hy).symm

theorem extend_values [CompactSpace L] [T2Space K]
    (q : E → L → K) (sep : ∀ x y, (∀ e, q e x = q e y) → x = y)
    (hq : ∀ e, Continuous (q e)) (t : E → G → K) (ht : ∀ e, Continuous (t e))
    (hs : Dense S) (h : ∀ x ∈ S, ∃ y, ∀ e, q e y = t e x) :
    ∃ a : G → L, Continuous a ∧ ∀ x e, q e (a x) = t e x := by
  let u : L → E → K := fun y e ↦ q e y
  let v : G → E → K := fun x e ↦ t e x
  have hu : IsClosedEmbedding u :=
    (show Continuous u from continuous_pi hq).isClosedEmbedding
      (fun _ _ e ↦ sep _ _ (congrFun e))
  have hv : Continuous v := continuous_pi ht
  have he (x : G) : v x ∈ Set.range u := by
    refine closed_induction hs (hu.isClosed_range.preimage hv) ?_ x
    intro g hg
    obtain ⟨y,hy⟩ := h g hg
    exact ⟨y,funext hy⟩
  choose a ha using he
  refine ⟨a,hu.isInducing.continuous_iff.mpr ?_,fun g e ↦ congrFun (ha g) e⟩
  rwa [show u ∘ a = v from funext ha]

end BUFM.Patch

end
end


-- BUFM.FixedOperators
section




/-! # The continuous operator on the fixed hyperspecial lattice -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch
open Filter Matrix Topology
universe u
variable {J G E K O X ι : Type u} [Fintype J] [DecidableEq J]
    [TopologicalSpace G] [CommRing O] [TopologicalSpace O]
    [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {Y : E → Type u} {w : E → O →+* K} {P : ∀ e, Matrix (Y e) J K}
    {x : X → G} {T : X → Matrix J J O}

theorem Decomposition.interpolate [CompactSpace O] (D : Decomposition w P)
    (hw : ∀ e, Continuous (w e)) (t : E → G → K) (ht : ∀ e, Continuous (t e))
    (hx : DenseRange x) (hT : ∀ i e, P e * (w e).mapMatrix (T i) = t e (x i) • P e) :
    ∃ a : G → Matrix J J O, Continuous a ∧ ∀ i, a (x i) = T i := by
  haveI := D.compact hw
  let b (i : X) : D.order := ⟨T i,D.scalar_values (fun e ↦ t e (x i)) (hT i)⟩
  have he (i : X) (e) : D.eig e (b i) = t e (x i) := D.reads e (hT i e)
  have h : ∀ g ∈ Set.range x, ∃ y, ∀ e, D.eig e y = t e g := by
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,he i⟩
  obtain ⟨a,ha,h₁⟩ := extend_values (fun e ↦ D.eig e) D.separates
    (D.continuous_eig hw) t ht hx h
  refine ⟨fun g ↦ (a g).val,continuous_subtype_val.comp ha,fun i ↦ ?_⟩
  exact congrArg Subtype.val (D.separates (a (x i)) (b i)
    fun e ↦ (h₁ (x i) e).trans (he i e).symm)

theorem matrix_lc (a : G → Matrix J J O) (ha : Continuous a)
    (I : Ideal O) (h : IsLocallyConstant (Ideal.Quotient.mk I)) :
    IsLocallyConstant (proj I ∘ a) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
  filter_upwards [eventually_all.mpr fun i : J ↦ eventually_all.mpr fun j : J ↦
    (IsLocallyConstant.iff_eventually_eq _).mp (h.comp_continuous (ha.matrix_elem i j)) g] with z hz
  exact Matrix.ext fun i j ↦ hz i j

omit [DecidableEq J] in
theorem eigen_everywhere [T2Space O] [IsTopologicalRing O] {a : G → Matrix J J O}
    (ha : Continuous a) (s : G → O) (hs : Continuous s) (v : J → O)
    (hx : DenseRange x) (h : ∀ i, a (x i) *ᵥ v = s (x i) • v) :
    ∀ g, a g *ᵥ v = s g • v := by
  refine closed_induction hx (isClosed_eq (ha.matrix_mulVec continuous_const)
    (hs.smul continuous_const)) ?_
  rintro _ ⟨i,rfl⟩
  exact h i

end BUFM.Patch

end
end


-- BUFM.OpenCoefficients
section




/-! # Local constancy in both coefficient filtrations of a compact DVR -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch.Coefficients
open Set IsLocalRing IsDiscreteValuationRing
universe u
variable {O : Type u} [CommRing O] [TopologicalSpace O] [T2Space O]
    [CompactSpace O] [IsTopologicalRing O]

theorem principal_open (a : O) [Finite (O ⧸ Ideal.span {a})] :
    IsLocallyConstant (Ideal.Quotient.mk (Ideal.span {a})) := by
  let I := Ideal.span {a}
  let f := Ideal.Quotient.mk I
  have hc (z : O ⧸ I) : IsClosed (f ⁻¹' {z}) := by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
    have h : f ⁻¹' {f b} = range (fun x ↦ a*x+b) := by
      ext x
      change f x = f b ↔ ∃ y, a*y+b = x
      rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
      exact ⟨fun ⟨c,hc⟩ ↦ ⟨c,by rw [← hc,sub_add_cancel]⟩,
        fun ⟨c,hc⟩ ↦ ⟨c,by rw [← hc,add_sub_cancel_right]⟩⟩
    exact h.symm ▸ (isCompact_range ((continuous_const.mul continuous_id).add continuous_const)).isClosed
  intro s
  apply isClosed_compl_iff.mp
  have he : (f ⁻¹' s)ᶜ = ⋃ z : (sᶜ : Set (O ⧸ I)), f ⁻¹' {z.val} := by
    ext x
    simp only [mem_compl_iff,mem_preimage,mem_iUnion,mem_singleton_iff]
    exact ⟨fun h ↦ ⟨⟨f x,h⟩,rfl⟩,fun ⟨z,h⟩ ↦ h.symm ▸ z.property⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun z ↦ hc z.val

variable [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]

theorem local_mod (n : ℕ) :
    IsLocallyConstant (Ideal.Quotient.mk (maximalIdeal O ^ n)) := by
  obtain ⟨π,hπ⟩ := exists_irreducible O
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow]
  haveI := KernelSize.index_finite (pow_ne_zero n hπ.ne_zero)
  exact principal_open _

theorem rational_mod [CharZero O] (p n : ℕ) [Fact p.Prime] :
    IsLocallyConstant (mk O (p^n)) := by
  have ha : ((p^n : ℕ) : O) ≠ 0 := by
    exact_mod_cast pow_ne_zero n (Fact.out : p.Prime).ne_zero
  haveI := KernelSize.index_finite ha
  exact principal_open _

end BUFM.Patch.Coefficients

end
end


-- Positive.LoweringChain
section


/-! # Iterating the change in lower triangular depth independently of diagonal level -/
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

/-- A chain of lower-depth changes. No Hecke operators on intermediate
spaces are part of the data. -/
inductive Lowering (R : Representatives A I) : {X Y : Type u} → Level A X → Level A Y → Prop
  | one {X Y : Type u} {P : Level A X} {Q : Level A Y} {f : Y → X}
      (compat : P.Compatible Q f) (matchAt : Matched R.positive P Q) : Lowering R P Q
  | join {X Y Z : Type u} [Fintype Y] {P : Level A X} {Q : Level A Y} {S : Level A Z}
      (left : Lowering R P Q) (right : Lowering R Q S) (level : Effective R Q) : Lowering R P S

theorem Lowering.compatible (h : Lowering R P Q) : ∃ f, P.Compatible Q f := by
  induction h with
  | one h _ => exact ⟨_,h⟩
  | join _ _ _ h k =>
    obtain ⟨_,h⟩ := h
    obtain ⟨_,k⟩ := k
    exact ⟨_,h.trans k⟩

theorem Lowering.steps (h : Lowering R P Q) (hp : Formulas R P H) (hq : Formulas R Q H') :
    Steps H H' := by
  classical
  induction h with
  | one h k => exact hp.depth hq h k
  | join _ right eff ih ik =>
    obtain ⟨_,hc⟩ := right.compatible
    obtain ⟨_,hv⟩ := hq.descend hc eff
    exact .trans (Pi.basisFun O _) (ih hp hv) (ik hv hq)

theorem Lowering.along (X : ℕ → Type u) [∀ i, Fintype (X i)] (P : ∀ i, Level A (X i))
    (f : ∀ i, X (i+1) → X i) (n : ℕ)
    (hc : ∀ i, i < n → (P i).Compatible (P (i+1)) (f i))
    (hm : ∀ i, i < n → Matched R.positive (P i) (P (i+1)))
    (he : ∀ i, i ≤ n → Effective R (P i)) : Lowering R (P 0) (P n) := by
  induction n with
  | zero => exact .one (f := fun x ↦ x) (fun _ ↦ rfl) (he 0 le_rfl).positive
  | succ n ih =>
    exact .join (ih (fun i hi ↦ hc i (by omega)) (fun i hi ↦ hm i (by omega))
        (fun i hi ↦ he i (by omega))) (.one (hc n (by omega)) (hm n (by omega))) (he n (by omega))
end Adeles


end BUFM.Control

end
end


-- BUFM.EigenvectorDescent
section



/-! # A single lattice vector for an arbitrary family of prescribed eigenvalues -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Module
universe u
variable {O K F J I : Type u} [CommRing O] [IsDomain O] [Field K] [Field F]
    [Fintype J] {f : O →+* K} {v : J → K} {T : I → Matrix J J O} {s : I → O}

omit [Fintype J] in
theorem detect_vector (F : Type u) [Field F] [Algebra F K] (hv : v ≠ 0) :
    ∃ ℓ : K →ₗ[F] F, ℓ ∘ v ≠ 0 := by
  let b := Basis.ofVectorSpace F K
  by_contra h
  push_neg at h
  apply hv
  funext j
  apply b.repr.injective
  rw [Pi.zero_apply,map_zero]
  exact Finsupp.ext fun i ↦ congrFun (h (b.coord i)) j

omit [IsDomain O] in
theorem fraction_vector [Algebra O F] [IsFractionRing O F] (hf : Function.Injective f)
    (hv : v ≠ 0) (he : ∀ i, (T i).map f *ᵥ v = f (s i) • v) :
    ∃ u : J → F, u ≠ 0 ∧ ∀ i, (T i).map (algebraMap O F) *ᵥ u = algebraMap O F (s i) • u := by
  let b : F →+* K := IsFractionRing.lift hf
  letI := b.toAlgebra
  obtain ⟨ℓ,hℓ⟩ := detect_vector F hv
  have h (x : O) (y : K) : ℓ (f x * y) = algebraMap O F x * ℓ y := by
    have e : f x * y = algebraMap O F x • y := by
      rw [Algebra.smul_def,show algebraMap F K = b from rfl,IsFractionRing.lift_algebraMap hf]
    rw [e,map_smul,smul_eq_mul]
  refine ⟨ℓ ∘ v,hℓ,fun i ↦ funext fun j ↦ ?_⟩
  have a := congrArg ℓ (congrFun (he i) j)
  simp only [mulVec,dotProduct,Matrix.map_apply,Pi.smul_apply,smul_eq_mul,map_sum,h] at a
  exact a

theorem integral_vector (hf : Function.Injective f)
    (hv : v ≠ 0) (he : ∀ i, (T i).map f *ᵥ v = f (s i) • v) :
    ∃ u : J → O, u ≠ 0 ∧ ∀ i, T i *ᵥ u = s i • u := by
  let F := FractionRing O
  let g := algebraMap O F
  have hg : Function.Injective g := IsFractionRing.injective O F
  obtain ⟨w,hw,hw'⟩ := fraction_vector (F := F) hf hv he
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) w
  have hc : ∀ j, ∃ a : O, g a = g d.val * w j := by
    intro j
    rw [← Algebra.smul_def]
    exact hd j
  choose u hu using hc
  refine ⟨u,?_,fun i ↦ funext fun j ↦ hg ?_⟩
  · intro hz
    apply hw
    funext j
    have e := hu j
    rw [hz,Pi.zero_apply,map_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left
      (fun h ↦ nonZeroDivisors.ne_zero d.property (hg (h.trans (map_zero g).symm)))
  have a := congrFun (hw' i) j
  change ((T i).map g *ᵥ w) j = _ at a
  simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,Matrix.map_apply] at a
  simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,hu]
  simp_rw [mul_left_comm _ (g d.val)]
  rw [← Finset.mul_sum,a]

end BUFM.Control

end
end


-- BUFM.FixedSpectrum
section




/-! # The normalized fixed operators at the original level -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch
open Filter Matrix Topology
universe u
variable {J G E K O X ι : Type u} [Fintype J] [DecidableEq J]
    [TopologicalSpace G] [CommRing O] [TopologicalSpace O]
    [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {Y : E → Type u} {w : E → O →+* K} {P : ∀ e, Matrix (Y e) J K}
    {x : X → G} {T : X → Matrix J J O}

variable [Fintype ι] [DecidableEq ι] [Group G] {q : X → ℕ} {u : X → Oˣ}
    {f : O →+* K} {s : G → O} {A : X → ℕ → Matrix J J O}
open Spherical

def normalizedFirst (u : X → Oˣ) (A : X → ℕ → Matrix J J O) (i : X) :=
  (u i).val • A i 1

/-- The unlocalized eigenvalues, the actual parameter on each summand
and the occurrence of the initial eigencharacter at the fixed level. -/
structure FixedSpectrum (ι : Type u) [Fintype ι] [DecidableEq ι]
    (f : O →+* K) (x : X → G) (q : X → ℕ) (u : X → Oˣ)
    (A : X → ℕ → Matrix J J O) (s : G → O) where
  E : Type u
  Y : E → Type u
  P : ∀ e, Matrix (Y e) J K
  dec : Decomposition (fun _ ↦ f) P
  r : E → G →* Matrix ι ι K
  cont : ∀ e i j, Continuous fun g ↦ r e g i j
  b : X → E → ℕ → K
  eigen : ∀ i e, P e * (A i 1).map f = b i e 1 • P e
  satake : ∀ i e, Parameter (q i) (r e (x i)) (b i e) (f (u i).val)
  v : J → K
  ne : v ≠ 0
  initial : ∀ i, (normalizedFirst u A i).map f *ᵥ v = f (s (x i)) • v

namespace FixedSpectrum
variable (B : FixedSpectrum ι f x q u A s)

omit [TopologicalSpace O] [IsTopologicalRing K] [T2Space K] in
theorem trace [Nonempty ι] (i : X) (e : B.E) :
    B.P e * f.mapMatrix (normalizedFirst u A i) = (B.r e (x i)).trace • B.P e := by
  rw [normalizedFirst,RingHom.mapMatrix_apply,Matrix.map_smul' _ _ _ (map_mul f),
    Matrix.mul_smul,B.eigen,smul_smul,(B.satake i e).first ((u i).isUnit.map f).ne_zero]

include B in
theorem interpolate [Nonempty ι] [IsDomain O] [T2Space O] [IsTopologicalRing O] [CompactSpace O]
    (hf : Function.Injective f) (hc : Continuous f) (hx : DenseRange x) (hs : Continuous s) :
    ∃ (a : G → Matrix J J O) (v : J → O), Continuous a ∧ v ≠ 0 ∧
      (∀ i, a (x i) = normalizedFirst u A i) ∧ ∀ g, a g *ᵥ v = s g • v := by
  obtain ⟨a,ha,hT⟩ := B.dec.interpolate (fun _ ↦ hc) (fun e g ↦ (B.r e g).trace)
    (fun e ↦ (show Continuous (B.r e) from continuous_matrix (B.cont e)).matrix_trace)
    hx B.trace
  obtain ⟨v,hv,he⟩ := Control.integral_vector (s := s ∘ x) hf B.ne B.initial
  refine ⟨a,v,ha,hv,hT,eigen_everywhere ha s hs v hx fun i ↦ ?_⟩
  rw [hT]
  exact he i

end FixedSpectrum
end BUFM.Patch

end
end


-- BUFM.FixedColumn
section




/-! # A fixed lattice vector and its scalar extension, in the common bottom basis -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open LinearMap Module Matrix Patch Spherical
universe u
variable {O M E J K X G ι : Type u} [CommRing O] [Field K] [Algebra O K]
    [AddCommGroup M] [Module O M] [Fintype J] [DecidableEq J]
    {c : Module.End O M}
    (B : Basis J O (LinearMap.range c))
    {x : X → G} {q : X → ℕ} {u : X → Oˣ} {A : X → ℕ → Module.End O M}
    {s : G → O} {y : M} {Z : E → Type u}
    {V : ∀ e, LinearMap.range c →ₗ[O] (Z e → K)}
set_option maxHeartbeats 1200000

def rawFixed (B : Basis J O (LinearMap.range c)) (A : X → ℕ → Module.End O M) :=
  fun i k ↦ toMatrix B B (push c (A i k))

omit [DecidableEq J] in
theorem column_ne (hf : Function.Injective (algebraMap O K)) {v : LinearMap.range c}
    (hv : v ≠ 0) : algebraMap O K ∘ B.equivFun v ≠ 0 := by
  intro h
  apply hv
  apply B.equivFun.injective
  rw [map_zero]
  exact funext fun j ↦ hf ((congrFun h j).trans (map_zero (algebraMap O K)).symm)

theorem fixed_column (hf : Function.Injective (algebraMap O K)) (h : c y = y) (hne : y ≠ 0)
    (hy : ∀ i, (u i).val • A i 1 y = s (x i) • y) :
    ∃ v : J → K, v ≠ 0 ∧ ∀ i, (normalizedFirst u (rawFixed B A) i).map (algebraMap O K) *ᵥ v =
      algebraMap O K (s (x i)) • v := by
  let v : LinearMap.range c := ⟨y,y,h⟩
  have hv : v ≠ 0 := fun he ↦ hne (congrArg Subtype.val he)
  refine ⟨_,column_ne B hf hv,fun i ↦ ?_⟩
  have hi : (u i).val • push c (A i 1) v = s (x i) • v := by
    apply Subtype.ext
    change (u i).val • c (A i 1 y) = s (x i) • y
    rw [← map_smul,hy,map_smul,h]
  have ht : normalizedFirst u (rawFixed B A) i *ᵥ B.equivFun v = s (x i) • B.equivFun v := by
    rw [normalizedFirst,rawFixed,Matrix.smul_mulVec_assoc,Basis.equivFun_apply,
      toMatrix_mulVec_repr,← Basis.equivFun_apply,← Basis.equivFun_apply,
      ← map_smul,hi,map_smul]
  funext j
  rw [← RingHom.map_mulVec,ht,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul]
  rfl

omit [Fintype J] [DecidableEq J] in
theorem fixed_split (hn : ∀ e, ∃ x, V e x ≠ 0)
    (hd : ∀ x, (∀ e, V e x = 0) → x = 0) :
    Rows.Split (fun _ ↦ algebraMap O K) (fun e ↦ (V e).toAddMonoidHom) := by
  refine ⟨?_,hn,hd⟩
  intro e t x
  change V e (t • x) = algebraMap O K t • V e x
  rw [map_smul]
  exact funext fun i ↦ Algebra.smul_def _ _

end BUFM.Control

end
end


-- BUFM.BottomSpectrum
section


/-! # Recovering the fixed spectrum from the projected functions and the initial eigenform -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open LinearMap Module Matrix Patch Spherical
universe u
variable {O M E J K X G ι : Type u} [CommRing O] [Field K] [Algebra O K]
    [AddCommGroup M] [Module O M] [Fintype J] [DecidableEq J]
    {c : Module.End O M}
    (B : Basis J O (LinearMap.range c))
    {x : X → G} {q : X → ℕ} {u : X → Oˣ} {A : X → ℕ → Module.End O M}
    {s : G → O} {y : M} {Z : E → Type u}
    {V : ∀ e, LinearMap.range c →ₗ[O] (Z e → K)}
set_option maxHeartbeats 1200000

variable [Group G] [Fintype ι] [DecidableEq ι] [TopologicalSpace G] [TopologicalSpace K]
    {r : E → G →* Matrix ι ι K} {β : X → E → ℕ → K}

theorem bottom_spectrum
    (hf : Function.Injective (algebraMap O K)) (h : c y = y) (hne : y ≠ 0)
    (hy : ∀ i, (u i).val • A i 1 y = s (x i) • y)
    (hn : ∀ e, ∃ x, V e x ≠ 0) (hd : ∀ x, (∀ e, V e x = 0) → x = 0)
    (hc : ∀ e i j, Continuous fun g ↦ r e g i j)
    (he : ∀ i e t, V e (push c (A i 1) t) = β i e 1 • V e t)
    (hs : ∀ i e, Parameter (q i) (r e (x i)) (β i e) (algebraMap O K (u i).val)) :
    Nonempty (FixedSpectrum ι (algebraMap O K) x q u (rawFixed B A) s) := by
  obtain ⟨v,hv,hg⟩ := fixed_column B hf h hne hy
  let hD := fixed_split hn hd
  refine ⟨⟨E,Z,_,hD.decomposition B,r,hc,β,?_,hs,v,hv,hg⟩⟩
  intro i e
  exact Rows.scalar B (hD.weight e) (T := push c (A i 1)) (he i e)

end BUFM.Control

end
end


-- Positive.DominantDifference
section



/-! # Removing one fundamental diagonal from a strictly dominant product -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000




open Matrix
variable {F ι : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {O : Subring F} {N K L : Subgroup (Matrix ι ι F)ˣ}
    {s t : (Matrix ι ι F)ˣ}

namespace Adeles
open TriangularLevel
variable {π : F} {b : ℕ} {D : ι → Set F}

structure Column (π : F) (t : (Matrix ι ι F)ˣ) where
  form : DiagonalForm t
  c : ι → ℕ
  bound : ∀ i, c i ≤ 1
  decrease : ∀ i j, i < j → c j ≤ c i
  read : ∀ i, form.d i = π^(c i)

theorem OrdinaryShape.weak (X : OrdinaryShape O N K π b D) {r : ι → ℕ}
    (P : DiagonalForm s) (hπ : π ∈ O) (hn : π ≠ 0) (he : ∀ i, P.d i = π ^ r i)
    (hd : ∀ i j, i < j → r j ≤ r i) : PositiveAt N K s :=
  ⟨TriangularLevel.positive (l := 0) P hπ hn he hd X.triangular,
   TriangularLevel.step (l := 0) P hπ hn he hd X.triangular X.triangular
     (fun a ↦ (X.level a).mp) (fun a ↦ (X.level a).mpr)⟩

theorem Strict.difference (P : Strict O π s) (T : Column π t)
    (h : ∀ i, 0 < P.r i) (X : OrdinaryShape O N K π b D) : PositiveAt N K (t⁻¹*s) := by
  let Q : DiagonalForm (t⁻¹*s) :=
    ⟨fun i ↦ (T.form.d i)⁻¹ * P.form.d i,
     fun i ↦ mul_ne_zero (inv_ne_zero (T.form.nonzero i)) (P.form.nonzero i),
     by rw [Units.val_mul,T.form.inverse,P.form.read,diagonal_mul_diagonal]⟩
  refine X.weak (r := fun i ↦ P.r i - T.c i) Q P.mem P.nz ?_ ?_
  · intro i
    change (T.form.d i)⁻¹ * P.form.d i = _
    rw [T.read,P.read,mul_comm,← div_eq_mul_inv,ratio P.nz ((T.bound i).trans (h i))]
  intro i j hij
  have hi := T.bound i
  have hj := P.gap i j hij
  dsimp only
  omega

theorem Strict.positiveAt (P : Strict O π s) (X : OrdinaryShape O N K π b D) :
    PositiveAt N K s :=
  X.weak P.form P.mem P.nz P.read fun i j hij ↦ le_trans (Nat.le_succ _) (P.gap i j hij)
end Adeles


end BUFM.Control

end
end
