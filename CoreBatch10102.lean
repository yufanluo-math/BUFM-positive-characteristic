import CoreBatch10083
import CoreBatch10093
import CoreBatch10088
import CoreBatch00425
import CoreBatch00615
import Mathlib.LinearAlgebra.Dual.Lemmas


-- JPanelOrbit
section




set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped Pointwise
variable {I J : Type u} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
  {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
  {E : J → Type u} [∀ i, LinearOrder (E i)] [∀ i, Fintype (E i)]

theorem matrix_sigma (T : PanelTopology P) (d : P.Valuation) (ι : Type u)
    [Fintype ι] [LinearOrder ι] :
    letI := T.top
    SigmaCompactSpace (GL ι P.F) := by
  letI := T.top
  letI := T.ring
  let M := (P.hyp ι : Set (GL ι P.F))
  let f (a : ι → ℤ) := M * {diagPower P a} * M
  have he : (⋃ a, f a) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨k,l,a,rfl⟩ := cartan d g
    exact Set.mem_iUnion.mpr ⟨a,_,⟨_,k.prop,_,Set.mem_singleton _,rfl⟩,_,l.prop,rfl⟩
  exact ⟨he ▸ isSigmaCompact_iUnion_of_isCompact f
    (fun _ ↦ ((T.compact_gl ι).mul isCompact_singleton).mul (T.compact_gl ι))⟩

theorem block_closed (T : PanelTopology P) (b : Blocks ι D) :
    letI := T.top
    IsClosed (b.group P : Set (GL ι P.F)) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  change IsClosed {g : GL ι P.F | ∀ ⦃i j⦄, b.tag j < b.tag i → g.val i j = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

def parabolic_cells (T : PanelTopology P) (d : P.Valuation)
    (b : Blocks ι D) (c : Blocks ι E) :
    letI := T.top
    Mackey.Cells (GL ι P.F) (Equiv.Perm ι) := by
  letI := T.top
  letI := T.ring
  letI := matrix_local_compact T ι
  letI := matrix_sigma T d ι
  apply Mackey.double (b.group P) (c.group P) Cells.weyl
    (block_closed T b) (block_closed T c)
  intro x
  obtain ⟨w,g,h,hg,hh,_,he⟩ := Cells.bruhat x
  exact ⟨w,g,b.upper P hg,h⁻¹,(c.group P).inv_mem (c.upper P hh),he⟩

end BUFM.LLC
end

end


-- JExhaustion
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Set Filter Topology
namespace Mackey
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B U : Subgroup G}

theorem exhaust_compacts [T2Space G] [LocallyCompactSpace G]
    (L : ℕ → Subgroup G) (hc : ∀ n, IsCompact (L n : Set G))
    (hm : Monotone L) (he : ∀ x ∈ U, ∃ n, x ∈ L n)
    (hu : IsClosed (U : Set G)) : LocallyBounded U := by
  letI := hu.locallyCompactSpace
  let A (n : ℕ) := (L n).subgroupOf U
  have he' : (⋃ n, (A n : Set U)) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr (he x.val x.prop)
  have hc' (n) : IsClosed (A n : Set U) :=
    (hc n).isClosed.preimage continuous_subtype_val
  obtain ⟨k,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hc' he'
  have ho : IsOpen (A k : Set U) := Subgroup.isOpen_of_mem_nhds _ (mem_interior_iff_mem_nhds.mp hx)
  intro D hd hD
  have hD' : IsCompact ((Subtype.val : U → G) ⁻¹' D) := by
    apply IsInducing.subtypeVal.isCompact_iff.mpr
    have he : (Subtype.val : U → G) '' ((Subtype.val : U → G) ⁻¹' D) = D := by
      ext g
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      exact fun hg ↦ ⟨⟨g,hD hg⟩,hg,rfl⟩
    exact he.symm ▸ hd
  let E (n : ℕ) : Set U := A (max k n)
  have hi (n) : IsOpen (E n) := Subgroup.isOpen_mono
    (show A k ≤ A (max k n) from fun _ h ↦ hm (le_max_left ..) h) ho
  have hj : Monotone E := fun _ _ h _ hx ↦ hm (max_le_max_left _ h) hx
  obtain ⟨n,hn⟩ := hD'.elim_directed_cover E hi (fun y _ ↦ by
    obtain ⟨m,h⟩ := he y.val y.prop
    exact mem_iUnion.mpr ⟨m,hm (le_max_right ..) h⟩) hj.directed_le
  exact ⟨L (max k n) ⊓ U,inf_le_right,(hc _).inter_right hu,
    fun x hx ↦ ⟨hn (show (⟨x,hD hx⟩ : U) ∈ (Subtype.val : U → G) ⁻¹' D from hx),hD hx⟩⟩

theorem inside_bound (hu : LocallyBounded U) (h : U ≤ B) : LocallyBounded (U.subgroupOf B) := by
  intro D hd hD
  obtain ⟨L,hl,hc,he⟩ := hu _ (hd.image continuous_subtype_val)
    (by rintro _ ⟨x,hx,rfl⟩; exact hD hx)
  refine ⟨L.subgroupOf B,fun x hx ↦ hl hx,?_,fun x hx ↦ he ⟨x,hx,rfl⟩⟩
  apply IsInducing.subtypeVal.isCompact_iff.mpr
  have hm : (Subtype.val : B → G) '' (L.subgroupOf B : Set B) = L := by
    ext g
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    exact fun hg ↦ ⟨⟨g,h (hl hg)⟩,hg,rfl⟩
  exact hm.symm ▸ hc

end Mackey


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open PositiveBG Parabolic
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)

theorem unipotent_closed (T : PanelTopology P) :
    letI := T.top
    IsClosed (b.unipotentPart P : Set (GL ι P.F)) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  change IsClosed {g : GL ι P.F | g ∈ b.unipotentPart P}
  simp only [b.entry_rule,Set.setOf_and,Set.setOf_forall]
  exact IsClosed.inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter
      fun _ ↦ isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const)
    (isClosed_iInter fun i ↦ isClosed_eq (Units.continuous_val.matrix_elem i i) continuous_const)

theorem unipotent_bounded (T : PanelTopology P) (l : Local.Factors P) :
    letI := T.top
    Mackey.LocallyBounded (b.unipotentPart P) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := matrix_local_compact T ι
  let c := chamber T l ι
  apply Mackey.exhaust_compacts c.U c.compact c.mono _ (unipotent_closed b T)
  intro x hx
  obtain ⟨ho,hd⟩ := (b.entry_rule _).mp hx
  exact c.exhaust x (nplus_iff.mpr ⟨fun i j hij ↦ ho _ _ (b.sorted hij.le) hij.ne, hd⟩)

end BUFM.LLC
end

end


-- JAction
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

open Topology Filter

theorem projection_continuous [TopologicalSpace P.F] [IsTopologicalRing P.F] (i : I) :
    Continuous (b.project P i) := by
  have hc : Continuous (fun x : b.group P ↦ (b.project P i x).val) := by
    apply continuous_matrix
    intro a c
    exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem (b.row i a) (b.row i c)
  refine Units.continuous_iff.mpr ⟨hc,?_⟩
  simp only [← map_inv]
  exact hc.comp continuous_inv

theorem tensor_fixed (T : PanelTopology P)
    (hs : letI := T.top; letI := T.ring; ∀ i, LocallyFixed (s i)) :
    letI := T.top
    letI := T.ring
    LocallyFixed (b.tensor L s (b.normalize P d a) μ) := by
  letI := T.top
  letI := T.ring
  intro x
  induction x using PiTensorProduct.induction_on with
  | smul_tprod k x =>
    have hm : ∀ᶠ g in 𝓝 (1:b.group P), ∀ i,
        s i (b.project P i g) (x i) = x i :=
      eventually_all.mpr fun i ↦ ((projection_continuous b i).tendsto 1).eventually
        (by rw [map_one]; exact hs i (x i))
    have hn : ∀ᶠ g in 𝓝 (1:b.group P), b.normalize P d a g = 1 :=
      (b.normalize_open P d a T).mem_nhds (b.normalize P d a).ker.one_mem
    filter_upwards [hm,hn] with g hg he
    rw [map_smul]
    congr 1
    simp only [Blocks.tensor,MonoidHom.coe_mk,OneHom.coe_mk,he,map_one,Units.val_one,
      one_smul,PiTensorProduct.map_tprod,hg]
  | add x y hx hy =>
    filter_upwards [hx,hy] with g hg he
    rw [map_add,hg,he]

abbrev radicalIn (b : Blocks ι D) (P : Panel.Place.{u}) :=
  (b.unipotentPart P).subgroupOf (b.group P)

theorem normal_unipotent : (radicalIn b P).Normal := by
  apply (Subgroup.normal_subgroupOf_iff (b.contained P)).mpr
  intro u g hu hg
  obtain ⟨hu,hs⟩ := (b.mem_unipotentPart _).mp hu
  let v : b.group P := ⟨u,hu⟩
  let l : b.group P := ⟨g,hg⟩
  apply (b.mem_unipotentPart _).mpr
  refine ⟨(l*v*l⁻¹).prop,fun i ↦ ?_⟩
  change b.project P i (l*v*l⁻¹) = 1
  rw [map_mul,map_mul,map_inv,show b.project P i v = 1 from hs i,mul_one,mul_inv_cancel]

theorem block_compact (T : PanelTopology P) (d : P.Valuation) :
    letI := T.top
    Rect.CompactMod (b.group P) := by
  letI := T.top
  refine ⟨P.hyp ι,T.compact_gl ι,fun g ↦ ?_⟩
  obtain ⟨k,l,hg⟩ := Isobaric.Chamber.iwasawa d ι g
  exact ⟨⟨k.val,b.upper P k.prop⟩,l.val,l.prop,hg⟩

end BUFM.LLC
end

end


-- JLetter
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

theorem normalize_insert {i : I} {x : GL (D i) P.F} (h : height d (D i) x = 1) :
    b.normalize P d a (b.insert P i x) = 1 := by
  have he : b.valDet P d (b.insert P i x) = 0 := by
    funext j
    by_cases hj : j=i
    · subst j
      rw [valDet, b.at_insert]
      exact h
    rw [valDet,b.off_insert _ _ _ _ hj,map_one,d.toDiscrete.one]
    rfl
  change Multiplicative.ofAdd (normalizedDegree _ a (b.valDet P d _)) = 1
  rw [he,normalized_zero]
  rfl

def onAxis (v : ∀ i, (L i).space) (i : I) :
    (L i).space →ₗ[K] ⨂[K] k, (L k).space :=
  (PiTensorProduct.tprod K).toLinearMap v i

theorem tensor_insert {i : I} {x : GL (D i) P.F} (h : height d (D i) x = 1)
    (v : ∀ j, (L j).space) (y : (L i).space) :
    b.tensor L s (b.normalize P d a) μ (b.insert P i x) (onAxis L v i y) =
      onAxis L v i (s i x y) := by
  simp only [onAxis,MultilinearMap.toLinearMap_apply,Blocks.tensor,MonoidHom.coe_mk,
    OneHom.coe_mk,normalize_insert b d a h,map_one,Units.val_one,one_smul,
    PiTensorProduct.map_tprod]
  apply congrArg (PiTensorProduct.tprod K)
  funext j
  by_cases he : j=i
  · subst j
    rw [Function.update_self,Function.update_self,b.at_insert]
  rw [Function.update_of_ne he,Function.update_of_ne he,b.off_insert _ _ _ _ he,
    map_one,End.one_apply]

theorem split_blocks (H : Subgroup (b.group P)) {i : I} {S : Set (D i)}
    (hS : ProperSet S) (hc : Factors.Cuspidal P (s i))
    (h : ∀ x ∈ radical S P.F, b.insert P i x ∈ H) :
    Delta (b.tensor L s (b.normalize P d a) μ) H = ⊤ := by
  let t := b.tensor L s (b.normalize P d a) μ
  apply eq_top_iff.mpr
  intro x hx
  clear hx
  induction x using PiTensorProduct.induction_on with
  | smul_tprod k v =>
    have he : Delta (s i) (radical S P.F) ≤ (Delta t H).comap (onAxis L v i) := by
      apply delta_le
      intro g hg z
      change onAxis L v i (s i g z - z) ∈ Delta t H
      rw [map_sub,← tensor_insert b L s d a μ (MonoidHom.mem_ker.mp (height_radical d S hg))]
      exact diff _ (h g hg) _
    have hv : onAxis L v i (v i) ∈ Delta t H :=
      he (show v i ∈ Delta (s i) (radical S P.F) from by rw [cusp_radical hc hS]; trivial)
    rw [onAxis,MultilinearMap.toLinearMap_apply,Function.update_eq_self] at hv
    exact (Delta t H).smul_mem k hv
  | add _ _ h₁ h₂ => exact (Delta t H).add_mem h₁ h₂

end BUFM.LLC
end

end


-- JInside
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

theorem insert_aux {i : I} (x : GL (D i) P.F) (v z : ι)
    (h : (b.insert P i x).val.val v z ≠ (1 : Matrix ι ι P.F) v z) :
    ∃ y t : D i, b.row i y = v ∧ b.row i t = z ∧
      x.val y t ≠ (1 : Matrix (D i) (D i) P.F) y t := by
  have he : b.tag v = b.tag z := by
    by_contra hne
    apply h
    rw [Matrix.one_apply_ne (ne_of_apply_ne _ hne)]
    change blockDiagonal' (fun j ↦ (Pi.mulSingle (f:=fun i ↦ GL (D i) P.F) i x j).val) (b.e v) (b.e z) = 0
    rw [blockDiagonal'_apply]
    exact dif_neg hne
  generalize hi : b.tag z = j
  obtain ⟨y,rfl⟩ := b.exists_row (he.trans hi)
  obtain ⟨t,rfl⟩ := b.exists_row hi
  change (b.project P j (b.insert P i x)).val y t ≠ _ at h
  simp only [Matrix.one_apply,EmbeddingLike.apply_eq_iff_eq] at h
  by_cases hji : j=i
  · subst j
    rw [b.at_insert] at h
    exact ⟨y,t,rfl,rfl,by rw [Matrix.one_apply]; exact h⟩
  rw [b.off_insert _ _ _ _ hji] at h
  exact (h Matrix.one_apply).elim

def sliceSet (i : I) (j : J) : Set (D i) :=
  {x | c.tag (σ (b.row i x)) ≤ j}

theorem insert_conj {i : I} {j : J} {x : GL (D i) P.F}
    (h : x ∈ radical (sliceSet b c σ i j) P.F) :
    Cells.weyl σ * (b.insert P i x).val * (Cells.weyl σ)⁻¹ ∈ c.unipotentPart P := by
  apply (c.entry_rule _).mpr
  constructor
  · intro v z hle hne
    obtain ⟨v,rfl⟩ := σ.surjective v
    obtain ⟨z,rfl⟩ := σ.surjective z
    rw [Cells.weyl_conjugate]
    have hvz : v ≠ z := fun h ↦ hne (congrArg _ h.symm)
    by_contra hh
    obtain ⟨y,t,rfl,rfl,hy⟩ := insert_aux b x v z
      (by rw [Matrix.one_apply_ne hvz]; exact hh)
    apply hy
    apply radical_iff.mp h
    exact or_iff_not_imp_left.mpr fun hy ↦ hle.trans (not_not.mp hy)
  · intro v
    obtain ⟨v,rfl⟩ := σ.surjective v
    rw [Cells.weyl_conjugate]
    by_contra hh
    obtain ⟨y,t,rfl,ht,hy⟩ := insert_aux b x v v
      (by rw [Matrix.one_apply_eq]; exact hh)
    replace ht := (b.row i).injective ht
    subst t
    exact hy (radical_iff.mp h _ _ (or_iff_not_imp_left.mpr fun hy ↦ not_not.mp hy))

end BUFM.LLC
end

end


-- JAlignment
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

/-- Each block of b is carried by σ into a single block of c. -/
def Aligns : Prop :=
  ∀ i : I, ∀ y z : D i, c.tag (σ (b.row i y)) = c.tag (σ (b.row i z))

theorem not_sliced (h : ∀ (i : I) (j : J), ¬ ProperSet (sliceSet b c σ i j)) :
    Aligns b c σ := by
  have hle : ∀ i : I, ∀ y z : D i, c.tag (σ (b.row i y)) ≤ c.tag (σ (b.row i z)) := by
    intro i y z
    by_contra hh
    exact h i _ ⟨⟨z,le_rfl⟩,⟨y,hh⟩⟩
  exact fun i y z ↦ le_antisymm (hle i y z) (hle i z y)

theorem tag_compatible (h : Aligns b c σ) {v z : ι} (hz : b.tag v = b.tag z) :
    c.tag (σ v) = c.tag (σ z) := by
  generalize hi : b.tag z = i
  obtain ⟨y,rfl⟩ := b.exists_row (hz.trans hi)
  obtain ⟨t,rfl⟩ := b.exists_row hi
  exact h i y t

theorem induces [∀ i, Nonempty (D i)] [∀ j, Nonempty (E j)] (h : Aligns b c σ) :
    ∃ f : I → J, Function.Surjective f ∧ ∀ v, c.tag (σ v) = f (b.tag v) := by
  let f (i : I) := c.tag (σ (b.row i (Classical.arbitrary _)))
  have hf : ∀ v, c.tag (σ v) = f (b.tag v) := fun v ↦ tag_compatible b c σ h
    (b.tag_row _ _).symm
  refine ⟨f,fun j ↦ ?_,hf⟩
  obtain ⟨v,hv⟩ := σ.surjective (c.row j (Classical.arbitrary _))
  exact ⟨b.tag v,by rw [← hf,hv,c.tag_row]⟩

theorem unipotent_first (h : Aligns b c σ) (g : b.group P)
    (hu : Cells.weyl σ * g.val * (Cells.weyl σ)⁻¹ ∈ c.unipotentPart P) :
    g.val ∈ b.unipotentPart P := by
  apply (b.entry_rule _).mpr
  obtain ⟨ho,hd⟩ := (c.entry_rule _).mp hu
  constructor
  · intro v z hle hne
    rcases lt_or_eq_of_le hle with hlt|he
    · exact g.prop hlt
    rw [← Cells.weyl_conjugate σ _ v z]
    exact ho _ _ (tag_compatible b c σ h he).le (σ.injective.ne hne)
  intro v
  rw [← Cells.weyl_conjugate σ _ v v]
  exact hd _

end BUFM.LLC
end

end


-- JFirst
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

abbrev rightRadical (P : Panel.Place.{u}) :=
  (radicalIn c P).subgroupOf (cross (b.group P) (c.group P) (Cells.weyl σ))
abbrev twistCross (P : Panel.Place.{u}) :=
  move (b.group P) (c.group P) (Cells.weyl σ)

theorem left_trivial (h : Aligns b c σ.symm) :
    ∀ v ∈ rightRadical b c σ P,
      ((b.tensor L s (b.normalize P d a) μ).comp (twistCross b c σ P)) v = 1 := by
  intro v hv
  have hu : (twistCross b c σ P v).val ∈ b.unipotentPart P := by
    apply unipotent_first b c σ.symm h
    let w : GL ι P.F := Cells.weyl σ
    change w⁻¹ * (w * v.val.val * w⁻¹) * (w⁻¹)⁻¹ ∈ c.unipotentPart P
    rw [← mul_assoc,inv_mul_cancel_left,inv_inv,inv_mul_cancel_right]
    exact hv
  exact tensor_on_radical b L s d a μ ⟨_,hu⟩

theorem inside_cross {x : b.group P}
    (h : Cells.weyl σ.symm * x.val * (Cells.weyl σ.symm)⁻¹ ∈ c.unipotentPart P) :
    x ∈ (rightRadical b c σ P).map (twistCross b c σ P) := by
  let w : GL ι P.F := Cells.weyl σ
  let y : c.group P := ⟨_,c.contained P h⟩
  have he : w * y.val * w⁻¹ = x.val := by
    change w * (w⁻¹*x.val*(w⁻¹)⁻¹) * w⁻¹ = x.val
    rw [← mul_assoc,mul_inv_cancel_left,inv_inv,mul_inv_cancel_right]
  have hy : y ∈ cross (b.group P) (c.group P) (Cells.weyl σ) := by
    change w * y.val * w⁻¹ ∈ b.group P
    rw [he]; exact x.prop
  exact ⟨⟨y,hy⟩,h,Subtype.ext he⟩

theorem aligned_first (hc : ∀ i, Factors.Cuspidal P (s i))
    (h : Delta ((b.tensor L s (b.normalize P d a) μ).comp (twistCross b c σ P))
      (rightRadical b c σ P) ≠ ⊤) : Aligns b c σ.symm := by
  apply not_sliced
  intro i j hS
  apply h
  rw [delta_comp]
  apply split_blocks b L s d a μ _ hS (hc i)
  intro x hx
  exact inside_cross b c σ (insert_conj b c σ.symm hx)

end BUFM.LLC
end

end


-- JNecessary
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

variable [CharZero K] (T : PanelTopology P) (l : Local.Factors P)
  (hs : letI := T.top; letI := T.ring; ∀ i, LocallyFixed (s i))
  (hc : ∀ i, Factors.Cuspidal P (s i))
  {τ : c.group P →* End K V} (hτ : ∀ x ∈ radicalIn c P, τ x = 1)
include l hs hc hτ

theorem cusp_layer :
    letI := T.top
    letI := T.ring
    let t := b.tensor L s (b.normalize P d a) μ
    Member ((translate t).comp (c.group P).subtype) τ →
    ∃ σ : Equiv.Perm ι, Aligns b c σ.symm ∧ Nonempty
      (Member (translate (t.comp (twistCross b c σ P))) τ
      (fun x ↦ Bounded (cross (b.group P) (c.group P) (Cells.weyl σ)) x.val)) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := matrix_local_compact T ι
  letI := normal_unipotent (P:=P) c
  intro t M
  let C := parabolic_cells T d b c
  obtain ⟨σ,⟨m⟩⟩ := C.layer (σ:=t) (ρ:=τ) (block_compact b T d) M
  refine ⟨σ,?_,⟨m⟩⟩
  apply aligned_first b L s d a μ c σ hc
  exact fibre_not_zero (inside_bound (unipotent_bounded c T l) (c.contained P))
    (move_fixed _ _ (tensor_fixed b L s d a μ T hs))
    (cross_closed (block_closed T b) _ _) hτ m

#print axioms cusp_layer

end BUFM.LLC
end

end


-- JLevi
section




set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

def clipping (P : Panel.Place.{u}) : c.group P →* c.group P :=
  (c.put P).comp {
    toFun := fun g i ↦ c.project P i g
    map_one' := funext fun i ↦ map_one _
    map_mul' := fun g h ↦ funext fun i ↦ map_mul _ _ _
  }

theorem clipping_corner (g : c.group P) (i : J) :
    c.project P i (clipping c P g) = c.project P i g := c.project_put P (fun j ↦ c.project P j g) i

theorem clipping_val (g : c.group P) {x y : ι} :
    (clipping c P g).val.val x y = if c.tag x = c.tag y then g.val.val x y else 0 := by
  by_cases he : c.tag x = c.tag y
  · rw [if_pos he]
    generalize hi : c.tag y = j
    obtain ⟨v,rfl⟩ := c.exists_row (he.trans hi)
    obtain ⟨z,rfl⟩ := c.exists_row hi
    exact congrArg (fun w : GL (E j) P.F ↦ w.val v z) (clipping_corner c g j)
  rw [if_neg he]
  change blockDiagonal' (fun j ↦ (c.project P j g).val) (c.e x) (c.e y) = 0
  rw [blockDiagonal'_apply]
  exact dif_neg he

theorem clipping_preserves (g : c.group P)
    (hg : g ∈ cross (b.group P) (c.group P) (Cells.weyl σ)) :
    clipping c P g ∈ cross (b.group P) (c.group P) (Cells.weyl σ) := by
  let w : GL ι P.F := Cells.weyl σ
  change w*g.val*w⁻¹ ∈ b.group P at hg
  change w*(clipping c P g).val*w⁻¹ ∈ b.group P
  intro x y h
  obtain ⟨x,rfl⟩ := σ.surjective x
  obtain ⟨y,rfl⟩ := σ.surjective y
  have he := hg h
  unfold w at he ⊢
  rw [Cells.weyl_conjugate] at he ⊢
  rw [clipping_val,he,ite_self]

def clippingProj (P : Panel.Place.{u}) [TopologicalSpace P.F] [IsTopologicalRing P.F] :
    Projection (cross (b.group P) (c.group P) (Cells.weyl σ)) (radicalIn c P) where
  p := clipping c P
  cont := (c.put_cont P).comp (continuous_pi fun i ↦ projection_continuous c i)
  mem := clipping_preserves b c σ
  kern g := by
    constructor
    · intro hg
      have hh : (fun i ↦ c.project P i g) = 1 := funext (fun i ↦
        c.identity_blocks (P:=P) ⟨g.val,hg⟩ i)
      change c.put P (fun i ↦ c.project P i g) = _
      rw [hh,map_one]
    intro hg
    apply (c.mem_unipotentPart (P:=P) _).mpr
    refine ⟨g.prop,fun i ↦ ?_⟩
    change c.project P i g = 1
    rw [← clipping_corner c g i,hg,map_one]
  idem g := congrArg (c.put P) (funext (clipping_corner c g))

theorem clipping_conjugate (j : J) (g : c.group P) :
    ∃ k : GL (E j) P.F, ∀ a : GL (E j) P.F,
      g*c.insert P j (k⁻¹*a*k)*(c.insert P j a*g)⁻¹ ∈ radicalIn c P := by
  refine ⟨c.project P j g,fun a ↦ ?_⟩
  let u := g*c.insert P j ((c.project P j g)⁻¹*a*c.project P j g)*(c.insert P j a*g)⁻¹
  apply (c.mem_unipotentPart (P:=P) _).mpr
  refine ⟨u.prop,fun i ↦ ?_⟩
  change c.project P i u = 1
  unfold u
  rw [map_mul,map_inv,map_mul (c.project P i),map_mul (c.project P i)]
  by_cases hi : i=j
  · subst i
    rw [c.at_insert,c.at_insert]
    group
  rw [c.off_insert _ _ _ _ hi,c.off_insert _ _ _ _ hi,mul_one,one_mul,mul_inv_cancel]

end BUFM.LLC
end

end


-- JSlot
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet.Factors Filter Topology
section
variable {K G H V : Type u} [Field K] [Group G] [Group H] [AddCommGroup V] [Module K V]
  [TopologicalSpace G] [TopologicalSpace H] {U : Subgroup G} {f : G →* H}

theorem Elliptic.map (hU : Elliptic U) (hf : Continuous f) : Elliptic (U.map f) := by
  intro F hF
  choose x hx he using fun y : F ↦ show ∃ x ∈ U, f x = y.val from hF _ y.prop
  obtain ⟨L,hL,hc,hh⟩ := hU (Finset.univ.image x)
    (by rintro _ ha; obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ha; exact hx y)
  refine ⟨L.map f,Subgroup.map_mono hL,hc.image hf,fun g hg ↦ ?_⟩
  let y : F := ⟨g,hg⟩
  exact ⟨x y,hh _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ y,rfl⟩),he y⟩

theorem fixed_comp {r : H →* End K V} (hr : LocallyFixed r) (hf : Continuous f) :
    LocallyFixed (r.comp f) := by
  intro x
  exact (hf.tendsto 1).eventually (by rw [map_one]; exact hr x)

end

open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

variable [∀ j, Nonempty (E j)] [CharZero K] {W : Type u} [AddCommGroup W] [Module K W]
  (e : K ≃+* ℂ) (T : PanelTopology P) (l : Local.Factors P)
  {τ : c.group P →* End K V} (hτ : letI := T.top; letI := T.ring; LocallyFixed τ)
  (hu : ∀ x ∈ radicalIn c P, τ x = 1)
  (hd : ∀ j : J, ∀ S : Set (E j), ProperSet S →
    Delta (τ.comp (c.insert P j)) (radical S P.F) = ⊤)
include e l hτ hu hd

include d in
theorem aligned_second {r : b.group P →* End K W}
    (hr : ∀ g ∈ radicalIn b P, r g = 1) :
    letI := T.top
    letI := T.ring
    let t := r.comp (twistCross b c σ P)
    Member (translate t) τ
      (fun x ↦ Bounded (cross (b.group P) (c.group P) (Cells.weyl σ)) x.val) →
    Aligns c b σ := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := normal_unipotent (P:=P) c
  intro t M
  apply not_sliced
  intro j i hS
  have hU := inside_bound (unipotent_bounded c T l) (c.contained P)
  let f := c.insert P j
  have hf : Continuous f := c.insert_cont P j
  obtain ⟨x,hx,hn,h⟩ := shifting M f e T d
    (fixed_comp (induction_fixed t) hf) (fixed_comp hτ hf) (hd j)
    (member_vanish (loc_elliptic hU) (induction_fixed t) hu M)
    (clipping_conjugate c j) hS
  let R := (radical (sliceSet c b σ j i) P.F).map f
  have hb : R ≤ cross (b.group P) (c.group P) (Cells.weyl σ) := by
    rintro _ ⟨y,hy,rfl⟩
    exact b.contained P (insert_conj c b σ hy)
  have ht : ∀ y (hy : y ∈ R), t ⟨y,hb hy⟩ = 1 := by
    rintro _ ⟨y,hy,rfl⟩
    apply hr
    exact insert_conj c b σ hy
  exact hn (second_forbidden hU ((elliptic_radical T d _).map hf)
    (clippingProj b c σ P) hb ht M.prop hx h)

#print axioms aligned_second

end BUFM.LLC
end

end


-- JReorder
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

structure Reorders where
  perm : J ≃ I
  basis : ∀ j, E j ≃ D (perm j)
  row : ∀ j x, b.row (perm j) (basis j x) = σ (c.row j x)

theorem reordered [∀ j, Nonempty (E j)] [∀ i, Nonempty (D i)]
    (hl : Aligns b c σ.symm) (hr : Aligns c b σ) : Nonempty (Reorders b c σ) := by
  obtain ⟨f,_,hf⟩ := induces c b σ hr
  obtain ⟨g,_,hg⟩ := induces b c σ.symm hl
  have hgf (j : J) : g (f j) = j := by
    have he := hg (σ (c.row j (Classical.arbitrary _)))
    simpa only [hf,σ.symm_apply_apply,c.tag_row] using he.symm
  have hfg (i : I) : f (g i) = i := by
    have he := hf (σ.symm (b.row i (Classical.arbitrary _)))
    simpa only [hg,σ.apply_symm_apply,b.tag_row] using he.symm
  let e : J ≃ I := ⟨f,g,hgf,hfg⟩
  have h (j : J) (x : E j) : ∃ y : D (f j), b.row (f j) y = σ (c.row j x) :=
    b.exists_row (by rw [hf,c.tag_row])
  choose a ha using h
  have hb (j : J) : Function.Bijective (a j) := by
    constructor
    · intro x y hxy
      apply (c.row j).injective
      apply σ.injective
      rw [← ha,← ha,hxy]
    intro y
    obtain ⟨x,hx⟩ := c.exists_row (a:=σ.symm (b.row (f j) y)) (i:=j)
      (by rw [hg,b.tag_row,hgf])
    exact ⟨x,(b.row _).injective (by rw [ha,hx,σ.apply_symm_apply])⟩
  exact ⟨e,fun j ↦ Equiv.ofBijective (a j) (hb j),ha⟩

theorem reordered_layer [∀ j, Nonempty (E j)] [∀ i, Nonempty (D i)] [CharZero K]
    (e : K ≃+* ℂ) (T : PanelTopology P) (l : Local.Factors P)
    (hs : letI := T.top; letI := T.ring; ∀ i, LocallyFixed (s i))
    (hc : ∀ i, Factors.Cuspidal P (s i))
    {τ : c.group P →* End K V} (hτ : letI := T.top; letI := T.ring; LocallyFixed τ)
    (hu : ∀ x ∈ radicalIn c P, τ x = 1)
    (hd : ∀ j : J, ∀ S : Set (E j), ProperSet S →
      Delta (τ.comp (c.insert P j)) (radical S P.F) = ⊤) :
    letI := T.top
    letI := T.ring
    let t := b.tensor L s (b.normalize P d a) μ
    Member ((translate t).comp (c.group P).subtype) τ →
    ∃ σ : Equiv.Perm ι, Nonempty (Reorders b c σ) ∧ Nonempty
      (Member (translate (t.comp (twistCross b c σ P))) τ
      (fun x ↦ Bounded (cross (b.group P) (c.group P) (Cells.weyl σ)) x.val)) := by
  letI := T.top
  letI := T.ring
  intro t M
  obtain ⟨σ,hl,⟨m⟩⟩ := cusp_layer b L s d a μ c T l hs hc hu M
  have ht : ∀ u ∈ radicalIn b P, t u = 1 := fun u hu ↦
    tensor_on_radical b L s d a μ ⟨u.val,hu⟩
  have hr := aligned_second b d c σ e T l hτ hu hd ht m
  exact ⟨σ,reordered b c σ hl hr,⟨m⟩⟩

#print axioms reordered_layer

end BUFM.LLC
end

end


-- VBound
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]

def Small (B : Submodule K V) : Prop :=
  ∀ x y : V, ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y ∈ B

theorem Small.mono {B C : Submodule K V} (h : Small B) (hle : B ≤ C) : Small C := by
  intro x y
  obtain ⟨a,b,hn,he⟩ := h x y
  exact ⟨a,b,hn,hle he⟩

open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

open Jacquet.Factors
variable {U L R : Subgroup G}

variable [CharZero K] [T2Space G] {x : smoothVectors t}

theorem bounded_zero (hU : LocallyBounded (⊤:Subgroup G))
    (ht : LocallyFixed t) (hB : IsClosed (B : Set G))
    (hL : IsCompact (L : Set G))
    (hb : ∀ g, x.val g ≠ 0 → ∃ b ∈ B, ∃ l ∈ L, g = b*l)
    (hf : ∀ l ∈ L, x.val l = x.val 1) (hx : x.val 1 ∈ Delta t ⊤) :
    x ∈ Delta (translate t) ⊤ := by
  obtain ⟨F,_,hF⟩ := finite_differences hx
  obtain ⟨M,hM,hc,hm⟩ := hU _ (hL.union (F.finite_toSet.isCompact.image continuous_subtype_val))
    (fun _ _ ↦ trivial)
  apply delta_mono _ hM
  apply pointwise_zero ht hB hc x
  have he (l) (hl : l ∈ L) : x.val l ∈ Delta t (slice B M l) := by
    have hl' : l ∈ M := hm (.inl hl)
    rw [hf l hl]
    apply hF
    intro b hh
    exact slice_iff.mpr (M.mul_mem (M.mul_mem (M.inv_mem hl') (hm (.inr ⟨b,hh,rfl⟩))) hl')
  exact fun g _ ↦ slice_all x hb he g

theorem confined_fixed (hL : IsCompact (L : Set G)) (x : smoothVectors t)
    (hb : ∀ g, x.val g ≠ 0 → ∃ b ∈ B, ∃ l ∈ L, g = b*l) :
    ∃ y : smoothVectors t, y-x ∈ Delta (translate t) ⊤ ∧
      (∀ l ∈ L, y.val l = y.val 1) ∧ (∀ g, y.val g ≠ 0 → ∃ b ∈ B, ∃ l ∈ L, g = b*l) := by
  obtain ⟨y,hy,hf,hs⟩ := projected hL x
  refine ⟨y,delta_mono _ le_top hy,?_,fun g hg ↦ ?_⟩
  · intro l hl
    have h : y.val (1*l) = y.val 1 :=
      congrArg (fun z : smoothVectors t ↦ z.val 1) (hf _ hl)
    rwa [one_mul] at h
  obtain ⟨l,hl,he⟩ := hs g hg
  obtain ⟨b,hb,k,hk,h⟩ := hb _ he
  exact ⟨_,hb,_,L.mul_mem hk (L.inv_mem hl),by rw [← mul_assoc,← h,mul_inv_cancel_right]⟩

theorem bounded_pair (hU : LocallyBounded (⊤:Subgroup G))
    (ht : LocallyFixed t) (hB : IsClosed (B : Set G)) (h : Small (Delta t ⊤))
    {x y : smoothVectors t} (hx : Bounded B x.val) (hy : Bounded B y.val) :
    ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y ∈ Delta (translate t) ⊤ := by
  obtain ⟨D,hD,hd⟩ := hx
  obtain ⟨E,hE,he⟩ := hy
  obtain ⟨L,_,hL,hl⟩ := hU _ (hD.union hE) (fun _ _ ↦ trivial)
  obtain ⟨p,hp,hp',hp''⟩ := confined_fixed hL x (fun g hg ↦ by
    obtain ⟨b,hb,k,hk,h⟩ := hd _ hg
    exact ⟨b,hb,k,hl (.inl hk),h⟩)
  obtain ⟨q,hq,hq',hq''⟩ := confined_fixed hL y (fun g hg ↦ by
    obtain ⟨b,hb,k,hk,h⟩ := he _ hg
    exact ⟨b,hb,k,hl (.inr hk),h⟩)
  obtain ⟨a,b,hn,hz⟩ := h (p.val 1) (q.val 1)
  let z := a • p + b • q
  have hh : z ∈ Delta (translate t) ⊤ := by
    apply bounded_zero hU ht hB hL _ _ hz
    · intro g hg
      by_cases ha : p.val g = 0
      · apply hq''
        intro hq
        apply hg
        change a • p.val g + b • q.val g = 0
        rw [ha,hq,smul_zero,smul_zero,zero_add]
      exact hp'' g ha
    intro l hl
    change a • p.val l + b • q.val l = a • p.val 1 + b • q.val 1
    rw [hp' l hl,hq' l hl]
  let S := Delta (translate t) ⊤
  have hs := S.sub_mem hh (S.add_mem (S.smul_mem a hp) (S.smul_mem b hq))
  refine ⟨a,b,hn,?_⟩
  have h' : z - (a • (p-x) + b • (q-y)) = a • x + b • y := by
    unfold z
    rw [smul_sub,smul_sub]
    abel
  exact h' ▸ hs

end Mackey
end BUFM.LLC
end

end


-- VTwist
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open Jacquet Jacquet.Factors Filter Topology
namespace Twisted
variable {K V W G : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {r : G →* End K V} {s : G →* End K W} 
    {χ : G →* Kˣ} {A : Submodule K V}

abbrev twist (r : G →* End K V) (χ : G →* Kˣ) := normalize r (MonoidHom.id G) χ

def rel (r : G →* End K V) (χ : G →* Kˣ) : Submodule K V := Delta (twist r χ) ⊤

theorem generator (r : G →* End K V) (χ : G →* Kˣ) (g : G) (x : V) :
    r g x - (χ g).val • x ∈ rel r χ := by
  have h := (rel r χ).smul_mem (χ g).val (diff (twist r χ)
    (show g ∈ (⊤:Subgroup G) from trivial) x)
  change (χ g).val • ((χ g)⁻¹.val • r g x - x) ∈ _ at h
  rwa [smul_sub,smul_smul,Units.mul_inv,one_smul] at h

theorem le (h : ∀ g x, r g x - (χ g).val • x ∈ A) : rel r χ ≤ A := by
  refine delta_le (fun g _ x ↦ ?_)
  change (χ g)⁻¹.val • r g x - x ∈ _
  have he := A.smul_mem (χ g)⁻¹.val (h g x)
  rwa [smul_sub,smul_smul,Units.inv_mul,one_smul] at he

theorem dual_iff {p : Dual K V} : rel r χ ≤ LinearMap.ker p ↔
    ∀ g x, p (r g x) = (χ g).val * p x := by
  constructor
  · intro h g x
    have hh := LinearMap.mem_ker.mp (h (generator r χ g x))
    rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hh
  intro h
  apply le
  intro g x
  rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,h,sub_self]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem fixed (hr : LocallyFixed r) (hχ : ∀ᶠ g in 𝓝 (1:G), χ g = 1) :
    LocallyFixed (twist r χ) := by
  intro x
  filter_upwards [hr x,hχ] with g hg hh
  change (χ g)⁻¹.val • r g x = x
  rw [hh,inv_one,Units.val_one,hg,one_smul]

theorem stable (hr : Factors.Stable r A) (χ : G →* Kˣ) : Factors.Stable (twist r χ) A :=
  fun g x hx ↦ A.smul_mem (χ g)⁻¹.val (hr g x hx)

theorem transport [CharZero K] (hG : Elliptic (⊤:Subgroup G))
    (hs : LocallyFixed s) (hχ : ∀ᶠ g in 𝓝 (1:G), χ g = 1)
    {p : V →ₗ[K] W} (he : ∀ g x, p (r g x) = s g (p x)) (ha : Factors.Stable r A)
    {x : V} (hx : x ∈ A) (hp : p x ∈ rel s χ) :
    x ∈ (A ⊓ LinearMap.ker p) ⊔ rel r χ := by
  let R := (twist r χ)
  let S := (twist s χ)
  have hl (g) (x) : p (R g x) = S g (p x) := by
    change p ((χ g)⁻¹.val • r g x) = (χ g)⁻¹.val • s g (p x)
    rw [map_smul,he]
  have hd : DeltaIn S ⊤ (A.map p) ≤ (A ⊓ rel r χ).map p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨R g y - y,⟨A.sub_mem (stable ha χ g y hy) hy,diff R hg y⟩,by rw [map_sub,hl]⟩
  obtain ⟨y,hy,he⟩ := hd (hG.exact (fixed hs hχ) ⟨x,hx,rfl⟩ hp)
  exact Submodule.mem_sup.mpr ⟨x-y,⟨A.sub_mem hx hy.1,by change p (x-y)=0; rw [map_sub,he,sub_self]⟩,
    y,hy.2,sub_add_cancel _ _⟩

end Twisted
end BUFM.LLC
end

end


-- VSmall
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] {B : Submodule K V}

namespace Small

theorem from_generator {x : V} (h : ∀ y, ∃ a : K, y - a • x ∈ B) : Small B := by
  intro y z
  obtain ⟨a,ha⟩ := h y
  obtain ⟨b,hb⟩ := h z
  by_cases he : a = 0
  · refine ⟨1,0,.inl one_ne_zero,?_⟩
    rw [one_smul,zero_smul,add_zero]
    simpa [he] using ha
  refine ⟨-b,a,.inr he,?_⟩
  have hh := B.sub_mem (B.smul_mem a hb) (B.smul_mem b ha)
  rw [smul_sub,smul_sub,smul_comm a b,sub_sub_sub_cancel_right] at hh
  rwa [neg_smul,add_comm,← sub_eq_add_neg]

theorem generator (h : Small B) : ∃ x : V, ∀ y, ∃ a : K, y - a • x ∈ B := by
  by_cases ht : B = ⊤
  · exact ⟨0,fun y ↦ ⟨0,by rw [ht]; trivial⟩⟩
  obtain ⟨x,_,hx⟩ := SetLike.exists_of_lt (show B < ⊤ from lt_of_le_of_ne le_top ht)
  refine ⟨x,fun y ↦ ?_⟩
  obtain ⟨a,b,hn,he⟩ := h x y
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_smul,add_zero] at he
    exact hx ((B.smul_mem_iff (hn.resolve_right (not_not.mpr rfl))).mp he)
  refine ⟨-(b⁻¹*a),?_⟩
  have hh := B.smul_mem b⁻¹ he
  rw [smul_add,inv_smul_smul₀ hb,smul_smul] at hh
  rwa [neg_smul,sub_neg_eq_add,add_comm]

theorem separate {x : V} (hx : x ∉ B) :
    ∃ f : Dual K V, f x ≠ 0 ∧ B ≤ LinearMap.ker f := by
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hx (Module.Free.of_divisionRing _ _)
  refine ⟨f,hf,fun y hy ↦ ?_⟩
  have hh : f y ∈ B.map f := ⟨_,hy,rfl⟩
  rw [hf'] at hh
  exact (Submodule.mem_bot _).mp hh

theorem from_dual (h : ∀ f g : Dual K V, B ≤ LinearMap.ker f → B ≤ LinearMap.ker g →
    g ≠ 0 → ∃ a : K, f = a • g) : Small B := by
  by_cases ht : B = ⊤
  · exact fun x y ↦ ⟨1,0,.inl one_ne_zero,by rw [ht]; trivial⟩
  obtain ⟨x,_,hx⟩ := SetLike.exists_of_lt (show B < ⊤ from lt_of_le_of_ne le_top ht)
  obtain ⟨g,hg,hg'⟩ := separate hx
  apply from_generator (x:=x)
  intro y
  refine ⟨g y / g x,?_⟩
  by_contra he
  obtain ⟨f,hf,hf'⟩ := separate he
  obtain ⟨a,rfl⟩ := h f g hf' hg' (fun h ↦ hg (by rw [h]; rfl))
  apply hf
  rw [LinearMap.smul_apply,map_sub,map_smul,smul_eq_mul (g y / g x),div_mul_cancel₀ _ hg,sub_self,smul_zero]

end Small
end BUFM.LLC
end

end


-- VUntwist
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

open Jacquet.Factors
variable {U L R : Subgroup G}

open Twisted
variable {χ : G →* Kˣ} (hχ : ∀ᶠ x in 𝓝 (1:G), χ x = 1)

def shifted (t : B →* End K V) (χ : G →* Kˣ) :=
  twist t (χ.comp B.subtype)

include hχ

theorem shifted_fixed (ht : LocallyFixed t) : LocallyFixed (shifted t χ) :=
  Twisted.fixed ht ((continuous_subtype_val.tendsto (1:B)).eventually hχ)

def untwist (t : B →* End K V) (hχ : ∀ᶠ x in 𝓝 (1:G), χ x = 1) :
    smoothVectors t ≃ₗ[K] smoothVectors (shifted t χ) where
  toFun f := ⟨fun x ↦ (χ x)⁻¹.val • f.val x,by
    constructor
    · intro b g
      change (χ (b.val*g))⁻¹.val • f.val (b.val*g) =
        (χ b.val)⁻¹.val • t b ((χ g)⁻¹.val • f.val g)
      rw [map_mul χ,mul_inv_rev,Units.val_mul,f.prop.1,map_smul,smul_smul,_root_.mul_comm]
    · filter_upwards [f.prop.2,hχ] with a ha hh
      intro g
      rw [map_mul χ,hh,mul_one,ha]⟩
  invFun f := ⟨fun x ↦ (χ x).val • f.val x,by
    constructor
    · intro b g
      change (χ (b.val*g)).val • f.val (b.val*g) = t b ((χ g).val • f.val g)
      rw [map_mul χ,Units.val_mul,f.prop.1,map_smul]
      change ((χ b.val).val * (χ g).val) • ((χ b.val)⁻¹.val • t b (f.val g)) = _
      rw [smul_smul,mul_right_comm,Units.mul_inv,one_mul]
    · filter_upwards [f.prop.2,hχ] with a ha hh
      intro g
      rw [map_mul χ,hh,mul_one,ha]⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    change (χ g).val • ((χ g)⁻¹.val • f.val g) = _
    rw [smul_smul,Units.mul_inv,one_smul]
  right_inv f := by
    apply Subtype.ext
    funext g
    change (χ g)⁻¹.val • ((χ g).val • f.val g) = _
    rw [smul_smul,Units.inv_mul,one_smul]
  map_add' x y := by
    apply Subtype.ext
    funext g
    exact smul_add _ _ _
  map_smul' a x := by
    apply Subtype.ext
    funext g
    exact smul_comm (χ g)⁻¹.val a (x.val g)

theorem untwist_law (g : G) (x : smoothVectors t) :
    untwist t hχ (twist (translate t) χ g x) =
      translate (shifted t χ) g (untwist t hχ x) := by
  apply Subtype.ext
  funext u
  change (χ u)⁻¹.val • ((χ g)⁻¹.val • x.val (u*g)) = (χ (u*g))⁻¹.val • x.val (u*g)
  rw [map_mul χ,mul_inv_rev,Units.val_mul,smul_smul,mul_comm]

theorem untwist_rel {x : smoothVectors t}
    (hx : untwist t hχ x ∈ Delta (translate (shifted t χ)) ⊤) :
    x ∈ rel (translate t) χ := by
  have h : Delta (translate (shifted t χ)) ⊤ ≤
      (rel (translate t) χ).comap (untwist t hχ).symm.toLinearMap := by
    refine delta_le (fun g _ y ↦ ?_)
    obtain ⟨z,rfl⟩ := (untwist t hχ).surjective y
    change (untwist t hχ).symm (translate (shifted t χ) g (untwist t hχ z) - untwist t hχ z) ∈ rel (translate t) χ
    rw [← untwist_law hχ,map_sub,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    exact diff _ (show g ∈ (⊤:Subgroup G) from trivial) z
  have hm := h hx
  change (untwist t hχ).symm (untwist t hχ x) ∈ rel (translate t) χ at hm
  rwa [LinearEquiv.symm_apply_apply] at hm

theorem untwist_bounded {x : smoothVectors t} (hx : Bounded B x.val) :
    Bounded B (untwist t hχ x).val := by
  obtain ⟨S,hS,hs⟩ := hx
  exact ⟨S,hS,fun g hg ↦ hs g (fun he ↦ hg (show (χ g)⁻¹.val • x.val g = 0 by rw [he,smul_zero]))⟩

variable [T2Space G] [CharZero K]
theorem twisted_pair (hU : LocallyBounded (⊤:Subgroup G))
    (ht : LocallyFixed t) (hB : IsClosed (B : Set G))
    (h : Small (rel t (χ.comp B.subtype)))
    {x y : smoothVectors t} (hx : Bounded B x.val) (hy : Bounded B y.val) :
    ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y ∈ rel (translate t) χ := by
  obtain ⟨a,b,hn,he⟩ := bounded_pair hU (shifted_fixed hχ ht) hB h
    (untwist_bounded hχ hx) (untwist_bounded hχ hy)
  exact ⟨a,b,hn,untwist_rel hχ (by rw [map_add,map_smul,map_smul]; exact he)⟩

theorem twisted_zero (hU : LocallyBounded (⊤:Subgroup G))
    (ht : LocallyFixed t) (hB : IsClosed (B : Set G))
    (h : rel t (χ.comp B.subtype) = ⊤)
    {x : smoothVectors t} (hx : Bounded B x.val) :
    x ∈ rel (translate t) χ := by
  apply untwist_rel hχ
  apply blocked hU (shifted_fixed hχ ht) hB _ _ (untwist_bounded hχ hx)
  rw [Subgroup.top_subgroupOf]
  exact h

end Mackey
end BUFM.LLC
end

end


-- VCells
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 770000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

open Jacquet.Factors
variable {U L R : Subgroup G}

variable [CharZero K] [T2Space G]
namespace Cells
open Twisted
variable (C : Cells G I) {R : Set G} {i : I} {σ : C.B →* End K V}
    {χ : C.N →* Kˣ}

abbrev localRel (σ : C.B →* End K V) (χ : C.N →* Kˣ) (i : I) :=
  rel (σ.comp (move C.B C.N (C.w i))) (χ.comp (cross C.B C.N (C.w i)).subtype)

abbrev globalRel (σ : C.B →* End K V) (χ : C.N →* Kˣ) :=
  rel ((translate σ).comp C.N.subtype) χ

variable (hU : LocallyBounded (⊤:Subgroup C.N))
    (hχ : ∀ᶠ x in 𝓝 (1:C.N), χ x = 1)
    (hB : Rect.CompactMod C.B) (ht : LocallyFixed σ)
    (hr : IsClosed R) (hs : C.stable R) (h : C.boundedAt R i)
    (hi : C.orbit i ⊆ R)

include hU hχ hs in
theorem lift_rel {x : smoothVectors σ}
    (hx : x ∈ away σ (R \ C.orbit i))
    (hp : restrictAt C.N (C.w i) σ x ∈ rel (translate (σ.comp (move C.B C.N (C.w i)))) χ) :
    x ∈ away σ R ⊔ C.globalRel σ χ := by
  have he := Twisted.transport (loc_elliptic hU) (induction_fixed _) hχ
    (r:=(translate σ).comp C.N.subtype) (A:=away σ (R \ C.orbit i))
    (p:=restrictAt C.N (C.w i) σ) (fun g y ↦ restrict_action (C.w i) σ g y)
    (C.stable_away (C.remove hs i)) hx hp
  suffices away σ (R \ C.orbit i) ⊓ LinearMap.ker (restrictAt C.N (C.w i) σ) ≤ away σ R from
    (sup_le_sup_right this (C.globalRel σ χ) : _ ≤ away σ R ⊔ C.globalRel σ χ) he
  intro y hy
  apply away_iff.mpr
  intro g hg
  by_cases hg' : g ∈ C.orbit i
  · exact restrict_zero _ _ y hy.2 _ hg'
  exact away_iff.mp hy.1 _ ⟨hg,hg'⟩

include hU hχ hB ht hr hs h hi
theorem lift_zero (hz : C.localRel σ χ i = ⊤) :
    away σ (R \ C.orbit i) ≤ away σ R ⊔ C.globalRel σ χ := by
  intro x hx
  exact C.lift_rel (σ:=σ) (i:=i) hU hχ hs hx (twisted_zero hχ hU
    (move_fixed C.N (C.w i) ht) (cross_closed C.closed C.N (C.w i)) hz (C.bounded hB hr hs h x hx hi))

theorem lift_small (hz : Small (C.localRel σ χ i))
    (hspan : away σ (R \ C.orbit i) ⊔ C.globalRel σ χ = ⊤) :
    Small (away σ R ⊔ C.globalRel σ χ) := by
  intro x y
  obtain ⟨x,hx,p,hp,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ away σ (R \ C.orbit i) ⊔ C.globalRel σ χ by rw [hspan]; trivial)
  obtain ⟨y,hy,q,hq,rfl⟩ := Submodule.mem_sup.mp
    (show y ∈ away σ (R \ C.orbit i) ⊔ C.globalRel σ χ by rw [hspan]; trivial)
  obtain ⟨a,b,hn,he⟩ := twisted_pair hχ hU (move_fixed C.N (C.w i) ht) (cross_closed C.closed C.N (C.w i)) hz
    (C.bounded hB hr hs h x hx hi) (C.bounded hB hr hs h y hy hi)
  let A := away σ (R \ C.orbit i)
  let D := C.globalRel σ χ
  have hh := C.lift_rel (σ:=σ) (i:=i) hU hχ hs (A.add_mem (A.smul_mem a hx) (A.smul_mem b hy))
    (by rw [map_add,map_smul,map_smul]; exact he)
  refine ⟨a,b,hn,?_⟩
  rw [smul_add,smul_add,add_add_add_comm]
  exact Submodule.add_mem _ hh (Submodule.mem_sup_right (D.add_mem (D.smul_mem _ hp) (D.smul_mem _ hq)))

end Cells

end Mackey
end BUFM.LLC
end

end
