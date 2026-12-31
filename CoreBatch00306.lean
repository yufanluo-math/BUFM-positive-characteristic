import CoreBatch00280
import Mathlib.Topology.Algebra.RestrictedProduct
import CoreBatch00293
import CoreBatch00281
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import CoreBatch00113
import BUFM.DepthCriteria
import BUFM.SeriesGeometry


-- Positive.RestrictedBundle
section



/-! # The restricted product and its reference compact open -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

structure Bundle (I : Type u) where
  G : I → Type u
  [group : ∀ i, Group (G i)]
  [top : ∀ i, TopologicalSpace (G i)]
  [sep : ∀ i, T2Space (G i)]
  [nonarch : ∀ i, NonarchimedeanGroup (G i)]
  K : ∀ i, Subgroup (G i)
  op : ∀ i, IsOpen (K i : Set (G i))
  cp : ∀ i, IsCompact (K i : Set (G i))

attribute [instance] Bundle.group Bundle.top Bundle.sep Bundle.nonarch

namespace Bundle
variable {I : Type u} (P : Bundle I)

abbrev H := RestrictedProduct P.G (fun i ↦ (P.K i : Set (P.G i))) cofinite

instance tg : IsTopologicalGroup P.H := by
  letI : Fact (∀ i, IsOpen (P.K i : Set (P.G i))) := ⟨P.op⟩
  exact RestrictedProduct.isTopologicalGroup P.G (B:=P.K)

def ev (i : I) : P.H →* P.G i := evalMonoidHom P.G (B:=P.K) i

theorem ev_cont (i : I) : Continuous (P.ev i) :=
  (continuous_apply i).comp RestrictedProduct.continuous_coe

@[ext] theorem eq {x y : P.H} (h : ∀ i, P.ev i x = P.ev i y) : x = y :=
  RestrictedProduct.ext _ _ h

def base : Subgroup P.H where
  carrier := {x | ∀ i, P.ev i x ∈ P.K i}
  one_mem' i := by rw [map_one]; exact (P.K i).one_mem
  mul_mem' ha hb i := by rw [map_mul]; exact (P.K i).mul_mem (ha i) (hb i)
  inv_mem' ha i := by rw [map_inv]; exact (P.K i).inv_mem (ha i)

theorem base_open : IsOpen (P.base : Set P.H) := isOpen_forall_mem P.op

abbrev into : (∀ i, P.K i) → P.H :=
  structureMap P.G (fun i ↦ (P.K i : Set (P.G i))) cofinite

theorem base_eq : (P.base : Set P.H) = Set.range P.into :=
  (range_structureMap P.G (fun i ↦ (P.K i : Set (P.G i)))).symm

theorem into_open : IsOpenEmbedding P.into := isOpenEmbedding_structureMap P.op

theorem base_compact : IsCompact (P.base : Set P.H) := by
  letI : ∀ i, CompactSpace (P.K i) := fun i ↦ isCompact_iff_compactSpace.mp (P.cp i)
  rw [P.base_eq]
  exact isCompact_range P.into_open.continuous

@[simp] theorem ev_into (i : I) (x : ∀ i, P.K i) : P.ev i (P.into x) = x i := rfl

@[simp] theorem into_one : P.into 1 = 1 := by
  apply P.eq
  intro i
  rw [map_one]
  rfl

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.RestrictedNeighborhoods
section


/-! # Basic open subgroups and finite control away from the distinguished places -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

theorem box {U : Set P.H} (hU : U ∈ 𝓝 1) :
    ∃ (s : Finset I) (V : ∀ i, OpenSubgroup (P.G i)),
      ∀ g ∈ P.base, (∀ i ∈ s, P.ev i g ∈ V i) → g ∈ U := by
  have hm : P.into ⁻¹' U ∈ 𝓝 1 :=
    (P.into_open.continuous.tendsto 1) (show U ∈ 𝓝 (P.into 1) by rwa [P.into_one])
  rw [nhds_pi,Filter.mem_pi'] at hm
  obtain ⟨s,t,ht,hs⟩ := hm
  have ho (i : I) : Subtype.val '' t i ∈ 𝓝 (1 : P.G i) :=
    (P.op i).isOpenEmbedding_subtypeVal.image_mem_nhds.mpr (ht i)
  choose V hV using fun i ↦ NonarchimedeanGroup.is_nonarchimedean _ (ho i)
  refine ⟨s,V,fun g hg he ↦ ?_⟩
  rw [← SetLike.mem_coe,P.base_eq] at hg
  obtain ⟨x,rfl⟩ := hg
  refine hs (show x ∈ (s : Set I).pi t from fun i hi ↦ ?_)
  obtain ⟨z,hz,h⟩ := hV i (he i hi)
  rwa [← show z = x i from Subtype.ext h]

def cut (s : Finset I) (V : ∀ i, OpenSubgroup (P.G i)) : Subgroup P.H where
  carrier := {g | g ∈ P.base ∧ ∀ i ∈ s, P.ev i g ∈ V i}
  one_mem' := ⟨P.base.one_mem,fun i _ ↦ by rw [map_one]; exact (V i).one_mem⟩
  mul_mem' ha hb := ⟨P.base.mul_mem ha.1 hb.1,fun i hi ↦ by
    rw [map_mul]; exact (V i).mul_mem (ha.2 i hi) (hb.2 i hi)⟩
  inv_mem' ha := ⟨P.base.inv_mem ha.1,fun i hi ↦ by
    rw [map_inv]; exact (V i).inv_mem (ha.2 i hi)⟩

theorem cut_open (s : Finset I) (V : ∀ i, OpenSubgroup (P.G i)) :
    IsOpen (P.cut s V : Set P.H) := by
  have hi := isOpen_set_pi (π:=P.G) (s:=fun i ↦ (V i : Set (P.G i)))
    s.finite_toSet (fun i _ ↦ (V i).isOpen)
  exact P.base_open.inter (hi.preimage (continuous_pi (fun i ↦ P.ev_cont i)))

instance nonarchH : NonarchimedeanGroup P.H where
  is_nonarchimedean U hU := by
    obtain ⟨s,V,h⟩ := P.box hU
    exact ⟨⟨P.cut s V,P.cut_open s V⟩,fun g hg ↦ h g hg.1 hg.2⟩

theorem finitely_many (U : Subgroup P.H) (ho : IsOpen (U : Set P.H)) :
    ∃ s : Finset I, ∀ g ∈ P.base, (∀ i ∈ s, P.ev i g = 1) → g ∈ U := by
  obtain ⟨s,V,h⟩ := P.box (ho.mem_nhds U.one_mem)
  exact ⟨s,fun g hg he ↦ h g hg fun i hi ↦ by rw [he i hi]; exact (V i).one_mem⟩

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.PlacesInBundle
section


/-! # Inserting a finite family of places into a restricted product -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

variable {V : Type u} [Finite V] (a : V ↪ I)

open Classical in
def pasted (g : ∀ v, P.G (a v)) (i : I) : P.G i :=
  if h : i ∈ Set.range a then (h.choose_spec ▸ g h.choose) else 1

omit [Finite V] in
theorem pasted_at (g : ∀ v, P.G (a v)) (v : V) : P.pasted a g (a v) = g v := by
  let h : a v ∈ Set.range a := ⟨v,rfl⟩
  rw [pasted,dif_pos h]
  have aux (w : V) (e : a w = a v) : (e ▸ g w : P.G (a v)) = g v := by
    obtain rfl := a.injective e
    rfl
  exact aux h.choose h.choose_spec

omit [Finite V] in
theorem pasted_off (g : ∀ v, P.G (a v)) (i : I) (hi : i ∉ Set.range a) :
    P.pasted a g i = 1 := dif_neg hi

def lift (g : ∀ v, P.G (a v)) : P.H :=
  ⟨P.pasted a g,by
    filter_upwards [(Set.finite_range a).eventually_cofinite_nmem] with i hi
    change P.pasted a g i ∈ P.K i
    rw [P.pasted_off a g i hi]
    exact (P.K i).one_mem⟩

@[simp] theorem lift_at (g : ∀ v, P.G (a v)) (v : V) :
    P.ev (a v) (P.lift a g) = g v := P.pasted_at a g v

theorem lift_off (g : ∀ v, P.G (a v)) (i : I) (hi : i ∉ Set.range a) :
    P.ev i (P.lift a g) = 1 := P.pasted_off a g i hi

def put : (∀ v, P.G (a v)) →* P.H where
  toFun := P.lift a
  map_one' := by
    apply P.eq
    intro i
    rw [map_one]
    by_cases hi : i ∈ Set.range a
    · obtain ⟨v,rfl⟩ := hi
      exact P.lift_at a 1 v
    exact P.lift_off a 1 i hi
  map_mul' x y := by
    apply P.eq
    intro i
    rw [map_mul]
    by_cases hi : i ∈ Set.range a
    · obtain ⟨v,rfl⟩ := hi
      rw [P.lift_at,P.lift_at,P.lift_at]
      rfl
    rw [P.lift_off a _ i hi,P.lift_off a _ i hi,P.lift_off a _ i hi,mul_one]

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.FiniteBundleMaps
section


/-! # Continuity of homomorphisms supported on finitely many places -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

variable {V : Type u} [Finite V] (a : V ↪ I)

theorem continuous_finite {X : Type u} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    (f : X →* P.H) (hc : ∀ i, Continuous ((P.ev i).comp f))
    {t : Set I} (ht : t.Finite) (hf : ∀ g i, i ∉ t → P.ev i (f g) = 1) :
    Continuous f := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt,map_one]
  intro U hU
  obtain ⟨s,D,h⟩ := P.box hU
  have ha : ∀ᶠ x in 𝓝 (1 : X), ∀ i ∈ t, P.ev i (f x) ∈ P.K i :=
    (eventually_all_finite ht).mpr fun i _ ↦
      (hc i).continuousAt.eventually ((P.op i).eventually_mem (by
        rw [map_one]; exact (P.K i).one_mem))
  have hb : ∀ᶠ x in 𝓝 (1 : X), ∀ i ∈ (↑s : Set I), P.ev i (f x) ∈ D i :=
    (eventually_all_finite s.finite_toSet).mpr fun i _ ↦
      (hc i).continuousAt.eventually ((D i).isOpen.eventually_mem (by
        rw [map_one]; exact (D i).one_mem))
  change ∀ᶠ x in 𝓝 (1 : X), f x ∈ U
  filter_upwards [ha,hb] with x hx hy
  refine h (f x) (fun i ↦ ?_) hy
  by_cases hi : i ∈ t
  · exact hx i hi
  rw [hf x i hi]
  exact (P.K i).one_mem

@[simp] theorem put_at (g : ∀ v, P.G (a v)) (v : V) :
    P.ev (a v) (P.put a g) = g v := P.lift_at a g v

theorem put_off (g : ∀ v, P.G (a v)) (i : I) (hi : i ∉ Set.range a) :
    P.ev i (P.put a g) = 1 := P.lift_off a g i hi

theorem put_cont : Continuous (P.put a) := by
  refine P.continuous_finite _ (fun i ↦ ?_) (Set.finite_range a) (P.put_off a)
  by_cases hi : i ∈ Set.range a
  · obtain ⟨v,rfl⟩ := hi
    exact (continuous_apply v).congr (fun g ↦ (P.put_at a g v).symm)
  exact (continuous_const (y:=(1 : P.G i))).congr (fun g ↦ (P.put_off a g i hi).symm)

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.BlockSelector
section


/-! # Projection and reinsertion of a finite block in given local coordinates -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

variable {V : Type u} [Finite V] (a : V ↪ I)

variable {L : V → Type u} [∀ v, Group (L v)] (e : ∀ v, P.G (a v) ≃* L v)

def block : Selector P.H (∀ v, L v) where
  inl := (P.put a).comp (Pi.monoidHom fun v ↦
    (e v).symm.toMonoidHom.comp (Pi.evalMonoidHom L v))
  out := Pi.monoidHom fun v ↦ (e v).toMonoidHom.comp (P.ev (a v))
  left x := by
    funext v
    change e v (P.ev (a v) (P.put a (fun w ↦ (e w).symm (x w)))) = x v
    rw [P.put_at,MulEquiv.apply_symm_apply]
  apart x y hy := by
    change _ * _ = _ * _
    apply P.eq
    intro i
    rw [map_mul,map_mul]
    change P.ev i (P.put a (fun w ↦ (e w).symm (x w))) * _ =
      _ * P.ev i (P.put a (fun w ↦ (e w).symm (x w)))
    by_cases hi : i ∈ Set.range a
    · obtain ⟨v,rfl⟩ := hi
      have hv : P.ev (a v) y = 1 := (e v).injective (by rw [map_one]; exact congrFun hy v)
      rw [hv,one_mul,mul_one]
    rw [P.put_off a _ i hi,one_mul,mul_one]

theorem out_at (x : P.H) (v : V) :
    (P.block a e).out x v = e v (P.ev (a v) x) := rfl

theorem inl_at (x : ∀ v, L v) (v : V) :
    P.ev (a v) ((P.block a e).inl x) = (e v).symm (x v) :=
  P.put_at a _ v

theorem inl_off (x : ∀ v, L v) (i : I) (hi : i ∉ Set.range a) :
    P.ev i ((P.block a e).inl x) = 1 := P.put_off a _ i hi

theorem block_kernel (x : P.H) :
    (P.block a e).out x = 1 ↔ ∀ v, P.ev (a v) x = 1 := by
  constructor
  · intro h v
    exact (e v).injective (by rw [map_one]; exact congrFun h v)
  intro h
  funext v
  rw [P.out_at,h,map_one]
  rfl

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.BlockIsolation
section


/-! # Levels and independence for disjoint finite sets of places -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

variable {V : Type u} [Finite V] (a : V ↪ I)

variable {L : V → Type u} [∀ v, Group (L v)] (e : ∀ v, P.G (a v) ≃* L v)

theorem isolates (D : ∀ v, Subgroup (L v)) (h : ∀ v x,
    e v x ∈ D v ↔ x ∈ P.K (a v)) :
    (P.block a e).Isolates P.base (Subgroup.pi Set.univ D) where
  enter x hx := by
    intro i
    by_cases hi : i ∈ Set.range a
    · obtain ⟨v,rfl⟩ := hi
      rw [P.inl_at,← h,MulEquiv.apply_symm_apply]
      exact (Subgroup.mem_pi _).mp hx v trivial
    rw [P.inl_off a e _ i hi]
    exact (P.K i).one_mem
  exit x hx := (Subgroup.mem_pi _).mpr fun v _ ↦ (h v _).mpr (hx (a v))

theorem independent {W : Type u} [Finite W] {M : W → Type u} [∀ w, Group (M w)]
    (b : W ↪ I) (d : ∀ w, P.G (b w) ≃* M w)
    (h : ∀ v w, a v ≠ b w) (x : ∀ w, M w) :
    (P.block a e).out ((P.block b d).inl x) = 1 := by
  rw [P.block_kernel]
  intro v
  exact P.inl_off b d _ _ fun ⟨w,hw⟩ ↦ h v w hw.symm

theorem inl_cont [∀ v, TopologicalSpace (L v)] (h : ∀ v, Continuous (e v).symm) :
    Continuous (P.block a e).inl :=
  (P.put_cont a).comp (continuous_pi fun v ↦ (h v).comp (continuous_apply v))

theorem out_cont [∀ v, TopologicalSpace (L v)] (h : ∀ v, Continuous (e v)) :
    Continuous (P.block a e).out :=
  continuous_pi fun v ↦ (h v).comp (P.ev_cont (a v))

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.OnePlaceSelector
section


/-! # One-place factors and their action outside a given block -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

def point (i : I) : PUnit.{u+1} ↪ I :=
  ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩

def insertOne (i : I) : P.G i →* P.H := (P.put (point i)).comp
  (Pi.monoidHom (fun _ ↦ MonoidHom.id (P.G i)))

@[simp] theorem same (i : I) (x : P.G i) : P.ev i (P.insertOne i x) = x :=
  P.put_at (point i) (fun _ ↦ x) PUnit.unit

theorem diff {i k : I} (h : k ≠ i) (x : P.G i) :
    P.ev k (P.insertOne i x) = 1 :=
  P.put_off (point i) (fun _ ↦ x) k fun ⟨_,e⟩ ↦ h e.symm

def single (i : I) : Selector P.H (P.G i) where
  inl := P.insertOne i
  out := P.ev i
  left := P.same i
  apart x y hy := by
    change _ * _ = _ * _
    apply P.eq
    intro k
    rw [map_mul,map_mul]
    by_cases h : k = i
    · subst k
      rw [hy,mul_one,one_mul]
    rw [P.diff h,mul_one,one_mul]

theorem insertOne_cont (i : I) : Continuous (P.insertOne i) :=
  (P.put_cont (point i)).comp (continuous_pi fun _ ↦ continuous_id)

theorem single_base (i : I) : (P.single i).Isolates P.base (P.K i) where
  enter x hx := by
    intro k
    change P.ev k (P.insertOne i x) ∈ P.K k
    by_cases h : k = i
    · subst k
      rwa [P.same]
    rw [P.diff h]
    exact (P.K k).one_mem
  exit x hx := hx i

variable {V : Type u} [Finite V] (a : V ↪ I)

variable {L : V → Type u} [∀ v, Group (L v)] (e : ∀ v, P.G (a v) ≃* L v)

theorem other_kernel {i : I} (hi : i ∉ Set.range a) (x : P.G i) :
    (P.block a e).out (P.insertOne i x) = 1 :=
  (P.block_kernel a e _).mpr fun v ↦ P.diff (fun h ↦ hi ⟨v,h⟩) x

theorem other_level {i : I} (hi : i ∉ Set.range a) :
    (P.single i).Isolates (P.base ⊓ (P.block a e).out.ker) (P.K i) :=
  ⟨fun x hx ↦ ⟨(P.single_base i).enter x hx,P.other_kernel a e hi x⟩,
    fun x hx ↦ (P.single_base i).exit x hx.1⟩

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.UniformQuotient
section





/-! # The common quotient of the restricted product and its local actions -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

structure Uniform where
  Γ : Subgroup P.H
  [disc : DiscreteTopology Γ]
  [cocompact : CompactSpace (P.H ⧸ Γ)]
  separates : ∀ i g, g ∈ Γ → P.ev i g = 1 → g = 1

attribute [instance] Uniform.disc Uniform.cocompact

namespace Uniform
variable {P} (D : P.Uniform)

abbrev points := P.H ⧸ D.Γ

def model : CompactPoints D.points where
  H := P.H
  Γ := D.Γ
  point := Equiv.refl _

def action {G : Type u} [Group G] (f : Selector P.H G) : MulAction G D.points :=
  letI := D.model.act
  MulAction.compHom D.points (show G →* D.model.H from f.inl)

def part {G : Type u} [Group G] (f : Selector P.H G) :
    @CompactPoints.Part _ D.model G _ (D.action f) :=
  letI := D.action f
  ⟨f.inl,f.out,f.left,f.apart,fun _ _ ↦ rfl⟩

abbrev primaryLevel := @cosets D.points (↥P.base) _ (by
  letI := D.model.act
  exact (inferInstance : MulAction (↥(show Subgroup D.model.H from P.base)) D.points))

theorem at_base : D.model.At D.primaryLevel P.base :=
  CompactPoints.At.from_cosets (T:=D.model) _ P.base_open P.base_compact

variable {V : Type u} [Finite V] (a : V ↪ I)

variable {L : V → Type u} [∀ v, Group (L v)] (e : ∀ v, P.G (a v) ≃* L v)

theorem faithful (v : V) (g : P.H) (hg : g ∈ D.Γ) (h : (P.block a e).out g v = 1) :
    g = 1 := D.separates _ _ hg ((e v).injective (by rw [map_one]; exact h))

theorem faithful_block (hn : Nonempty V) (g : P.H) (hg : g ∈ D.Γ)
    (h : (P.block a e).out g = 1) : g = 1 :=
  D.faithful a e hn.some g hg (congrFun h _)

end Uniform

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.BundleAway
section


/-! # The full family of factors away from a distinguished block -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

namespace Uniform
variable {P} (D : P.Uniform)

variable {V : Type u} [Finite V] (a : V ↪ I)

variable {L : V → Type u} [∀ v, Group (L v)] (e : ∀ v, P.G (a v) ≃* L v)

variable {W : Type u} (b : W ↪ I)
    (hd : ∀ w, b w ∉ Set.range a)
    (hc : ∀ i, i ∈ Set.range a ∨ i ∈ Set.range b)

include hd hc in
def away : CompactPoints.ProductAway (T:=D.model) (P.base ⊓ (P.block a e).out.ker) W where
  localGroup w := P.G (b w)
  proj w := P.single (b w)
  cont w := (P.insertOne_cont (b w)).comp (P.ev_cont (b w))
  level w := P.K (b w)
  factors w := P.other_level a e (hd w)
  apart i k h g := P.diff (fun h' ↦ h (b.injective h')) g
  basis U ho := by
    obtain ⟨s,h⟩ := P.finitely_many U ho
    refine ⟨s.preimage b b.injective.injOn,fun g hg ht ↦ h g hg.1 (fun i hi ↦ ?_)⟩
    rcases hc i with ⟨v,rfl⟩|⟨w,rfl⟩
    · exact (P.block_kernel a e _).mp hg.2 v
    exact ht w (Finset.mem_preimage.mpr hi)

end Uniform

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.BundleCoordinates
section


/-! # A local factor in a second group of coordinates -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

variable {L : Type u} [Group L] {i : I} (r : P.G i ≃* L)

def atOne : Selector P.H L where
  inl := (P.insertOne i).comp r.symm.toMonoidHom
  out := r.toMonoidHom.comp (P.ev i)
  left x := by
    change r (P.ev i (P.insertOne i (r.symm x))) = x
    rw [P.same,MulEquiv.apply_symm_apply]
  apart x y h := (P.single i).apart _ _ (r.injective (by
    rw [map_one]
    exact h))

theorem atOne_applied : Continuous (P.atOne r).applied := by
  have h : ⇑(P.atOne r).applied = (P.insertOne i) ∘ (P.ev i) := by
    funext x
    change P.insertOne i (r.symm (r (P.ev i x))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  rw [h]
  exact (P.insertOne_cont i).comp (P.ev_cont i)

theorem atOne_isolate {D : Subgroup L} (h : ∀ x, r x ∈ D ↔ x ∈ P.K i) :
    (P.atOne r).Isolates P.base D where
  enter x hx := (P.single_base i).enter _ ((h (r.symm x)).mp (by simpa using hx))
  exit x hx := (h _).mpr (hx i)

variable {V : Type u} [Finite V] (a : V ↪ I)
    {M : V → Type u} [∀ v, Group (M v)] (e : ∀ v, P.G (a v) ≃* M v)

theorem atOne_apart (hi : i ∉ Set.range a) (x : L) :
    (P.block a e).out ((P.atOne r).inl x) = 1 :=
  P.other_kernel a e hi (r.symm x)

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.ContinuousChangeOfFactors
section


/-! # Changing the reference lattice at finitely many factors -/
noncomputable section
namespace BUFM.Control.Adeles.Bundle
open Filter Topology RestrictedProduct
universe u
set_option maxHeartbeats 1400000

variable {I : Type u} {P Q : Bundle I}

structure Transition (P Q : Bundle I) where
  e : ∀ i, P.G i ≃ₜ* Q.G i
  good : ∀ᶠ i in cofinite, ∀ g, e i g ∈ Q.K i ↔ g ∈ P.K i

namespace Transition

variable (d : Transition P Q)

def inv : Transition Q P where
  e i := (d.e i).symm
  good := by
    filter_upwards [d.good] with i hi g
    simpa using (hi ((d.e i).symm g)).symm

def act : P.H →* Q.H where
  toFun x := ⟨fun i ↦ d.e i (P.ev i x), by
    filter_upwards [d.good, x.property] with i hi hx using (hi _).mpr hx⟩
  map_one' := Q.eq fun i ↦ show d.e i (P.ev i 1) = Q.ev i 1 by simp
  map_mul' x y := Q.eq fun i ↦ show d.e i (P.ev i (x*y)) = d.e i (P.ev i x) *
    d.e i (P.ev i y) by simp

theorem act_continuous : Continuous d.act := by
  refine continuous_dom.mpr fun S hS ↦ ?_
  let A : Set I := {i | ∀ g, d.e i g ∈ Q.K i ↔ g ∈ P.K i}
  have hT : cofinite ≤ 𝓟 (S ∩ A) :=
    le_principal_iff.mpr (inter_mem (le_principal_iff.mp hS) d.good)
  let f : RestrictedProduct P.G (fun i ↦ (P.K i : Set (P.G i))) (𝓟 S) →
      RestrictedProduct Q.G (fun i ↦ (Q.K i : Set (Q.G i))) (𝓟 (S ∩ A)) :=
    fun x ↦ ⟨fun i ↦ d.e i (x i), eventually_principal.mpr fun i hi ↦
      (hi.2 _).mpr (eventually_principal.mp x.property i hi.1)⟩
  have cf : Continuous f := continuous_rng_of_principal.mpr <| continuous_pi fun i ↦
    (d.e i).continuous.comp ((continuous_apply i).comp RestrictedProduct.continuous_coe)
  exact (continuous_inclusion hT).comp cf

def change : P.H ≃ₜ* Q.H where
  toFun := d.act
  invFun := d.inv.act
  left_inv _ := P.eq fun i ↦ (d.e i).symm_apply_apply _
  right_inv _ := Q.eq fun i ↦ (d.e i).apply_symm_apply _
  map_mul' := map_mul d.act
  continuous_toFun := d.act_continuous
  continuous_invFun := d.inv.act_continuous

theorem at_change (x : P.H) (i : I) :
    Q.ev i (d.change x) = d.e i (P.ev i x) := rfl

end Transition
end BUFM.Control.Adeles.Bundle

end
end


-- Positive.TheFiniteSumOfTranslatesOfACompactSphericalTest
section







/-! # The coset formula for the normalized convolution on fixed vectors -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control.Adeles.SphericalHecke
open scoped Classical
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G] {L : Subgroup G}
    {f : G → ℂ}
set_option maxHeartbeats 1800000
/-- We normalize the measure of the compact open subgroup to be one. -/
structure Test (L : Subgroup G) where
  value : G → ℂ
  compact : IsCompact (Function.support value)
  left : ∀ g : G, ∀ a : L, value (a.val * g) = value g
  right : ∀ g : G, ∀ a : L, value (g * a.val) = value g

namespace Test
variable (h : Test L)

theorem finite (ho : IsOpen (L : Set G)) :
    (Function.support (fun q : G ⧸ L ↦ h.value q.out)).Finite := by
  haveI := L.discreteTopology ho
  have hs := (h.compact.image (QuotientGroup.continuous_mk (N := L))).finite_of_discrete
  exact hs.subset fun q hq ↦ ⟨q.out,hq,Quotient.out_eq q⟩

def coefficients (ho : IsOpen (L : Set G)) : (G ⧸ L) →₀ ℂ :=
  Finsupp.ofSupportFinite _ (h.finite ho)

def evaluation (ho : IsOpen (L : Set G)) : G →₀ ℂ :=
  (h.coefficients ho).embDomain ⟨Quotient.out,fun _ _ e ↦
    (Quotient.out_eq _).symm.trans ((congrArg Quotient.mk'' e).trans (Quotient.out_eq _))⟩
end Test
end BUFM.Control.Adeles.SphericalHecke
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Control.Adeles.SphericalHecke
open scoped Classical
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G] {L : Subgroup G}
    {f : G → ℂ}
set_option maxHeartbeats 1800000
namespace Test
variable (h : Test L)
    {V : Type v} [AddCommGroup V] [Module (ULift.{w} ℂ) V]
    (r : G →* Module.End (ULift.{w} ℂ) V) (x : V)

def act : V :=
   ∑ᶠ q : G ⧸ L, (ULift.up (h.value q.out) : ULift.{w} ℂ) • r q.out x

theorem act_eq (ho : IsOpen (L : Set G)) :
    (h.evaluation ho).sum (fun g c ↦ (ULift.up c : ULift.{w} ℂ) • r g x) =
      h.act r x := by
  rw [evaluation,Finsupp.sum_embDomain,act]
  let s := (h.coefficients ho).support
  rw [finsum_eq_sum_of_support_subset _ (s := s)]
  · rfl
  intro q hq
  apply Finsupp.mem_support_iff.mpr
  intro he
  change h.value q.out = 0 at he
  apply hq
  simp only [he,show (ULift.up (0 : ℂ) : ULift.{w} ℂ) = 0 from rfl,zero_smul]

omit [ContinuousMul G] in
theorem coset_term (hx : ∀ k : L, r k.val x = x) {a b : G}
    (he : (a : G ⧸ L) = b) :
    (ULift.up (h.value a) : ULift.{w} ℂ) • r a x =
      (ULift.up (h.value b) : ULift.{w} ℂ) • r b x := by
  let k : L := ⟨a⁻¹ * b,QuotientGroup.eq.mp he⟩
  have hk : b = a * k.val := (mul_inv_cancel_left a b).symm
  rw [hk,h.right a k,map_mul,Module.End.mul_apply,hx k]
end Test
end BUFM.Control.Adeles.SphericalHecke

end
end


-- Extended755.E086
section



/-! # A compact test sends fixed vectors to fixed vectors -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control.Adeles.SphericalHecke
open scoped Classical
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G] {L : Subgroup G}
    {f : G → ℂ}
set_option maxHeartbeats 1800000
namespace Test
variable (h : Test L)
    {V : Type v} [AddCommGroup V] [Module (ULift.{w} ℂ) V]
    (r : G →* Module.End (ULift.{w} ℂ) V) (x : V)


omit [ContinuousMul G] in
/-- The coset evaluation of a bi-invariant test is again fixed. -/
theorem act_fixed (hx : ∀ k : L, r k.val x = x) (k : L) :
    r k.val (h.act r x) = h.act r x := by
  let w := fun q : G ⧸ L ↦ (ULift.up (h.value q.out) : ULift.{w} ℂ) • r q.out x
  let e : Equiv.Perm (G ⧸ L) := MulAction.toPerm k.val
  have hi : Function.Injective (r k.val) := by
    apply Function.LeftInverse.injective (g:=r k.val⁻¹)
    intro y
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  have he (q : G ⧸ L) : r k.val (w q) = w (e q) := by
    have hq : (↑(k.val * q.out) : G ⧸ L) = ↑(e q).out := by
      change k.val • (↑q.out : G ⧸ L) = ↑(e q).out
      have ho (t : G ⧸ L) : (↑t.out : G ⧸ L) = t := Quotient.out_eq t
      rw [ho,ho]
      rfl
    have z := h.coset_term r x hx hq
    rw [h.left,map_mul,Module.End.mul_apply] at z
    simpa only [w,map_smul] using z
  change (r k.val).toAddMonoidHom (∑ᶠ q, w q) = _
  rw [AddMonoidHom.map_finsum_of_injective _ hi]
  change (∑ᶠ q, r k.val (w q)) = ∑ᶠ q, w q
  simp_rw [he]
  exact finsum_comp_equiv e

end Test
end BUFM.Control.Adeles.SphericalHecke

end
end


-- Extended755.E087
section



/-! # Constructing the normalized section of unramified induction -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control.Adeles.SphericalHecke
open Module Jacquet.Parabolic
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000
variable {G : Type u} [Group G] {L : Subgroup G}

/-- One normalized inducing character and the Iwasawa decomposition
for the chosen compact open subgroup. -/
structure UnramifiedDatum (L : Subgroup G) where
  B : Subgroup G
  χ : B →* ULift.{u} ℂ
  trivial : ∀ b : B, b.val ∈ L → χ b = 1
  iwasawa : ∀ g : G, ∃ b : B, ∃ k : L, g = b.val * k.val

namespace UnramifiedDatum
variable (A : UnramifiedDatum L)

def sectionValue (g : G) : ULift.{u} ℂ :=
  A.χ (A.iwasawa g).choose

theorem section_mul (b : A.B) (k : L) :
    A.sectionValue (b.val * k.val) = A.χ b := by
  let c := (A.iwasawa (b.val * k.val)).choose
  obtain ⟨t,ht⟩ := (A.iwasawa (b.val * k.val)).choose_spec
  change b.val * k.val = c.val * t.val at ht
  have h : (b⁻¹ * c).val ∈ L := by
    have e : b.val⁻¹ * c.val = k.val * t.val⁻¹ := by
      calc
        _ = b.val⁻¹ * (c.val * t.val) * t.val⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [← ht,inv_mul_cancel_left]
    rw [Subgroup.coe_mul,Subgroup.coe_inv,e]
    exact L.mul_mem k.property (L.inv_mem t.property)
  change A.χ c = A.χ b
  calc
    _ = A.χ (b * (b⁻¹ * c)) := by rw [mul_inv_cancel_left]
    _ = _ := by rw [map_mul,A.trivial _ h,mul_one]

theorem section_one : A.sectionValue 1 = 1 := by
  simpa using A.section_mul 1 1

theorem section_translate (b : A.B) (g : G) (k : L) :
    A.sectionValue (b.val * g * k.val) = A.χ b * A.sectionValue g := by
  obtain ⟨c,t,rfl⟩ := A.iwasawa g
  rw [A.section_mul,← map_mul,← A.section_mul _ (t*k)]
  simp only [Subgroup.coe_mul,mul_assoc]
end UnramifiedDatum

end BUFM.Control.Adeles.SphericalHecke

end
end


-- Extended755.E088
section


/-! # Evaluation on the fixed vectors of a subrepresentation -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control.Adeles.SphericalHecke
open Module Jacquet.Parabolic
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000
variable {G : Type u} [Group G] {L : Subgroup G}


namespace UnramifiedDatum
variable (A : UnramifiedDatum L)
    {V W : Type u} [AddCommGroup V] [Module (ULift.{u} ℂ) V]
    [AddCommGroup W] [Module (ULift.{u} ℂ) W]
    {r : G →* End (ULift.{u} ℂ) V} {s : G →* End (ULift.{u} ℂ) W}

/-- An embedding into normalized induction in terms of evaluation at
the identity. Its translates separate vectors. -/
structure Evaluation (A : UnramifiedDatum L) (r : G →* End (ULift.{u} ℂ) V) where
  ev : V →ₗ[ULift.{u} ℂ] ULift.{u} ℂ
  covariance : ∀ (b : A.B) (x : V), ev (r b.val x) = A.χ b * ev x
  separates : ∀ x, (∀ g, ev (r g x) = 0) → x = 0

variable {A}
theorem Evaluation.values (F : A.Evaluation r) {x : V} (hx : ∀ k : L, r k.val x = x) (g : G) :
    F.ev (r g x) = A.sectionValue g * F.ev x := by
  obtain ⟨b,k,rfl⟩ := A.iwasawa g
  rw [A.section_mul,map_mul,End.mul_apply,hx,F.covariance]

theorem Evaluation.ext_fixed (F : A.Evaluation r)
    {x y : V} (hx : ∀ k : L, r k.val x = x) (hy : ∀ k : L, r k.val y = y)
    (h : F.ev x = F.ev y) : x = y := by
  refine sub_eq_zero.mp (F.separates (x-y) ?_)
  intro g
  rw [map_sub,map_sub,F.values hx,F.values hy,h,sub_self]
end UnramifiedDatum

end BUFM.Control.Adeles.SphericalHecke

end

set_option autoImplicit false
noncomputable section
namespace BUFM.Control.Adeles.SphericalHecke
open Module Jacquet.Parabolic
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000
variable {G : Type u} [Group G] {L : Subgroup G}


namespace UnramifiedDatum
variable [TopologicalSpace G] [ContinuousMul G] {A : UnramifiedDatum L}
    {V : Type u} [AddCommGroup V] [Module (ULift.{u} ℂ) V]
    {r : G →* End (ULift.{u} ℂ) V}

def transform (A : UnramifiedDatum L) (ho : IsOpen (L : Set G)) (h : Test L) : ULift.{u} ℂ :=
  (h.evaluation ho).sum fun g c ↦ (ULift.up c : ULift.{u} ℂ) * A.sectionValue g

theorem Evaluation.test (F : A.Evaluation r)
    (ho : IsOpen (L : Set G)) (h : Test L)
    (x : V) (hx : ∀ k : L, r k.val x = x) :
    h.act r x = A.transform ho h • x := by
  apply F.ext_fixed (h.act_fixed r x hx)
  · intro k
    rw [map_smul,hx]
  rw [← h.act_eq r x ho,map_smul,transform,Finsupp.sum,Finsupp.sum,map_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl ?_
  intro g _
  rw [map_smul,F.values hx,smul_eq_mul,smul_eq_mul,mul_assoc]
end UnramifiedDatum

end BUFM.Control.Adeles.SphericalHecke

end
end


-- Positive.DualDifferentials
section



/-! # Dual derivatives for a unit Jacobian minor -/
noncomputable section
namespace BUFM.Geometry

universe u v w
set_option maxHeartbeats 1200000

open Conormal IsLocalRing Finset
open scoped Classical
namespace Parameters

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {n d : ℕ} {x : Fin n → R} {z : Fin d → R} {f : A →+* R}
    {J : Ideal R}
set_option maxHeartbeats 2450000

def dual (D : Fin n → Differential f (RingHom.id R)) (x : Fin n → R)
    (i : Fin n) : Differential f (RingHom.id R) :=
  let M := Matrix.of fun a b ↦ (D b).d (x a)
  { d := {
      toFun := fun a ↦ ∑ b, (D b).d a * M⁻¹ b i
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [add_mul,sum_add_distrib] }
    base := fun a ↦ by simp [Differential.base]
    leibniz := fun a b ↦ by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk,Differential.leibniz,add_mul,
        sum_add_distrib,mul_assoc,Finset.mul_sum] }

omit [IsLocalRing R] in
theorem dual_entry {D : Fin n → Differential f (RingHom.id R)}
    (h : IsUnit (Matrix.of fun a b ↦ (D b).d (x a)).det) (i j : Fin n) :
    (dual D x i).d (x j) = if j = i then 1 else 0 := by
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M j i)
    (Matrix.mul_nonsing_inv _ h)
  simpa only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply] using he

theorem kills_span (D : Differential f (RingHom.id R)) {s : Set R}
    (hs : ∀ y ∈ s, y ∈ maximalIdeal R ∧ D.d y = 0) (y : R) (hy : y ∈ Ideal.span s) :
    D.d y ∈ maximalIdeal R := by
  have hk : Ideal.span s ≤ maximalIdeal R := Ideal.span_le.mpr fun a ha ↦ (hs a ha).1
  change y ∈ Submodule.span R s at hy
  induction hy using Submodule.span_induction with
  | mem z hz => rw [(hs z hz).2]; exact (maximalIdeal R).zero_mem
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact (maximalIdeal R).add_mem ha hb
  | smul a b hb h =>
      rw [smul_eq_mul,D.leibniz,RingHom.id_apply,RingHom.id_apply]
      exact (maximalIdeal R).add_mem ((maximalIdeal R).mul_mem_left _ h)
        ((maximalIdeal R).mul_mem_right _ (hk hb))

end Parameters
end BUFM.Geometry

end
end
