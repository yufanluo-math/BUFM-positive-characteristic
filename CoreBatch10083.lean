import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Compactness.SigmaCompact


-- JCells
section




/-! # Exhausting double cosets by closed subsets. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Mackey
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

/-- A finite double coset calculation with the right group exhausted by
compact subsets. The representatives need not be known to be distinct. -/
structure Cells (G I : Type u) [Group G] [TopologicalSpace G] where
  B : Subgroup G
  N : Subgroup G
  w : I → G
  U : ℕ → Set G
  closed : IsClosed (B : Set G)
  compact : ∀ k, IsCompact (U k : Set G)
  mono : Monotone U
  inside : ∀ k, U k ⊆ N
  bound : ∀ k, ∀ a ∈ N, ∃ l, ∀ x ∈ U k, x*a ∈ U l
  exhaust : ∀ x ∈ N, ∃ k, x ∈ U k
  cover : ∀ x, ∃ i, ∃ b ∈ B, ∃ n ∈ N, x = b * w i * n

namespace Cells
variable (C : Cells G I)

def orbit (i : I) : Set G := {x | ∃ b ∈ C.B, ∃ n ∈ C.N, x = b * C.w i * n}

def piece (i : I) (k : ℕ) : Set G :=
  {x | ∃ b ∈ C.B, ∃ n ∈ C.U k, x = b * C.w i * n}

def stable (R : Set G) : Prop :=
  ∀ b ∈ C.B, ∀ n ∈ C.N, ∀ x ∈ R, b*x*n ∈ R

def boundedAt (R : Set G) (i : I) : Prop :=
  ∀ x ∈ C.orbit i, ∃ k, x ∈ interior (Rᶜ ∪ C.piece i k)

end Cells

end BUFM.LLC.Mackey

end

set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Mackey
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem grows (i : I) (h : k ≤ l) : C.piece i k ⊆ C.piece i l := by
  rintro _ ⟨b,hb,n,hn,rfl⟩
  exact ⟨b,hb,n,C.mono h hn,rfl⟩

theorem part (i : I) (k : ℕ) : C.piece i k ⊆ C.orbit i := by
  rintro _ ⟨b,hb,n,hn,rfl⟩
  exact ⟨b,hb,n,C.inside k hn,rfl⟩

theorem appears (h : x ∈ C.orbit i) : ∃ k, x ∈ C.piece i k := by
  obtain ⟨b,hb,n,hn,rfl⟩ := h
  obtain ⟨k,hk⟩ := C.exhaust n hn
  exact ⟨k,b,hb,n,hk,rfl⟩

theorem stays {b n : G} (hb : b ∈ C.B) (hn : ∀ z ∈ C.U k, z*n ∈ C.U l) (hx : x ∈ C.piece i k) :
    b*x*n ∈ C.piece i l := by
  obtain ⟨b',hb',n',hn',rfl⟩ := hx
  refine ⟨b*b',C.B.mul_mem hb hb',n'*n,hn _ hn',?_⟩
  simp only [mul_assoc]

theorem orbit_stable (i : I) : C.stable (C.orbit i) := by
  rintro b hb n hn _ ⟨b',hb',n',hn',rfl⟩
  refine ⟨b*b',C.B.mul_mem hb hb',n'*n,C.N.mul_mem hn' hn,?_⟩
  simp only [mul_assoc]

end Cells

end BUFM.LLC.Mackey

end

set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Mackey
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem transport (h : C.stable R) {b n : G} (hb : b ∈ C.B) (hn : n ∈ C.N) :
    b*x*n ∈ R ↔ x ∈ R := by
  refine ⟨fun e ↦ ?_,h b hb n hn x⟩
  simpa only [← mul_assoc,inv_mul_cancel,one_mul,mul_inv_cancel_right] using
    h _ (C.B.inv_mem hb) _ (C.N.inv_mem hn) _ e

theorem remove (h : C.stable R) (i : I) : C.stable (R \ C.orbit i) := by
  intro b hb n hn x hx
  exact ⟨h b hb n hn x hx.1, fun he ↦ hx.2 ((C.transport (C.orbit_stable i) hb hn).mp he)⟩

theorem transitive {y : G} (hx : x ∈ C.orbit i) (hy : y ∈ C.orbit i) :
    ∃ b ∈ C.B, ∃ n ∈ C.N, y = b*x*n := by
  obtain ⟨b,hb,n,hn,rfl⟩ := hx
  obtain ⟨b',hb',n',hn',rfl⟩ := hy
  refine ⟨b'*b⁻¹,C.B.mul_mem hb' (C.B.inv_mem hb),n⁻¹*n',C.N.mul_mem (C.N.inv_mem hn) hn',?_⟩
  simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

theorem closed_piece [IsTopologicalGroup G] (i : I) (k : ℕ) :
    IsClosed (C.piece i k) := by
  have he : C.piece i k = (C.B : Set G) * {C.w i} * (C.U k : Set G) := by
    ext y
    constructor
    · rintro ⟨b,hb,n,hn,rfl⟩
      exact ⟨_,⟨b,hb,C.w i,rfl,rfl⟩,n,hn,rfl⟩
    rintro ⟨_,⟨b,hb,z,hz,rfl⟩,n,hn,rfl⟩
    rw [Set.mem_singleton_iff] at hz
    exact ⟨b,hb,n,hn,by rw [hz]⟩
  rw [he]
  exact (C.closed.mul_right_of_isCompact isCompact_singleton).mul_right_of_isCompact (C.compact k)

end Cells

end BUFM.LLC.Mackey

end
end


-- JBaire
section


/-! # The Baire theorem and the existence of a relatively open orbit. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Mackey
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

def captured (R : Set G) (s : Finset I) : Prop := ∀ x ∈ R, ∃ i ∈ s, x ∈ C.orbit i

omit [Group G] in
theorem relative_interior {A : Set G} {x : R}
    (hx : x ∈ interior ((Subtype.val : R → G) ⁻¹' A)) :
    x.val ∈ interior (Rᶜ ∪ A) := by
  obtain ⟨U,hU,e⟩ := isOpen_induced_iff.mp (isOpen_interior
    (s:=(Subtype.val : R → G) ⁻¹' A))
  refine mem_interior.mpr ⟨U,?_,hU,?_⟩
  · intro y hy
    by_cases h : y ∈ R
    · have h' : (⟨y,h⟩ : R) ∈ (Subtype.val : R → G) ⁻¹' U := hy
      rw [e] at h'
      have h'' := interior_subset h'
      exact Or.inr h''
    exact Or.inl h
  rw [← e] at hx
  exact hx

theorem find_piece [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hr : IsClosed R) (hne : R.Nonempty)
    {s : Finset I} (h : C.captured R s) :
    ∃ i ∈ s, ∃ k, ∃ x ∈ R, x ∈ interior (Rᶜ ∪ C.piece i k) := by
  letI := hr.locallyCompactSpace
  letI : Nonempty R := hne.to_subtype
  let f (j : (↥s) × ℕ) := (Subtype.val : R → G) ⁻¹' C.piece j.1.val j.2
  have he : (⋃ j, f j) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi,hx⟩ := h x x.property
    obtain ⟨k,hk⟩ := C.appears hx
    exact mem_iUnion.mpr ⟨(⟨i,hi⟩,k),hk⟩
  have hc : ∀ j, IsClosed (f j) :=
    fun j ↦ (C.closed_piece _ _).preimage continuous_subtype_val
  obtain ⟨⟨i,k⟩,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hc he
  exact ⟨i.val,i.property,k,x,x.property,relative_interior hx⟩

end Cells

end BUFM.LLC.Mackey

end

set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Mackey
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem across_orbit [IsTopologicalGroup G] (hr : C.stable R) (hx : x ∈ R)
    (hp : x ∈ interior (Rᶜ ∪ C.piece i k)) : C.boundedAt R i := by
  have ht : x ∈ C.orbit i := C.part _ _ ((interior_subset hp).resolve_left (not_not.mpr hx))
  intro y hy
  obtain ⟨b,hb,n,hn,rfl⟩ := C.transitive ht hy
  obtain ⟨l,hl⟩ := C.bound k n hn
  let U := interior (Rᶜ ∪ C.piece i k)
  let f (z : G) := b⁻¹ * z * n⁻¹
  have hf : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have he (z : G) : b * f z * n = z := by
    simp [f,← mul_assoc]
  refine ⟨l,mem_interior.mpr ⟨f ⁻¹' U,?_,isOpen_interior.preimage hf,?_⟩⟩
  · intro z hz
    by_cases h : z ∈ R
    · have hz' : f z ∈ R := hr _ (C.B.inv_mem hb) _ (C.N.inv_mem hn) z h
      have ho : f z ∈ C.piece i k := (interior_subset (show f z ∈ U from hz)).resolve_left
        (not_not.mpr hz')
      have hh := C.stays hb hl ho
      rw [he] at hh
      exact Or.inr hh
    exact Or.inl h
  change b⁻¹ * (b * x * n) * n⁻¹ ∈ U
  simpa only [← mul_assoc,inv_mul_cancel,one_mul,mul_inv_cancel_right] using hp

theorem closed_complement (h : IsClosed R) (hi : C.boundedAt R i) :
    IsClosed (R \ C.orbit i) := by
  rw [← isOpen_compl_iff,Set.diff_eq,Set.compl_inter,compl_compl]
  rw [isOpen_iff_mem_nhds]
  rintro y (hy|hy)
  · exact mem_of_superset (h.isOpen_compl.mem_nhds hy) subset_union_left
  obtain ⟨l,hl⟩ := hi y hy
  exact mem_of_superset (mem_interior_iff_mem_nhds.mp hl) (union_subset_union (Subset.refl _) (C.part i l))

end Cells

end BUFM.LLC.Mackey

end
end


-- JRemove
section


/-! # A uniform bound for compact support and induction on the remaining orbits. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Mackey
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem compact_part {A : Set G} (hn : C.boundedAt R i)
    (ha : IsCompact A) (h : A ⊆ R) (hi : A ⊆ C.orbit i) :
    ∃ k, A ⊆ C.piece i k := by
  let V := fun k ↦ interior (Rᶜ ∪ C.piece i k)
  have hV : Monotone V := fun _ _ hk ↦
    interior_mono (union_subset_union (Subset.refl _) (C.grows i hk))
  obtain ⟨k,hk⟩ := ha.elim_directed_cover V (fun _ ↦ isOpen_interior)
    (fun x hx ↦ mem_iUnion.mpr (hn x (hi hx))) hV.directed_le
  refine ⟨k,fun x hx ↦ ?_⟩
  exact (interior_subset (hk hx)).resolve_left (not_not.mpr (h hx))

theorem compact_representatives (hn : C.boundedAt R i) (hr : IsClosed R)
    (hs : C.stable R) {K : Set G} (hK : IsCompact K)
    (hI : ∀ x : G, ∃ b ∈ C.B, ∃ y ∈ K, x = b*y)
    {T : Set G} (ht : IsClosed T)
    (hT : ∀ b ∈ C.B, ∀ y, b*y ∈ T → y ∈ T)
    (ht' : R ∩ T ⊆ C.orbit i) : ∃ k, R ∩ T ⊆ C.piece i k := by
  obtain ⟨k,hk⟩ := C.compact_part hn (hK.inter_right (hr.inter ht))
    (fun _ h ↦ h.2.1) (fun _ h ↦ ht' h.2)
  refine ⟨k,?_⟩
  rintro x ⟨hx,hx'⟩
  obtain ⟨b,hb,y,hy,rfl⟩ := hI x
  have e : y ∈ R := (C.transport hs hb C.N.one_mem).mp (by rw [mul_one]; exact hx)
  have he := C.stays (l:=k) (n:=1) hb (fun z hz ↦ by rwa [mul_one]) (hk ⟨hy,e,hT b hb y hx'⟩)
  rwa [mul_one] at he

end Cells

end BUFM.LLC.Mackey

end

set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Mackey
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem reduce_by_orbits [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [Fintype I] (P : Set G → Finset I → Prop)
    (last : ∀ s, P ∅ s)
    (step : ∀ R s i, i ∈ s → IsClosed R → C.stable R → C.boundedAt R i →
      P (R \ C.orbit i) (s.erase i) → P R s) : P univ Finset.univ := by
  have p (s : Finset I) : ∀ R, IsClosed R → C.stable R → C.captured R s → P R s := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro R hR hS hC
      rcases Set.eq_empty_or_nonempty R with rfl|hn
      · exact last s
      obtain ⟨i,hi,k,x,hx,hp⟩ := C.find_piece hR hn hC
      have h := C.across_orbit hS hx hp
      apply step R s i hi hR hS h
      refine ih _ (Finset.erase_ssubset hi) _ (C.closed_complement hR h) (C.remove hS i) ?_
      rintro y ⟨hy,hy'⟩
      obtain ⟨j,hj,hj'⟩ := hC y hy
      exact ⟨j,Finset.mem_erase.mpr ⟨fun he ↦ hy' (he ▸ hj'),hj⟩,hj'⟩
  apply p _ _ isClosed_univ (fun _ _ _ _ _ _ ↦ mem_univ _)
  intro y _
  obtain ⟨i,hi⟩ := C.cover y
  exact ⟨i,Finset.mem_univ _,hi⟩

end Cells

end BUFM.LLC.Mackey

end
end


-- JCompactCells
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
open scoped Pointwise
namespace Mackey
variable {G I : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SigmaCompactSpace G] [LocallyCompactSpace G]

def double (P Q : Subgroup G) (w : I → G) (hP : IsClosed (P : Set G))
    (hQ : IsClosed (Q : Set G))
    (h : ∀ x, ∃ i, ∃ b ∈ P, ∃ n ∈ Q, x = b * w i * n) : Cells G I where
  B := P
  N := Q
  w := w
  U k := (CompactExhaustion.choice G) k ∩ Q
  closed := hP
  compact k := ((CompactExhaustion.choice G).isCompact k).inter_right hQ
  mono := fun _ _ he x hx ↦ ⟨(CompactExhaustion.choice G).subset he hx.1,hx.2⟩
  inside _ := inter_subset_right
  bound k n hn := by
    let X := CompactExhaustion.choice G
    obtain ⟨j,hj⟩ := X.exists_superset_of_isCompact
      ((X.isCompact k).image (continuous_id.mul (continuous_const (y:=n))))
    exact ⟨j,fun x hx ↦ ⟨hj ⟨x,hx.1,rfl⟩,Q.mul_mem hx.2 hn⟩⟩
  exhaust x hx := by
    obtain ⟨k,hk⟩ := (CompactExhaustion.choice G).exists_mem x
    exact ⟨k,hk,hx⟩
  cover := h
end Mackey

end BUFM.LLC
end

end


-- LClosedPiecesInAnExhaustionOfTheDoubleCosets
section




/-! # Exhausting double cosets by closed subsets. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Bruhat
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

/-- A finite double coset calculation with the right group exhausted by
compact subgroups. The representatives need not be known to be distinct. -/
structure Cells (G I : Type u) [Group G] [TopologicalSpace G] where
  B : Subgroup G
  N : Subgroup G
  w : I → G
  U : ℕ → Subgroup G
  closed : IsClosed (B : Set G)
  compact : ∀ k, IsCompact (U k : Set G)
  mono : Monotone U
  inside : ∀ k, U k ≤ N
  exhaust : ∀ x ∈ N, ∃ k, x ∈ U k
  cover : ∀ x, ∃ i, ∃ b ∈ B, ∃ n ∈ N, x = b * w i * n

namespace Cells
variable (C : Cells G I)

def orbit (i : I) : Set G := {x | ∃ b ∈ C.B, ∃ n ∈ C.N, x = b * C.w i * n}

def piece (i : I) (k : ℕ) : Set G :=
  {x | ∃ b ∈ C.B, ∃ n ∈ C.U k, x = b * C.w i * n}

def stable (R : Set G) : Prop :=
  ∀ b ∈ C.B, ∀ n ∈ C.N, ∀ x ∈ R, b*x*n ∈ R

def boundedAt (R : Set G) (i : I) : Prop :=
  ∀ x ∈ C.orbit i, ∃ k, x ∈ interior (Rᶜ ∪ C.piece i k)

end Cells

end BUFM.LLC.Bruhat

end

set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Bruhat
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem grows (i : I) (h : k ≤ l) : C.piece i k ⊆ C.piece i l := by
  rintro _ ⟨b,hb,n,hn,rfl⟩
  exact ⟨b,hb,n,C.mono h hn,rfl⟩

theorem part (i : I) (k : ℕ) : C.piece i k ⊆ C.orbit i := by
  rintro _ ⟨b,hb,n,hn,rfl⟩
  exact ⟨b,hb,n,C.inside k hn,rfl⟩

theorem appears (h : x ∈ C.orbit i) : ∃ k, x ∈ C.piece i k := by
  obtain ⟨b,hb,n,hn,rfl⟩ := h
  obtain ⟨k,hk⟩ := C.exhaust n hn
  exact ⟨k,b,hb,n,hk,rfl⟩

theorem stays {b n : G} (hb : b ∈ C.B) (hn : n ∈ C.U k) (hx : x ∈ C.piece i k) :
    b*x*n ∈ C.piece i k := by
  obtain ⟨b',hb',n',hn',rfl⟩ := hx
  refine ⟨b*b',C.B.mul_mem hb hb',n'*n,(C.U k).mul_mem hn' hn,?_⟩
  simp only [mul_assoc]

theorem orbit_stable (i : I) : C.stable (C.orbit i) := by
  rintro b hb n hn _ ⟨b',hb',n',hn',rfl⟩
  refine ⟨b*b',C.B.mul_mem hb hb',n'*n,C.N.mul_mem hn' hn,?_⟩
  simp only [mul_assoc]

end Cells

end BUFM.LLC.Bruhat

end

set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Bruhat
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem transport (h : C.stable R) {b n : G} (hb : b ∈ C.B) (hn : n ∈ C.N) :
    b*x*n ∈ R ↔ x ∈ R := by
  refine ⟨fun e ↦ ?_,h b hb n hn x⟩
  simpa only [← mul_assoc,inv_mul_cancel,one_mul,mul_inv_cancel_right] using
    h _ (C.B.inv_mem hb) _ (C.N.inv_mem hn) _ e

theorem remove (h : C.stable R) (i : I) : C.stable (R \ C.orbit i) := by
  intro b hb n hn x hx
  exact ⟨h b hb n hn x hx.1, fun he ↦ hx.2 ((C.transport (C.orbit_stable i) hb hn).mp he)⟩

theorem transitive {y : G} (hx : x ∈ C.orbit i) (hy : y ∈ C.orbit i) :
    ∃ b ∈ C.B, ∃ n ∈ C.N, y = b*x*n := by
  obtain ⟨b,hb,n,hn,rfl⟩ := hx
  obtain ⟨b',hb',n',hn',rfl⟩ := hy
  refine ⟨b'*b⁻¹,C.B.mul_mem hb' (C.B.inv_mem hb),n⁻¹*n',C.N.mul_mem (C.N.inv_mem hn) hn',?_⟩
  simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

theorem closed_piece [IsTopologicalGroup G] (i : I) (k : ℕ) :
    IsClosed (C.piece i k) := by
  have he : C.piece i k = (C.B : Set G) * {C.w i} * (C.U k : Set G) := by
    ext y
    constructor
    · rintro ⟨b,hb,n,hn,rfl⟩
      exact ⟨_,⟨b,hb,C.w i,rfl,rfl⟩,n,hn,rfl⟩
    rintro ⟨_,⟨b,hb,z,hz,rfl⟩,n,hn,rfl⟩
    rw [Set.mem_singleton_iff] at hz
    exact ⟨b,hb,n,hn,by rw [hz]⟩
  rw [he]
  exact (C.closed.mul_right_of_isCompact isCompact_singleton).mul_right_of_isCompact (C.compact k)

end Cells

end BUFM.LLC.Bruhat

end
end


-- LAnOpenOrbitInEachClosedInvariantSubset
section


/-! # The Baire theorem and the existence of a relatively open orbit. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Bruhat
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

def captured (R : Set G) (s : Finset I) : Prop := ∀ x ∈ R, ∃ i ∈ s, x ∈ C.orbit i

omit [Group G] in
theorem relative_interior {A : Set G} {x : R}
    (hx : x ∈ interior ((Subtype.val : R → G) ⁻¹' A)) :
    x.val ∈ interior (Rᶜ ∪ A) := by
  obtain ⟨U,hU,e⟩ := isOpen_induced_iff.mp (isOpen_interior
    (s:=(Subtype.val : R → G) ⁻¹' A))
  refine mem_interior.mpr ⟨U,?_,hU,?_⟩
  · intro y hy
    by_cases h : y ∈ R
    · have h' : (⟨y,h⟩ : R) ∈ (Subtype.val : R → G) ⁻¹' U := hy
      rw [e] at h'
      have h'' := interior_subset h'
      exact Or.inr h''
    exact Or.inl h
  rw [← e] at hx
  exact hx

theorem find_piece [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hr : IsClosed R) (hne : R.Nonempty)
    {s : Finset I} (h : C.captured R s) :
    ∃ i ∈ s, ∃ k, ∃ x ∈ R, x ∈ interior (Rᶜ ∪ C.piece i k) := by
  letI := hr.locallyCompactSpace
  letI : Nonempty R := hne.to_subtype
  let f (j : (↥s) × ℕ) := (Subtype.val : R → G) ⁻¹' C.piece j.1.val j.2
  have he : (⋃ j, f j) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi,hx⟩ := h x x.property
    obtain ⟨k,hk⟩ := C.appears hx
    exact mem_iUnion.mpr ⟨(⟨i,hi⟩,k),hk⟩
  have hc : ∀ j, IsClosed (f j) :=
    fun j ↦ (C.closed_piece _ _).preimage continuous_subtype_val
  obtain ⟨⟨i,k⟩,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hc he
  exact ⟨i.val,i.property,k,x,x.property,relative_interior hx⟩

end Cells

end BUFM.LLC.Bruhat

end

set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Bruhat
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem across_orbit [IsTopologicalGroup G] (hr : C.stable R) (hx : x ∈ R)
    (hp : x ∈ interior (Rᶜ ∪ C.piece i k)) : C.boundedAt R i := by
  have ht : x ∈ C.orbit i := C.part _ _ ((interior_subset hp).resolve_left (not_not.mpr hx))
  intro y hy
  obtain ⟨b,hb,n,hn,rfl⟩ := C.transitive ht hy
  obtain ⟨l,hl⟩ := C.exhaust n hn
  let U := interior (Rᶜ ∪ C.piece i k)
  let f (z : G) := b⁻¹ * z * n⁻¹
  have hf : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have he (z : G) : b * f z * n = z := by
    simp [f,← mul_assoc]
  refine ⟨max k l,mem_interior.mpr ⟨f ⁻¹' U,?_,isOpen_interior.preimage hf,?_⟩⟩
  · intro z hz
    by_cases h : z ∈ R
    · have hz' : f z ∈ R := hr _ (C.B.inv_mem hb) _ (C.N.inv_mem hn) z h
      have ho : f z ∈ C.piece i k := (interior_subset (show f z ∈ U from hz)).resolve_left
        (not_not.mpr hz')
      have hh := C.stays hb (C.mono (le_max_right k l) hl) (C.grows i (le_max_left k l) ho)
      rw [he] at hh
      exact Or.inr hh
    exact Or.inl h
  change b⁻¹ * (b * x * n) * n⁻¹ ∈ U
  simpa only [← mul_assoc,inv_mul_cancel,one_mul,mul_inv_cancel_right] using hp

theorem closed_complement (h : IsClosed R) (hi : C.boundedAt R i) :
    IsClosed (R \ C.orbit i) := by
  rw [← isOpen_compl_iff,Set.diff_eq,Set.compl_inter,compl_compl]
  rw [isOpen_iff_mem_nhds]
  rintro y (hy|hy)
  · exact mem_of_superset (h.isOpen_compl.mem_nhds hy) subset_union_left
  obtain ⟨l,hl⟩ := hi y hy
  exact mem_of_superset (mem_interior_iff_mem_nhds.mp hl) (union_subset_union (Subset.refl _) (C.part i l))

end Cells

end BUFM.LLC.Bruhat

end
end


-- LCompactSupportOnAnOrbitAndSuccessiveRemovalOfOpenOrbits
section


/-! # A uniform bound for compact support and induction on the remaining orbits. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Bruhat
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem compact_part {A : Set G} (hn : C.boundedAt R i)
    (ha : IsCompact A) (h : A ⊆ R) (hi : A ⊆ C.orbit i) :
    ∃ k, A ⊆ C.piece i k := by
  let V := fun k ↦ interior (Rᶜ ∪ C.piece i k)
  have hV : Monotone V := fun _ _ hk ↦
    interior_mono (union_subset_union (Subset.refl _) (C.grows i hk))
  obtain ⟨k,hk⟩ := ha.elim_directed_cover V (fun _ ↦ isOpen_interior)
    (fun x hx ↦ mem_iUnion.mpr (hn x (hi hx))) hV.directed_le
  refine ⟨k,fun x hx ↦ ?_⟩
  exact (interior_subset (hk hx)).resolve_left (not_not.mpr (h hx))

theorem compact_representatives (hn : C.boundedAt R i) (hr : IsClosed R)
    (hs : C.stable R) {K : Set G} (hK : IsCompact K)
    (hI : ∀ x : G, ∃ b ∈ C.B, ∃ y ∈ K, x = b*y)
    {T : Set G} (ht : IsClosed T)
    (hT : ∀ b ∈ C.B, ∀ y, b*y ∈ T → y ∈ T)
    (ht' : R ∩ T ⊆ C.orbit i) : ∃ k, R ∩ T ⊆ C.piece i k := by
  obtain ⟨k,hk⟩ := C.compact_part hn (hK.inter_right (hr.inter ht))
    (fun _ h ↦ h.2.1) (fun _ h ↦ ht' h.2)
  refine ⟨k,?_⟩
  rintro x ⟨hx,hx'⟩
  obtain ⟨b,hb,y,hy,rfl⟩ := hI x
  have e : y ∈ R := (C.transport hs hb C.N.one_mem).mp (by rw [mul_one]; exact hx)
  have he := C.stays hb (C.U k).one_mem (hk ⟨hy,e,hT b hb y hx'⟩)
  rwa [mul_one] at he

end Cells

end BUFM.LLC.Bruhat

end

set_option autoImplicit false
noncomputable section
namespace BUFM.LLC.Bruhat
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

theorem reduce_by_orbits [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [Fintype I] (P : Set G → Finset I → Prop)
    (last : ∀ s, P ∅ s)
    (step : ∀ R s i, i ∈ s → IsClosed R → C.stable R → C.boundedAt R i →
      P (R \ C.orbit i) (s.erase i) → P R s) : P univ Finset.univ := by
  have p (s : Finset I) : ∀ R, IsClosed R → C.stable R → C.captured R s → P R s := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro R hR hS hC
      rcases Set.eq_empty_or_nonempty R with rfl|hn
      · exact last s
      obtain ⟨i,hi,k,x,hx,hp⟩ := C.find_piece hR hn hC
      have h := C.across_orbit hS hx hp
      apply step R s i hi hR hS h
      refine ih _ (Finset.erase_ssubset hi) _ (C.closed_complement hR h) (C.remove hS i) ?_
      rintro y ⟨hy,hy'⟩
      obtain ⟨j,hj,hj'⟩ := hC y hy
      exact ⟨j,Finset.mem_erase.mpr ⟨fun he ↦ hy' (he ▸ hj'),hj⟩,hj'⟩
  apply p _ _ isClosed_univ (fun _ _ _ _ _ _ ↦ mem_univ _)
  intro y _
  obtain ⟨i,hi⟩ := C.cover y
  exact ⟨i,Finset.mem_univ _,hi⟩

end Cells

end BUFM.LLC.Bruhat

end
end
