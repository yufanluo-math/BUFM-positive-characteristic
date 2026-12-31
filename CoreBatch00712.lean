import CoreBatch00673
import CoreBatch00672
import CoreBatch00339
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Finiteness.Cardinality
import CoreBatch00360


-- RedFRelative
section




/-! # Functoriality of relative singular homology -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {A B D : Set X} {U V : Set Y} {E : Set T} {n : ℕ}

namespace Rel

abbrev Good (A : Set X) (c : Chain X (n+1)) := boundary n c ∈ supported A n

def box {c : Chain X (n+1)} (h : Good A c) : Relative A n := proj A n ⟨c,h⟩

theorem rep (x : Relative A n) : ∃ (c : Chain X (n+1)) (h : Good A c), x = box h := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (Pair.B A n) x
  exact ⟨c.val,c.prop,rfl⟩

theorem zero {c : Chain X (n+1)} (h : Good A c) : box h = 0 ↔ c ∈ nulls A (n+1) :=
  Compares.proj_zero ⟨c,h⟩

theorem same {b c : Chain X (n+1)} (hb : Good A b) (hc : Good A c) :
    box hb = box hc ↔ b-c ∈ nulls A (n+1) := by
  rw [← sub_eq_zero,box,box,← map_sub,Compares.proj_zero]
  rfl

def map {f : C(X,Y)} (h : Set.MapsTo f A U) (n : ℕ) : Relative A n →+ Relative U n :=
  QuotientAddGroup.map _ _
    (((chains (n+1) f).comp (Pair.Z A n).subtype).codRestrict (Pair.Z U n)
      fun z ↦ valid_maps h z.prop)
    fun _ hz ↦ nulls_maps h hz

theorem map_box {f : C(X,Y)} (h : Set.MapsTo f A U) {c : Chain X (n+1)}
    (hc : Good A c) : map h n (box hc) = box (valid_maps h hc) := rfl

theorem map_id (a : Set.MapsTo (ContinuousMap.id X) A A) (x : Relative A n) : map a n x = x := by
  obtain ⟨c,h,rfl⟩ := rep x
  rw [map_box,same,chains_id,sub_self]
  exact AddSubgroup.zero_mem _

theorem map_comp {f : C(X,Y)} {g : C(Y,T)}
    (h : Set.MapsTo f A U) (k : Set.MapsTo g U E)
    {l : C(X,T)} (t : Set.MapsTo l A E) (e : l = g.comp f) (x : Relative A n) :
    map k n (map h n x) = map t n x := by
  subst l
  obtain ⟨c,hc,rfl⟩ := rep x
  rw [map_box,map_box,map_box,same,chains_comp,sub_self]
  exact AddSubgroup.zero_mem _

def res (h : A ⊆ B) (n : ℕ) : Relative A n →+ Relative B n :=
  map (f:=ContinuousMap.id X) (fun _ ha ↦ h ha) n

theorem res_box (h : A ⊆ B) {c : Chain X (n+1)} (hc : Good A c) :
    res h n (box hc) = box (A:=B) (c:=c) (support_mono h _ hc) := by
  rw [res,map_box,same,chains_id,sub_self]
  exact AddSubgroup.zero_mem _

theorem res_refl (x : Relative A n) : res (Set.Subset.refl A) n x = x :=
  map_id _ x

theorem res_comp (h : A ⊆ B) (k : B ⊆ D) (x : Relative A n) :
    res k n (res h n x) = res (h.trans k) n x :=
  map_comp _ _ _ rfl _

theorem commute {f : C(X,Y)} (h : A ⊆ B) (k : U ⊆ V)
    (f₁ : Set.MapsTo f A U) (f₂ : Set.MapsTo f B V) (x : Relative A n) :
    map f₂ n (res h n x) = res k n (map f₁ n x) := by
  obtain ⟨c,hc,rfl⟩ := rep x
  rw [res_box,map_box,map_box,res_box]

theorem equip {f : C(X,Y)} (h : Set.MapsTo f A U) (s : Compares A U f n) :
    Function.Bijective (map h n) := s.induced_bijective

theorem vanishing (h : ∀ c : Chain X (n+1), Good A c → c ∈ nulls A (n+1)) :
    ∀ y : Relative A n, y = 0 := by
  intro y
  obtain ⟨c,hc,rfl⟩ := rep y
  exact (zero hc).mpr (h c hc)

theorem isNull (h : ∀ y : Relative A n, y = 0) {c : Chain X (n+1)}
    (hc : Good A c) : c ∈ nulls A (n+1) := (zero hc).mp (h _)

end Rel

end BUFM.Singular.Central.Join
end


end


-- RedFEdge
section


/-! # The connecting homomorphism of an ordered triple -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {A B D : Set X} {U V : Set Y} {E : Set T} {n : ℕ}

namespace Rel

abbrev part (B A : Set X) := inclusion B ⁻¹' A

def inside (A B : Set X) (n : ℕ) : Relative (part B A) n →+ Relative A n :=
  map (f:=inclusion B) (fun _ hy ↦ hy) n

def selected (z : Pair.Z B (n+1)) : Chain B (n+1) := Classical.choose z.prop

theorem selected_eq (z : Pair.Z B (n+1)) :
    chains (n+1) (inclusion B) (selected z) = boundary (n+1) z.val :=
  Classical.choose_spec z.prop

def edgeCycle (B : Set X) (n : ℕ) : Pair.Z B (n+1) →+ cycles B n where
  toFun z := ⟨selected z,support_bdy (selected_eq z)⟩
  map_zero' := by
    apply Subtype.ext
    apply in_injective B (n+1)
    exact (selected_eq 0).trans (by rw [AddSubgroup.coe_zero,map_zero]; exact (map_zero _).symm)
  map_add' y z := by
    apply Subtype.ext
    apply in_injective B (n+1)
    change chains (n+1) _ (selected (y+z)) = chains _ _ (selected y + selected z)
    rw [map_add,selected_eq,selected_eq,selected_eq]
    exact map_add _ _ _

theorem edge_formula (z : Pair.Z B (n+1)) :
    chains (n+1) (inclusion B) (edgeCycle B n z).val = boundary (n+1) z.val :=
  Classical.choose_spec z.prop

theorem edge_null (z : Pair.Z B (n+1)) (h : z ∈ Pair.B B (n+1)) :
    cl n (edgeCycle B n z) = 0 := by
  obtain ⟨_,⟨b,rfl⟩,_,⟨c,rfl⟩,e⟩ := AddSubgroup.mem_sup.mp h
  have g : edgeCycle B n z = fill n c := by
    apply Subtype.ext
    apply in_injective B (n+1)
    have h' : boundary (n+2) b + chains (n+2) (inclusion B) c = z.val := e
    rw [edge_formula,← h',map_add,square,zero_add,natural]
    rfl
  rw [g]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨c,rfl⟩

def deltaB (B : Set X) (n : ℕ) : Relative B (n+1) →+ H B n :=
  QuotientAddGroup.lift _ ((cl n).comp (edgeCycle B n)) (fun z h ↦ edge_null z h)

def edge (A B : Set X) (n : ℕ) : Relative B (n+1) →+ Relative (part B A) n :=
  (Pair.restrict _ _).comp (deltaB B n)

theorem delta_box {b : Chain X (n+2)} (hb : Good B b) {c : cycles B n}
    (hc : chains (n+1) (inclusion B) c.val = boundary (n+1) b) :
    deltaB B n (box hb) = cl n c := by
  apply congrArg (cl n)
  apply Subtype.ext
  apply in_injective B (n+1)
  exact (edge_formula ⟨b,hb⟩).trans hc.symm

theorem edge_box (A : Set X) {b : Chain X (n+2)} (hb : Good B b) {c : Chain B (n+1)}
    (hc : chains (n+1) (inclusion B) c = boundary (n+1) b) :
    edge A B n (box hb) = box (A:=part B A) (c:=c) (by
      rw [Good,support_bdy hc]
      exact AddSubgroup.zero_mem _) := by
  rw [edge,AddMonoidHom.comp_apply,delta_box (c:=⟨c,support_bdy hc⟩) hb hc]
  rfl

end Rel

end BUFM.Singular.Central.Join
end


end


-- RedFExact
section


/-! # Exactness of three successive maps for a triple -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {A B D : Set X} {U V : Set Y} {E : Set T} {n : ℕ}

namespace Rel

theorem inside_box {c : Chain B (n+1)} (hc : Good (part B A) c) :
    inside A B n (box hc) = box (c:=chains (n+1) (inclusion B) c) (A:=A)
      (by rw [Good,natural]; exact support_into hc) := rfl

theorem inside_edge (x : Relative B (n+1)) : inside A B n (edge A B n x) = 0 := by
  obtain ⟨c,hc,rfl⟩ := rep x
  obtain ⟨b,hb⟩ := id hc
  rw [edge_box A hc hb,inside_box,zero,hb]
  exact trivial_bdy _ _

theorem edge_exact (h : A ⊆ B) (x : Relative (part B A) n) (hx : inside A B n x = 0) :
    ∃ y, edge A B n y = x := by
  obtain ⟨c,hc,rfl⟩ := rep x
  rw [inside_box,zero] at hx
  obtain ⟨_,⟨b,rfl⟩,a,ha,he⟩ := AddSubgroup.mem_sup.mp hx
  have e : boundary (n+1) b = chains (n+1) (inclusion B) c - a := by
    rw [← he,add_sub_cancel_right]
  have hb : Good B b := by
    rw [Good,e]
    exact (supported B _).sub_mem ⟨c,rfl⟩ (support_mono h _ ha)
  obtain ⟨b',hb'⟩ := id hb
  refine ⟨box hb,?_⟩
  rw [edge_box A hb hb',same]
  apply trivial_support
  apply support_reflect h
  rw [map_sub,hb',e,sub_right_comm,sub_self,zero_sub]
  exact (supported A _).neg_mem ha

theorem res_inside (h : A ⊆ B) (x : Relative (part B A) n) :
    res h n (inside A B n x) = 0 := by
  obtain ⟨c,hc,rfl⟩ := rep x
  rw [inside_box,res_box,zero]
  exact trivial_support ⟨c,rfl⟩

theorem inside_exact (h : A ⊆ B) (x : Relative A n) (hx : res h n x = 0) :
    ∃ y, inside A B n y = x := by
  obtain ⟨c,hc,rfl⟩ := rep x
  rw [res_box,zero] at hx
  obtain ⟨_,⟨b,rfl⟩,_,⟨a,rfl⟩,he⟩ := AddSubgroup.mem_sup.mp hx
  have ha : Good (part B A) a := by
    apply support_reflect h
    rw [← natural]
    rw [Good,←he,map_add,square,zero_add] at hc
    exact hc
  refine ⟨box ha,?_⟩
  rw [inside_box,same,← he,add_comm (boundary (n+1) b),← sub_sub,sub_self]
  simpa using (nulls A _).neg_mem (trivial_bdy A b)

theorem edge_res (h : A ⊆ B) (x : Relative A (n+1)) :
    edge A B n (res h (n+1) x) = 0 := by
  obtain ⟨c,hc,rfl⟩ := rep x
  have hb : Good B c := support_mono h _ hc
  obtain ⟨b,hb'⟩ := id hb
  rw [res_box,edge_box A hb hb',zero]
  exact trivial_support (support_reflect h (by rw [hb']; exact hc))

theorem res_exact (h : A ⊆ B) (x : Relative B (n+1)) (hx : edge A B n x = 0) :
    ∃ y, res h (n+1) y = x := by
  obtain ⟨c,hc,rfl⟩ := rep x
  obtain ⟨a,ha⟩ := id hc
  rw [edge_box A hc ha,zero] at hx
  obtain ⟨_,⟨b,rfl⟩,w,hw,he⟩ := AddSubgroup.mem_sup.mp hx
  have hy : Good A (c - chains (n+2) (inclusion B) b) := by
    rw [Good,map_sub,natural,← ha,← he,map_add,add_sub_cancel_left]
    exact support_into hw
  refine ⟨box hy,?_⟩
  rw [res_box,same,sub_right_comm,sub_self,zero_sub]
  exact (nulls B _).neg_mem (trivial_support ⟨b,rfl⟩)

end Rel

end BUFM.Singular.Central.Join
end


end


-- RedFNatural
section


/-! # Naturality of the maps of the triple -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {A B D : Set X} {U V : Set Y} {E : Set T} {n : ℕ}

namespace Rel

def restrictTo {f : C(X,Y)} (h : Set.MapsTo f B V) : C(B,V) :=
  ⟨fun x ↦ ⟨f x.val,h x.prop⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem restricted {f : C(X,Y)} (h : Set.MapsTo f B V) (k : Set.MapsTo f A U) :
    Set.MapsTo (restrictTo h) (part B A) (part V U) := fun _ t ↦ k t

theorem edge_map {f : C(X,Y)} (h : Set.MapsTo f B V) (k : Set.MapsTo f A U)
    (x : Relative B (n+1)) :
    map (restricted h k) n (edge A B n x) = edge U V n (map h (n+1) x) := by
  obtain ⟨c,hc,rfl⟩ := rep x
  obtain ⟨b,hb⟩ := id hc
  have he : chains (n+1) (inclusion V) (chains (n+1) (restrictTo h) b) =
      boundary (n+1) (chains (n+2) f c) := by
    rw [natural,← hb,←chains_comp,←chains_comp]
    rfl
  rw [edge_box A hc hb,map_box,map_box,edge_box U _ he]

theorem inside_map {f : C(X,Y)} (h : Set.MapsTo f B V) (k : Set.MapsTo f A U)
    (x : Relative (part B A) n) :
    map k n (inside A B n x) = inside U V n (map (restricted h k) n x) := by
  obtain ⟨c,hc,rfl⟩ := rep x
  rw [inside_box,map_box,map_box,inside_box,same,←chains_comp,←chains_comp]
  change _ - chains _ (f.comp (inclusion B)) c ∈ _
  rw [sub_self]
  exact AddSubgroup.zero_mem _

theorem change (h : A ⊆ D) (B : Set X) : part B A ⊆ part B D :=
  fun _ t ↦ h t

theorem edge_part (h : A ⊆ D) (x : Relative B (n+1)) :
    res (change h B) n (edge A B n x) = edge D B n x := by
  obtain ⟨c,hc,rfl⟩ := rep x
  obtain ⟨b,hb⟩ := id hc
  rw [edge_box A hc hb,edge_box D hc hb,res_box]

theorem inside_part (h : A ⊆ D) (x : Relative (part B A) n) :
    res h n (inside A B n x) = inside D B n (res (change h B) n x) := by
  obtain ⟨c,hc,rfl⟩ := rep x
  rw [inside_box,res_box,res_box,inside_box]

theorem self_map {f : C(X,X)} {h : Set.MapsTo f A A} (e : ∀ x, f x = x)
    (x : Relative A n) : map h n x = x := by
  have he : f = ContinuousMap.id X := ContinuousMap.ext e
  subst f
  exact map_id h x

theorem empty (A : Set X) (h : ∀ x, x ∈ A) (y : Relative A n) : y = 0 := by
  apply vanishing _ y
  intro c _
  apply trivial_support
  exact (buildAny (fun _ ↦ True) (fun _ ↦ trivial) c).inside (AddMonoidHom.id _) _
    fun s _ ↦ support_of fun x ↦ h _

end Rel

end BUFM.Singular.Central.Join
end


end


-- RedFBinary
section


/-! # A binary separation lemma for disjoint closed supports -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {A B D : Set X} {U V : Set Y} {E : Set T} {n : ℕ}

namespace Rel

theorem meet {c : Chain X n} (h : c ∈ supported A n) (k : c ∈ supported B n) :
    c ∈ supported (A ∩ B) n := by
  obtain ⟨a,rfl⟩ := h
  have hw := reflects_support (f:=inclusion A) Subtype.val_injective k
  exact support_image hw (inclusion A) (fun x hx ↦ ⟨x.prop,hx⟩)

theorem binary_zero (ha : IsOpen A) (hb : IsOpen B) (e : ∀ x, x ∈ A ∨ x ∈ B)
    {c : Chain X (n+1)} (hc : Good (A ∩ B) c)
    (za : c ∈ nulls A (n+1)) (zb : c ∈ nulls B (n+1)) :
    c ∈ nulls (A ∩ B) (n+1) := by
  obtain ⟨_,⟨a,rfl⟩,p,hp,ea⟩ := AddSubgroup.mem_sup.mp za
  obtain ⟨_,⟨b,rfl⟩,q,hq,eb⟩ := AddSubgroup.mem_sup.mp zb
  obtain ⟨k,hk⟩ := (eventually_small ha hb e (a-b)).exists
  obtain ⟨d,hd,t,ht,et⟩ := AddSubgroup.mem_sup.mp hk
  have pA : cut k (n+1) p ∈ supported A (n+1) := by
    obtain ⟨r,rfl⟩ := hp
    exact ⟨cut k (n+1) r,(cut_chain k _ r).symm⟩
  have qB : cut k (n+1) q ∈ supported B (n+1) := by
    obtain ⟨r,rfl⟩ := hq
    exact ⟨cut k (n+1) r,(cut_chain k _ r).symm⟩
  have em : cut k (n+1) c - boundary (n+1) (cut k (n+2) a-d) ∈ supported (A ∩ B) (n+1) := by
    apply meet
    · rw [map_sub,cut_boundary,←ea,map_add]
      convert (supported A _).add_mem pA (support_edge hd) using 1
      abel
    · have ht' : cut k (n+2) a - d = cut k (n+2) b + t := by
        rw [map_sub] at et
        rw [show cut k (n+2) a = d + t + cut k (n+2) b from (eq_sub_iff_add_eq.mp et).symm]
        abel
      rw [ht',map_add (boundary _),cut_boundary,← eb,map_add]
      convert (supported B _).sub_mem qB (support_edge ht) using 1
      abel
  have h₁ := (nulls (A ∩ B) (n+1)).add_mem (trivial_support em)
    (trivial_bdy _ (cut k (n+2) a-d))
  rw [sub_add_cancel] at h₁
  have h₂ := (nulls (A ∩ B) _).sub_mem h₁ (cut_rel k hc)
  rwa [sub_sub_cancel] at h₂

theorem local_one (ha : IsOpen A) (hb : IsOpen B) (e : ∀ x, x ∈ A ∨ x ∈ B)
    {c : Chain X (n+1)} (hc : Good A c) :
    ∃ d : Chain X (n+1), d ∈ supported B (n+1) ∧ Good (A ∩ B) d ∧ d-c ∈ nulls A (n+1) := by
  obtain ⟨k,hk⟩ := (eventually_small ha hb e c).exists
  obtain ⟨a,hia,b,hib,he⟩ := AddSubgroup.mem_sup.mp hk
  have eq : b = cut k (n+1) c - a := by rw [← he,add_sub_cancel_left]
  refine ⟨b,hib,meet ?_ (support_edge hib),?_⟩
  · rw [eq,map_sub]
    exact (supported A _).sub_mem (cut_valid k hc) (support_edge hia)
  rw [eq,sub_right_comm]
  exact (nulls A _).sub_mem (cut_rel k hc) (trivial_support hia)

end Rel

end BUFM.Singular.Central.Join
end


end


-- RedFSplit
section


/-! # Relative homology with finitely many disjoint closed supports -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {A B D : Set X} {U V : Set Y} {E : Set T} {n : ℕ}

namespace Rel
variable {I : Type z} [Fintype I] {P : I → Set X}

structure Separate (A : Set X) (P : I → Set X) : Prop where
  opened : ∀ i, IsOpen (P i)
  incl : ∀ i, A ⊆ P i
  covers : ∀ x, (∀ i, x ∈ P i) → x ∈ A
  pair : ∀ i j, i ≠ j → ∀ x, x ∈ P i ∨ x ∈ P j

def meetAll (P : I → Set X) (S : Finset I) : Set X := {x | ∀ i ∈ S, x ∈ P i}

omit [TopologicalSpace X] [Fintype I] in
theorem meet_insert (P : I → Set X) (S : Finset I) (i : I) :
    meetAll P (insert i S) = P i ∩ meetAll P S := by
  ext x
  simp [meetAll]

namespace Separate
variable (h : Separate A P)
include h

omit [Fintype I] in
theorem isOpen (S : Finset I) : IsOpen (meetAll P S) := by
  induction S using Finset.induction_on with
  | empty => simp [meetAll]
  | insert i S _ ih => rw [meet_insert]; exact (h.opened i).inter ih

omit [Fintype I] in
theorem cover (S : Finset I) {i : I} (hi : i ∉ S) (x : X) :
    x ∈ P i ∨ x ∈ meetAll P S := by
  by_cases hx : x ∈ P i
  · exact Or.inl hx
  exact Or.inr fun j hj ↦ (h.pair i j (by rintro rfl; contradiction) x).resolve_left hx

omit [Fintype I] in
theorem induct {c : Chain X (n+1)} (hc : Good A c)
    (e : ∀ i, c ∈ nulls (P i) (n+1)) (S : Finset I) : c ∈ nulls (meetAll P S) (n+1) := by
  induction S using Finset.induction_on with
  | empty =>
    exact trivial_support ((buildAny (fun _ ↦ True) (fun _ ↦ trivial) c).inside
      (AddMonoidHom.id _) _ fun s _ ↦ support_of fun x i hi ↦ False.elim (not_mem_empty i hi))
  | @insert i S hi ih =>
    rw [meet_insert]
    exact binary_zero (h.opened i) (h.isOpen S) (h.cover S hi)
      (support_mono (A:=A) (B:=P i ∩ meetAll P S) (fun x hx ↦ ⟨h.incl i hx,fun j _ ↦ h.incl j hx⟩) _ hc) (e i) ih

def split (n : ℕ) : Relative A n →+ ∀ i, Relative (P i) n :=
  { toFun := fun x i ↦ res (h.incl i) n x
    map_zero' := funext fun i ↦ map_zero (res (h.incl i) n)
    map_add' := fun x y ↦ funext fun i ↦ map_add (res (h.incl i) n) x y }

theorem inject : Function.Injective (h.split n) := by
  intro x y e
  rw [←sub_eq_zero] at e ⊢
  rw [←map_sub] at e
  obtain ⟨c,hc,hx⟩ := rep (x-y)
  rw [hx,zero]
  rw [hx] at e
  have E : meetAll P univ = A :=
    Set.Subset.antisymm (fun t ht ↦ h.covers t (fun i ↦ ht i (mem_univ _)))
      fun _ ht i _ ↦ h.incl i ht
  rw [←E]
  apply h.induct hc
  intro i
  have hi : res (h.incl i) n (box hc) = 0 := congrFun e i
  rwa [res_box,zero] at hi

theorem one (i : I) (x : Relative (P i) n) :
    ∃ y : Relative A n, res (h.incl i) n y = x ∧ ∀ j, j ≠ i → res (h.incl j) n y = 0 := by
  obtain ⟨c,hc,rfl⟩ := rep x
  obtain ⟨d,hd,hg,he⟩ := local_one (h.opened i) (h.isOpen (univ.erase i))
    (h.cover _ (not_mem_erase _ _)) hc
  have hy : Good A d := by
    refine support_mono ?_ _ hg
    rintro y ⟨hi,hj⟩
    refine h.covers y fun j ↦ ?_
    by_cases hj' : j = i
    · rwa [hj']
    exact hj j (mem_erase.mpr ⟨hj',mem_univ j⟩)
  refine ⟨box hy,?_,?_⟩
  · rw [res_box,same]
    exact he
  intro j hj
  rw [res_box,zero]
  exact trivial_support (support_mono (A:=meetAll P (univ.erase i))
    (fun _ ht ↦ ht j (mem_erase.mpr ⟨hj,mem_univ j⟩)) _ hd)

theorem bijective (n : ℕ) : Function.Bijective (h.split n) := by
  refine ⟨h.inject,?_⟩
  intro x
  choose y hy hz using fun i ↦ h.one i (x i)
  refine ⟨∑ i, y i,?_⟩
  funext j
  change res (h.incl j) n (∑ i, y i) = _
  rw [map_sum,Fintype.sum_eq_single j (fun i hi ↦ hz i j hi.symm)]
  exact hy _

end Separate
end Rel

end BUFM.Singular.Central.Join
end


end


-- RedFFan
section


/-! # Homology over a finite collection of arms meeting in a common base -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {A B D : Set X} {U V : Set Y} {E : Set T} {n : ℕ}

namespace Rel
variable {I : Type z} [Fintype I] {P : I → Set X}

/-- The closed sets are complements. A is the complement of the union,
B the complement of the common intersection, P i the complement of one arm. -/
structure Fan (A : Set X) (P : I → Set X) (B : Set X) : Prop where
  opened : ∀ i, IsOpen (P i)
  incl : ∀ i, A ⊆ P i
  common : ∀ i, P i ⊆ B
  covers : ∀ x, (∀ i, x ∈ P i) → x ∈ A
  pair : ∀ i j, i ≠ j → ∀ x ∈ B, x ∈ P i ∨ x ∈ P j

namespace Fan
variable (h : Fan A P B)
include h

omit [Fintype I] in
theorem separate : Separate (part B A) (fun i ↦ part B (P i)) where
  opened i := (h.opened i).preimage (inclusion B).continuous
  incl i := change (h.incl i) B
  covers x hs := h.covers x.val hs
  pair i j e x := h.pair i j e x.val x.prop

omit [Fintype I] in
theorem le [Nonempty I] : A ⊆ B :=
  let i := Classical.arbitrary I
  (h.incl i).trans (h.common i)

def slot (i : I) (n : ℕ) : Relative (part B (P i)) n →+ Relative (part B A) n :=
  (AddEquiv.ofBijective _ (h.separate.bijective n)).symm.toAddMonoidHom.comp
    { toFun x := Pi.single i x
      map_zero' := Pi.single_zero _
      map_add' _ _ := Pi.single_add _ _ _ }

theorem slot_eq (i : I) (x : Relative (part B (P i)) n) :
    h.separate.split n (h.slot i n x) = Pi.single i x :=
  (AddEquiv.ofBijective _ (h.separate.bijective n)).apply_symm_apply (Pi.single i x)

theorem full (i : I) (x : Relative (part B (P i)) n) :
    res (change (h.incl i) B) n (h.slot i n x) = x := by
  exact (congrFun (h.slot_eq i x) i).trans (Pi.single_eq_same _ _)

theorem other {i j : I} (e : j ≠ i) (x : Relative (part B (P i)) n) :
    res (change (h.incl j) B) n (h.slot i n x) = 0 :=
  (congrFun (h.slot_eq i x) j).trans (Pi.single_eq_of_ne e _)

theorem determine {x y : Relative (part B A) n}
    (e : ∀ i, res (change (h.incl i) B) n x = res (change (h.incl i) B) n y) :
    x = y := h.separate.inject (funext e)

theorem to_zero {x : Relative (part B A) n}
    (e : ∀ i, res (change (h.incl i) B) n x = 0) : x = 0 :=
  h.determine (fun i ↦ (e i).trans (map_zero _).symm)

theorem read_sum (x : ∀ i, Relative (part B (P i)) n) (j : I) :
    res (change (h.incl j) B) n (∑ i, h.slot i n (x i)) = x j := by
  rw [map_sum,Fintype.sum_eq_single j (fun i hi ↦ h.other hi.symm _),h.full]

theorem rebuild (x : Relative (part B A) n) :
    (∑ i, h.slot i n (res (change (h.incl i) B) n x)) = x :=
  h.determine fun j ↦ h.read_sum (fun i ↦ res (change (h.incl i) B) n x) j

def link (i : I) (n : ℕ) : Relative B (n+1) →+ Relative A n :=
  (inside A B n).comp ((h.slot i n).comp (edge (P i) B n))

theorem sum_zero (x : Relative B (n+1)) :
    (∑ i, h.link i n x) = 0 := by
  simp only [link,AddMonoidHom.comp_apply,←map_sum]
  have he : (∑ i, h.slot i n (edge (P i) B n x)) = edge A B n x :=
    h.determine fun j ↦ (h.read_sum (fun i ↦ edge (P i) B n x) j).trans
      (edge_part (h.incl j) x).symm
  rw [he,inside_edge]

theorem zero_res (i : I) (y : Relative (P i) (n+1)) :
    h.link i n (res (h.common i) (n+1) y) = 0 := by
  rw [link,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,edge_res,map_zero,map_zero]

end Fan
end Rel

end BUFM.Singular.Central.Join
end


end


-- RedFCokernel
section


/-! # Relations among the arm maps, including degree just below local orientation -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {A B D : Set X} {U V : Set Y} {E : Set T} {n : ℕ}
namespace Rel
variable {I : Type z} [Fintype I] {P : I → Set X}

namespace Fan
variable (h : Fan A P B)
include h

theorem generate [Nonempty I] 
    (hi : ∀ i, ∀ x : Relative (P i) n, x = 0)
    (hb : ∀ x : Relative B n, x = 0)
    (x : Relative A n) : ∃ y : I → Relative B (n+1), (∑ i, h.link i n (y i)) = x := by
  obtain ⟨v,rfl⟩ := inside_exact h.le x (hb _)
  choose y hy using fun i ↦ edge_exact (h.common i) (res (change (h.incl i) B) n v) (hi i _)
  refine ⟨y,?_⟩
  simp only [link,AddMonoidHom.comp_apply,←map_sum,hy]
  rw [h.rebuild]

theorem relation [Nonempty I] (y : I → Relative B (n+1))
    (hy : (∑ i, h.link i n (y i)) = 0) :
    ∃ b : Relative B (n+1), ∀ i, ∃ u : Relative (P i) (n+1),
      res (h.common i) (n+1) u = y i - b := by
  simp only [link,AddMonoidHom.comp_apply,←map_sum] at hy
  obtain ⟨b,hb⟩ := edge_exact h.le _ hy
  refine ⟨b,fun i ↦ res_exact (h.common i) _ ?_⟩
  rw [map_sub,←edge_part (h.incl i) b,hb,
    h.read_sum (fun j ↦ edge (P j) B n (y j)),sub_self]

theorem cancel [Nonempty I]
    (hi : ∀ i, Function.Injective (res (h.common i) n))
    (ho : ∀ i, Function.Surjective (res (h.common i) (n+1))) :
    Function.Injective (res h.le n) := by
  intro x y he
  rw [←sub_eq_zero,←map_sub] at he
  obtain ⟨v,hv⟩ := inside_exact h.le _ he
  have hh (i : I) : inside (P i) B n (res (change (h.incl i) B) n v) = 0 := by
    apply hi i
    rw [res_inside,map_zero]
  have hv0 : v = 0 := by
    refine h.to_zero fun i ↦ ?_
    obtain ⟨b,hb⟩ := edge_exact (h.common i) _ (hh i)
    obtain ⟨w,rfl⟩ := ho i b
    exact hb.symm.trans (edge_res _ _)
  rw [←sub_eq_zero,←hv,hv0,map_zero]

theorem lift [Nonempty I] 
    (hi : ∀ i, Function.Surjective (res (h.common i) (n+1))) :
    Function.Surjective (res h.le (n+1)) := by
  intro y
  refine res_exact h.le _ (h.to_zero ?_)
  intro i
  obtain ⟨x,rfl⟩ := hi i y
  rw [edge_part (h.incl i),edge_res]

theorem glue [Nonempty I] (hn : 0 < n)
    (hi : ∀ i, Function.Bijective (res (h.common i) n))
    (ho : ∀ i, Function.Surjective (res (h.common i) (n+1))) :
    Function.Bijective (res h.le n) := by
  refine ⟨h.cancel (fun i ↦ (hi i).1) ho,?_⟩
  cases n with
  | zero => omega
  | succ n => exact h.lift fun i ↦ (hi i).2

end Fan
end Rel

end BUFM.Singular.Central.Join
end


end


-- RedFSlotMap
section


/-! # Equivariance of the arm maps under relabelling -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {A B D : Set X} {U V : Set Y} {E : Set T} {n : ℕ}
namespace Rel
variable {I : Type z} [Fintype I] {P : I → Set X}

namespace Fan
variable (h : Fan A P B)
include h

variable {f : C(X,Y)} {Q : I → Set Y}
theorem slot_map (k : Fan U Q V) (s : Equiv.Perm I)
    (ha : Set.MapsTo f A U) (hb : Set.MapsTo f B V)
    (hp : ∀ j, Set.MapsTo f (P j) (Q (s j))) (i : I) (x : Relative (part B (P i)) n) :
    map (restricted hb ha) n (h.slot i n x) =
      k.slot (s i) n (map (restricted hb (hp i)) n x) := by
  apply k.determine
  intro a
  obtain ⟨j,rfl⟩ := s.surjective a
  rw [← commute (change (h.incl j) B) _ _ (restricted hb (hp j))]
  by_cases hij : j = i
  · subst j
    rw [h.full,k.full]
  rw [h.other hij,map_zero,k.other (s.injective.ne hij)]

theorem link_map (k : Fan U Q V) (s : Equiv.Perm I)
    (ha : Set.MapsTo f A U) (hb : Set.MapsTo f B V)
    (hp : ∀ j, Set.MapsTo f (P j) (Q (s j))) (i : I) (x : Relative B (n+1)) :
    map ha n (h.link i n x) = k.link (s i) n (map hb (n+1) x) := by
  simp only [link,AddMonoidHom.comp_apply]
  rw [inside_map hb ha,h.slot_map k s ha hb hp,edge_map hb (hp i)]

end Fan
end Rel

end BUFM.Singular.Central.Join
end


end


-- RedFDescend
section



/-! # Gluing additive functionals over the common base -/
noncomputable section
namespace BUFM.Singular.Central.Join
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
variable {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    {A B D : Set X} {U V : Set Y} {E : Set T} {n : ℕ}
namespace Rel
variable {I : Type z} [Fintype I] {P : I → Set X}

namespace Fan
variable (h : Fan A P B)
include h

def boundarySum (n : ℕ) : (I → Relative B (n+1)) →+ Relative A n where
  toFun u := ∑ i, h.link i n (u i)
  map_zero' := by simp
  map_add' u v := by simp only [Pi.add_apply,map_add,sum_add_distrib]

theorem descend [Nonempty I] {R : Type w} [AddCommGroup R]
    (hi : ∀ i, ∀ x : Relative (P i) n, x = 0)
    (hb : ∀ x : Relative B n, x = 0)
    (F : I → Relative B (n+1) →+ R)
    (hs : ∀ b, (∑ i, F i b) = 0)
    (hz : ∀ i x, F i (res (h.common i) (n+1) x) = 0) :
    ∃ f : Relative A n →+ R, ∀ i x, f (h.link i n x) = F i x := by
  let G : (I → Relative B (n+1)) →+ R :=
    { toFun y := ∑ i, F i (y i)
      map_zero' := by simp
      map_add' u v := by simp only [Pi.add_apply,map_add,sum_add_distrib] }
  have hk : (h.boundarySum n).ker ≤ G.ker := by
    intro x hx
    obtain ⟨b,t⟩ := h.relation x hx
    have e (i : I) : F i (x i) = F i b := by
      obtain ⟨u,hu⟩ := t i
      rw [←sub_eq_zero,←map_sub,←hu]
      exact hz _ _
    change (∑ i, F i (x i)) = 0
    exact (sum_congr rfl fun i _ ↦ e i).trans (hs b)
  have surj : Function.Surjective (h.boundarySum n) := h.generate hi hb
  let r := (h.boundarySum n).liftOfSurjective (G₃:=R) surj
  refine ⟨r ⟨G,hk⟩,fun i x ↦ ?_⟩
  have e : (r ⟨G,hk⟩).comp (h.boundarySum n) = G :=
    congrArg Subtype.val (r.symm_apply_apply ⟨G,hk⟩)
  have d := DFunLike.congr_fun e (Pi.single i x)
  have e₁ : h.boundarySum n (Pi.single i x) = h.link i n x := by
    change (∑ j, h.link j n ((Pi.single i x : I → Relative B (n+1)) j)) = _
    rw [Fintype.sum_eq_single i,Pi.single_eq_same]
    intro j hj
    rw [Pi.single_eq_of_ne hj,map_zero]
  have e₂ : G (Pi.single i x) = F i x := by
    change (∑ j, F j ((Pi.single i x : I → Relative B (n+1)) j)) = _
    rw [Fintype.sum_eq_single i,Pi.single_eq_same]
    intro j hj
    rw [Pi.single_eq_of_ne hj,map_zero]
  rw [AddMonoidHom.comp_apply,e₁,e₂] at d
  exact d

end Fan
end Rel

end BUFM.Singular.Central.Join
end


end


-- RedGSyzygies
section




/-! # Finite projective resolutions through successive kernels

The bound is quantified over all finite projective presentations.
A lifting argument proves independence of the presentation, including
the direct summand property used after dividing by a parameter.
-/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Syzygy
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

/-- Projective dimension at most `n`, tested on successive finite presentations. -/
def Bound (R : Type u) [CommRing R] :
    ℕ → (M : Type u) → [AddCommGroup M] → [Module R M] → Prop
  | 0, M, _, _ => Projective R M
  | n+1, M, _, _ =>
    ∀ {F : Type u} [AddCommGroup F] [Module R F] [Module.Finite R F] [Projective R F]
      (f : F →ₗ[R] M), Function.Surjective f → Bound R n (LinearMap.ker f)


variable {R : Type u} [CommRing R] {n : ℕ}
    {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]


theorem bound_zero : Bound R 0 M ↔ Projective R M := by rw [Bound]

theorem Bound.down (h : Bound R (n+1) M) [Module.Finite R N] [Projective R N]
    (f : N →ₗ[R] M) (hf : Function.Surjective f) : Bound R n (LinearMap.ker f) := by
  rw [Bound] at h
  exact h f hf

theorem Bound.retract [IsNoetherianRing R] [Module.Finite R N]
    (h : Bound R n N) (i : M →ₗ[R] N) (r : N →ₗ[R] M)
    (hi : ∀ x, r (i x) = x) : Bound R n M := by
  induction n generalizing M N with
  | zero =>
    haveI := bound_zero.mp h
    exact bound_zero.mpr (Projective.of_split i r (LinearMap.ext hi))
  | succ n ih =>
    rw [Bound]
    intro F _ _ _ _ f hf
    obtain ⟨d,g,hg⟩ := Module.Finite.exists_fin' R N
    let j := (i.comp f).coprod (g - i.comp (r.comp g))
    have hj (x : F) (y : Fin d → R) : j (x,y) = i (f x) + (g y - i (r (g y))) := rfl
    have hs : Function.Surjective j := by
      intro y
      obtain ⟨a,ha⟩ := hf (r y)
      obtain ⟨b,hb⟩ := hg y
      exact ⟨(a,b),by rw [hj,ha,hb,add_sub_cancel]⟩
    let a : LinearMap.ker f →ₗ[R] LinearMap.ker j :=
      ((LinearMap.ker f).subtype.prod 0).codRestrict _ (by
        intro x
        change j (x.val,0) = 0
        rw [hj,LinearMap.mem_ker.mp x.property];simp)
    let b : LinearMap.ker j →ₗ[R] LinearMap.ker f :=
      ((LinearMap.fst _ _ _).comp (LinearMap.ker j).subtype).codRestrict _ (by
        intro x
        have ht := congrArg r (LinearMap.mem_ker.mp x.property)
        change f x.val.1 = 0
        rw [show j x.val = _ from hj x.val.1 x.val.2,map_add,map_sub,hi,hi,sub_self,add_zero,map_zero] at ht
        exact ht)
    exact ih (h.down j hs) a b (fun _ ↦ rfl)

theorem Bound.congr [IsNoetherianRing R] [Module.Finite R N]
    (h : Bound R n N) (e : N ≃ₗ[R] M) : Bound R n M :=
  h.retract e.symm.toLinearMap e.toLinearMap e.apply_symm_apply

theorem Bound.prod [IsNoetherianRing R] [Projective R P] (h : Bound R n M) :
    Bound R n (M × P) := by
  cases n with
  | zero =>
    haveI := bound_zero.mp h
    exact bound_zero.mpr inferInstance
  | succ n =>
    rw [Bound]
    intro F _ _ _ _ f hf
    let g := (LinearMap.fst R M P).comp f
    have hg : Function.Surjective g := fun x ↦ by
      obtain ⟨a,ha⟩ := hf (x,0)
      exact ⟨a,by change (f a).1 = _;rw [ha]⟩
    obtain ⟨l,hl⟩ := projective_lifting_property f (LinearMap.inr R M P) hf
    have hl' (x : P) : f (l x) = (0,x) := DFunLike.congr_fun hl x
    let a : LinearMap.ker f →ₗ[R] LinearMap.ker g :=
      (LinearMap.ker f).subtype.codRestrict _ fun x ↦ by
        change (f x.val).1 = 0
        rw [LinearMap.mem_ker.mp x.property];rfl
    let b : LinearMap.ker g →ₗ[R] LinearMap.ker f :=
      ((LinearMap.id - l.comp ((LinearMap.snd R M P).comp f)).comp
        (LinearMap.ker g).subtype).codRestrict _ fun x ↦ by
          change f (x.val - l (f x.val).2) = 0
          rw [map_sub,hl',sub_eq_zero]
          exact Prod.ext (LinearMap.mem_ker.mp x.property) rfl
    apply (h.down g hg).retract a b
    intro x
    apply Subtype.ext
    change x.val - l (f x.val).2 = x.val
    rw [LinearMap.mem_ker.mp x.property];simp

theorem Bound.up [IsNoetherianRing R] [Module.Finite R N] [Projective R N]
    (f : N →ₗ[R] M) (hf : Function.Surjective f) (h : Bound R n (LinearMap.ker f)) :
    Bound R (n+1) M := by
  rw [Bound]
  intro F _ _ _ _ g hg
  obtain ⟨a,ha⟩ := projective_lifting_property f g hf
  obtain ⟨b,hb⟩ := projective_lifting_property g f hg
  have ha' (x : F) : f (a x) = g x := DFunLike.congr_fun ha x
  have hb' (y : N) : g (b y) = f y := DFunLike.congr_fun hb y
  let i : LinearMap.ker g →ₗ[R] LinearMap.ker f × F :=
    ((a.comp (LinearMap.ker g).subtype).codRestrict _ (fun x ↦ by
      change f (a x.val) = 0
      rw [ha',LinearMap.mem_ker.mp x.property])).prod (LinearMap.ker g).subtype
  let r : LinearMap.ker f × F →ₗ[R] LinearMap.ker g :=
    ((b.comp (LinearMap.ker f).subtype).coprod (LinearMap.id - b.comp a)).codRestrict _
      (fun x ↦ by
        change g (b x.1.val + (x.2 - b (a x.2))) = 0
        rw [map_add,hb',map_sub,hb',ha',LinearMap.mem_ker.mp x.1.property,sub_self,add_zero])
  apply (h.prod (P:=F)).retract i r
  intro x
  apply Subtype.ext
  change b (a x.val) + (x.val - b (a x.val)) = x.val
  abel

end BUFM.Geometry.Syzygy
end

end


-- RedGChange
section


/-! # Kernels and extension of scalars for short projective presentations -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Syzygy
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {R : Type u} [CommRing R] {n : ℕ}
    {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]


variable (B : Type u) [CommRing B] [Algebra R B]

def changeKernel (f : N →ₗ[R] M) (hf : Function.Surjective f)
    (hi : Function.Injective ((LinearMap.ker f).subtype.baseChange B)) :
    B ⊗[R] (LinearMap.ker f) ≃ₗ[B] LinearMap.ker (f.baseChange B) := by
  have he : Function.Exact ((LinearMap.ker f).subtype.baseChange B) (f.baseChange B) :=
    lTensor_exact B (LinearMap.exact_subtype_ker_map f) hf
  exact (LinearEquiv.ofInjective _ hi).trans (LinearEquiv.ofEq _ _ he.linearMap_ker_eq.symm)

theorem Bound.base [IsNoetherianRing R] [IsNoetherianRing B] [Module.Finite R M]
    (C : (X : Type u) → [AddCommGroup X] → [Module R X] → Prop)
    (stable : ∀ {X : Type u} [AddCommGroup X] [Module R X] {m : ℕ}
      (f : (Fin m → R) →ₗ[R] X), C X →
        C (LinearMap.ker f) ∧ Function.Injective ((LinearMap.ker f).subtype.baseChange B))
    (h : Bound R n M) (hc : C M) : Bound B n (B ⊗[R] M) := by
  induction n generalizing M with
  | zero =>
    haveI := bound_zero.mp h
    exact bound_zero.mpr inferInstance
  | succ n ih =>
    obtain ⟨k,f,hf⟩ := Module.Finite.exists_fin' R M
    obtain ⟨hs,hi⟩ := stable f hc
    exact Bound.up (f.baseChange B) (f.lTensor_surjective B hf)
      ((ih (h.down f hf) hs).congr (changeKernel B f hf hi))

theorem Bound.flat [IsNoetherianRing R] [IsNoetherianRing B] [Module.Finite R M]
    [Module.Flat R B] (h : Bound R n M) : Bound B n (B ⊗[R] M) := by
  refine h.base B (fun _ ↦ True) ?_ trivial
  intro X _ _ m f _
  exact ⟨trivial,Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)⟩

abbrev reduce (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M] :
    M →ₗ[R] (R ⧸ I) ⊗[R] M := TensorProduct.mk R (R ⧸ I) M 1

theorem reduce_onto (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M] :
    Function.Surjective (reduce I M) := by
  intro x
  obtain ⟨y,hy⟩ := (TensorProduct.quotTensorEquivQuotSMul M I).symm.surjective x
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨z,by rw [TensorProduct.quotTensorEquivQuotSMul_symm_mk] at hy;exact hy⟩

theorem reduce_zero (I : Ideal R) (x : M) :
    reduce I M x = 0 ↔ x ∈ I • (⊤ : Submodule R M) := by
  change 1 ⊗ₜ[R] x = (0 : (R ⧸ I) ⊗[R] M) ↔ _
  rw [← TensorProduct.quotTensorEquivQuotSMul_symm_mk,
    LinearEquiv.map_eq_zero_iff,Submodule.Quotient.mk_eq_zero]

theorem reduce_regular (x : R) (y : M) :
    reduce (Ideal.span {x}) M y = 0 ↔ ∃ z : M, x • z = y := by
  rw [reduce_zero,Submodule.ideal_span_singleton_smul]
  simp [Submodule.mem_smul_pointwise_iff_exists]

def Cancels (x : R) (M : Type u) [AddCommGroup M] [Module R M] :=
  ∀ y : M, x • y = 0 → y = 0

theorem Cancels.free {x : R} (hr : Cancels x R) (m : ℕ) (V : Submodule R (Fin m → R)) :
    Cancels x V := by
  intro y hy
  apply Subtype.ext
  funext i
  exact hr (y.val i) (congrFun (congrArg Subtype.val hy) i)

theorem Cancels.mono {x : R} (f : N →ₗ[R] M) (h : Cancels x M) :
    Function.Injective ((LinearMap.ker f).subtype.baseChange (R ⧸ Ideal.span {x})) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨z,rfl⟩ := reduce_onto _ _ y
  have hh := (reduce_regular x z.val).mp hy
  obtain ⟨w,hw⟩ := hh
  have hg : f w = 0 := h (f w) (by rw [← map_smul,hw];exact z.property)
  exact (reduce_regular x z).mpr ⟨⟨w,hg⟩,Subtype.ext hw⟩

theorem Bound.reduceAt [IsNoetherianRing R] [Module.Finite R M]
    {x : R} (h : Bound R n M) (hr : Cancels x R) (hm : Cancels x M) :
    Bound (R ⧸ Ideal.span {x}) n ((R ⧸ Ideal.span {x}) ⊗[R] M) := by
  refine h.base _ (Cancels x) ?_ hm
  intro X _ _ m f hf
  exact ⟨hr.free _ _,hf.mono f⟩


end BUFM.Geometry.Syzygy
end

end


-- RedGLiftFree
section


/-! # Lifting projectivity and finite projective dimension through a regular element -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Syzygy
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {R : Type u} [CommRing R] {n : ℕ}
    {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]

variable [IsLocalRing R] [Module.Finite R M]

theorem lift_surjective {I : Ideal R} (hi : I ≤ maximalIdeal R)
    (f : N →ₗ[R] M) (hf : Function.Surjective (f.baseChange (R ⧸ I))) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top,eq_top_iff]
  rw [← jacobson_eq_maximalIdeal _ bot_ne_top] at hi
  apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hi
  intro x _
  obtain ⟨y,hy⟩ := hf (reduce I _ x)
  obtain ⟨z,rfl⟩ := reduce_onto _ _ y
  refine Submodule.mem_sup.mpr ⟨f z,⟨z,rfl⟩,x - f z,?_,by abel⟩
  rw [← reduce_zero,map_sub,sub_eq_zero]
  exact hy.symm

theorem lift_basis {I : Ideal R} (hi : I ≤ maximalIdeal R)
    [Free (R ⧸ I) ((R ⧸ I) ⊗[R] M)] :
    ∃ d : ℕ, ∃ f : (Fin d → R) →ₗ[R] M, Function.Surjective f ∧
      Function.Injective (f.baseChange (R ⧸ I)) := by
  haveI := Ideal.Quotient.nontrivial (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hi)
  let B := R ⧸ I
  let b := Module.finBasis B (B ⊗[R] M)
  let d := finrank B (B ⊗[R] M)
  let e := Pi.basisFun R (Fin d)
  choose v hv using fun i ↦ reduce_onto I M (b i)
  let f : (Fin d → R) →ₗ[R] M := e.constr R v
  have h : f.baseChange B = ((e.baseChange B).equiv b (Equiv.refl _)).toLinearMap := by
    apply (e.baseChange B).ext
    intro i
    rw [LinearEquiv.coe_coe,Basis.equiv_apply,Basis.baseChange_apply,LinearMap.baseChange_tmul]
    change 1 ⊗ₜ[R] (e.constr R v (e i)) = b i
    rw [Basis.constr_basis]
    exact hv i
  have hh : Function.Bijective (f.baseChange B) := by rw [h];exact LinearEquiv.bijective _
  exact ⟨d,f,lift_surjective hi f hh.2,hh.1⟩

variable [IsNoetherianRing R] {x : R}

theorem lift_projective (hx : x ∈ maximalIdeal R) (hm : Cancels x M)
    (h : Projective (R ⧸ Ideal.span {x}) ((R ⧸ Ideal.span {x}) ⊗[R] M)) :
    Projective R M := by
  let I := Ideal.span {x}
  have hi : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr hx
  haveI := Ideal.Quotient.nontrivial (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hi)
  haveI := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  haveI := Module.free_of_flat_of_isLocalRing (R:=R ⧸ I) (P:=(R ⧸ I) ⊗[R] M)
  obtain ⟨d,f,hf,hj⟩ := lift_basis (M:=M) hi
  have he : LinearMap.ker f = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I _ (IsNoetherian.noetherian _)
    · intro y hy
      let z : LinearMap.ker f := ⟨y,hy⟩
      change z.val ∈ I • LinearMap.ker f
      rw [← Submodule.mem_smul_top_iff,← reduce_zero]
      apply hm.mono f
      rw [map_zero]
      change reduce I _ y = 0
      apply hj
      rw [map_zero]
      change reduce I _ (f y) = 0
      rw [LinearMap.mem_ker.mp hy,map_zero]
    · rwa [jacobson_eq_maximalIdeal _ bot_ne_top]
  exact Projective.of_equiv (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp he,hf⟩)

theorem Bound.lift (hx : x ∈ maximalIdeal R) (hr : Cancels x R) (hm : Cancels x M)
    (h : Bound (R ⧸ Ideal.span {x}) n ((R ⧸ Ideal.span {x}) ⊗[R] M)) :
    Bound R n M := by
  induction n generalizing M with
  | zero => exact bound_zero.mpr (lift_projective hx hm (bound_zero.mp h))
  | succ n ih =>
    obtain ⟨d,f,hf⟩ := Module.Finite.exists_fin' R M
    apply Bound.up f hf
    apply ih (hr.free _ _)
    exact (h.down (f.baseChange _) (f.lTensor_surjective _ hf)).congr
      (changeKernel _ f hf (hm.mono f)).symm

end BUFM.Geometry.Syzygy
end

end


-- RedGParameters
section



/-! # Cutting a regular local ring using Krull height alone

The auxiliary parameter argument only needs the height theorem, so
it is independent of the formula for dimensions of complete domains.
-/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Syzygy
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {R : Type u} [CommRing R] {n : ℕ}
    {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]

open FlatCut Parameters
variable [IsLocalRing R] [IsNoetherianRing R] {v : Fin n → R}

theorem generated (hv : maximalIdeal R = equations v) : ringKrullDim R ≤ n := by
  have h : maximalIdeal R ∈ (equations v).minimalPrimes := by
    rw [← hv]
    exact ⟨⟨inferInstance,le_rfl⟩,fun _ h _ ↦ h.2⟩
  have hu := HeightBound.height n v _ h
  rwa [localization_max _ le_rfl] at hu

theorem dimension_one (hd : ringKrullDim R = ↑(n+1)) {x : R} (hx : x ∈ maximalIdeal R)
    (hu : ringKrullDim (R ⧸ Ideal.span {x}) ≤ n) :
    ringKrullDim (R ⧸ Ideal.span {x}) = n := by
  let z := fun _ : Fin 1 ↦ x
  have hz : equations z = Ideal.span {x} := by rw [equations,Set.range_const]
  rw [← hz] at hu ⊢
  have hn : equations z ≠ ⊤ := by
    rw [hz]
    exact ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  haveI := Ideal.Quotient.nontrivial hn
  haveI := IsLocalRing.of_surjective' (Ideal.Quotient.mk (equations z)) Ideal.Quotient.mk_surjective
  obtain ⟨d,he⟩ := HeightBound.finite_dimension (R:=R ⧸ equations z)
  obtain ⟨w,hw⟩ := FlatCut.lift hn he
  have hh := HeightBound.height _ w _ hw
  rw [localization_max _ le_rfl,hd,Nat.cast_le] at hh
  exact le_antisymm hu (by rw [he,Nat.cast_le];omega)

theorem choose (hd : ringKrullDim R = ↑(n+1)) {a : R}
    (hv : maximalIdeal R = aug (equations v) a) :
    ∃ x ∈ maximalIdeal R, (∀ P ∈ (⊥ : Ideal R).minimalPrimes, x ∉ P) ∧
      ringKrullDim (R ⧸ Ideal.span {x}) = n ∧
      ∃ _ : IsLocalRing (R ⧸ Ideal.span {x}), ∃ w : Fin n → R ⧸ Ideal.span {x},
        maximalIdeal _ = equations w := by
  let ht := Ideal.finite_minimalPrimes_of_isNoetherianRing R (⊥ : Ideal R)
  have h : ∀ P ∈ ht.toFinset, P.IsPrime ∧ ¬ aug (equations v) a ≤ P := by
    intro P hp
    have hp' := ht.mem_toFinset.mp hp
    haveI := hp'.1.1
    refine ⟨hp'.1.1,fun h ↦ ?_⟩
    rw [← hv] at h
    have hc := HeightBound.height 0 (Fin.elim0 : Fin 0 → R) P (by rwa [empty_equations])
    rw [localization_max _ h,hd,Nat.cast_le] at hc
    omega
  obtain ⟨t,ht',he⟩ := avoid_coset h
  let x := a+t
  have hb : maximalIdeal R = aug (equations v) x := by unfold x;rwa [adjust_aug ht']
  have hx : x ∈ maximalIdeal R := by rw [hb];exact in_aug
  have hn : Ideal.span {x} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  let q := Ideal.Quotient.mk (Ideal.span {x})
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  haveI := Ideal.Quotient.nontrivial hn
  haveI := IsLocalRing.of_surjective' q hs
  have hz : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hg := generators_quotient hs hz hb
  exact ⟨x,hx,fun P hp ↦ he P (ht.mem_toFinset.mpr hp),
    dimension_one hd hx (generated hg),inferInstance,_,hg⟩

theorem domain (hd : ringKrullDim R = n) (hv : maximalIdeal R = equations v) :
    IsDomain R := by
  induction n generalizing R with
  | zero =>
    rw [empty_equations] at hv
    exact domain_of_bot (by rw [← hv];infer_instance)
  | succ n ih =>
    cases v using Fin.consCases with
    | h a v =>
      rw [equations_cons,sup_comm] at hv
      obtain ⟨x,hx,hm,hq,hl,w,hw⟩ := choose hd (a:=a) (v:=v) hv
      haveI := hl
      exact prime_parameter hx hm (ih hq hw)

end BUFM.Geometry.Syzygy
end

end


-- RedGGlobalResolution
section


/-! # Finite projective dimension over a regular local ring -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Syzygy
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {R : Type u} [CommRing R] {n : ℕ}
    {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]

open FlatCut Parameters

theorem cancel_of_regular {x : R} (h : RegularMod ⊥ x) : Cancels x R := by
  intro y hy
  exact Ideal.mem_bot.mp (h (mem_colon.mpr (Ideal.mem_bot.mpr (by rw [mul_comm];exact hy))))

theorem resolve [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]
    (hd : ringKrullDim R = n)
    (v : Fin n → R) (hv : maximalIdeal R = equations v) :
    Bound R n M := by
  induction n generalizing R M with
  | zero =>
    rw [empty_equations] at hv
    letI := (isField_iff_maximalIdeal_eq.mpr hv).toField
    exact bound_zero.mpr inferInstance
  | succ n ih =>
    have hr := domain hd hv
    cases v using Fin.consCases with
    | h a v =>
      rw [equations_cons,sup_comm] at hv
      obtain ⟨x,hx,hm,hq,hl,w,hw⟩ := Syzygy.choose hd (a:=a) (v:=v) hv
      haveI := hl
      have hc := cancel_of_regular (initial_regular hm hr)
      obtain ⟨d,f,hf⟩ := Module.Finite.exists_fin' R M
      apply Bound.up f hf
      apply Bound.lift hx hc (hc.free _ _)
      exact ih hq w hw

end BUFM.Geometry.Syzygy
end

end


-- RedGSocle
section


/-! # The socle test and choice of a parameter outside the square

If a nonzero socle element annihilates a finite module of finite
projective dimension, successive minimal covers force the module to
vanish. Applied to the maximal ideal this gives a regular parameter
outside its square, unless the ring is already a field.
-/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Syzygy
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {R : Type u} [CommRing R] {n : ℕ}
    {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]

open FlatCut
variable [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]

omit [IsNoetherianRing R] in
theorem minimal_cover :
    ∃ d : ℕ, ∃ f : (Fin d → R) →ₗ[R] M, Function.Surjective f ∧
      LinearMap.ker f ≤ maximalIdeal R • (⊤ : Submodule R (Fin d → R)) := by
  letI : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  obtain ⟨d,f,hf,hj⟩ := lift_basis (M:=M) (I:=maximalIdeal R) le_rfl
  refine ⟨d,f,hf,?_⟩
  intro y hy
  rw [← reduce_zero]
  apply hj
  rw [map_zero]
  change reduce (maximalIdeal R) _ (f y) = 0
  rw [LinearMap.mem_ker.mp hy,map_zero]

omit [IsNoetherianRing R] in
theorem zero_of_projective {s : R} (hs : s ≠ 0) (h : Projective R M)
    (ha : ∀ x : M, s • x = 0) : Subsingleton M := by
  haveI := Module.free_of_flat_of_isLocalRing (R:=R) (P:=M)
  by_contra! h
  haveI := not_subsingleton_iff_nontrivial.mp h
  exact hs (eq_of_smul_eq_smul fun x : M ↦ (ha x).trans (zero_smul R x).symm)

theorem zero_of_socle {s : R} (hs : s ≠ 0) (he : ∀ x ∈ maximalIdeal R, s*x = 0)
    (h : Bound R n M) (ha : ∀ x : M, s • x = 0) : Subsingleton M := by
  induction n generalizing M with
  | zero => exact zero_of_projective hs (bound_zero.mp h) ha
  | succ n ih =>
    obtain ⟨d,f,hf,hj⟩ := minimal_cover (R:=R) (M:=M)
    have hi : Subsingleton (LinearMap.ker f) := by
      apply ih (h.down f hf)
      intro x
      apply Subtype.ext
      change s • x.val = 0
      refine Submodule.smul_induction_on (p:=fun z ↦ s • z = 0) (hj x.property) ?_ ?_
      · intro r hr y _
        rw [← mul_smul,he _ hr,zero_smul]
      · intro x y a b
        rw [smul_add,a,b,add_zero]
    have hinj := LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp hi)
    exact zero_of_projective hs
      (Projective.of_equiv (LinearEquiv.ofBijective f ⟨hinj,hf⟩)) ha

theorem no_socle (hn : maximalIdeal R ≠ ⊥) (h : Bound R n (maximalIdeal R)) :
    maximalIdeal R ∉ associated (⊥ : Ideal R) := by
  rintro ⟨_,s,hs,he⟩
  have hk (x : R) (hx : x ∈ maximalIdeal R) : s*x = 0 := by
    rw [mul_comm]
    exact Ideal.mem_bot.mp (mem_colon.mp (show x ∈ colon ⊥ s from by rwa [he]))
  exact hn (Submodule.subsingleton_iff_eq_bot.mp
    (zero_of_socle (show s ≠ 0 from fun e ↦ hs (Ideal.mem_bot.mpr e)) hk h
      (fun x ↦ Subtype.ext (hk x.val x.property))))

theorem regular_choice (hn : maximalIdeal R ≠ ⊥) (h : Bound R n (maximalIdeal R)) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ RegularMod ⊥ x := by
  let m := maximalIdeal R
  let S := associated (⊥ : Ideal R)
  have hs : (insert (m^2) S).Finite := (associated_finite _).insert _
  have hh : ¬ (m : Set R) ⊆ ⋃ i ∈ (↑hs.toFinset : Set (Ideal R)), ((id i : Ideal R) : Set R) := by
    rw [Ideal.subset_union_prime (s:=hs.toFinset) (f:=id) (m^2) (m^2) (by
      intro i hi hne _
      rw [Set.Finite.mem_toFinset,Set.mem_insert_iff] at hi
      exact (hi.resolve_left hne).1)]
    rintro ⟨P,hP,hsub⟩
    rw [Set.Finite.mem_toFinset,Set.mem_insert_iff] at hP
    rcases hP with rfl|hP
    · apply hn
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m _ (IsNoetherian.noetherian _)
      · rw [id_eq,pow_two] at hsub
        exact hsub
      · rw [jacobson_eq_maximalIdeal _ bot_ne_top]
    · have he := (maximalIdeal.isMaximal R).eq_of_le hP.1.ne_top hsub
      exact no_socle hn h (he.symm ▸ hP)
  obtain ⟨x,hx,ht⟩ := Set.not_subset.mp hh
  have hv (P : Ideal R) (hp : P ∈ insert (m^2) S) : x ∉ P :=
    fun he ↦ ht (Set.mem_iUnion₂.mpr ⟨P,hs.mem_toFinset.mpr hp,he⟩)
  exact ⟨x,hx,hv _ (Set.mem_insert ..),
    regular_of_avoids (fun P hp ↦ hv P (Set.mem_insert_of_mem _ hp))⟩

end BUFM.Geometry.Syzygy
end

end
