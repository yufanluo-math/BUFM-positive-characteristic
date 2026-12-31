import CoreBatch10102
import CoreBatch10099
import CoreBatch00113
import CoreBatch00744
import CoreBatch00248
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import CoreBatch00258
import Mathlib.Data.Fintype.Pigeonhole
import CoreBatch00297
import VShear
import CoreBatch10118


-- RProjection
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

open Matrix Jacquet Jacquet.Factors Filter Topology
namespace Orbit
open Mackey
variable {K V W G : Type u} [Field K] [CharZero K] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {r : G →* End K V} {s : G →* End K W} 
    {L M N : Subgroup G} {x y z : V} {w : W}

structure Projects (r : G →* End K V) (L : Subgroup G) (x y : V) : Prop where
  modif : y-x ∈ Delta r L
  fixed : ∀ l ∈ L, r l y = y

theorem choose_project (hr : LocallyFixed r) (hl : IsCompact (L : Set G)) (x : V) :
    ∃ y, Projects r L x y := by
  obtain ⟨y,hf,he⟩ := average_mod (hr.compact _ hl) x
  exact ⟨y,by simpa only [neg_sub] using (Delta r L).neg_mem he,fun l h ↦ hf ⟨_,h⟩⟩

theorem Projects.unique (h : Projects r L x y) (hr : LocallyFixed r)
    (hl : IsCompact (L : Set G)) (h' : Projects r L x z) : y = z := by
  apply sub_eq_zero.mp
  apply fixed_injective (hr.compact _ hl)
  · simpa using (Delta r L).sub_mem h.modif h'.modif
  intro a
  change r a.val (y-z) = _
  rw [map_sub,h.fixed _ a.prop,h'.fixed _ a.prop]

def project (hr : LocallyFixed r) (hl : IsCompact (L : Set G)) : End K V where
  toFun x := (choose_project hr hl x).choose
  map_add' x y := by
    have h (x) := (choose_project hr hl x).choose_spec
    apply (h _).unique hr hl
    refine ⟨?_,fun l h' ↦ ?_⟩
    · rw [add_sub_add_comm]
      exact (Delta _ _).add_mem (h x).modif (h y).modif
    rw [map_add,(h x).fixed _ h',(h y).fixed _ h']
  map_smul' a x := by
    have h (x) := (choose_project hr hl x).choose_spec
    apply (h _).unique hr hl
    refine ⟨?_,fun l h' ↦ ?_⟩
    · rw [RingHom.id_apply,← smul_sub]
      exact (Delta _ _).smul_mem a (h x).modif
    rw [map_smul,(h x).fixed _ h']

theorem projects (hr : LocallyFixed r) (hl : IsCompact (L : Set G)) (x : V) :
    Projects r L x (project hr hl x) := (choose_project hr hl x).choose_spec

theorem Projects.equal (hy : Projects r L x y) {g h : G}
    (he : g⁻¹*h ∈ L) : r g y = r h y := by
  simpa only [← End.mul_apply,← map_mul,mul_inv_cancel_left] using
    (congrArg (r g) (hy.fixed _ he)).symm

theorem Projects.map (hy : Projects r L x y) (p : V →ₗ[K] W)
    (f : G → G) (hm : ∀ g ∈ L, f g ∈ M) (ho : ∀ g ∈ M, ∃ h ∈ L, f h = g)
    (he : ∀ g ∈ L, ∀ x, p (r g x) = s (f g) (p x)) : Projects s M (p x) (p y) := by
  have hle : Delta r L ≤ (Delta s M).comap p := by
    apply delta_le
    intro g hg x
    change p (r g x - x) ∈ Delta s M
    rw [map_sub,he _ hg]
    exact diff _ (hm _ hg) _
  refine ⟨by rw [← map_sub]; exact hle hy.modif,?_⟩
  intro g hg
  obtain ⟨h,hh,rfl⟩ := ho g hg
  rw [← he _ hh,hy.fixed _ hh]

theorem trace_fixed (hy : Projects r L x y) [Fintype (M ⧸ L.subgroupOf M)] (m : M) :
    r m.val (∑ q : M ⧸ L.subgroupOf M, r q.out.val y) =
      ∑ q : M ⧸ L.subgroupOf M, r q.out.val y := by
  rw [map_sum]
  apply Fintype.sum_equiv (MulAction.toPerm (β:=M ⧸ L.subgroupOf M) m)
  intro q
  let p := (MulAction.toPerm (β:=M ⧸ L.subgroupOf M) m) q
  have he : (↑(m*q.out) : M ⧸ L.subgroupOf M) = ↑p.out := by
    rw [QuotientGroup.out_eq']
    change m • (↑q.out : M ⧸ L.subgroupOf M) = _
    rw [QuotientGroup.out_eq']
    rfl
  rw [← End.mul_apply,← map_mul]
  have hh := QuotientGroup.eq.mp he
  exact hy.equal hh

theorem trace_eq (hr : LocallyFixed r) (hy : Projects r L x y) (hz : Projects r M x z)
    (hl : L ≤ M) (hc : IsCompact (M : Set G)) [Fintype (M ⧸ L.subgroupOf M)] :
    ∑ q : M ⧸ L.subgroupOf M, r q.out.val y = (L.relindex M : K) • z := by
  apply sub_eq_zero.mp
  apply fixed_injective (hr.compact M hc)
  · have he : (L.relindex M : K) • z = ∑ _ : M ⧸ L.subgroupOf M, z := by
      rw [Subgroup.relindex,Subgroup.index_eq_card,Nat.card_eq_fintype_card,
        Nat.cast_smul_eq_nsmul,Finset.sum_const,Finset.card_univ]
    rw [he,← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    have hh := (Delta r M).sub_mem (delta_mono _ hl hy.modif) hz.modif
    simpa using (Delta r M).add_mem (diff _ q.out.prop y) hh
  intro a
  change r a.val (_-_) = _
  rw [map_sub,trace_fixed hy a,map_smul,hz.fixed _ a.prop]

end Orbit
end BUFM.LLC
end

end


-- RStabilize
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

open Matrix Jacquet Jacquet.Factors Filter Topology
namespace Orbit
open Mackey
variable {K V W G : Type u} [Field K] [CharZero K] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {r : G →* End K V} {s : G →* End K W} 
    {L M N : Subgroup G} {x y z : V} {w : W}

abbrev Ball {G : Type u} [Group G] [TopologicalSpace G] (L : Subgroup G) := Chunk ⊤ L

theorem extend_ball (hl : Ball L) (hU : LocallyBounded (⊤:Subgroup G)) (S : Set G)
    (hs : IsCompact S) : ∃ M, Ball M ∧ L ≤ M ∧ S ⊆ M := by
  obtain ⟨M,hm,hc,he⟩ := hU _ (hl.compact.union hs) (fun _ _ ↦ trivial)
  have h : L ≤ M := fun _ hl ↦ he (.inl hl)
  exact ⟨M,⟨hm,hc,Subgroup.isOpen_mono (fun _ h' ↦ h h') hl.isOpen⟩,h,
    fun _ hy ↦ he (.inr hy)⟩

variable (hr : LocallyFixed r) (B : V →ₗ[K] W →ₗ[K] K)
    {L₀ : Subgroup G} (h₀ : Ball L₀) (hU : LocallyBounded (⊤:Subgroup G))
    {a b : K}

def Located (hr : LocallyFixed r) (B : V →ₗ[K] W →ₗ[K] K)
    (hl : Ball L) (x : V) (w : W) : Prop :=
  ∀ g ∉ L, B (r g (project hr hl.compact x)) w = 0

def Stabilizes (hr : LocallyFixed r) (B : V →ₗ[K] W →ₗ[K] K)
    (L₀ : Subgroup G) (x : V) (w : W) (a : K) : Prop :=
  ∃ L, Ball L ∧ ∀ M, ∀ hm : Ball M, L ≤ M →
    volume K M L₀ * B (project hr hm.compact x) w = a

theorem Located.stable {hr : LocallyFixed r} {B : V →ₗ[K] W →ₗ[K] K}
    {hl : Ball L} (h : Located hr B hl x w) (h₀ : Ball L₀) :
    Stabilizes hr B L₀ x w (volume K L L₀ * B (project hr hl.compact x) w) := by
  refine ⟨L,hl,fun M hm hle ↦ ?_⟩
  letI := hl.finite hm
  letI := Fintype.ofFinite (M ⧸ L.subgroupOf M)
  let u := project hr hl.compact x
  let v := project hr hm.compact x
  have he : ∑ q : M ⧸ L.subgroupOf M, r q.out.val u = (L.relindex M : K) • v :=
    trace_eq hr (projects _ _ _) (projects _ _ _) hle hm.compact
  let p := B.flip w
  have hh := congrArg p he
  rw [map_sum,map_smul,smul_eq_mul] at hh
  let q₀ : M ⧸ L.subgroupOf M := ↑(1:M)
  have hh' : ∑ q : M ⧸ L.subgroupOf M, p (r q.out.val u) = p u := by
    rw [Finset.sum_eq_single q₀]
    · have hq : (↑q₀.out : M ⧸ L.subgroupOf M) = ↑(1:M) := QuotientGroup.out_eq' _
      have hn := QuotientGroup.eq.mp hq
      have ht : r q₀.out.val u = r (1:M).val u := (projects hr hl.compact x).equal hn
      rw [ht,Subgroup.coe_one,map_one,End.one_apply]
    · intro q _ hq
      apply h
      intro hn
      apply hq
      rw [← QuotientGroup.out_eq' q]
      apply QuotientGroup.eq.mpr
      change q.out.val⁻¹ * 1 ∈ L
      rw [mul_one]
      exact L.inv_mem hn
    simp
  rw [hh'] at hh
  change volume K M L₀ * p v = volume K L L₀ * p u
  rw [hh,← hm.cocycle hl h₀,volume_mono hle]
  ring

theorem Stabilizes.unique {hr : LocallyFixed r} {B : V →ₗ[K] W →ₗ[K] K}
    (ha : Stabilizes hr B L₀ x w a) (hb : Stabilizes hr B L₀ x w b)
    (hU : LocallyBounded (⊤:Subgroup G)) : a = b := by
  obtain ⟨L,hl,ha⟩ := ha
  obtain ⟨M,hm,hb⟩ := hb
  obtain ⟨N,hn,h₁,h₂⟩ := common_chunk hU hl hm
  exact (ha _ hn h₁).symm.trans (hb _ hn h₂)

end Orbit
end BUFM.LLC
end

end


-- RIntegrate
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

open Matrix Jacquet Jacquet.Factors Filter Topology
namespace Orbit
open Mackey
variable {K V W G : Type u} [Field K] [CharZero K] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {r : G →* End K V} {s : G →* End K W} 
    {L M N : Subgroup G} {x y z : V} {w : W}
variable (hr : LocallyFixed r) (B : V →ₗ[K] W →ₗ[K] K)
    {L₀ : Subgroup G} (h₀ : Ball L₀) (hU : LocallyBounded (⊤:Subgroup G))
    {a b : K}

include hU in
theorem integrate (hloc : ∀ x w, ∃ L, ∃ hl : Ball L, Located hr B hl x w)
    (h₀ : Ball L₀) :
    ∃ F : V →ₗ[K] W →ₗ[K] K, ∀ x w, Stabilizes hr B L₀ x w (F x w) := by
  have hs (x : V) (w : W) : ∃ a, Stabilizes hr B L₀ x w a := by
    obtain ⟨L,hl,he⟩ := hloc x w
    exact ⟨_,he.stable h₀⟩
  choose f hf using hs
  let A (x : V) : W →ₗ[K] K :=
    { toFun := f x
      map_add' := by
        intro y z
        apply (hf x (y+z)).unique _ hU
        obtain ⟨L,hl,h₁⟩ := hf x y
        obtain ⟨M,hm,h₂⟩ := hf x z
        obtain ⟨N,hn,h₃,h₄⟩ := common_chunk hU hl hm
        refine ⟨N,hn,fun D hd he ↦ ?_⟩
        rw [map_add,_root_.mul_add,h₁ _ hd (h₃.trans he),h₂ _ hd (h₄.trans he)]
      map_smul' := by
        intro a y
        apply (hf x (a • y)).unique _ hU
        obtain ⟨L,hl,h₁⟩ := hf x y
        refine ⟨L,hl,fun D hd he ↦ ?_⟩
        rw [map_smul,smul_eq_mul,mul_left_comm,h₁ _ hd he,RingHom.id_apply,smul_eq_mul] }
  refine ⟨⟨⟨A,?_⟩,?_⟩,hf⟩
  · intro x y
    apply LinearMap.ext
    intro w
    change f (x+y) w = f x w + f y w
    apply (hf (x+y) w).unique _ hU
    obtain ⟨L,hl,h₁⟩ := hf x w
    obtain ⟨M,hm,h₂⟩ := hf y w
    obtain ⟨N,hn,h₃,h₄⟩ := common_chunk hU hl hm
    refine ⟨N,hn,fun D hd he ↦ ?_⟩
    rw [map_add,map_add,LinearMap.add_apply,_root_.mul_add,h₁ _ hd (h₃.trans he),h₂ _ hd (h₄.trans he)]
  intro a x
  apply LinearMap.ext
  intro w
  change f (a • x) w = a • f x w
  apply (hf (a • x) w).unique _ hU
  obtain ⟨L,hl,h₁⟩ := hf x w
  refine ⟨L,hl,fun D hd he ↦ ?_⟩
  rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_left_comm,h₁ _ hd he,smul_eq_mul]

variable {hr : LocallyFixed r} {B F : V →ₗ[K] W →ₗ[K] K}
    (hf : ∀ x w, Stabilizes hr B L₀ x w (F x w))

include hf hU in
theorem kill_left (hx : x ∈ Delta r ⊤) (w : W) : F x w = 0 := by
  obtain ⟨L,hl,he⟩ := hf x w
  obtain ⟨D,_,hD⟩ := finite_differences hx
  obtain ⟨M,hm,h₁,h₂⟩ := extend_ball hl hU _ D.finite_toSet.isCompact
  have hh : Projects r M x 0 := ⟨by rw [zero_sub,Submodule.neg_mem_iff]; exact hD M (fun _ h ↦ h₂ h),fun _ _ ↦ map_zero _⟩
  rw [← he _ hm h₁,(projects hr hm.compact x).unique hr hm.compact hh,map_zero,LinearMap.zero_apply,
    mul_zero]

include hf hU in
theorem kill_right (h : ∀ g x w, B (r g x) (s g w) = B x w) (x : V) (hw : w ∈ Delta s ⊤) :
    F x w = 0 := by
  obtain ⟨L,hl,he⟩ := hf x w
  obtain ⟨D,_,hD⟩ := finite_differences hw
  obtain ⟨M,hm,h₁,h₂⟩ := extend_ball hl hU _ D.finite_toSet.isCompact
  let y := project hr hm.compact x
  have hh : Delta s M ≤ LinearMap.ker (B y) := by
    apply delta_le
    intro g hg w
    have hu := h g y w
    rw [show r g y = y from (projects hr hm.compact x).fixed g hg] at hu
    rw [LinearMap.mem_ker,map_sub,hu,sub_self]
  have hz : B y w = 0 := hh (hD M (fun _ h ↦ h₂ h))
  exact (he _ hm h₁).symm.trans (by change volume K M L₀ * B y w = 0; rw [hz,mul_zero])

end Orbit
end BUFM.LLC
end

end


-- RConjugate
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

open Matrix Jacquet Jacquet.Factors Filter Topology
namespace Orbit
open Mackey
variable {K V W G : Type u} [Field K] [CharZero K] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {r : G →* End K V} {s : G →* End K W} 
    {L M N : Subgroup G} {x y z : V} {w : W}

def send (e : G ≃* G) (L : Subgroup G) := L.comap e.symm.toMonoidHom

theorem mem_send {e : G ≃* G} {u : G} : u ∈ send e L ↔ e.symm u ∈ L := Iff.rfl

theorem send_relindex (e : G ≃* G) :
    (send e L).relindex (send e M) = L.relindex M := by
  unfold send
  rw [Subgroup.relindex_comap,Subgroup.map_comap_eq_self_of_surjective e.symm.surjective]

theorem send_volume (e : G ≃* G) : volume K (send e L) (send e M) = volume K L M := by
  rw [volume,send_relindex,send_relindex,volume]

theorem sent_ball (h : Ball L) {e : G ≃* G} (he : Continuous e) (he' : Continuous e.symm) :
    Ball (send e L) := by
  refine ⟨le_top,?_,?_⟩
  · have hs : (send e L : Set G) = e '' (L:Set G) := by
      ext x
      exact ⟨fun hx ↦ ⟨_,mem_send.mp hx,e.apply_symm_apply x⟩, by
        rintro ⟨y,hy,rfl⟩; exact mem_send.mpr (by rwa [e.symm_apply_apply])⟩
    rw [hs]
    exact h.compact.image he
  have ho : IsOpen (L : Set G) :=
    h.isOpen.preimage (show Continuous (fun x : G ↦ (⟨x,trivial⟩ : (⊤ : Subgroup G))) from
      continuous_id.subtype_mk _)
  exact (ho.preimage he').preimage continuous_subtype_val

theorem sent (h : LocallyBounded (⊤:Subgroup G))
    {hr : LocallyFixed r} {B F : V →ₗ[K] W →ₗ[K] K}
    {L₀ : Subgroup G} (h₀ : Ball L₀)
    (hf : ∀ x w, Stabilizes hr B L₀ x w (F x w))
    {e : G ≃* G} (he : Continuous e) (he' : Continuous e.symm)
    (p : End K V) (q : End K W) (c : K)
    (h₁ : ∀ g x, p (r g x) = r (e g) (p x))
    (h₂ : ∀ x w, B (p x) (q w) = c * B x w) (x : V) (w : W) :
    F (p x) (q w) = volume K (send e L₀) L₀ * c * F x w := by
  obtain ⟨L,hl,hx⟩ := hf x w
  obtain ⟨M,hm,hw⟩ := hf (p x) (q w)
  obtain ⟨N,hn,hl',hm'⟩ := common_chunk h hl (sent_ball hm he' he)
  have hle : M ≤ send e N := by
    intro g hg
    exact mem_send.mpr (hm' (mem_send.mpr (by rwa [MulEquiv.symm_symm,e.apply_symm_apply])))
  have hy := sent_ball hn he he'
  have hh : project hr hy.compact (p x) = p (project hr hn.compact x) := by
    apply (projects hr hy.compact (p x)).unique hr hy.compact
    exact (projects hr hn.compact x).map p e (fun g hg ↦ mem_send.mpr (by rwa [e.symm_apply_apply]))
      (fun g hg ↦ ⟨e.symm g,mem_send.mp hg,e.apply_symm_apply _⟩) (fun g _ ↦ h₁ g)
  rw [← hw _ hy hle,← hx _ hn hl',hh,h₂,← hy.cocycle (sent_ball h₀ he he') h₀,send_volume]
  ring

end Orbit
end BUFM.LLC
end

end


-- RTest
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

open Matrix Jacquet Jacquet.Factors Filter Topology
namespace Orbit
open Mackey
variable {K V W G : Type u} [Field K] [CharZero K] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {r : G →* End K V} {s : G →* End K W} 
    {L M N : Subgroup G} {x y z : V} {w : W}

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] 
    {R : H →* End K V} {S : H →* End K W} {D : Subgroup H}
    {B : V →ₗ[K] W →ₗ[K] K}

structure Shift (r : G →* End K V) (L : Subgroup G) (g : G) (p : End K V) : Prop where
  preserves : ∀ {x y}, Projects r L x y → Projects r L (p x) (p y)
  eigen : ∀ y, (∀ l ∈ L, r l y = y) → p y = y →
      ∃ c : K, c ≠ 1 ∧ p (r g y) = c • r g y

def Rich (r : G →* End K V) (R : H →* End K V) (D : Subgroup H) : Prop :=
  ∀ J : OpenSubgroup H, ∃ L, Ball L ∧ ∀ g ∉ L, ∃ c ∈ D, c ∈ J ∧ Shift r L g (R c)

variable (hr : LocallyFixed r) (hR : LocallyFixed R) (hS : LocallyFixed S)
  (hD : IsCompact (D : Set H)) (hB : ∀ c ∈ D, ∀ x w, B (R c x) (S c w) = B x w)
  (hh : Rich r R D)

theorem Shift.fixed (hr : LocallyFixed r) (hl : Ball L) {g p} (h : Shift r L g p)
    (hx : p x = x) : p (project hr hl.compact x) = project hr hl.compact x := by
  have hz := h.preserves (projects hr hl.compact x)
  rw [hx] at hz
  exact hz.unique hr hl.compact (projects hr hl.compact x)

include hB in
theorem Shift.vanish {c : H} (hc : c ∈ D) {g : G} (h : Shift r L g (R c))
    (hy : ∀ l ∈ L, r l y = y) (he : R c y = y) (hw : S c w = w) :
    B (r g y) w = 0 := by
  obtain ⟨a,ha,hz⟩ := h.eigen y hy he
  have hh := hB _ hc (r g y) w
  rw [hz,hw,map_smul,LinearMap.smul_apply,smul_eq_mul] at hh
  exact (mul_eq_zero.mp (show (a-1)*B (r g y) w = 0 by
    rw [sub_mul,one_mul,hh,sub_self])).resolve_left (sub_ne_zero.mpr ha)

include hR hS hB hh in
theorem localizes (x : V) (w : W) : ∃ L, ∃ hl : Ball L, Located hr B hl x w := by
  obtain ⟨I,hi⟩ := hR.open_fix x
  obtain ⟨J,hj⟩ := hS.open_fix w
  obtain ⟨L,hl,hL⟩ := hh (I ⊓ J)
  refine ⟨L,hl,fun g hg ↦ ?_⟩
  obtain ⟨c,hc,hc',hs⟩ := hL g hg
  exact hs.vanish hB hc (projects hr hl.compact x).fixed
    (hs.fixed hr hl (hi _ hc'.1)) (hj _ hc'.2)

include hS hD hB in
theorem simultaneous (h : ∃ w, B x w ≠ 0) (hR : LocallyFixed R) :
    ∃ w, B x w ≠ 0 ∧ ∀ c ∈ D, R c x = x → S c w = w := by
  let J := Jacquet.Factors.stabilizer R x
  have ho : IsOpen (J : Set H) := Subgroup.isOpen_of_mem_nhds _ (g:=1) (hR x)
  have hc : IsCompact ((D ⊓ J : Subgroup H) : Set H) :=
    hD.inter_right (J.isClosed_of_isOpen ho)
  obtain ⟨y,hy⟩ := h
  obtain ⟨w,hw⟩ := choose_project hS hc y
  have he : Delta S (D ⊓ J) ≤ LinearMap.ker (B x) := by
    apply delta_le
    intro g hg z
    have hh := hB _ hg.1 x z
    rw [show R g x = x from hg.2] at hh
    rw [LinearMap.mem_ker,map_sub,hh,sub_self]
  have hz := LinearMap.mem_ker.mp (he hw.modif)
  rw [map_sub,sub_eq_zero] at hz
  exact ⟨w,by rwa [hz],fun c hc h ↦ hw.fixed _ ⟨hc,h⟩⟩

include hR hS hD hB hh in
theorem detects {A : Submodule K V} (hn : ∀ x ∉ A, ∃ w, B x w ≠ 0)
    (hx : x ∉ A ⊔ Delta r ⊤) :
    ∃ w L, ∃ hl : Ball L, Located hr B hl x w ∧ B (project hr hl.compact x) w ≠ 0 := by
  obtain ⟨J,hj⟩ := hR.open_fix x
  obtain ⟨L,hl,hL⟩ := hh J
  let y := project hr hl.compact x
  have h : Projects r L x y := projects _ _ _
  have hy : y ∉ A := by
    intro he
    have hh := (Delta r ⊤).neg_mem (delta_mono r le_top h.modif)
    rw [neg_sub] at hh
    exact hx (Submodule.mem_sup.mpr ⟨_,he,_,hh,add_sub_cancel ..⟩)
  obtain ⟨w,hw,he⟩ := simultaneous hS hD hB (hn _ hy) hR
  refine ⟨w,L,hl,fun g hg ↦ ?_,hw⟩
  obtain ⟨c,hc,hc',hs⟩ := hL g hg
  have ht := hs.fixed hr hl (hj _ hc')
  exact hs.vanish hB hc h.fixed ht (he _ hc ht)

end Orbit
end BUFM.LLC
end

end


-- RStep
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

open Matrix Jacquet Jacquet.Factors Filter Topology
namespace Orbit
open Mackey
variable {K V W G : Type u} [Field K] [CharZero K] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {r : G →* End K V} {s : G →* End K W} 
    {L M N : Subgroup G} {x y z : V} {w : W}

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] 
    {R : H →* End K V} {S : H →* End K W} {D : Subgroup H}
    {B : V →ₗ[K] W →ₗ[K] K}

structure LeftPerfect (A : Submodule K V) (C : Submodule K W)
    (B : V →ₗ[K] W →ₗ[K] K) : Prop where
  left : ∀ x ∈ A, ∀ w, B x w = 0
  right : ∀ w ∈ C, ∀ x, B x w = 0
  detects : ∀ x ∉ A, ∃ w, B x w ≠ 0

variable {A : Submodule K V} {C : Submodule K W}

theorem adjoint (h : ∀ g x w, B (r g x) (s g w) = B x w)
    {v : W} (hy : Projects r L x y) (hv : Projects s L w v) :
    B y w = B x v := by
  have h₁ : Delta r L ≤ LinearMap.ker (B.flip v) := by
    apply delta_le
    intro g hg z
    have he := h g z v
    rw [hv.fixed _ hg] at he
    rw [LinearMap.mem_ker,map_sub,LinearMap.flip_apply,LinearMap.flip_apply,he,sub_self]
  have h₂ : Delta s L ≤ LinearMap.ker (B y) := by
    apply delta_le
    intro g hg z
    have he := h g y z
    rw [hy.fixed _ hg] at he
    rw [LinearMap.mem_ker,map_sub,he,sub_self]
  have hu := LinearMap.mem_ker.mp (h₁ hy.modif)
  have ht := LinearMap.mem_ker.mp (h₂ hv.modif)
  rw [map_sub,sub_eq_zero] at hu ht
  exact ht.symm.trans hu

theorem advance (hr : LocallyFixed r) (hs : LocallyFixed s)
    (hR : LocallyFixed R) (hS : LocallyFixed S)
    (hD : IsCompact (D : Set H)) (hB : ∀ c ∈ D, ∀ x w, B (R c x) (S c w) = B x w)
    (hh : Rich r R D)
    (h : ∀ g x w, B (r g x) (s g w) = B x w)
    (hp : LeftPerfect A C B) {L₀ : Subgroup G} (h₀ : Ball L₀)
    (hU : LocallyBounded (⊤:Subgroup G)) :
    ∃ F : V →ₗ[K] W →ₗ[K] K,
      LeftPerfect (A ⊔ Delta r ⊤) (C ⊔ Delta s ⊤) F ∧
      ∀ x w, Stabilizes hr B L₀ x w (F x w) := by
  obtain ⟨F,hf⟩ := integrate hr B hU (localizes hr hR hS hB hh) h₀
  refine ⟨F,⟨?_,?_,?_⟩,hf⟩
  · intro x hx w
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,LinearMap.add_apply,kill_left hU hf hz w,add_zero]
    obtain ⟨L,hl,he⟩ := hf y w
    obtain ⟨v,hv⟩ := choose_project hs hl.compact w
    rw [← he _ hl le_rfl,adjoint h (projects hr hl.compact y) hv,hp.left _ hy,mul_zero]
  · intro w hw x
    obtain ⟨v,hv,u,hu,rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add,kill_right hU hf h x hu,add_zero]
    obtain ⟨L,hl,he⟩ := hf x v
    rw [← he _ hl le_rfl,hp.right _ hv,mul_zero]
  intro x hx
  obtain ⟨w,L,hl,he,hv⟩ := detects hr hR hS hD hB hh hp.detects hx
  exact ⟨w,by rw [(hf x w).unique (he.stable h₀) hU]; exact mul_ne_zero (hl.volume_ne h₀) hv⟩

#print axioms advance

end Orbit
end BUFM.LLC
end

end


-- VFinite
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


namespace Spectral
variable {K G : Type u} [Field K] [CommGroup G]

theorem finite_dual [Finite G] {f : G → (G →* Kˣ)} (h : Function.Injective f) :
    Function.Surjective f := by
  letI := Fintype.ofFinite G
  let g : G → (G →* K) := fun x ↦ (Units.coeHom K).comp (f x)
  have hg : Function.Injective g := by
    intro x y e
    exact h (MonoidHom.ext fun z ↦ Units.ext (DFunLike.congr_fun e z))
  have hd := linearIndependent_monoidHom G K
  letI : Finite (G →* K) := hd.finite
  letI := Fintype.ofFinite (G →* K)
  have hn : Fintype.card (G →* K) ≤ Fintype.card G := by
    simpa using hd.fintype_card_le_finrank
  have hs : Function.Surjective g := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hg,le_antisymm (Fintype.card_le_of_injective g hg) hn⟩).2
  intro χ
  obtain ⟨x,hx⟩ := hs ((Units.coeHom K).comp χ)
  exact ⟨x,MonoidHom.ext fun z ↦ Units.ext (DFunLike.congr_fun hx z)⟩

theorem reciprocal (b : G →* G →* Kˣ) (χ : G →* Kˣ)
    (hs : ∀ x y, b x y = b y x) (hf : (Set.range b).Finite)
    (h : b.ker ≤ χ.ker) : ∃ x, b x = χ := by
  let r := b.rangeRestrict
  obtain ⟨i,hi⟩ := b.rangeRestrict_surjective.hasRightInverse
  letI : Finite b.range := hf.to_subtype
  let e : b.range → (b.range →* Kˣ) := fun z ↦
    { toFun := fun u ↦ u.val (i z)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have he (z : b.range) (x : G) : e z (r x) = z.val x := by
    change b x (i z) = _
    rw [hs]
    exact DFunLike.congr_fun (congrArg Subtype.val (hi z)) _
  have hi' : Function.Injective e := by
    intro z y hzy
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    rw [← he,← he,hzy]
  have hl : r.ker ≤ χ.ker := fun x hx ↦ h (show b x = 1 from congrArg Subtype.val
    (show r x = 1 from hx))
  let t := (⟨χ,hl⟩ : {g : G →* Kˣ // r.ker ≤ g.ker})
  obtain ⟨z,hz⟩ := finite_dual hi' ((r.liftOfRightInverse i hi) t)
  obtain ⟨y,hy⟩ := z.prop
  refine ⟨y,MonoidHom.ext fun x ↦ ?_⟩
  rw [hy,← he,hz]
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ t x

end Spectral

end BUFM.LLC
end

end


-- VOpen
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

open Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Spectral
variable {K : Type u} [Field K] {P : Panel.Place.{u}}
  (T : PanelTopology P) (d : P.Valuation)
  {ψ χ : Multiplicative P.F →* Kˣ}


def smooth (T : PanelTopology P) (ψ : Multiplicative P.F →* Kˣ) : Prop :=
  letI := T.top
  ∀ᶠ x in 𝓝 0, ψ (ofAdd x) = 1

theorem smooth.lc (h : smooth T ψ) :
    letI := T.top
    IsLocallyConstant (fun x : P.F ↦ ψ (ofAdd x)) := by
  letI := T.top
  letI := T.ring
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ht : Tendsto (fun y ↦ y - x) (𝓝 x) (𝓝 0) := by
    simpa using (continuousAt_id.sub (continuousAt_const (y:=x)) : ContinuousAt (fun y ↦ y-x) x).tendsto
  filter_upwards [ht.eventually h] with y hy
  exact div_eq_one.mp ((map_div ψ (ofAdd y) (ofAdd x)).symm.trans hy)

def res (ψ : Multiplicative P.F →* Kˣ) (c : P.F) : Multiplicative P.O →* Kˣ where
  toFun x := ψ (ofAdd (c * x.toAdd.val))
  map_one' := by
    change ψ (ofAdd (c * 0)) = 1
    rw [mul_zero]
    exact map_one _
  map_mul' x y := by
    change ψ (ofAdd (c * (x.toAdd.val + y.toAdd.val))) = _
    rw [mul_add]
    exact map_mul ψ (ofAdd _) (ofAdd _)

def test (ψ : Multiplicative P.F →* Kˣ) (c : P.F) :
    Multiplicative P.O →* Multiplicative P.O →* Kˣ where
  toFun x := res ψ (c * x.toAdd.val)
  map_one' := by
    apply MonoidHom.ext
    intro y
    change ψ (ofAdd (c * 0 * y.toAdd.val)) = 1
    rw [mul_zero,zero_mul]
    exact map_one _
  map_mul' x y := by
    apply MonoidHom.ext
    intro z
    change ψ (ofAdd (c * (x.toAdd.val + y.toAdd.val) * z.toAdd.val)) = _
    rw [mul_add,add_mul]
    exact map_mul ψ (ofAdd _) (ofAdd _)

theorem test_symm (ψ : Multiplicative P.F →* Kˣ) (c : P.F) (x y) :
    test ψ c x y = test ψ c y x :=
  congrArg (fun a ↦ ψ (ofAdd a)) (mul_right_comm c _ _)

theorem finite_test (h : smooth T ψ) (c : P.F) : (Set.range (test ψ c)).Finite := by
  letI := T.top
  letI := T.ring
  letI : CompactSpace P.O := isCompact_iff_compactSpace.mp T.cp
  let f (x : P.O) := test ψ c (ofAdd x)
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    let g (p : P.O × P.O) := c * (p.1.val - x.val) * p.2.val
    have hg : Continuous g := by unfold g; fun_prop
    have ho : IsOpen {p | ψ (ofAdd (g p)) = 1} := ((smooth.lc T h) {1}).preimage hg
    have hm : ({x}:Set P.O) ×ˢ Set.univ ⊆ {p | ψ (ofAdd (g p)) = 1} := by
      rintro ⟨y,z⟩ ⟨(rfl : y=x),_⟩
      change ψ (ofAdd (c * (y.val-y.val) * z.val)) = 1
      rw [sub_self,mul_zero,zero_mul]
      exact map_one _
    obtain ⟨U,L,hU,_,hu,hl,hm⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ ho hm
    filter_upwards [hU.mem_nhds (hu (Set.mem_singleton x))] with y hy
    apply MonoidHom.ext
    intro z
    have hh : ψ (ofAdd (c * (y.val-x.val) * z.toAdd.val)) = 1 :=
      hm (show (y,z.toAdd) ∈ U ×ˢ L from ⟨hy,hl trivial⟩)
    rw [mul_sub,sub_mul] at hh
    exact div_eq_one.mp ((map_div ψ (ofAdd _) (ofAdd _)).symm.trans hh)
  exact hf.range_finite.subset (by rintro _ ⟨x,rfl⟩; exact ⟨x.toAdd,rfl⟩)

include d in
theorem infiniteO : Infinite P.O := by
  let p : P.O := ⟨P.π,P.integral⟩
  apply Infinite.of_injective (fun i : ℕ ↦ p^i)
  intro i j he
  have h' : P.uniformizer ^ (i:ℤ) = P.uniformizer ^ (j:ℤ) := by
    rw [zpow_natCast,zpow_natCast]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
    exact congrArg Subtype.val he
  have hh := congrArg d.order h'
  rw [d.toDiscrete.pow,d.toDiscrete.pow] at hh
  exact Int.ofNat_inj.mp hh

include d in
theorem small (h : smooth T ψ) : ∃ ε : P.O, ε.val ≠ 0 ∧ ∀ y : P.O,
    ψ (ofAdd (ε.val * y.val)) = 1 := by
  let f (x : P.O) := test ψ 1 (ofAdd x)
  have hf : (Set.range f).Finite := (finite_test T h 1).subset
    (by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩)
  letI : Infinite P.O := infiniteO d
  letI := hf.to_subtype
  obtain ⟨x,y,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite (Set.rangeFactorization f)
  refine ⟨x-y,fun he ↦ hn (sub_eq_zero.mp (Subtype.ext he)),fun z ↦ ?_⟩
  have he' : test ψ 1 (ofAdd (x-y)) (ofAdd z) = 1 := by
    have h' : test ψ 1 (ofAdd x) = test ψ 1 (ofAdd y) := congrArg Subtype.val he
    change test ψ 1 (ofAdd x / ofAdd y) _ = _
    rw [map_div,h',div_self']
    rfl
  change ψ (ofAdd (1 * (x-y).val * z.val)) = 1 at he'
  rwa [one_mul] at he'

end Spectral
end BUFM.LLC
end

end


-- VLattice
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

open Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Spectral
variable {K : Type u} [Field K] {P : Panel.Place.{u}}
  (T : PanelTopology P) (d : P.Valuation)
  {ψ χ : Multiplicative P.F →* Kˣ}


def stretch (χ : Multiplicative P.F →* Kˣ) (s : P.F) :
    Multiplicative P.F →* Kˣ where
  toFun x := χ (ofAdd (s * x.toAdd))
  map_one' := by
    change χ (ofAdd (s * 0)) = 1
    rw [mul_zero]
    exact map_one _
  map_mul' x y := by
    change χ (ofAdd (s * (x.toAdd + y.toAdd))) = _
    rw [mul_add]
    exact map_mul χ (ofAdd _) (ofAdd _)

theorem smooth.stretch (h : smooth T χ) (s : P.F) : smooth T (Spectral.stretch χ s) := by
  letI := T.top
  letI := T.ring
  have ht : Tendsto (fun x ↦ s*x) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const (y:=s)).mul continuous_id).tendsto (0:P.F)
  exact ht.eventually h

include d in
theorem divide (x y : P.F) (hx : x ≠ 0) (hy : y ≠ 0) :
    x/y ∈ P.O ∨ y/x ∈ P.O := by
  let u := Units.mk0 (x/y) (div_ne_zero hx hy)
  rcases le_total 0 (d.order u) with h|h
  · exact .inl ((d.integral_iff u).mpr h)
  have hh : u⁻¹.val ∈ P.O := (d.integral_iff _).mpr (by rw [d.inverse]; omega)
  rw [Units.val_inv_eq_inv_val,show u.val=x/y from rfl,inv_div] at hh
  exact .inr hh

include d in
theorem test_surj (hψ : smooth T ψ) {a : P.F} (ha : ψ (ofAdd a) ≠ 1)
    (hχ : smooth T χ) : ∃ y : P.F, ∀ x : P.O, ψ (ofAdd (y*x.val)) = χ (ofAdd x.val) := by
  obtain ⟨ε,he,hε⟩ := small T d hχ
  let c := a/ε.val
  have h : (test ψ c).ker ≤ (res χ 1).ker := by
    intro x hx
    have h₀ : ∀ y : P.O, ψ (ofAdd (c * x.toAdd.val * y.val)) = 1 :=
      fun y ↦ DFunLike.congr_fun (MonoidHom.mem_ker.mp hx) (ofAdd y)
    change χ (ofAdd (1 * x.toAdd.val)) = 1
    rw [one_mul]
    by_cases ht : x.toAdd.val = 0
    · rw [ht]; exact map_one _
    rcases divide d _ _ ht he with hy|hy
    · have hh := hε ⟨_,hy⟩
      change χ (ofAdd (ε.val * (x.toAdd.val/ε.val))) = 1 at hh
      rwa [mul_div_cancel₀ _ he] at hh
    exfalso
    apply ha
    have hh := h₀ ⟨_,hy⟩
    change ψ (ofAdd (a / ε.val * x.toAdd.val * (ε.val/x.toAdd.val))) = 1 at hh
    rwa [mul_assoc,mul_div_cancel₀ _ ht,div_mul_cancel₀ _ he] at hh
  obtain ⟨x,hx⟩ := reciprocal _ _ (test_symm ψ c) (finite_test T hψ c) h
  refine ⟨c * x.toAdd.val,fun y ↦ ?_⟩
  have hh := DFunLike.congr_fun hx (ofAdd y)
  change ψ (ofAdd (c * x.toAdd.val * y.val)) = χ (ofAdd (1*y.val)) at hh
  rwa [one_mul] at hh

include d in
theorem bounded (hχ : smooth T χ) {a : P.F} (ha : ψ (ofAdd a) ≠ 1) :
    letI := T.top
    ∃ C : Set P.F, IsCompact C ∧ ∀ t : P.F,
      (∀ x : P.O, ψ (ofAdd (t*x.val)) = χ (ofAdd x.val)) → t ∈ C := by
  letI := T.top
  letI := T.ring
  obtain ⟨ε,he,hε⟩ := small T d hχ
  have ha' : a ≠ 0 := fun h ↦ ha (by rw [h]; exact map_one _)
  let b := a / ε.val
  have hb : b ≠ 0 := div_ne_zero ha' he
  refine ⟨(fun x ↦ b*x) '' P.O,T.cp.image (continuous_const.mul continuous_id),fun t ht ↦ ?_⟩
  by_cases h : t = 0
  · exact ⟨0,P.O.zero_mem,(mul_zero b).trans h.symm⟩
  rcases divide d _ _ h hb with hm|hm
  · exact ⟨_,hm,mul_div_cancel₀ _ hb⟩
  exfalso
  apply ha
  let y : P.O := ⟨_,hm⟩
  have hh := (ht (ε*y)).trans (hε y)
  change ψ (ofAdd (t * (ε.val*(b/t)))) = 1 at hh
  rwa [mul_left_comm,mul_div_cancel₀ _ h,mul_div_cancel₀ _ he] at hh

end Spectral
end BUFM.LLC
end

end


-- VSelfDual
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

open Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Spectral
variable {K : Type u} [Field K] {P : Panel.Place.{u}}
  (T : PanelTopology P) (d : P.Valuation)
  {ψ χ : Multiplicative P.F →* Kˣ}


include d in
theorem self_dual (hψ : smooth T ψ) (hn : ψ ≠ 1) (hχ : smooth T χ) :
    ∃ t : P.F, ∀ x : P.F, χ (ofAdd x) = ψ (ofAdd (t*x)) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  obtain ⟨a,ha⟩ : ∃ a : P.F, ψ (ofAdd a) ≠ 1 := by
    by_contra! h
    exact hn (MonoidHom.ext fun x ↦ h x.toAdd)
  let H (s : P.Fˣ) : Set P.F :=
    {t | ∀ x : P.O, ψ (ofAdd (t*(s.val*x.val))) = χ (ofAdd (s.val*x.val))}
  have Hclosed (s) : IsClosed (H s) := by
    unfold H
    rw [Set.setOf_forall]
    refine isClosed_iInter fun x ↦ ?_
    exact ((smooth.lc T hψ).isClosed_fiber (χ (ofAdd (s.val*x.val)))).preimage
      (continuous_id.mul continuous_const)
  have Hnonempty (s) : (H s).Nonempty := by
    obtain ⟨u,hu⟩ := test_surj T d hψ ha (smooth.stretch T hχ s.val)
    refine ⟨u/s.val,fun x ↦ ?_⟩
    rw [← mul_assoc,div_mul_cancel₀ _ s.ne_zero]
    exact hu x
  have Hmono (s t : P.Fˣ) (h : t.val/s.val ∈ P.O) : H s ⊆ H t := by
    intro y hy x
    let z : P.O := ⟨_,h⟩
    have hh : s.val * (z*x).val = t.val * x.val := by
      change s.val * (t.val/s.val * x.val) = _
      rw [← mul_assoc,mul_div_cancel₀ _ s.ne_zero]
    rw [← hh]
    exact hy _
  have Htotal (s t : P.Fˣ) : H s ⊆ H t ∨ H t ⊆ H s :=
    (divide d _ _ t.ne_zero s.ne_zero).imp (Hmono s t) (Hmono t s)
  obtain ⟨C,hC,hc⟩ := bounded T d hχ ha
  let L (s : P.Fˣ) := H s ∩ H 1
  have hd : Directed (fun a b ↦ a ⊇ b) L := by
    intro s t
    rcases Htotal s t with h|h
    · exact ⟨s,Set.Subset.rfl,Set.inter_subset_inter h Set.Subset.rfl⟩
    exact ⟨t,Set.inter_subset_inter h Set.Subset.rfl,Set.Subset.rfl⟩
  have hl (s) : (L s).Nonempty := by
    rcases Htotal s 1 with h|h
    · obtain ⟨t,ht⟩ := Hnonempty s
      exact ⟨t,ht,h ht⟩
    obtain ⟨t,ht⟩ := Hnonempty 1
    exact ⟨t,h ht,ht⟩
  have ho (s) : IsClosed (L s) := (Hclosed s).inter (Hclosed 1)
  have hk (s) : IsCompact (L s) := by
    refine hC.of_isClosed_subset (ho s) (fun t ht ↦ hc _ (fun x ↦ ?_))
    simpa only [Units.val_one,one_mul] using ht.2 x
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed L hd hl hk ho
  refine ⟨t,fun x ↦ ?_⟩
  by_cases hx : x = 0
  · rw [hx,mul_zero]
    exact (map_one χ).trans (map_one ψ).symm
  have hh := (Set.mem_iInter.mp ht (Units.mk0 x hx)).1 1
  change ψ (ofAdd (t*(x*1))) = χ (ofAdd (x*1)) at hh
  rw [mul_one] at hh
  exact hh.symm

#print axioms self_dual

end Spectral
end BUFM.LLC
end

end


-- RConductor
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

open Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Orbit
variable {K : Type u} [Field K] {P : Panel.Place.{u}}
  (T : PanelTopology P) (d : P.Valuation) (l : Local.Factors P)
  {ψ : Multiplicative P.F →* Kˣ}

include d in
theorem thin {Q : P.F → Prop} (h : letI := T.top; ∀ᶠ y in 𝓝 0, Q y) :
    ∃ ε : P.O, ε.val ≠ 0 ∧ ∀ z : P.O, Q (ε.val*z.val) := by
  letI := T.top
  letI := T.ring
  obtain ⟨U,hu,ho,h₀⟩ := mem_nhds_iff.mp (show {y | Q y} ∈ 𝓝 0 from h)
  have h' : ({0}:Set P.F) ×ˢ (P.O : Set P.F) ⊆ (fun p : P.F × P.F ↦ p.1*p.2) ⁻¹' U := by
    rintro ⟨x,y⟩ ⟨(rfl : x=0),_⟩
    simpa using h₀
  obtain ⟨V,W,hV,_,hv,hw,hh⟩ := generalized_tube_lemma isCompact_singleton T.cp
    (ho.preimage (continuous_fst.mul continuous_snd)) h'
  suffices ∃ x : P.O, x.val ∈ V ∧ x.val ≠ 0 by
    obtain ⟨x,hx,hn⟩ := this
    exact ⟨x,hn,fun z ↦ hu (hh (show (x.val,z.val) ∈ V ×ˢ W from ⟨hx,hw z.prop⟩))⟩
  by_contra! ha
  have hc : IsLocallyConstant (fun x : P.O ↦ x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have he := hV.mem_nhds (show x.val-x.val ∈ V by rw [sub_self]; exact hv (Set.mem_singleton _))
    filter_upwards [((continuous_subtype_val.sub continuous_const).tendsto x).eventually
      (show ∀ᶠ y in 𝓝 (x.val-x.val), y ∈ V from he)] with y hy
    exact Subtype.ext (sub_eq_zero.mp (ha (y-x) hy))
  letI : CompactSpace P.O := isCompact_iff_compactSpace.mp T.cp
  letI := Spectral.infiniteO d
  exact Set.infinite_univ (by simpa using hc.range_finite)

include d l in
theorem conductor (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1) :
    ∃ δ : P.F, ψ (ofAdd δ) ≠ 1 ∧ ∀ y : P.O, P.red y = 0 → ψ (ofAdd (δ*y.val)) = 1 := by
  obtain ⟨a,ha⟩ : ∃ a : P.F, ψ (ofAdd a) ≠ 1 := by
    by_contra! h
    exact hn (MonoidHom.ext fun x ↦ h x.toAdd)
  obtain ⟨ε,he,hε⟩ := Spectral.small T d hψ
  let A (n : ℕ) := ∀ y : P.O, ψ (ofAdd ((P.π^n*a)*y.val)) = 1
  have hs : ∃ n, A n := by
    obtain ⟨m,hm⟩ := Local.clear l (a/ε.val)
    refine ⟨m,fun y ↦ ?_⟩
    let b : P.O := ⟨_,hm⟩
    have hh := hε (b*y)
    have hb : ε.val * b.val = P.π^m * a := by
      change ε.val * (P.π^m * (a/ε.val)) = _
      rw [mul_left_comm,mul_div_cancel₀ _ he]
    change ψ (ofAdd (ε.val * (b.val*y.val))) = 1 at hh
    rwa [← mul_assoc,hb] at hh
  have hz : ¬ A 0 := by
    intro h
    apply ha
    simpa using h 1
  have h₁ := Nat.find_spec hs
  have hp : Nat.find hs ≠ 0 := fun h ↦ hz (h ▸ h₁)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp
  have h₂ := Nat.find_min hs (show m < Nat.find hs by omega)
  rw [hm] at h₁
  unfold A at h₂
  push_neg at h₂
  obtain ⟨z,hz⟩ := h₂
  refine ⟨_,hz,fun y hy ↦ ?_⟩
  obtain ⟨v,hv⟩ := (P.kernel y).mp hy
  have hh := h₁ (z*v)
  change ψ (ofAdd ((P.π^m.succ*a)*(z.val*v.val))) = 1 at hh
  rw [hv]
  convert hh using 3
  rw [pow_succ']
  ring

include d in
theorem flip_ratio (x c : P.F) (hc : c ≠ 0) (hx : x/c ∉ P.O) :
    ∃ z : P.O, P.red z = 0 ∧ z.val = c/x := by
  have hn : x ≠ 0 := by rintro rfl; rw [zero_div] at hx; exact hx P.O.zero_mem
  let z : P.O := ⟨_,(Spectral.divide d _ _ hn hc).resolve_left hx⟩
  refine ⟨z,?_,rfl⟩
  by_contra h
  obtain ⟨u,hu⟩ := P.unit z h
  have he : (P.unitEmbed u)⁻¹.val = x/c := by
    rw [Units.val_inv_eq_inv_val,show (P.unitEmbed u).val = c/x from congrArg Subtype.val hu,inv_div]
  exact hx (he ▸ (show (P.unitEmbed u)⁻¹.val ∈ P.O by rw [← map_inv]; exact u⁻¹.val.prop))

end Orbit
end BUFM.LLC
end

end


-- RBall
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

open Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Orbit
variable {K : Type u} [Field K] {P : Panel.Place.{u}}
  (T : PanelTopology P) (d : P.Valuation) (l : Local.Factors P)
  {ψ : Multiplicative P.F →* Kˣ}

open Mackey
variable {I : Type u} [Fintype I]

abbrev Col (I : Type u) (P : Panel.Place.{u}) := Multiplicative (I → P.F)

def lattice (I : Type u) (P : Panel.Place.{u}) (c : P.F) : Subgroup (Col I P) where
  carrier := {x | ∀ i, x.toAdd i / c ∈ P.O}
  one_mem' := fun i ↦ by change (0:P.F)/c ∈ P.O; rw [zero_div]; exact P.O.zero_mem
  mul_mem' := by
    intro x y hx hy i
    change (x.toAdd i + y.toAdd i)/c ∈ P.O
    rw [add_div]
    exact P.O.add_mem (hx i) (hy i)
  inv_mem' := by
    intro x hx i
    change -(x.toAdd i)/c ∈ P.O
    rw [neg_div]
    exact P.O.neg_mem (hx i)

theorem lattice_open (c : P.F) :
    letI := T.top
    IsOpen (lattice I P c : Set (Col I P)) := by
  letI := T.top
  letI := T.ring
  change IsOpen {x : Col I P | ∀ i, x.toAdd i / c ∈ P.O}
  rw [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact T.op.preimage (show Continuous (fun x : Col I P ↦ x.toAdd i / c) from
    ((continuous_apply i).comp continuous_toAdd).div_const _)

theorem lattice_ball {c : P.F} (hc : c ≠ 0) :
    letI := T.top
    Ball (lattice I P c) := by
  letI := T.top
  letI := T.ring
  let U := {x : P.F | x/c ∈ P.O}
  have hu : U = (fun y : P.F ↦ y*c) '' P.O := by
    ext x
    exact ⟨fun hx ↦ ⟨_,hx,div_mul_cancel₀ _ hc⟩,by
      rintro ⟨y,hy,rfl⟩; change y*c/c ∈ P.O; rwa [mul_div_cancel_right₀ _ hc]⟩
  have hU : IsCompact U := by rw [hu]; exact T.cp.image (continuous_id.mul continuous_const)
  refine ⟨le_top,?_,(lattice_open T c).preimage continuous_subtype_val⟩
  exact isCompact_pi_infinite (X:=fun _ : I ↦ P.F) (s:=fun _ ↦ U) (fun _ ↦ hU)

include l in
theorem col_bounded :
    letI := T.top
    LocallyBounded (⊤:Subgroup (Col I P)) := by
  letI := T.top
  letI := T.ring
  let c (n : ℕ) := (P.π^n)⁻¹
  let E (n : ℕ) := (lattice I P (c n) : Set (Col I P))
  have hm : Monotone E := by
    intro m n h x hx i
    have h₀ := hx i
    simp only [c,div_inv_eq_mul] at h₀ ⊢
    rw [← Nat.add_sub_of_le h,pow_add,← mul_assoc]
    exact P.O.mul_mem h₀ (P.O.pow_mem P.integral _)
  have he (x : Col I P) : ∃ n, x ∈ E n := by
    choose k hk using fun i ↦ Local.clear l (x.toAdd i)
    refine ⟨Finset.univ.sup k,fun i ↦ ?_⟩
    let n := Finset.univ.sup k
    have hi : k i ≤ n := Finset.le_sup (f:=k) (Finset.mem_univ i)
    change x.toAdd i / (P.π^n)⁻¹ ∈ P.O
    rw [div_inv_eq_mul,mul_comm,← Nat.sub_add_cancel hi,pow_add,mul_assoc]
    exact P.O.mul_mem (P.O.pow_mem P.integral _) (hk i)
  intro D hD _
  obtain ⟨n,hn⟩ := hD.elim_directed_cover E (fun n ↦ lattice_open T (c n))
    (fun x _ ↦ Set.mem_iUnion.mpr (he x)) hm.directed_le
  have hc : c n ≠ 0 := inv_ne_zero (pow_ne_zero n P.nonzero)
  exact ⟨lattice I P (c n),le_top,(lattice_ball T hc).compact,hn⟩

end Orbit
end BUFM.LLC
end

end


-- RLinear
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

open Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Orbit
variable {K : Type u} [Field K] {P : Panel.Place.{u}}
  (T : PanelTopology P) (d : P.Valuation) (l : Local.Factors P)
  {ψ : Multiplicative P.F →* Kˣ}

open Mackey
variable {I : Type u} [Fintype I]

open Matrix Jacquet Jacquet.Factors Twisted
variable [LinearOrder I] {i p : I} {h : GL I P.F} {x : Col I P}

def linear (h : GL I P.F) : Col I P ≃* Col I P where
  toFun x := ofAdd (h.val.mulVec x.toAdd)
  invFun x := ofAdd (h⁻¹.val.mulVec x.toAdd)
  left_inv x := by simp only [toAdd_ofAdd,mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mulVec,ofAdd_toAdd]
  right_inv x := by simp only [toAdd_ofAdd,mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mulVec,ofAdd_toAdd]
  map_mul' x y := congrArg ofAdd (mulVec_add _ _ _)

theorem linear_mul (h k : GL I P.F) (x : Col I P) :
    linear (h*k) x = linear h (linear k x) :=
  congrArg ofAdd (mulVec_mulVec _ _ _).symm

theorem linear_cont (h : GL I P.F) :
    letI := T.top
    Continuous (linear h) := by
  letI := T.top
  letI := T.ring
  apply continuous_ofAdd.comp
  apply continuous_pi
  intro j
  exact continuous_finset_sum _ fun k _ ↦
    continuous_const.mul ((continuous_apply k).comp continuous_toAdd)

theorem linear_hyp (hh : h ∈ P.hyp I) {c : P.F} (hx : x ∈ lattice I P c) :
    linear h x ∈ lattice I P c := by
  intro i
  change (∑ j, h.val i j * x.toAdd j) / c ∈ P.O
  rw [Finset.sum_div]
  apply P.O.sum_mem
  intro j _
  rw [mul_div_assoc]
  exact P.O.mul_mem (Place.hyp_entry hh i j) (hx j)

theorem linear_shift {z : P.F} (hh : h.val = transvection p i z) (x : Col I P) (a : I) :
    (linear h x).toAdd a = x.toAdd a + if a=p then z*x.toAdd i else 0 := by
  change h.val.mulVec _ _ = _
  rw [hh,transvection,add_mulVec,one_mulVec,mulVec_stdBasisMatrix]
  simp [Function.update_apply]

def observe (ψ : Multiplicative P.F →* Kˣ) (p : I) : Col I P →* Kˣ where
  toFun x := ψ (ofAdd (x.toAdd p))
  map_one' := map_one ψ
  map_mul' x y := map_mul ψ (ofAdd (x.toAdd p)) (ofAdd (y.toAdd p))

theorem observe_shift {z : P.F} (hh : h.val = transvection p i z) (x : Col I P) :
    observe ψ p (linear h x) = ψ (ofAdd (z*x.toAdd i)) * observe ψ p x := by
  change ψ (ofAdd ((linear h x).toAdd p)) = _
  rw [linear_shift hh,if_pos rfl,add_comm]
  exact map_mul ψ (ofAdd _) (ofAdd _)

theorem observe_fixed (hψ : Spectral.smooth T ψ) (p : I) :
    letI := T.top
    ∀ᶠ x in 𝓝 (1:Col I P), observe ψ p x = 1 := by
  letI := T.top
  exact (((continuous_apply p).comp continuous_toAdd).tendsto (1:Col I P)).eventually hψ

end Orbit
end BUFM.LLC
end

end


-- RSmall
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

open Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Orbit
variable {K : Type u} [Field K] {P : Panel.Place.{u}}
  (T : PanelTopology P) (d : P.Valuation) (l : Local.Factors P)
  {ψ : Multiplicative P.F →* Kˣ}

include d l in
theorem adjust (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1) {Q : P.F → Prop}
    (hQ : letI := T.top; ∀ᶠ y in 𝓝 0, Q y) :
    ∃ c : P.F, c ≠ 0 ∧ ∀ x : P.F, x/c ∉ P.O →
      ∃ z : P.O, P.red z = 0 ∧ Q z.val ∧ (z.val*x)/c ∈ P.O ∧ ψ (ofAdd (z.val*x)) ≠ 1 ∧
        (∀ y : P.F, y/c ∈ P.O → ψ (ofAdd (z.val*y)) = 1) := by
  obtain ⟨δ,hd,hδ⟩ := conductor T d l hψ hn
  obtain ⟨ε,he,hε⟩ := thin T d hQ
  have hd' : δ ≠ 0 := fun h ↦ hd (by rw [h]; exact map_one _)
  let c := δ/ε.val
  have hc : c ≠ 0 := div_ne_zero hd' he
  refine ⟨c,hc,fun x hx ↦ ?_⟩
  have hn : x ≠ 0 := by rintro rfl; rw [zero_div] at hx; exact hx P.O.zero_mem
  obtain ⟨t,ht,hx'⟩ := flip_ratio d x c hc hx
  let z := ε*t
  have hz : z.val*x = δ := by
    change ε.val*t.val*x = δ
    rw [hx',mul_assoc,div_mul_cancel₀ _ hn]
    exact mul_div_cancel₀ _ he
  refine ⟨z,by rw [show z=ε*t from rfl,map_mul,ht,mul_zero],hε t,?_,hz.symm ▸ hd,
    fun y hy ↦ ?_⟩
  · rw [hz,show δ/c = ε.val by unfold c; field_simp]
    exact ε.prop
  let u : P.O := ⟨_,hy⟩
  have hu : (t*u).val = y/x := by
    change t.val * (y/c) = _
    rw [hx']
    field_simp
    ring
  have h := hδ (t*u) (by rw [map_mul,ht,zero_mul])
  rwa [hu,← hz,mul_assoc,mul_div_cancel₀ _ hn] at h

end Orbit
end BUFM.LLC
end

end


-- RAxis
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

open Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Orbit
variable {K : Type u} [Field K] {P : Panel.Place.{u}}
  (T : PanelTopology P) (d : P.Valuation) (l : Local.Factors P)
  {ψ : Multiplicative P.F →* Kˣ}

open Mackey
variable {I : Type u} [Fintype I]

open Matrix Jacquet Jacquet.Factors Twisted
variable [LinearOrder I] {i p : I} {h : GL I P.F} {x : Col I P}

open Isobaric.Chamber
theorem lattice_one : x ∈ lattice I P 1 ↔ ∀ j, x.toAdd j ∈ P.O := by
  change (∀ j, x.toAdd j/1 ∈ P.O) ↔ _
  simp only [div_one]

theorem step_inv (i : I) (x : Col I P) (j : I) :
    ((linear (step P {i})).symm x).toAdd j =
      if j=i then (P.π)⁻¹ * x.toAdd j else x.toAdd j := by
  change (step P {i})⁻¹.val.mulVec x.toAdd j = _
  rw [step,← map_inv,Panel.Place.torus_matrix,mulVec_diagonal,Pi.inv_apply,
    Units.val_inv_eq_inv_val]
  by_cases h : j=i
  · simp [vector,h,Panel.Place.uniformizer]
  simp [vector,h]

theorem mem_send' {e : Col I P ≃* Col I P} {L : Subgroup (Col I P)} :
    x ∈ send e L ↔ e.symm x ∈ L := Iff.rfl

theorem step_le (i : I) :
    send (linear (step P {i})) (lattice I P 1) ≤ lattice I P 1 := by
  intro x hx
  have hh := lattice_one.mp (mem_send'.mp hx)
  apply lattice_one.mpr
  intro j
  have he := hh j
  rw [step_inv] at he
  split at he
  · simpa only [mul_inv_cancel_left₀ P.nonzero] using P.O.mul_mem P.integral he
  exact he

theorem step_index (i : I) :
    (send (linear (step P {i})) (lattice I P 1)).relindex (lattice I P 1) = Fintype.card P.K := by
  let f (x : lattice I P 1) : P.O := ⟨_,lattice_one.mp x.prop i⟩
  rw [← Nat.card_eq_fintype_card]
  apply Census.relindex_of_fibres (fun x ↦ P.red (f x))
  · intro a
    obtain ⟨t,ht⟩ := P.onto a
    exact ⟨⟨ofAdd (fun _ ↦ t.val),lattice_one.mpr fun _ ↦ t.prop⟩,ht⟩
  intro x y
  have hx : x.val⁻¹ * y.val ∈ lattice I P 1 := (x⁻¹*y).prop
  rw [mem_send',lattice_one,← sub_eq_zero,← map_sub,P.kernel]
  constructor
  · intro h
    have hh := h i
    rw [step_inv,if_pos rfl] at hh
    exact ⟨⟨_ ,P.O.neg_mem hh⟩,by
      change x.val.toAdd i - y.val.toAdd i =
        P.π * -(P.π⁻¹ * (-x.val.toAdd i + y.val.toAdd i))
      rw [mul_neg,mul_inv_cancel_left₀ P.nonzero]; abel⟩
  rintro ⟨t,ht⟩ j
  rw [step_inv]
  split
  · subst j
    change x.val.toAdd i - y.val.toAdd i = P.π * t.val at ht
    change P.π⁻¹ * (-x.val.toAdd i + y.val.toAdd i) ∈ _
    rw [show -x.val.toAdd i + y.val.toAdd i = -(x.val.toAdd i - y.val.toAdd i) by abel,
      ht,mul_neg,inv_mul_cancel_left₀ P.nonzero]
    exact P.O.neg_mem t.prop
  exact lattice_one.mp hx _

theorem step_height (i : I) :
    height d I (step P {i}) = ofAdd (1:ℤ) := by
  have hh : GeneralLinearGroup.det (step P {i}) = P.uniformizer := by
    apply Units.ext
    change (step P {i}).val.det = _
    rw [step,Panel.Place.torus_matrix,Matrix.det_diagonal,Fintype.prod_eq_single i]
    · simp [vector]
    intro j hj
    simp [vector,hj]
  rw [height,MonoidHom.comp_apply,hh]
  exact congrArg ofAdd d.uniformizer

end Orbit
end BUFM.LLC
end

end


-- RMove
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

open Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Orbit
variable {K : Type u} [Field K] {P : Panel.Place.{u}}
  (T : PanelTopology P) (d : P.Valuation) (l : Local.Factors P)
  {ψ : Multiplicative P.F →* Kˣ}

open Mackey
variable {I : Type u} [Fintype I]

open Matrix Jacquet Jacquet.Factors Twisted
variable [LinearOrder I] {i p : I} {h : GL I P.F} {x : Col I P}

theorem move (p i : I) {z : P.O} (hz : P.red z = 0) :
    ∃ h ∈ P.hyp I, h.val = transvection p i z.val := by
  have he : ∃ g : GL I P.O, g.val = transvection p i z := by
    by_cases hi : p = i
    · subst i
      obtain ⟨v,hv⟩ := P.unit (1+z) (by rw [map_add,map_one,hz,add_zero]; exact one_ne_zero)
      let f := fun t : P.Oˣ ↦ diagonal (fun a ↦ if p=a then t.val else 1)
      have hh (s t : P.Oˣ) (hst : s.val*t.val = 1) : f s * f t = 1 := by
        unfold f
        rw [diagonal_mul_diagonal]
        convert (diagonal_one : diagonal (fun _ : I ↦ (1:P.O)) = 1) using 2
        funext a
        split <;> simp only [hst,mul_one]
      refine ⟨⟨f v, f v⁻¹, hh _ _ (Units.mul_inv _),hh _ _ (Units.inv_mul _)⟩,?_⟩
      apply Matrix.ext
      intro a b
      change f v a b = _
      unfold f
      by_cases h : a=b
      · subst b
        by_cases h : p=a <;> simp [transvection,stdBasisMatrix,hv,h]
      have h' : ¬(p=a ∧ p=b) := fun hh ↦ h (hh.1.symm.trans hh.2)
      simp [transvection,stdBasisMatrix,h',h]
    exact ⟨⟨transvection p i z,transvection p i (-z), by
      rw [transvection_mul_transvection_same _ _ hi,add_neg_cancel,transvection_zero],by
      rw [transvection_mul_transvection_same _ _ hi,neg_add_cancel,transvection_zero]⟩,rfl⟩
  obtain ⟨g,hg⟩ := he
  refine ⟨P.embedGL g,⟨_,rfl⟩,?_⟩
  change P.O.subtype.mapMatrix g.val = _
  rw [hg,transvection,map_add,map_one,transvection]
  congr 1
  ext a b
  by_cases he : p=a ∧ i=b <;> simp [stdBasisMatrix,he]

theorem near_moves (p : I) :
    letI := T.top
    ∀ J : OpenSubgroup (GL I P.F), ∀ᶠ z in 𝓝 0, ∀ i : I, ∀ h ∈ P.hyp I,
      h.val = transvection p i z → h ∈ J := by
  letI := T.top
  letI := T.sep
  letI := T.ring
  intro J
  let U := Units.val '' ((P.hyp I : Set (GL I P.F)) \ J)
  have hu : IsClosed U :=
    ((T.compact_gl I).diff J.isOpen).image Units.continuous_val |>.isClosed
  have he : (1 : Matrix I I P.F) ∈ Uᶜ := by
    rintro ⟨h,hh,he⟩
    exact hh.2 (show h ∈ J by rw [show h=1 from Units.ext he]; exact J.one_mem)
  apply eventually_all.mpr
  intro i
  have hc : Continuous (fun z : P.F ↦ transvection p i z) := by
    apply continuous_matrix
    intro a b
    by_cases h : p=a ∧ i=b
    · simp only [transvection,Matrix.add_apply,stdBasisMatrix,of_apply,h,if_true]
      exact continuous_const.add continuous_id
    simp only [transvection,Matrix.add_apply,StdBasisMatrix.apply_of_ne _ _ _ _ _ h]
    exact continuous_const
  filter_upwards [(hu.isOpen_compl.preimage hc).mem_nhds (show transvection p i (0:P.F) ∈ Uᶜ by
    rwa [transvection_zero])] with z hz h hh h'
  exact by_contradiction fun hn ↦ hz ⟨_,⟨hh,hn⟩,h'⟩

end Orbit
end BUFM.LLC
end

end
