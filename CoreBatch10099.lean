import CoreBatch10088


-- JConj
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


open Topology
namespace Mackey
variable {G K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [Field K] [CharZero K]
  {U B L M N R : Subgroup G}

def carry (g : G) (L : Subgroup G) := L.comap (MulAut.conj g⁻¹).toMonoidHom

theorem carry_iff {g x : G} : x ∈ carry g L ↔ g⁻¹*x*g ∈ L := by
  change g⁻¹*x*(g⁻¹)⁻¹ ∈ L ↔ _
  rw [inv_inv]

theorem carry_one : carry 1 L = L := by
  ext x; simp only [carry_iff,inv_one,one_mul,mul_one]

theorem carry_mul (g h : G) : carry (g*h) L = carry g (carry h L) := by
  ext x; simp only [carry_iff,mul_inv_rev,mul_assoc]

theorem carry_inf (g : B) : carry g.val (B ⊓ L) = B ⊓ carry g.val L := by
  ext x
  rw [carry_iff,Subgroup.mem_inf,Subgroup.mem_inf,carry_iff]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨?_,k⟩
    simpa [mul_assoc] using B.mul_mem (B.mul_mem g.prop h) (B.inv_mem g.prop)
  exact fun h ↦ ⟨B.mul_mem (B.mul_mem (B.inv_mem g.prop) h.1) g.prop,h.2⟩

theorem carry_relindex (g : G) :
    (carry g L).relindex (carry g M) = L.relindex M := by
  unfold carry
  rw [Subgroup.relindex_comap,Subgroup.map_comap_eq_self_of_surjective
    ((MulAut.conj g⁻¹).surjective)]

theorem carry_volume (g : G) :
    volume K (carry g L) (carry g M) = volume K L M := by
  rw [volume,carry_relindex,carry_relindex,volume]

theorem Chunk.carry [U.Normal] (g : G) (hl : Chunk U L) :
    Chunk U (Mackey.carry g L) := by
  constructor
  · intro x hx
    have hm := hl.le (carry_iff.mp hx)
    simpa [mul_assoc] using Subgroup.Normal.conj_mem (inferInstance : U.Normal) _ hm g
  · have he : (Mackey.carry g L : Set G) = (fun x ↦ g*x*g⁻¹) '' (L : Set G) := by
      ext x
      exact ⟨fun hx ↦ ⟨_,carry_iff.mp hx,by group⟩, by
        rintro ⟨y,hy,rfl⟩
        apply carry_iff.mpr
        simpa [mul_assoc] using hy⟩
    rw [he]
    exact hl.compact.image ((continuous_const.mul continuous_id).mul continuous_const)
  let f : U → U := fun x ↦ ⟨g⁻¹*x.val*g,by
    simpa using Subgroup.Normal.conj_mem (inferInstance : U.Normal) _ x.prop g⁻¹⟩
  have hf : Continuous f := ((continuous_const.mul continuous_subtype_val).mul
    continuous_const).subtype_mk _
  have he : ((Mackey.carry g L).subgroupOf U : Set U) = f ⁻¹' (L.subgroupOf U : Set U) := by
    ext x; exact carry_iff
  rw [he]
  exact hl.isOpen.preimage hf

end Mackey

end BUFM.LLC
end

end


-- JMass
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


open Topology
namespace Mackey
variable {G K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [Field K] [CharZero K]
  {U B L M N R : Subgroup G}

def mass (B : Subgroup G) (K : Type u) [Field K] (L M : Subgroup G) :=
  volume K L M / volume K (B ⊓ L) (B ⊓ M)

theorem mass_self : mass B K L L = 1 := by simp only [mass,volume_self,div_one]

theorem Chunk.mass_ne (hb : IsClosed (B : Set G)) (hl : Chunk U L) (hm : Chunk U M) :
    mass B K L M ≠ 0 :=
  div_ne_zero (hl.volume_ne hm) ((hl.cut hb).volume_ne (hm.cut hb))

theorem mass_mono (h : M ≤ L) :
    mass B K L M = (M.relindex L : K) / ((B ⊓ M).relindex (B ⊓ L) : K) := by
  rw [mass,volume_mono h,volume_mono (inf_le_inf_left _ h)]

theorem mass_cycle (hb : IsClosed (B : Set G)) (hl : Chunk U L)
    (hm : Chunk U M) (hn : Chunk U N) :
    mass B K L M * mass B K M N = mass B K L N := by
  rw [mass,mass,mass,div_mul_div_comm,hl.cocycle hm hn,
    (hl.cut hb).cocycle (hm.cut hb) (hn.cut hb)]

theorem carry_mass (b : B) : mass B K (carry b.val L) (carry b.val M) = mass B K L M := by
  rw [mass,carry_volume,← carry_inf,← carry_inf,carry_volume,mass]

variable [U.Normal]
theorem carry_ratio (hb : IsClosed (B : Set G))
    (hl : Chunk U L) (hm : Chunk U M) (b : B) :
    mass B K (carry b.val L) L * mass B K L M = mass B K (carry b.val L) M :=
  mass_cycle hb (hl.carry _) hl hm

def transfer (hb : IsClosed (B : Set G)) (hl : Chunk U L) : B →* K where
  toFun b := mass B K (carry b.val L) L
  map_one' := by rw [Subgroup.coe_one,carry_one,mass_self]
  map_mul' b a := by
    rw [Subgroup.coe_mul,carry_mul,← mass_cycle hb ((hl.carry a.val).carry b.val)
      (hl.carry b.val) hl,carry_mass b,mul_comm]

theorem transfer_value (hb : IsClosed (B : Set G)) (hl : Chunk U L) (b : B) :
    transfer (K:=K) hb hl b = mass B K (carry b.val L) L := rfl

theorem transfer_change (hb : IsClosed (B : Set G)) (hl : Chunk U L)
    (hm : Chunk U M) (b : B) :
    mass B K (carry b.val M) L = transfer hb hl b * mass B K M L := by
  rw [transfer_value,mul_comm,← carry_mass (L:=M) (M:=L) b,
    mass_cycle hb (hm.carry _) (hl.carry _) hl]

end Mackey

end BUFM.LLC
end

end


-- JTrace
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

variable {M N : Subgroup G} {x y z : smoothVectors t}

structure Projected (L : Subgroup G) (x y : smoothVectors t) : Prop where
  modif : y-x ∈ Delta (translate t) L
  fixed : ∀ l ∈ L, translate t l y = y

theorem Projected.unique [CharZero K] (hc : IsCompact (L : Set G))
    (hy : Projected L x y) (hz : Projected L x z) : y = z := by
  apply sub_eq_zero.mp
  apply fixed_injective ((induction_fixed t).compact L hc)
  · simpa using (Delta (translate t) L).sub_mem hy.modif hz.modif
  intro a
  change translate t a.val (y-z) = _
  rw [map_sub,hy.fixed _ a.prop,hz.fixed _ a.prop]

theorem Projected.equal (hy : Projected L x y) {g h : G}
    (he : g⁻¹*h ∈ L) : translate t g y = translate t h y := by
  simpa only [← End.mul_apply,← map_mul,mul_inv_cancel_left] using
    (congrArg (translate t g) (hy.fixed _ he)).symm

theorem Projected.eval (hy : Projected L x y) {g h : G}
    (he : g⁻¹*h ∈ L) : y.val g = y.val h := by
  have hm : y.val (1*g) = y.val (1*h) :=
    congrArg (fun a : smoothVectors t ↦ a.val 1) (hy.equal he)
  simpa only [one_mul] using hm

theorem trace_fixed (hy : Projected L x y) [Fintype (M ⧸ L.subgroupOf M)]
    (m : M) :
    translate t m.val (∑ q : M ⧸ L.subgroupOf M, translate t q.out.val y) =
      ∑ q : M ⧸ L.subgroupOf M, translate t q.out.val y := by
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
  have h' := QuotientGroup.eq.mp he
  exact hy.equal h'

theorem trace_eq [CharZero K] (hy : Projected L x y) (hz : Projected M x z)
    (hl : L ≤ M) (hc : IsCompact (M : Set G)) [Fintype (M ⧸ L.subgroupOf M)] :
    ∑ q : M ⧸ L.subgroupOf M, translate t q.out.val y = (L.relindex M : K) • z := by
  apply sub_eq_zero.mp
  apply fixed_injective ((induction_fixed t).compact M hc)
  · have he : (L.relindex M : K) • z = ∑ _ : M ⧸ L.subgroupOf M, z := by
      rw [Subgroup.relindex,Subgroup.index_eq_card,Nat.card_eq_fintype_card,
        Nat.cast_smul_eq_nsmul,Finset.sum_const,Finset.card_univ]
    rw [he,← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    have hh := (Delta (translate t) M).sub_mem (delta_mono _ hl hy.modif) hz.modif
    simpa using (Delta (translate t) M).add_mem (diff (translate t) q.out.prop y) hh
  intro a
  change translate t a.val (_-_) = _
  rw [map_sub,trace_fixed hy a,map_smul,hz.fixed _ a.prop]

end Mackey

end BUFM.LLC
end

end


-- JCoset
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

variable {M N : Subgroup G} {x y z : smoothVectors t}

abbrev InB (B L M : Subgroup G) := (↥(B ⊓ M) ⧸ (B ⊓ L).subgroupOf (B ⊓ M))

def inQuotient (q : InB B L M) : M ⧸ L.subgroupOf M :=
  ↑(⟨q.out.val,q.out.prop.2⟩ : M)

theorem in_eq (p : InB B L M) (q : M ⧸ L.subgroupOf M) :
    inQuotient p = q ↔ (p.out.val)⁻¹*q.out.val ∈ L := by
  let m : M := ⟨p.out.val,p.out.prop.2⟩
  exact Iff.trans (show inQuotient p = q ↔ (↑m : M ⧸ L.subgroupOf M) = ↑q.out by
    rw [QuotientGroup.out_eq']; rfl) (QuotientGroup.eq (a:=m) (b:=q.out))

theorem in_injective : Function.Injective (inQuotient (B:=B) (L:=L) (M:=M)) := by
  intro p q he
  have h : p.out.val⁻¹ * q.out.val ∈ L := (QuotientGroup.eq (s:=L.subgroupOf M) (a:=⟨p.out.val,p.out.prop.2⟩)
    (b:=⟨q.out.val,q.out.prop.2⟩)).mp he
  have hh : (↑p.out : InB B L M) = ↑q.out :=
    QuotientGroup.eq.mpr ⟨B.mul_mem (B.inv_mem p.out.prop.1) q.out.prop.1,h⟩
  simpa only [QuotientGroup.out_eq'] using hh

theorem in_range (hl : L ≤ M) (q : M ⧸ L.subgroupOf M)
    (h : ∃ b ∈ B, ∃ l ∈ L, q.out.val = b*l) : q ∈ Set.range (inQuotient (B:=B)) := by
  obtain ⟨b,hb,l,hl',he⟩ := h
  have hm : b ∈ M := by simpa [he] using M.mul_mem q.out.prop (M.inv_mem (hl hl'))
  let a : ↥(B ⊓ M) := ⟨b,hb,hm⟩
  let p : InB B L M := ↑a
  have hh : p.out.val⁻¹*b ∈ L := (QuotientGroup.eq.mp
    (show (↑p.out : InB B L M) = ↑a from QuotientGroup.out_eq' p)).2
  refine ⟨p,(in_eq _ _).mpr ?_⟩
  rw [he,← mul_assoc]
  exact L.mul_mem hh hl'

theorem trace_value (hy : Projected L x y)
    (hl : L ≤ M) (ht : ∀ b ∈ M.subgroupOf B, t b = 1)
    (hs : ∀ z ∈ M, y.val z ≠ 0 → ∃ b ∈ B, ∃ d ∈ L, z = b*d)
    [Fintype (InB B L M)] [Fintype (M ⧸ L.subgroupOf M)] :
    ∑ q : M ⧸ L.subgroupOf M, y.val q.out.val = ((B ⊓ L).relindex (B ⊓ M) : K) • y.val 1 := by
  have he : ((B ⊓ L).relindex (B ⊓ M) : K) • y.val 1 =
      ∑ _ : InB B L M, y.val 1 := by
    rw [Subgroup.relindex,Subgroup.index_eq_card,Nat.card_eq_fintype_card,
      Nat.cast_smul_eq_nsmul,Finset.sum_const,Finset.card_univ]
  rw [he]
  symm
  apply Fintype.sum_of_injective inQuotient in_injective
  · intro q hn
    by_contra hh
    exact hn (in_range hl _ (hs _ q.out.prop hh))
  intro p
  rw [← hy.eval ((in_eq p (inQuotient p)).mp rfl)]
  let b : B := ⟨p.out.val,p.out.prop.1⟩
  change y.val 1 = y.val b.val
  rw [eval_rule y b,ht b p.out.prop.2,End.one_apply]

end Mackey

end BUFM.LLC
end

end


-- JNormalize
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

variable {M N : Subgroup G} {x y z : smoothVectors t}

variable [CharZero K] [T2Space G]

def confined (U L : Subgroup G) (x : smoothVectors t) :=
  ∀ g ∈ U, x.val g ≠ 0 → ∃ b ∈ B, ∃ d ∈ L, g = b*d

theorem confined.mono (hy : confined U L y) (hl : L ≤ M) : confined U M y := by
  intro g hg hh
  obtain ⟨b,hb,d,hd,he⟩ := hy _ hg hh
  exact ⟨b,hb,d,hl hd,he⟩

theorem confine (hm : Chunk U M) (hx : confined U M x) :
    ∃ y, Projected M x y ∧ confined U M y := by
  obtain ⟨y,hy,hf,hs⟩ := projected hm.compact x
  refine ⟨y,⟨hy,hf⟩,fun g hg hh ↦ ?_⟩
  obtain ⟨l,hl,he⟩ := hs g hh
  obtain ⟨b,hb,d,hd,h⟩ := hx _ (U.mul_mem hg (hm.le hl)) he
  exact ⟨b,hb,d*l⁻¹,M.mul_mem hd (M.inv_mem hl),by
    rw [← mul_assoc,← h,mul_inv_cancel_right]⟩

theorem relative_eval (hb : IsClosed (B : Set G)) (ht : ∀ b ∈ U.subgroupOf B, t b = 1)
    (hl : Chunk U L) (hm : Chunk U M) (hle : L ≤ M)
    (hy : Projected L x y) (hz : Projected M x z) (hc : confined U L y) :
    mass B K M L • z.val 1 = y.val 1 := by
  letI := hl.finite hm
  letI := (hl.cut hb).finite (hm.cut hb)
  letI := Fintype.ofFinite (M ⧸ L.subgroupOf M)
  letI := Fintype.ofFinite (InB B L M)
  have hh := congrArg (fun a : smoothVectors t ↦ a.val 1) (trace_eq hy hz hle hm.compact)
  dsimp only at hh
  rw [Submodule.coe_sum,Finset.sum_apply] at hh
  change ∑ q : M ⧸ L.subgroupOf M, y.val (1*q.out.val) = (L.relindex M : K) • z.val 1 at hh
  simp only [one_mul] at hh
  rw [trace_value hy hle (fun b h ↦ ht b (hm.le h))
    (fun g h ↦ hc g (hm.le h))] at hh
  rw [mass_mono hle,div_eq_inv_mul, mul_smul,← hh,
    inv_smul_smul₀ ((hl.cut hb).ne (hm.cut hb))]

theorem common_chunk (hu : LocallyBounded U) (hl : Chunk U L) (hm : Chunk U M) :
    ∃ N : Subgroup G, Chunk U N ∧ L ≤ N ∧ M ≤ N := by
  obtain ⟨N,hn,hc,he⟩ := hu _ (hl.compact.union hm.compact) (Set.union_subset hl.le hm.le)
  have hh : L ≤ N := fun _ h ↦ he (Or.inl h)
  exact ⟨N,⟨hn,hc,Subgroup.isOpen_mono (fun _ h ↦ hh h) hl.isOpen⟩,hh,fun _ h ↦ he (Or.inr h)⟩

end Mackey

end BUFM.LLC
end

end


-- JWeight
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

variable {M N : Subgroup G} {x y z : smoothVectors t}

variable [CharZero K] [T2Space G]

variable {L₀ : Subgroup G} {v v' : V}

structure Computes (U L₀ L : Subgroup G) (x y : smoothVectors t) (v : V) : Prop where
  projected : Projected L x y
  support : confined U L y
  formula : mass B K L L₀ • y.val 1 = v

def value (U L₀ : Subgroup G) (x : smoothVectors t) (v : V) : Prop :=
  ∃ L : Subgroup G, Chunk U L ∧ ∃ y : smoothVectors t, Computes U L₀ L x y v

structure Geometry (t : B →* End K V) (U L₀ : Subgroup G) : Prop where
  closed : IsClosed (B : Set G)
  bounded : LocallyBounded U
  start : Chunk U L₀
  trivial : ∀ b ∈ U.subgroupOf B, t b = 1

variable (F : Geometry t U L₀)
include F

theorem Computes.enlarge (hl : Chunk U L) (hm : Chunk U M) (hle : L ≤ M)
    (h : Computes U L₀ L x y v) : ∃ z, Computes U L₀ M x z v := by
  obtain ⟨z,hz,hc⟩ := confine hm (h.support.mono hle)
  have he : Projected M x z := by
    refine ⟨?_,hz.fixed⟩
    exact (sub_add_sub_cancel z y x) ▸ (Delta (translate t) M).add_mem hz.modif
      (delta_mono _ hle h.projected.modif)
  refine ⟨z,he,hc,?_⟩
  have hh := relative_eval F.closed F.trivial hl hm hle h.projected he h.support
  rw [← mass_cycle F.closed hm hl F.start,mul_comm,mul_smul,hh,h.formula]

theorem value.unique (h : value U L₀ x v) (h' : value U L₀ x v') : v = v' := by
  obtain ⟨L,hl,y,hy⟩ := h
  obtain ⟨M,hm,z,hz⟩ := h'
  obtain ⟨N,hn,h₁,h₂⟩ := common_chunk F.bounded hl hm
  obtain ⟨a,ha⟩ := hy.enlarge F hl hn h₁
  obtain ⟨b,hb⟩ := hz.enlarge F hm hn h₂
  have he := ha.projected.unique hn.compact hb.projected
  rw [← ha.formula,← hb.formula,he]

theorem value.add (h : value U L₀ x v) (h' : value U L₀ y v') :
    value U L₀ (x+y) (v+v') := by
  obtain ⟨L,hl,a,ha⟩ := h
  obtain ⟨M,hm,b,hb⟩ := h'
  obtain ⟨N,hn,h₁,h₂⟩ := common_chunk F.bounded hl hm
  obtain ⟨c,hc⟩ := ha.enlarge F hl hn h₁
  obtain ⟨d,hd⟩ := hb.enlarge F hm hn h₂
  refine ⟨N,hn,c+d,⟨?_,?_⟩,?_,?_⟩
  · rw [add_sub_add_comm]
    exact (Delta _ _).add_mem hc.projected.modif hd.projected.modif
  · intro l he
    rw [map_add,hc.projected.fixed _ he,hd.projected.fixed _ he]
  · intro z hz he
    by_cases hh : c.val z = 0
    · apply hd.support z hz
      change c.val z + d.val z ≠ 0 at he
      rwa [hh,zero_add] at he
    exact hc.support _ hz hh
  change _ • (c.val 1 + d.val 1) = _
  rw [smul_add,hc.formula,hd.formula]

omit F in
theorem value.smul (h : value U L₀ x v) (k : K) : value U L₀ (k • x) (k • v) := by
  obtain ⟨L,hl,y,hy⟩ := h
  refine ⟨L,hl,k • y,⟨?_,?_⟩,?_,?_⟩
  · simpa only [smul_sub] using (Delta _ _).smul_mem k hy.projected.modif
  · intro l he
    rw [map_smul,hy.projected.fixed _ he]
  · intro g hg he
    exact hy.support _ hg (fun hh ↦ he (by change k • y.val g = 0; rw [hh,smul_zero]))
  change _ • (k • y.val 1) = _
  rw [smul_comm,hy.formula]

end Mackey

end BUFM.LLC
end

end


-- JIntegral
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

variable {M N : Subgroup G} {x y z : smoothVectors t}

variable [CharZero K] [T2Space G]

variable {L₀ : Subgroup G} {v v' : V}

variable (F : Geometry t U L₀)
include F

theorem has_value (p : Projection B U) (hx : Bounded B x.val) :
    ∃ v, value U L₀ x v := by
  obtain ⟨D,hD,hd,hh⟩ := p.support hx
  obtain ⟨L,hl,hc,he⟩ := F.bounded _ (F.start.compact.union hD)
    (Set.union_subset F.start.le hd)
  have hs : L₀ ≤ L := fun _ h ↦ he (Or.inl h)
  have h : Chunk U L := ⟨hl,hc,Subgroup.isOpen_mono (fun _ h ↦ hs h) F.start.isOpen⟩
  have hu : confined U L x := by
    intro g hg hn
    obtain ⟨b,hb,d,hd,hm⟩ := hh _ hg hn
    exact ⟨b,hb,d,he (Or.inr hd),hm⟩
  obtain ⟨y,hy,h'⟩ := confine h hu
  exact ⟨_,L,h,y,hy,h',rfl⟩

theorem zero_value (h : ∀ g : G, ∃ b ∈ B, ∃ u ∈ U, g = b*u)
    (hx : value U L₀ x 0) : x ∈ Delta (translate t) U := by
  obtain ⟨L,hl,y,hy⟩ := hx
  have hz : y.val 1 = 0 := (smul_eq_zero.mp hy.formula).resolve_left
    (hl.mass_ne F.closed F.start)
  have he : y = 0 := by
    apply Subtype.ext
    funext g
    change y.val g = 0
    obtain ⟨b,hb,u,hu,rfl⟩ := h g
    rw [y.prop.1 ⟨b,hb⟩]
    suffices y.val u = 0 by rw [this,map_zero]
    by_contra hn
    obtain ⟨b',hb',l,hl',rfl⟩ := hy.support _ hu hn
    have hm : y.val l = y.val 1 := hy.projected.eval (by simpa using L.inv_mem hl')
    exact hn (by rw [y.prop.1 ⟨b',hb'⟩,hm,hz,map_zero])
  have hh := hy.projected.modif
  rw [he,zero_sub,Submodule.neg_mem_iff] at hh
  exact delta_mono _ hl.le hh

variable [U.Normal]
omit F in
theorem shifted_eval (b : B) (g : G) :
    (translate t b.val x).val g = t b (x.val (b.val⁻¹*g*b.val)) := by
  rw [← x.prop.1]
  simp only [← mul_assoc,mul_inv_cancel,one_mul]
  rfl

theorem value.shift (h : value U L₀ x v) (b : B) :
    value U L₀ (translate t b.val x)
      (transfer (K:=K) F.closed F.start b • t b v) := by
  obtain ⟨L,hl,y,hy⟩ := h
  refine ⟨carry b.val L,hl.carry b.val,translate t b.val y,⟨?_,?_⟩,?_,?_⟩
  · rw [← map_sub]
    exact delta_norm (fun g hg ↦ carry_iff.mpr (by simpa [mul_assoc] using hg))
      hy.projected.modif
  · intro l he
    have hm := hy.projected.fixed _ (carry_iff.mp he)
    simpa only [← End.mul_apply,← map_mul,← mul_assoc,mul_inv_cancel,one_mul]
      using congrArg (translate t b.val) hm
  · intro g hg he
    have hm : b.val⁻¹*g*b.val ∈ U := by
      simpa using Subgroup.Normal.conj_mem (inferInstance : U.Normal) _ hg b.val⁻¹
    obtain ⟨a,ha,l,hl',h⟩ := hy.support _ hm (fun hh ↦ he (by rw [shifted_eval,hh,map_zero]))
    refine ⟨b.val*a*b.val⁻¹,B.mul_mem (B.mul_mem b.prop ha) (B.inv_mem b.prop),
      b.val*l*b.val⁻¹,carry_iff.mpr (by simpa [mul_assoc] using hl'),?_⟩
    calc
      g = b.val*(b.val⁻¹*g*b.val)*b.val⁻¹ := by group
      _ = _ := by rw [h]; group
  rw [shifted_eval,mul_one,inv_mul_cancel,transfer_change F.closed F.start hl b,← hy.formula,
    map_smul,mul_smul]

end Mackey

end BUFM.LLC
end

end


-- JMatched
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

variable {M N : Subgroup G} {x y z : smoothVectors t}

variable [CharZero K] [T2Space G]

variable {L₀ : Subgroup G} {v v' : V}

variable (F : Geometry t U L₀)
include F

theorem linear_value (p : Projection B U) {A : Submodule K (smoothVectors t)}
    (ha : ∀ x ∈ A, Bounded B x.val) :
    ∃ q : smoothVectors t →ₗ[K] V, ∀ x ∈ A, value U L₀ x (q x) := by
  choose f hf using fun a : A ↦ has_value F p (ha a.val a.prop)
  let m : A →ₗ[K] V := {
    toFun := f
    map_add' a b := (hf (a+b)).unique F ((hf a).add F (hf b))
    map_smul' k a := (hf (k • a)).unique F ((hf a).smul k)
  }
  obtain ⟨q,hq⟩ := m.exists_extend
  refine ⟨q,fun x hx ↦ ?_⟩
  have hh : q x = f ⟨x,hx⟩ := LinearMap.congr_fun hq ⟨x,hx⟩
  rw [hh]
  exact hf ⟨x,hx⟩

omit F in
def weighted (d : B →* K) (t : B →* End K V) : B →* End K V where
  toFun b := d b • t b
  map_one' := by rw [map_one,map_one,one_smul]
  map_mul' b c := by
    apply LinearMap.ext
    intro y
    rw [map_mul,map_mul,End.mul_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,map_smul,End.mul_apply,mul_smul]

variable [U.Normal] {τ : G →* End K W}

def transport (p : Projection B U)
    (h : ∀ g : G, ∃ b ∈ B, ∃ u ∈ U, g = b*u)
    (hτ : ∀ u ∈ U, τ u = 1)
    (M : Member (translate t) τ (fun x ↦ Bounded B x.val)) :
    Member (weighted (transfer F.closed F.start) t) (τ.comp B.subtype) := by
  let q := (linear_value F p M.prop).choose
  have hq := (linear_value F p M.prop).choose_spec
  apply (M.restrict B.subtype).pass q _ (fun _ _ ↦ trivial)
  · intro x hx hh
    have he := hq x hx
    change value U L₀ x (q x) at he
    rw [hh] at he
    exact member_vanish (loc_elliptic F.bounded) (induction_fixed _) hτ M x hx
      (zero_value F h he)
  intro b x hx
  exact value.unique F (hq _ (M.stable b.val _ hx)) ((hq _ hx).shift F b)

#print axioms transport

end Mackey

end BUFM.LLC
end

end


-- PPatch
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

namespace Patches
variable {H J M : Subgroup G} {a g : G} {x y z : smoothVectors t}

def zone (B H : Subgroup G) (a g : G) := ∃ b : B, ∃ h : H, g = b.val * a * h.val

theorem shift_left (b : B) :
    zone B H a (b.val * g) ↔ zone B H a g := by
  constructor
  · rintro ⟨c,h,e⟩
    exact ⟨b⁻¹*c,h,by rw [Subgroup.coe_mul,Subgroup.coe_inv]; rw [mul_assoc,mul_assoc,← mul_assoc c.val,← e,inv_mul_cancel_left]⟩
  rintro ⟨c,h,rfl⟩
  exact ⟨b*c,h,by simp only [Subgroup.coe_mul,mul_assoc]⟩

theorem shift_right (h : H) :
    zone B H a (g * h.val) ↔ zone B H a g := by
  constructor
  · rintro ⟨b,k,e⟩
    exact ⟨b,k*h⁻¹,by rw [Subgroup.coe_mul,Subgroup.coe_inv,← mul_assoc,← e,mul_inv_cancel_right]⟩
  rintro ⟨b,k,rfl⟩
  exact ⟨b,k*h,by rw [Subgroup.coe_mul,mul_assoc]⟩

def tile (t : B →* End K V) (H : Subgroup G) (a : G) (v : V) (g : G) :=
  if h : zone B H a g then t h.choose v else 0

theorem tile_eq {v : V} (hf : ∀ b : B, a⁻¹ * b.val * a ∈ H → t b v = v)
    (b : B) (h : H) (he : g = b.val * a * h.val) :
    tile t H a v g = t b v := by
  let hx : zone B H a g := ⟨b,h,he⟩
  rw [tile,dif_pos hx]
  obtain ⟨k,hk⟩ := hx.choose_spec
  have h' : a⁻¹ * (b⁻¹ * hx.choose).val * a = h.val * k.val⁻¹ := by
    rw [Subgroup.coe_mul,Subgroup.coe_inv]
    calc
      _ = a⁻¹ * b.val⁻¹ * (hx.choose.val * a * k.val) * k.val⁻¹ := by group
      _ = _ := by rw [← hk,he]; group
  have hh := hf (b⁻¹*hx.choose) (h' ▸ H.mul_mem h.prop (H.inv_mem k.prop))
  exact (show t b (t (b⁻¹*hx.choose) v) = t hx.choose v by
    rw [← End.mul_apply,← map_mul,mul_inv_cancel_left]).symm.trans (congrArg (t b) hh)

theorem has_tile {v : V} (ho : IsOpen (H : Set G))
    (hf : ∀ b : B, a⁻¹ * b.val * a ∈ H → t b v = v) :
    ∃ x : smoothVectors t, x.val a = v ∧ (∀ h ∈ H, translate t h x = x) ∧
      (∀ g, x.val g ≠ 0 → zone B H a g) := by
  let f := tile t H a v
  have he (g : G) (h : H) : f (g*h.val) = f g := by
    by_cases hg : zone B H a g
    · obtain ⟨b,k,rfl⟩ := hg
      exact (tile_eq hf b (k*h) (by rw [Subgroup.coe_mul,mul_assoc])).trans
        (tile_eq hf b k rfl).symm
    simp only [f,tile,dif_neg hg,dif_neg (mt (shift_right h).mp hg)]
  have hs : f ∈ smoothVectors t := by
    constructor
    · intro b g
      by_cases hg : zone B H a g
      · obtain ⟨c,h,rfl⟩ := hg
        exact (tile_eq hf (b*c) h (by simp only [Subgroup.coe_mul,mul_assoc])).trans
          (by rw [map_mul,End.mul_apply,show f _ = _ from tile_eq hf c h rfl])
      simp only [f,tile,dif_neg hg,dif_neg (mt (shift_left b).mp hg),map_zero]
    filter_upwards [ho.mem_nhds H.one_mem] with h hh using fun g ↦ he g ⟨h,hh⟩
  refine ⟨⟨f,hs⟩,?_,fun h hh ↦ Subtype.ext (funext fun g ↦ he g ⟨h,hh⟩),?_⟩
  · exact (tile_eq hf 1 1 (g:=a) (by simp)).trans (by rw [map_one,End.one_apply])
  intro g hn
  exact Classical.byContradiction fun hh ↦ hn (dif_neg hh)
end Patches

end Mackey

end BUFM.LLC
end

end


-- PDecompose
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

namespace Patches
variable {H J M : Subgroup G} {a g : G} {x y z : smoothVectors t}

def Fixed (H : Subgroup G) (x : smoothVectors t) := ∀ h ∈ H, translate t h x = x

theorem Fixed.at (hx : Fixed H x) (a : G) (h : H) : x.val (a*h.val) = x.val a :=
  congrArg (fun y : smoothVectors t ↦ y.val a) (hx _ h.prop)

theorem Fixed.origin (hx : Fixed H x) (a : G) :
    ∀ b : B, a⁻¹ * b.val * a ∈ H → t b (x.val a) = x.val a := by
  intro b hb
  have hh := hx.at a ⟨_,hb⟩
  rwa [← x.prop.1,show b.val*a = a*(a⁻¹*b.val*a) by group]

theorem Fixed.equal (hx : Fixed H x) (hy : Fixed H y) (he : x.val a = y.val a)
    (h : zone B H a g) : x.val g = y.val g := by
  obtain ⟨b,j,rfl⟩ := h
  rw [hx.at,hy.at,x.prop.1,y.prop.1,he]

theorem cover (h : Jacquet.Series.FactorsThrough B L) (hc : IsCompact (L : Set G))
    (ho : IsOpen (H : Set G)) : ∃ s : Finset L, ∀ g, ∃ k ∈ s, zone B H k.val g := by
  letI := isCompact_iff_compactSpace.mp hc
  letI := Subgroup.quotient_finite_of_isOpen _ (show IsOpen (H.subgroupOf L : Set L) from
    ho.preimage continuous_subtype_val)
  letI := Fintype.ofFinite (L ⧸ H.subgroupOf L)
  refine ⟨Finset.univ.image (fun q : L ⧸ H.subgroupOf L ↦ q.out),fun g ↦ ?_⟩
  obtain ⟨b,k,rfl⟩ := h g
  let q : L ⧸ H.subgroupOf L := ↑k
  have hh : (q.out.val)⁻¹*k.val ∈ H := (QuotientGroup.eq (s:=H.subgroupOf L) (a:=q.out) (b:=k)).mp (QuotientGroup.out_eq' q)
  exact ⟨q.out,Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩,b,⟨_,hh⟩,by
    simp only [mul_assoc,mul_inv_cancel_left]⟩

theorem by_tiles (h : Jacquet.Series.FactorsThrough B L) (hc : IsCompact (L : Set G))
    (ho : IsOpen (H : Set G)) (hx : Fixed H x)
    (P : smoothVectors t → Prop) (hz : P 0) (ha : ∀ y z, P y → P z → P (y+z))
    (hp : ∀ k : L, ∀ y : smoothVectors t, Fixed H y →
      (∀ g, y.val g ≠ 0 → zone B H k.val g) → P y) : P x := by
  obtain ⟨s,hs⟩ := cover h hc ho
  have hh : ∀ s : Finset L, ∀ y : smoothVectors t, Fixed H y →
      (∀ g, y.val g ≠ 0 → ∃ k ∈ s, zone B H k.val g) → P y := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro y _ h
      have he : y = 0 := by
        apply Subtype.ext
        funext g
        by_contra hn
        obtain ⟨_,h,_⟩ := h g hn
        simpa using h
      rwa [he]
    | @insert k u _ ih =>
      intro y hy he
      obtain ⟨z,hz',hf,hs'⟩ := has_tile ho (hy.origin k.val)
      have h : P (y-z) := by
        apply ih
        · intro j hj
          rw [map_sub,hy _ hj,hf _ hj]
        intro g hn
        change y.val g - z.val g ≠ 0 at hn
        have hm : ¬zone B H k.val g := fun hh ↦ hn (sub_eq_zero.mpr (hy.equal hf hz'.symm hh))
        have hz'' : z.val g = 0 := Classical.byContradiction fun h ↦ hm (hs' g h)
        obtain ⟨a,ha,hh⟩ := he g (by rwa [hz'',sub_zero] at hn)
        exact ⟨a,(Finset.mem_insert.mp ha).resolve_left (fun h ↦ hm (h ▸ hh)),hh⟩
      simpa only [sub_add_cancel] using ha _ _ h (hp k z hf hs')
  exact hh s x hx fun g _ ↦ hs g

end Patches

end Mackey

end BUFM.LLC
end

end


-- PIndex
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


namespace Mackey
variable {G K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field K]
    {H L M U B : Subgroup G}

theorem index_by_kernel (p : G →* G)
    (hp : ∀ x, p (p x) = p x)
    (hL : ∀ x ∈ L, p x ∈ L) (hM : ∀ x ∈ M, p x ∈ M) :
    L.relindex M =
      (p.ker ⊓ L).relindex (p.ker ⊓ M) * (L.map p).relindex (M.map p) := by
  let A := (L.map p).comap p ⊓ M
  let C := L ⊓ M
  have hc : C ≤ A := fun x h ↦ ⟨⟨x,h.1,rfl⟩,h.2⟩
  have h : Function.Surjective (inQuotient (B:=p.ker) (L:=C) (M:=A)) := by
    intro q
    apply in_range hc
    let x := q.out.val
    have hx : x ∈ M := q.out.prop.2
    have hz : p x ∈ L := by
      obtain ⟨y,hy,he⟩ := q.out.prop.1
      exact he ▸ hL y hy
    refine ⟨x*(p x)⁻¹,?_,p x,⟨hz,hM x hx⟩,by rw [inv_mul_cancel_right]⟩
    rw [MonoidHom.mem_ker,map_mul,map_inv,hp,mul_inv_cancel]
  have hm : p.ker ⊓ A = p.ker ⊓ M := by
    apply le_antisymm (inf_le_inf_left _ inf_le_right)
    intro x hx
    refine ⟨hx.1,?_,hx.2⟩
    change p x ∈ L.map p
    rw [MonoidHom.mem_ker.mp hx.1]
    exact (L.map p).one_mem
  have hh : (p.ker ⊓ C).relindex (p.ker ⊓ A) = C.relindex A :=
    Nat.card_congr (Equiv.ofBijective inQuotient ⟨in_injective,h⟩)
  rw [hm,show p.ker ⊓ C = (p.ker ⊓ L) ⊓ (p.ker ⊓ M) from by
      ext x; simp [C]; tauto,
    Subgroup.inf_relindex_right] at hh
  rw [← Subgroup.inf_relindex_right L M,← Subgroup.relindex_mul_relindex C A M hc inf_le_right,
    hh,show A = (L.map p).comap p ⊓ M from rfl,Subgroup.inf_relindex_right,Subgroup.relindex_comap]

theorem volume_by_kernel (p : G →* G)
    (hp : ∀ x, p (p x) = p x)
    (hL : ∀ x ∈ L, p x ∈ L) (hM : ∀ x ∈ M, p x ∈ M) :
    volume K L M = volume K (p.ker ⊓ L) (p.ker ⊓ M) *
      volume K (L.map p) (M.map p) := by
  rw [volume,index_by_kernel p hp hM hL,index_by_kernel p hp hL hM,
    Nat.cast_mul,Nat.cast_mul,volume,volume,div_mul_div_comm]

end Mackey

end BUFM.LLC
end

end


-- PCompact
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


namespace Mackey
variable {G K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Field K]
    {H L M U B : Subgroup G}

variable [CharZero K]

theorem positive_order {r : K} (a b n : ℕ) (hb : (b : K) ≠ 0) (hn : 0 < n)
    (hr : r = (a : K)/b) (he : r ^ n = 1) : r = 1 := by
  rw [hr,div_pow,div_eq_iff (pow_ne_zero _ hb),one_mul,← Nat.cast_pow,← Nat.cast_pow,
    Nat.cast_inj] at he
  rw [hr,(Nat.pow_left_inj hn.ne').mp he,div_self hb]

theorem mass_order (hl : Chunk (⊤ : Subgroup G) L) (hb : IsClosed (B : Set G))
    (b : B) {n : ℕ} (hn : 0 < n) (he : (transfer (K:=K) hb hl b) ^ n = 1) :
    transfer (K:=K) hb hl b = 1 := by
  let A := carry b.val L
  have ha : Chunk ⊤ A := hl.carry _
  apply positive_order (L.relindex A * (B ⊓ A).relindex (B ⊓ L))
    (A.relindex L * (B ⊓ L).relindex (B ⊓ A)) n _ hn _ he
  · rw [Nat.cast_mul]
    exact mul_ne_zero (ha.ne hl) ((hl.cut hb).ne (ha.cut hb))
  rw [transfer_value,mass,volume,volume,Nat.cast_mul,Nat.cast_mul]
  unfold A
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem carry_self {x : G} (h : x ∈ L) : carry x L = L := by
  ext y
  rw [carry_iff]
  constructor
  · intro hh
    simpa [mul_assoc] using L.mul_mem (L.mul_mem h hh) (L.inv_mem h)
  exact fun hh ↦ L.mul_mem (L.mul_mem (L.inv_mem h) hh) h

theorem transfer_compact (hl : Chunk (⊤ : Subgroup G) L) (hb : IsClosed (B : Set G))
    (b : B) (hc : IsCompact (H : Set G)) (h : b.val ∈ H) :
    transfer (K:=K) hb hl b = 1 := by
  letI := isCompact_iff_compactSpace.mp hc
  letI := Subgroup.quotient_finite_of_isOpen _ (hl.subopen (show H ≤ ⊤ from le_top))
  obtain ⟨n,hn,_,hh⟩ := Subgroup.exists_pow_mem_of_relindex_ne_zero
    (show L.relindex H ≠ 0 from (show 0 < Nat.card (H ⧸ L.subgroupOf H) from Nat.card_pos).ne') h
  apply mass_order hl hb b hn
  rw [← map_pow,transfer_value,Subgroup.coe_pow,carry_self hh.1,mass_self]

end Mackey

end BUFM.LLC
end

end


-- PSymmetric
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


namespace Mackey
variable {G K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Field K]
    {H L M U B : Subgroup G}

theorem symmetric_index (θ : G ≃* G) {x : G}
    (hL : ∀ y, θ y ∈ L ↔ y ∈ L) (hx : θ x = x⁻¹) :
    L.relindex (carry x L) = (carry x L).relindex L := by
  have hm : L.comap θ.toMonoidHom = L := Subgroup.ext hL
  have hc : (carry x L).map θ.toMonoidHom = carry x⁻¹ L := by
    ext z
    obtain ⟨y,rfl⟩ := θ.surjective z
    have hm : θ y ∈ (carry x L).map θ.toMonoidHom ↔ y ∈ carry x L :=
      ⟨by rintro ⟨z,hz,he⟩; exact (show z = y from θ.injective he) ▸ hz,fun h ↦ ⟨y,h,rfl⟩⟩
    rw [hm,carry_iff,carry_iff]
    have he : (x⁻¹)⁻¹ * θ y * x⁻¹ = θ (x⁻¹*y*x) := by rw [map_mul,map_mul,map_inv,hx]
    rw [he,hL]
  calc
    L.relindex (carry x L) = L.relindex (carry x⁻¹ L) := by
      rw [← hc,← Subgroup.relindex_comap,hm]
    _ = (carry x L).relindex L := by
      rw [← carry_relindex (L:=L) (M:=carry x⁻¹ L) x,← carry_mul,mul_inv_cancel,carry_one]

theorem carry_subgroup (x : B) :
    carry x (L.subgroupOf B) = (carry x.val L).subgroupOf B := by
  ext z
  rw [carry_iff]
  exact carry_iff.symm

theorem carry_based (x : B) :
    carry x ((B ⊓ L).subgroupOf B) = (B ⊓ carry x.val L).subgroupOf B := by
  rw [carry_subgroup,carry_inf]

theorem index_over (x : B) (hL : L ≤ B) :
    (L.subgroupOf B).relindex (carry x (L.subgroupOf B)) = L.relindex (carry x.val L) := by
  have hc : carry x.val L ≤ B := by
    intro y hy
    simpa [mul_assoc] using B.mul_mem (B.mul_mem x.prop (hL (carry_iff.mp hy))) (B.inv_mem x.prop)
  rw [carry_subgroup,Subgroup.relindex_subgroupOf hc]

theorem index_under (x : B) (hL : L ≤ B) :
    (carry x (L.subgroupOf B)).relindex (L.subgroupOf B) = (carry x.val L).relindex L := by
  rw [carry_subgroup,Subgroup.relindex_subgroupOf hL]

theorem symmetric_sub (θ : G ≃* G) {x : B} {M : Subgroup B}
    (hL : ∀ y, θ y ∈ M.map B.subtype ↔ y ∈ M.map B.subtype)
    (hx : θ x.val = x.val⁻¹) :
    M.relindex (carry x M) = (carry x M).relindex M := by
  let L := M.map B.subtype
  have hl : L ≤ B := by rintro _ ⟨y,_,rfl⟩; exact y.prop
  have he : L.subgroupOf B = M := by
    ext y
    exact ⟨by rintro ⟨z,hz,h⟩; exact (show z = y from Subtype.ext h) ▸ hz,fun h ↦ ⟨y,h,rfl⟩⟩
  have t : L.relindex (carry x.val L) = (carry x.val L).relindex L :=
    symmetric_index θ hL hx
  rwa [← index_over x hl,← index_under x hl,he] at t

end Mackey

end BUFM.LLC
end

end


-- PMean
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

namespace Patches
variable {H J M : Subgroup G} {a g : G} {x y z : smoothVectors t}

variable [CharZero K] [T2Space G]

variable (t) (hL : Chunk ⊤ L)

def avg : End K (smoothVectors t) where
  toFun x := (projected hL.compact x).choose
  map_add' x y := by
    have h (x : smoothVectors t) : Projected L x (projected hL.compact x).choose :=
      ⟨(projected hL.compact x).choose_spec.1,(projected hL.compact x).choose_spec.2.1⟩
    apply (h _).unique hL.compact
    refine ⟨?_,fun l hl ↦ ?_⟩
    · rw [add_sub_add_comm]
      exact (Delta _ _).add_mem (h x).modif (h y).modif
    rw [map_add,(h x).fixed _ hl,(h y).fixed _ hl]
  map_smul' a x := by
    have h (x : smoothVectors t) : Projected L x (projected hL.compact x).choose :=
      ⟨(projected hL.compact x).choose_spec.1,(projected hL.compact x).choose_spec.2.1⟩
    apply (h _).unique hL.compact
    refine ⟨?_,fun l hl ↦ ?_⟩
    · rw [RingHom.id_apply,← smul_sub]
      exact (Delta _ _).smul_mem a (h x).modif
    rw [map_smul,(h x).fixed _ hl]

def mean : smoothVectors t →ₗ[K] V :=
  (LinearMap.proj 1).comp ((smoothVectors t).subtype.comp (avg t hL))

theorem avged (x : smoothVectors t) : Projected L x (avg t hL x) :=
  ⟨(projected hL.compact x).choose_spec.1,(projected hL.compact x).choose_spec.2.1⟩

variable {t}

theorem mean_small {g : G} (hg : g ∈ L) (x : smoothVectors t) :
    mean t hL (translate t g x) = mean t hL x := by
  have h := avged t hL x
  have he : avg t hL (translate t g x) = avg t hL x := by
    apply (avged _ _ _).unique hL.compact
    refine ⟨?_,h.fixed⟩
    simpa only [sub_sub_sub_cancel_right] using
      (Delta (translate t) L).sub_mem h.modif (diff _ hg x)
  exact congrArg (fun z : smoothVectors t ↦ z.val 1) he

theorem mean_local (hb : IsClosed (B : Set G)) (ht : ∀ b ∈ L.subgroupOf B, t b = 1)
    (hH : Chunk ⊤ H) (hle : H ≤ L) (hx : Fixed H x) (hs : confined L H x) :
    mean t hL x = mass B K H L • x.val 1 := by
  have hm : Chunk L H := ⟨hle,hH.compact,hH.subopen le_top⟩
  have hn : Chunk L L := ⟨le_rfl,hL.compact,hL.subopen le_top⟩
  have hh : mass B K L H • mean t hL x = x.val 1 :=
    relative_eval hb ht hm hn hle ⟨by simp,hx⟩ (avged _ _ _) hs
  rw [← hh,← mul_smul,mass_cycle hb hH hL hH,mass_self,one_smul]

theorem shifted_tile (hx : Fixed H x) (hs : ∀ g, x.val g ≠ 0 → zone B H a g) (b : B) :
    Fixed (carry (b.val*a) H) (translate t (b.val*a) x) ∧
      confined L (carry (b.val*a) H) (translate t (b.val*a) x) := by
  constructor
  · intro u hu
    have hh := congrArg (translate t (b.val*a)) (hx _ (carry_iff.mp hu))
    simpa only [← End.mul_apply,← map_mul,← mul_assoc,mul_inv_cancel,one_mul] using hh
  intro g _ hg
  obtain ⟨c,j,h⟩ := hs (g*(b.val*a)) hg
  refine ⟨c.val*b.val⁻¹,B.mul_mem c.prop (B.inv_mem b.prop),
    (b.val*a)*j.val*(b.val*a)⁻¹,carry_iff.mpr (by simpa [mul_assoc] using j.prop),?_⟩
  calc
    g = g*(b.val*a)*(b.val*a)⁻¹ := (mul_inv_cancel_right ..).symm
    _ = _ := by rw [h]; group

end Patches
end Mackey

end BUFM.LLC
end

end


-- PInvariant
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

namespace Patches
variable {H J M : Subgroup G} {a g : G} {x y z : smoothVectors t}

variable [CharZero K] [T2Space G]

theorem global_open (hL : Chunk ⊤ L) : IsOpen (L : Set G) :=
  hL.isOpen.preimage (show Continuous (fun x : G ↦ (⟨x,trivial⟩ : (⊤ : Subgroup G))) from
    continuous_id.subtype_mk _)

theorem both_levels (g : G) (hL : Chunk ⊤ L) (x : smoothVectors t) :
    ∃ H : Subgroup G, Chunk ⊤ H ∧ H ≤ L ∧ carry g H ≤ L ∧ Fixed H x := by
  obtain ⟨D,hD⟩ := (induction_fixed t).open_fix x
  let M := D.toSubgroup ⊓ L
  have hm : Chunk ⊤ M := ⟨le_top,hL.compact.inter_left D.isClosed,
    (D.isOpen.inter (global_open hL)).preimage continuous_subtype_val⟩
  refine ⟨M ⊓ carry g⁻¹ L,hm.inf (hL.carry g⁻¹),inf_le_left.trans inf_le_right,?_,
    fun j hj ↦ hD j hj.1.1⟩
  intro y hy
  have hh := carry_iff.mp (carry_iff.mp hy).2
  simpa [mul_assoc] using hh

theorem carry_le {g : G} (hg : g ∈ L) (h : H ≤ L) : carry g H ≤ L := by
  intro y hy
  rw [← carry_self hg]
  exact carry_iff.mpr (h (carry_iff.mp hy))

variable (hL : Chunk ⊤ L)
    (hb : IsClosed (B : Set G)) (h : Jacquet.Series.FactorsThrough B L)
    (ht : ∀ b ∈ L.subgroupOf B, t b = 1)
    (hχ : ∀ b : B, transfer (K:=K) hb hL b • t b = 1)
include h ht hχ

theorem mean_invariant (g : G) (x : smoothVectors t) :
    mean t hL (translate t g x) = mean t hL x := by
  obtain ⟨H,hH,h₁,h₂,hx⟩ := both_levels g hL x
  apply by_tiles h hL.compact (global_open hH) hx
    (fun y ↦ mean t hL (translate t g y) = mean t hL y) (by rw [map_zero,map_zero])
  · intro y z hy hz
    rw [map_add,map_add,hy,hz,map_add]
  intro k y hf hs
  obtain ⟨b,j,he⟩ := h (k.val*g⁻¹)
  have eq : j.val*g = b.val⁻¹*k.val := by rw [← inv_mul_cancel_left b.val j.val,← he]; group
  have hh (u : B) (hu : carry (u.val*k.val) H ≤ L) :
      mean t hL (translate t (u.val*k.val) y) =
        mass B K (carry k.val H) L • y.val k.val := by
    obtain ⟨hp,hq⟩ := shifted_tile (L:=L) hf hs u
    rw [mean_local hL hb ht (hH.carry _) hu hp hq]
    change _ • y.val (1*(u.val*k.val)) = _
    rw [one_mul,y.prop.1,carry_mul,transfer_change hb hL (hH.carry _),mul_comm,
      mul_smul,← LinearMap.smul_apply,hχ,End.one_apply]
  have hn : carry ((b⁻¹).val*k.val) H ≤ L := by
    rw [Subgroup.coe_inv,← eq,carry_mul]
    exact carry_le j.prop h₂
  have hm : carry ((1:B).val*k.val) H ≤ L := by
    rw [Subgroup.coe_one,one_mul]
    exact carry_le k.prop h₁
  have hl := (hh b⁻¹ hn).trans (hh 1 hm).symm
  rw [Subgroup.coe_inv,← eq,Subgroup.coe_one,one_mul,map_mul,End.mul_apply,
    mean_small hL j.prop,mean_small hL k.prop] at hl
  exact hl

end Patches
end Mackey

end BUFM.LLC
end

end


-- PProduct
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

namespace Patches
variable {H J M : Subgroup G} {a g : G} {x y z : smoothVectors t}

variable [CharZero K] [T2Space G]

variable {s : B →* End K W} {χ : B →* K} (A : V →ₗ[K] W →ₗ[K] K)
  (ha : ∀ b v w, A (t b v) (s b w) = χ b * A v w)
  (hL : Chunk ⊤ L)

def scalar (χ : B →* K) : B →* End K K where
  toFun b := χ b • 1
  map_one' := by rw [map_one,one_smul]
  map_mul' b c := by
    apply LinearMap.ext
    intro z
    simp only [map_mul,End.mul_apply,LinearMap.smul_apply,End.one_apply,smul_smul]

def point (ha : ∀ b v w, A (t b v) (s b w) = χ b * A v w)
    (x : smoothVectors t) (y : smoothVectors s) : smoothVectors (scalar χ) :=
  ⟨fun g ↦ A (x.val g) (y.val g), by
    constructor
    · intro b g
      dsimp only
      rw [x.prop.1,y.prop.1,ha]
      rfl
    filter_upwards [x.prop.2,y.prop.2] with u hu hv
    intro g
    rw [hu,hv]⟩

include ha in
def form : smoothVectors t →ₗ[K] smoothVectors s →ₗ[K] K where
  toFun x := {
    toFun y := mean _ hL (point A ha x y)
    map_add' y z := by
      rw [← map_add]
      exact congrArg (mean _ hL) (Subtype.ext (funext (fun g ↦
        map_add (A (x.val g)) (y.val g) (z.val g))))
    map_smul' a y := by
      rw [RingHom.id_apply,← map_smul]
      exact congrArg (mean _ hL) (Subtype.ext (funext (fun g ↦
        map_smul (A (x.val g)) a (y.val g))))
  }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change mean _ hL (point A ha (x+y) z) = mean _ hL (point A ha x z) + mean _ hL (point A ha y z)
    rw [← map_add]
    exact congrArg (mean _ hL) (Subtype.ext (funext (fun g ↦
      LinearMap.congr_fun (map_add A (x.val g) (y.val g)) (z.val g))))
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    change mean _ hL (point A ha (a • x) y) = a • mean _ hL (point A ha x y)
    rw [← map_smul]
    exact congrArg (mean _ hL) (Subtype.ext (funext (fun g ↦
      LinearMap.congr_fun (map_smul A a (x.val g)) (y.val g))))

variable (hb : IsClosed (B : Set G)) (h : Jacquet.Series.FactorsThrough B L)
    (hχ : transfer (K:=K) hb hL * χ = 1)

include hχ in
theorem scalar_small : ∀ b ∈ L.subgroupOf B, scalar χ b = 1 := by
  intro b hh
  have he : transfer hb hL b * χ b = 1 := DFunLike.congr_fun hχ b
  rw [transfer_value,carry_self (show b.val ∈ L from hh),mass_self,one_mul] at he
  change χ b • (1 : End K K) = 1
  rw [he,one_smul]

include ha hχ h in
theorem invariant (g : G) (x : smoothVectors t) (y : smoothVectors s) :
    form A ha hL (translate t g x) (translate s g y) = form A ha hL x y := by
  have ht (b : B) : transfer (K:=K) hb hL b • scalar χ b = 1 := by
    change transfer (K:=K) hb hL b • χ b • (1 : End K K) = 1
    rw [← mul_smul,show transfer hb hL b * χ b = 1 from DFunLike.congr_fun hχ b,one_smul]
  exact mean_invariant hL hb h (scalar_small hL hb hχ) ht g (point A ha x y)

end Patches
end Mackey

end BUFM.LLC
end

end
