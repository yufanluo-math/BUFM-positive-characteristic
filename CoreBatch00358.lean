import Positive.TameConjugationAction
import BUFM.InertiaFiniteAway
import CoreBatch00334
import BUFM.RankOneGlobal


-- Positive.PowerInWild
section


/-! # A pro-prime-to-p kernel inside a finite abelian p-quotient -/
noncomputable section
namespace BUFM.Reduction.Classes
open Primes Topology
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {H D : Subgroup G}
variable [TopologicalSpace G] [IsTopologicalGroup G]


variable [CompactSpace G] {F : Type v} [Group F] [TopologicalSpace F] {p : ℕ}
    {i : F →* G}

theorem wild_mem (o : IsOpen (D : Set G)) (le : D ≤ H) (h : AbelianMod H D)
    {e : ℕ} (he : ∀ x ∈ H, x^(p^e) ∈ D) (hc : Continuous i)
    (t : Tame.PrimeTo p F) (x : F) (hx : i x ∈ H) : i x ∈ D := by
  haveI := D.quotient_finite_of_isOpen o
  haveI := D.finiteIndex_of_finite_quotient
  have ho := D.normalCore.isOpen_of_isClosed_of_finiteIndex
    (D.normalCore_isClosed (D.isClosed_of_isOpen o))
  obtain ⟨n,hn,hn'⟩ := t (D.normalCore.comap i) inferInstance (ho.preimage hc) x
  have hy : (i x)^n ∈ D := by
    rw [← map_pow]
    exact D.normalCore_le hn'
  haveI := h.normal le
  let y : H := ⟨i x,hx⟩
  let z := QuotientGroup.mk' (D.subgroupOf H) y
  have ha : z^n = 1 := (pow_mem_iff y n).mpr hy
  have hb : z^(p^e) = 1 := (pow_mem_iff y _).mpr (he _ hx)
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  rw [(hn.pow_right e).gcd_eq_one,Nat.dvd_one] at hd
  exact (QuotientGroup.eq_one_iff y).mp (orderOf_eq_one_iff.mp hd)

theorem image_mem (o : IsOpen (D : Set G)) (le : D ≤ H) (h : AbelianMod H D)
    {e : ℕ} (he : ∀ x ∈ H, x^(p^e) ∈ D) (hc : Continuous i)
    {B : Type w} [Group B] {β : F →* B} (t : Tame.PrimeTo p β.ker) {x : F}
    (hx : i x ∈ H) (ha : β x ∈ (D.comap i).map β) : i x ∈ D := by
  obtain ⟨y,hy,hb⟩ := ha
  let z : β.ker := ⟨x*y⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,hb,mul_inv_cancel]⟩
  have hv := wild_mem (i := i.comp β.ker.subtype) o le h he (hc.comp continuous_subtype_val :
    Continuous (i.comp β.ker.subtype)) t z (by
      change i (x*y⁻¹) ∈ H
      rw [map_mul,map_inv]
      exact H.mul_mem hx (H.inv_mem (le hy)))
  change i (x*y⁻¹) ∈ D at hv
  rwa [map_mul,map_inv,D.mul_mem_cancel_right (D.inv_mem hy)] at hv

end BUFM.Reduction.Classes

end
end


-- Positive.ResidueExponent
section



/-! # A single exponent for inertia after passage to an arbitrary open subgroup -/
noncomputable section
namespace BUFM.Reduction.Classes
open Primes Topology
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {H D : Subgroup G}


theorem comm_power (h : AbelianMod H D) {a x : G} (ha : a ∈ H) (hx : x ∈ H)
    {n : ℕ} (hn : 1 ≤ n) (hr : a*x*a⁻¹*(x^n)⁻¹ ∈ D) : x^(n-1) ∈ D := by
  have he := D.inv_mem (D.mul_mem (h x hx a ha) hr)
  have he' : (x*a*(a*x)⁻¹ * (a*x*a⁻¹*(x^n)⁻¹))⁻¹ = x^(n-1) := by
    calc
      _ = x^n * x⁻¹ := by group
      _ = _ := by conv => lhs; rw [← Nat.sub_add_cancel hn,pow_succ,mul_inv_cancel_right]
  rwa [he'] at he

variable {K : Type u} [Field K] [NumberField K] {H D : Subgroup (GK K)} {p : ℕ}
    {v : Place K} {w : RootIdeal K}

theorem inertia_power [Fact p.Prime] (o : IsOpen (D : Set (GK K))) (le : D ≤ H)
    (h : AbelianMod H D) {e : ℕ} (he : ∀ x ∈ H, x^(p^e) ∈ D)
    {z : Frobenius K} (t : TameQuotient p z) (hv : Primes.below z.v ≠ p)
    {k : ℕ} (hk : 0 < k) (hf : z.φ^k ∈ H) {x : GK K} (hx : x ∈ H)
    (hi : InertiaAt z.w x) : x^((Primes.norm z.v)^k - 1) ∈ D := by
  haveI := compact_galois (K := K)
  haveI := top_group (K := K)
  let i := (decomp z.w).subtype
  let U := (D.comap i).map t.β
  have hu : IsOpen (U : Set t.H) := t.onto.isOpen_preimage.mp
    (Subgroup.isOpen_mono (Subgroup.le_comap_map t.β (D.comap i))
      (o.preimage continuous_subtype_val))
  let y : decomp z.w := ⟨x,inertia_le _ hi⟩
  let f : decomp z.w := ⟨z.φ,frob_decomp z.frob⟩
  let b := f^k*y*(f^k)⁻¹*(y^((Primes.norm z.v)^k))⁻¹
  have hb : i b ∈ H := H.mul_mem (H.mul_mem (H.mul_mem hf hx) (H.inv_mem hf))
    (H.inv_mem (H.pow_mem hx _))
  refine comm_power h hf hx (one_lt_pow₀ (norm_gt_one z hv) hk.ne').le ?_
  apply image_mem (i := i) o le h he continuous_subtype_val t.ker hb
  unfold b
  simp only [map_mul,map_pow,map_inv]
  exact action_mod_open t.coordinates.action (t.generated y hi) hu k

end BUFM.Reduction.Classes

end
end


-- Positive.UniformTameBound
section



/-! # Simultaneous local exponent bounds for all finite abelian p-quotients -/
noncomputable section
namespace BUFM.Reduction.Classes
open Primes Topology
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K] {H D : Subgroup (GK K)} {p : ℕ}
    {v : Place K} {w : RootIdeal K}


structure Allowed (T : Set (Place K)) (p : ℕ) (H D : Subgroup (GK K)) : Prop where
  le : D ≤ H
  op : IsOpen (D : Set (GK K))
  nr : ∀ v : Place K, (v ∉ T ∨ (p : OK K) ∈ v.val) →
    ∀ w, Above w v → ∀ g ∈ H, InertiaAt w g → g ∈ D
  ab : AbelianMod H D
  exp : ∃ e : ℕ, ∀ x ∈ H, x^(p^e) ∈ D

theorem uniform [Fact p.Prime] (t : SemidirectTame K p)
    {T : Set (Place K)} (ht : T.Finite) (o : IsOpen (H : Set (GK K))) :
    ∃ m : ℕ, 0 < m ∧ ∀ D, Allowed T p H D →
      ∀ v : Place K, ∀ w, Above w v → ∀ x ∈ H, InertiaAt w x → x^m ∈ D := by
  classical
  haveI := top_group (K := K)
  haveI := compact_galois (K := K)
  haveI := H.quotient_finite_of_isOpen o
  haveI := H.finiteIndex_of_finite_quotient
  let k := H.normalCore.index
  have hk : 0 < k := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  let f : Place K → ℕ := fun v ↦ (Primes.norm v)^k - 1
  let S := ht.toFinset.filter fun v ↦ Primes.below v ≠ p
  refine ⟨∏ v ∈ S, f v,Finset.prod_pos ?_,?_⟩
  · intro v hv
    obtain ⟨w,hw⟩ := prime_above v
    obtain ⟨g,hg⟩ := IntegralLevels.frobenius _ _ hw
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (norm_gt_one ⟨v,w,g,hg⟩
      (Finset.mem_filter.mp hv).2) hk.ne')
  · intro D d v w hw x hx hi
    by_cases hr : v ∉ T ∨ (p : OK K) ∈ v.val
    · exact D.pow_mem (d.nr v hr w hw x hx hi) _
    push_neg at hr
    have hv := below_ne.mpr hr.2
    have hs : v ∈ S := Finset.mem_filter.mpr ⟨ht.mem_toFinset.mpr hr.1,hv⟩
    obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem f hs
    rw [ha,pow_mul]
    obtain ⟨g,hg⟩ := IntegralLevels.frobenius v w hw
    let z : Frobenius K := ⟨v,w,g,hg⟩
    obtain ⟨U⟩ := t z hv
    obtain ⟨e,he⟩ := d.exp
    exact D.pow_mem (inertia_power d.op d.le d.ab he U hv hk
      (H.normalCore_le (H.normalCore.pow_index_mem g)) hx hi) a

end BUFM.Reduction.Classes

end
end


-- Positive.UnramifiedAbelianClass
section




/-! # Both class-field finiteness statements from the unramified theorem -/
noncomputable section
namespace BUFM.Reduction.Classes
open Primes Topology
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K] {H D : Subgroup (GK K)} {p : ℕ}
    {v : Place K} {w : RootIdeal K}


theorem common_kernel [Fact p.Prime] (u : HilbertClass K) (g : LocalGeneration K)
    (t : SemidirectTame K p) {T : Set (Place K)} (ht : T.Finite) (o : IsOpen (H : Set (GK K))) :
    ∃ W : Subgroup (GK K), IsOpen (W : Set (GK K)) ∧ ∀ D, Allowed T p H D → W ≤ D := by
  haveI := top_group (K := K)
  let J := {D : Subgroup (GK K) // Allowed T p H D}
  let j : J := ⟨H,le_rfl,o,fun _ _ _ _ _ hx _ ↦ hx,fun _ hx _ hy ↦
    H.mul_mem (H.mul_mem hx hy) (H.inv_mem (H.mul_mem hy hx)),0,fun _ hx ↦ H.pow_mem hx _⟩
  let W := ⨅ j : J, j.val
  have co : IsClosed (W : Set (GK K)) := by
    unfold W
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun j ↦ j.val.isClosed_of_isOpen j.property.op
  have le : W ≤ H := iInf_le (fun j : J ↦ j.val) j
  have ab : AbelianMod H W := fun x hx y hy ↦ Subgroup.mem_iInf.mpr
    fun i ↦ i.property.ab x hx y hy
  have a : Outside T H W := fun v hv w hw x hx hi ↦ Subgroup.mem_iInf.mpr
    fun i ↦ i.property.nr v (Or.inl hv) w hw x hx hi
  obtain ⟨m,hm,he⟩ := uniform t ht o
  refine ⟨W,bounded_inertia u g ht o le co ab a hm ?_,fun D d ↦ iInf_le
    (fun i : J ↦ i.val) (⟨D,d⟩ : J)⟩
  exact fun v w hw x hx hi ↦ Subgroup.mem_iInf.mpr fun i ↦ he _ i.property v w hw x hx hi

theorem both (u : ∀ K : Type u, [Field K] → [NumberField K] → HilbertClass K)
    (g : ∀ K : Type u, [Field K] → [NumberField K] → LocalGeneration K)
    (t : ∀ K : Type u, [Field K] → [NumberField K] → ∀ p, p.Prime → SemidirectTame K p) :
    AbelianExponent.{u} ∧ AbelianAway.{u} := by
  constructor
  · intro L _ _ T ht A B o l c a h q hq e he
    exact bounded (u L) (g L) ht o l c h a (pow_pos hq.pos e) he
  · intro L _ _ T ht q hq A o
    haveI : Fact q.Prime := ⟨hq⟩
    obtain ⟨W,ow,hw⟩ := common_kernel (u L) (g L) (t L q hq) ht o
    exact ⟨W,ow,fun D l d a h e he ↦ hw D ⟨l,d,a,h,e,he⟩⟩

end BUFM.Reduction.Classes

end
end
