import CoreBatch00209
import Mathlib.NumberTheory.NumberField.ClassNumber
import BUFM.JacquetExhaustion
import BUFM.CompactCosets


-- Positive.PrimeToRay
section



/-! # An elementary description of ideals prime to the modulus -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField nonZeroDivisors Classical
variable {q : ℕ} {x y : Kˣ}

open FractionalIdeal


variable {A B : Ideals K}
def Meets (q : ℕ) (A : Ideals K) : Prop :=
  ∃ a : 𝓞 K, a ≠ 0 ∧ (q : 𝓞 K) ∣ a-1 ∧ (a:K) ∈ A.val

omit [NumberField K] in
theorem Meets.one : Meets q (1 : Ideals K) := by
  refine ⟨1,one_ne_zero,by simp,?_⟩
  exact one_mem_one (𝓞 K)⁰

omit [NumberField K] in
theorem Meets.mul (h : Meets q A) (g : Meets q B) : Meets q (A*B) := by
  obtain ⟨a,ha,ha',ha''⟩ := h
  obtain ⟨b,hb,hb',hb''⟩ := g
  exact ⟨a*b,mul_ne_zero ha hb,congr_mul ha' hb',FractionalIdeal.mul_mem_mul ha'' hb''⟩

def away (K : Type u) [Field K] (q : ℕ) : Subgroup (Ideals K) where
  carrier := {A | Meets q A ∧ Meets q A⁻¹}
  one_mem' := ⟨Meets.one,by rw [inv_one]; exact Meets.one⟩
  mul_mem' {A B} h g := ⟨h.1.mul g.1,by rw [mul_inv_rev]; exact g.2.mul h.2⟩
  inv_mem' {A} h := ⟨h.2,by rw [inv_inv]; exact h.1⟩

theorem principal_power (A : Ideals K) :
    ∃ x, principal K x = A ^ classNumber K := by
  let T := (principal K).range
  let t := (ClassGroup.equiv (R := 𝓞 K) K).symm ((QuotientGroup.mk' T) A)
  have he : t ^ classNumber K = 1 := pow_card_eq_one
  apply (QuotientGroup.eq_one_iff (N := T) _).mp
  change (QuotientGroup.mk' T) (A ^ classNumber K) = 1
  rw [map_pow]
  apply (ClassGroup.equiv (R := 𝓞 K) K).symm.injective
  rw [map_pow,map_one]
  exact he

end BUFM.Dwork.Hecke

end
end


-- Positive.RayResidues
section


/-! # Raising invertible residue classes into the principal ray -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField nonZeroDivisors Classical
variable {q : ℕ} {x y : Kˣ}

open FractionalIdeal


abbrev rayIdeal (K : Type u) [Field K] (q : ℕ) := Ideal.span {(q : 𝓞 K)}
abbrev reduce (K : Type u) [Field K] (q : ℕ) :=
  Ideal.Quotient.mk (rayIdeal K q)

abbrev residueOrder (K : Type u) [Field K] (q : ℕ) :=
  Nat.card (𝓞 K ⧸ rayIdeal K q)ˣ

theorem ray_finite (hq : q ≠ 0) : Finite (𝓞 K ⧸ rayIdeal K q) := by
  apply (Ideal.absNorm_ne_zero_iff _).mp
  rw [Ne,Ideal.absNorm_eq_zero_iff,rayIdeal,Ideal.span_singleton_eq_bot]
  exact Nat.cast_ne_zero.mpr hq

theorem residue_pos (hq : q ≠ 0) : 0 < residueOrder K q := by
  haveI := ray_finite (K := K) hq
  exact Nat.card_pos

omit [NumberField K] in
theorem congr_iff (a : 𝓞 K) : (q : 𝓞 K) ∣ a - 1 ↔ reduce K q a = 1 := by
  rw [← map_one (reduce K q),reduce,Ideal.Quotient.eq,rayIdeal,Ideal.mem_span_singleton]

omit [NumberField K] in
theorem lift_power {a : 𝓞 K} (h : IsUnit (reduce K q a)) :
    (q : 𝓞 K) ∣ a ^ residueOrder K q - 1 := by
  rw [congr_iff,map_pow]
  exact (Units.val_pow_eq_pow_val h.unit _).symm.trans
    (congrArg Units.val (pow_card_eq_one' (x := h.unit)))

end BUFM.Dwork.Hecke

end
end


-- Positive.RayDenominator
section


/-! # Generators of a principal ideal prime to the modulus -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField nonZeroDivisors Classical
variable {q : ℕ} {x y : Kˣ}

open FractionalIdeal


theorem meets_principal (h : Meets q (principal K x)) :
    ∃ a b : 𝓞 K, a ≠ 0 ∧ reduce K q a = 1 ∧ (a:K) = x.val * (b : K) := by
  obtain ⟨a,ha,hu,he⟩ := h
  rw [principal,coe_toPrincipalIdeal,mem_spanSingleton] at he
  obtain ⟨b,hb⟩ := he
  rw [Algebra.smul_def,mul_comm] at hb
  exact ⟨a,b,ha,(congr_iff a).mp hu,hb.symm⟩

theorem ray_denominator (h : principal K x ∈ away K q) :
    ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧ IsUnit (reduce K q a) ∧ IsUnit (reduce K q b) ∧
      (a:K) = x.val*(b:K) := by
  obtain ⟨a,b,ha,hu,he⟩ := meets_principal h.1
  have hinv : Meets q (principal K x⁻¹) := by rw [map_inv]; exact h.2
  obtain ⟨c,d,_,hv,hf⟩ := meets_principal hinv
  have ht : b*d = a*c := by
    apply RingOfIntegers.ext
    change (b:K) * (d:K) = (a:K) * (c:K)
    rw [he,hf,mul_mul_mul_comm,Units.mul_inv,one_mul]
  have hz : reduce K q b * reduce K q d = 1 := by
    rw [← map_mul,ht,map_mul,hu,hv,one_mul]
  have hb : b ≠ 0 := by
    intro hb
    apply ha
    apply RingOfIntegers.ext
    rw [he,hb]
    simp
  exact ⟨a,b,ha,hb,by rw [hu]; exact isUnit_one,⟨⟨_,_,hz,(mul_comm _ _).trans hz⟩,rfl⟩,he⟩

theorem principal_to_ray (h : principal K x ∈ away K q) :
    InRay q (x ^ residueOrder K q) := by
  obtain ⟨a,b,ha,hb,hu,hv,he⟩ := ray_denominator h
  refine ⟨_,_,pow_ne_zero _ ha,pow_ne_zero _ hb,lift_power hu,lift_power hv,?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_pow,
    Units.val_pow_eq_pow_val,← mul_pow]
  exact congrArg (fun z : K ↦ z ^ residueOrder K q) he

end BUFM.Dwork.Hecke

end
end


-- Positive.RayAnnihilator
section


/-! # Finite order for characters of trivial infinity type -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K]
    {Ω : Type v} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

open scoped NumberField nonZeroDivisors Classical
variable {q : ℕ} {x y : Kˣ}

open FractionalIdeal


def rayBound (K : Type u) [Field K] [NumberField K] (q : ℕ) :=
  classNumber K * residueOrder K q

theorem bound_pos (hq : q ≠ 0) : 0 < rayBound K q :=
  Nat.mul_pos Fintype.card_pos (residue_pos hq)

theorem ray_power {A : Ideals K} (h : A ∈ away K q) :
    ∃ x : Kˣ, InRay q x ∧ principal K x = A ^ rayBound K q := by
  obtain ⟨x,hx⟩ := principal_power A
  have hm : principal K x ∈ away K q := by rw [hx]; exact (away _ _).pow_mem h _
  exact ⟨_,principal_to_ray hm,by rw [map_pow,hx,rayBound,pow_mul]⟩

omit [IsAlgClosed Ω] in
theorem zero_power {ψ : Ideals K →* Ωˣ} (h : InfinityType q 0 ψ)
    {A : Ideals K} (ha : A ∈ away K q) :
    ψ A ^ rayBound K q = 1 := by
  obtain ⟨x,hx,he⟩ := ray_power ha
  rw [← map_pow,← he,h _ hx]
  apply Units.ext
  simp [monomial_eval]

open Polynomial

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem finite_roots {e : ℕ} (he : 0 < e) : {z : Ωˣ | z ^ e = 1}.Finite := by
  have h := finite_setOf_isRoot (X_pow_sub_C_ne_zero he (1 : Ω))
  apply (h.preimage (f := Units.val) (fun _ _ _ _ ht ↦ Units.ext ht)).subset
  intro z hz
  change z ^ e = 1 at hz
  change IsRoot _ z.val
  simp [IsRoot,← Units.val_pow_eq_pow_val,hz]

omit [IsAlgClosed Ω] in
theorem zero_finite {ψ : Ideals K →* Ωˣ} (hq : q ≠ 0) (h : InfinityType q 0 ψ) :
    (ψ '' (away K q : Set (Ideals K))).Finite := by
  apply (finite_roots (Ω := Ω) (bound_pos (K := K) hq)).subset
  rintro _ ⟨A,ha,rfl⟩
  exact zero_power h ha

end BUFM.Dwork.Hecke

end
end


-- Positive.SmoothFunctions
section


/-! # The smooth induced representation in its function model -/
noncomputable section
namespace BUFM.Jacquet.Series
open Module Topology Filter Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F ι Y : Type u} [Group G] [Field F] {B K U N : Subgroup G}
    {η : B →* F} {s : G} {f : G → F}

variable [TopologicalSpace G] [IsTopologicalGroup G]

def LeftRule (η : B →* F) (f : G → F) : Prop :=
  ∀ b : B, ∀ g, f (b.val*g) = η b * f g

def RightRule (U : Subgroup G) (f : G → F) : Prop :=
  ∀ u : U, ∀ g, f (g*u.val) = f g

def locallyFixed (f : G → F) := ∀ᶠ u in 𝓝 (1 : G), ∀ g, f (g*u) = f g

def induced (η : B →* F) : Submodule F (G → F) where
  carrier := {f | LeftRule η f ∧ locallyFixed f}
  zero_mem' := ⟨fun _ _ ↦ (mul_zero _).symm,Eventually.of_forall fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨hf,cf⟩ ⟨hg,cg⟩
    constructor
    · intro b a
      simp only [Pi.add_apply,hf b,hg b,mul_add]
    · filter_upwards [cf,cg] with u h k using
        fun a ↦ congrArg₂ (· + ·) (h a) (k a)
  smul_mem' := by
    rintro a f ⟨hf,cf⟩
    constructor
    · intro b x
      simp only [Pi.smul_apply,hf b,smul_eq_mul,mul_left_comm a]
    · filter_upwards [cf] with u h using fun x ↦ congrArg (a • ·) (h x)

omit [Field F] in
theorem moved (s : G) (h : locallyFixed f) : locallyFixed (fun x ↦ f (x*s)) := by
  have ht : Tendsto (fun u ↦ s⁻¹*u*s) (𝓝 (1:G)) (𝓝 1) := by
    simpa using ((continuous_const (y:=s⁻¹) |>.mul continuous_id).mul
      (continuous_const (y:=s))).tendsto 1
  filter_upwards [ht.eventually h] with u hu
  intro g
  simpa only [mul_assoc,mul_inv_cancel_left] using hu (g*s)

def action (η : B →* F) : G →* Module.End F (induced η) where
  toFun s := {
    toFun f := ⟨fun g ↦ f.val (g*s),fun a x ↦ by dsimp only; rw [mul_assoc];exact f.prop.1 a _,
      moved s f.prop.2⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (funext fun a ↦ congrArg x.val (mul_one a))
  map_mul' s t := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (funext fun a ↦ congrArg x.val (mul_assoc a s t).symm)

theorem action_eval (x : induced η) (s a : G) :
    (action η s x).val a = x.val (a*s) := rfl


end BUFM.Jacquet.Series

end
end


-- Positive.CompactSmooth
section


/-! # Finite orbits under compact subgroups and the spaces at open level -/
noncomputable section
namespace BUFM.Jacquet.Series
open Module Topology Filter Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F ι Y : Type u} [Group G] [Field F] {B K U N : Subgroup G}
    {η : B →* F} {s : G} {f : G → F}

variable [TopologicalSpace G] [IsTopologicalGroup G]

def stabilizer (N : Subgroup G) (f : G → F) : Subgroup N where
  carrier := {a | ∀ x, f (x*a.val) = f x}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro a b ha hb x
    rw [Subgroup.coe_mul,← mul_assoc,hb,ha]
  inv_mem' := by
    intro a ha x
    simpa only [Subgroup.coe_inv,inv_mul_cancel_right] using (ha (x*a.val⁻¹)).symm

theorem compact_smooth (η : B →* F) (hN : IsCompact (N : Set G)) :
    Smooth ((action η).comp N.subtype) := by
  letI : CompactSpace N := isCompact_iff_compactSpace.mp hN
  apply smooth_of_open
  intro x
  have ho : IsOpen (stabilizer N x.val : Set N) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
    exact (continuous_subtype_val.tendsto (1 : N)).eventually x.prop.2
  exact ⟨⟨stabilizer N x.val,ho⟩,fun g h ↦ Subtype.ext (funext h)⟩

def atLevel (η : B →* F) (U : Subgroup G) : Submodule F (G → F) where
  carrier := {f | LeftRule η f ∧ RightRule U f}
  zero_mem' := ⟨fun _ _ ↦ (mul_zero _).symm,fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨hf,cf⟩ ⟨hg,cg⟩
    exact ⟨fun b a ↦ by simp only [Pi.add_apply,hf b,hg b,mul_add],
      fun u a ↦ congrArg₂ (· + ·) (cf u a) (cg u a)⟩
  smul_mem' := by
    rintro a f ⟨hf,cf⟩
    exact ⟨fun b x ↦ by simp only [Pi.smul_apply,hf b,smul_eq_mul,mul_left_comm a],
      fun u x ↦ congrArg (a • ·) (cf u x)⟩

omit [IsTopologicalGroup G] in
theorem atLevel_le (η : B →* F) (hU : IsOpen (U : Set G)) : atLevel η U ≤ induced η := by
  rintro f ⟨hf,h⟩
  exact ⟨hf, Filter.mem_of_superset (hU.mem_nhds U.one_mem) fun a ha ↦ h ⟨a,ha⟩⟩


end BUFM.Jacquet.Series

end
end


-- Positive.MinimalTests
section


/-! # Selecting a basis of point evaluations -/
noncomputable section
namespace BUFM.Jacquet.Series
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {F E I : Type u} [Field F] [AddCommGroup E] [Module F E]
    {l : I → E →ₗ[F] F} {s : Finset I}

def Detects (l : I → E →ₗ[F] F) (s : Finset I) : Prop :=
  ∀ x, (∀ i ∈ s, l i x = 0) → x = 0

theorem Detects.subset [Fintype I] (h : Detects l univ) :
    ∃ s, Detects l s ∧ ∀ t, Detects l t → s.card ≤ t.card := by
  classical
  let S : Set (Finset I) := {s | Detects l s}
  obtain ⟨s,hs,hm⟩ := Set.Finite.exists_minimal_wrt card S
    (Set.toFinite S) ⟨univ,h⟩
  exact ⟨s,hs,fun t ht ↦ le_of_not_gt fun he ↦
    (ne_of_gt he) (hm _ ht he.le)⟩

theorem axis_vector [DecidableEq I] (h : Detects l s) (hm : ∀ t, Detects l t → s.card ≤ t.card)
    (i : s) : ∃ v, ∀ j : s, l j.val v = if j = i then 1 else 0 := by
  classical
  have hn : ¬ Detects l (s.erase i.val) :=
    fun k ↦ (not_le_of_gt (card_erase_lt_of_mem i.prop)) (hm _ k)
  unfold Detects at hn
  push_neg at hn
  obtain ⟨x,hx,hz⟩ := hn
  have hy : l i.val x ≠ 0 := by
    intro he
    apply hz
    apply h
    intro j hj
    by_cases he' : j = i.val
    · rwa [he']
    exact hx _ (mem_erase.mpr ⟨he',hj⟩)
  refine ⟨(l i.val x)⁻¹ • x,?_⟩
  intro j
  rw [map_smul,smul_eq_mul]
  split
  · subst j; exact inv_mul_cancel₀ hy
  · rename_i he
    rw [hx _ (mem_erase.mpr ⟨fun e ↦ he (Subtype.ext e),j.prop⟩),mul_zero]

theorem chosen_basis [Fintype I] (h : Detects l univ) :
    ∃ (s : Finset I) (e : E ≃ₗ[F] (s → F)), ∀ v i, e v i = l i.val v := by
  classical
  obtain ⟨s,hs,hm⟩ := h.subset
  let f := LinearMap.pi fun i : s ↦ l i.val
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    exact hs x fun i hi ↦ congrFun hx ⟨i,hi⟩
  have ho : Function.Surjective f := by
    choose v hv using axis_vector hs hm
    intro g
    refine ⟨∑ i : s, g i • v i,?_⟩
    funext j
    change l j.val _ = _
    simp [map_sum,map_smul,hv]
  exact ⟨s,LinearEquiv.ofBijective f ⟨hi,ho⟩,fun _ _ ↦ rfl⟩

end BUFM.Jacquet.Series

end
end


-- Positive.LevelEvaluations
section


/-! # Coordinates of a compact model obtained by restriction to K -/
noncomputable section
namespace BUFM.Jacquet.Series
open Module Topology Filter Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F ι Y : Type u} [Group G] [Field F] {B K U N : Subgroup G}
    {η : B →* F} {s : G} {f : G → F}

variable [TopologicalSpace G] [IsTopologicalGroup G]

def FactorsThrough (B K : Subgroup G) :=
  ∀ g : G, ∃ (b : B) (k : K), g = b.val * k.val

def evaluate (η : B →* F) (U : Subgroup G) (x : G) : atLevel η U →ₗ[F] F where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Coordinates (η : B →* F) (K U : Subgroup G) (Y : Type u) where
  x : Y → K
  E : atLevel η U ≃ₗ[F] (Y → F)
  read : ∀ f i, E f i = f.val (x i).val

theorem coordinates (η : B →* F) (h : FactorsThrough B K)
    (hk : IsCompact (K : Set G)) (hu : IsOpen (U : Set G)) :
    ∃ (Y : Type u) (_ : Fintype Y), Nonempty (Coordinates η K U Y) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let V := U.subgroupOf K
  haveI := Subgroup.quotient_finite_of_isOpen V (hu.preimage continuous_subtype_val)
  letI := Fintype.ofFinite (K ⧸ V)
  let l (i : K ⧸ V) := evaluate η U i.out.val
  have h₀ : Detects l Finset.univ := by
    intro f hf
    apply Subtype.ext
    funext g
    obtain ⟨b,k,rfl⟩ := h g
    let a := (k : K ⧸ V).out
    have ha : a⁻¹*k ∈ V := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
    have hb : f.val k.val = f.val a.val := by
      simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_cancel_left] using
        f.prop.2 ⟨(a⁻¹*k).val,ha⟩ a.val
    have hz : f.val a.val = 0 := hf (k : K ⧸ V) (Finset.mem_univ _)
    rw [f.prop.1 b,hb,hz,mul_zero]
    rfl
  obtain ⟨s,e,he⟩ := chosen_basis h₀
  exact ⟨s,inferInstance,⟨⟨fun i ↦ i.val.out,e,he⟩⟩⟩

end BUFM.Jacquet.Series

end
end


-- Positive.InducingOrders
section


/-! # Diagonal valuations in a compact model of a principal series -/
noncomputable section
namespace BUFM.Jacquet.Series
open Module Topology Filter Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F ι Y : Type u} [Group G] [Field F] {B K U N : Subgroup G}
    {η : B →* F} {s : G} {f : G → F}

/-- Restriction of the diagonal valuations to a Borel. -/
structure Orders (B K : Subgroup G) (ι : Type u) where
  split : FactorsThrough B K
  ord : B → ι → ℤ
  add : ∀ b c i, ord (b*c) i = ord b i + ord c i
  trivial : ∀ b : B, b.val ∈ K → ∀ i, ord b i = 0

namespace Orders
variable (D : Orders B K ι)

def upper (g : G) := (D.split g).choose
def integral (g : G) := (D.split g).choose_spec.choose

theorem factors (g : G) : g = (D.upper g).val * (D.integral g).val :=
  (D.split g).choose_spec.choose_spec

theorem one (i : ι) : D.ord 1 i = 0 := D.trivial 1 K.one_mem i

theorem unique (g : G) (b : B) (k : K) (he : g = b.val*k.val) (i : ι) :
    D.ord (D.upper g) i = D.ord b i := by
  have ht : ((b⁻¹*D.upper g : B).val) ∈ K := by
    have hh : b.val*k.val = (D.upper g).val * (D.integral g).val := he.symm.trans (D.factors g)
    have h₀ : (b⁻¹*D.upper g : B).val = k.val*(D.integral g).val⁻¹ := by
      rw [Subgroup.coe_mul,Subgroup.coe_inv,eq_mul_inv_iff_mul_eq,
        mul_assoc,← hh,inv_mul_cancel_left]
    rw [h₀]
    exact K.mul_mem k.prop (K.inv_mem (D.integral g).prop)
  have h := D.add b⁻¹ b i
  have t := D.trivial _ ht i
  rw [inv_mul_cancel,D.one] at h
  rw [D.add] at t
  omega

theorem left (g : G) (b : B) (i : ι) :
    D.ord (D.upper (b.val*g)) i = D.ord b i + D.ord (D.upper g) i := by
  rw [← D.add]
  exact D.unique _ _ (D.integral g) (by rw [Subgroup.coe_mul,mul_assoc,← D.factors]) _

theorem right (g : G) (k : K) (i : ι) :
    D.ord (D.upper (g*k.val)) i = D.ord (D.upper g) i :=
  D.unique _ _ (D.integral g * k) (by rw [Subgroup.coe_mul,← mul_assoc,← D.factors]) _

theorem compact (k : K) (i : ι) : D.ord (D.upper k.val) i = 0 :=
  (D.unique _ 1 k (by rw [Subgroup.coe_one,one_mul]) i).trans (D.one i)

end Orders

end BUFM.Jacquet.Series

end
end


-- Positive.UnramifiedFactor
section


/-! # Varying all uniformizer values independently -/
noncomputable section
namespace BUFM.Jacquet.Series
open Module Topology Filter Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F ι Y : Type u} [Group G] [Field F] {B K U N : Subgroup G}
    {η : B →* F} {s : G} {f : G → F}

namespace Orders
variable (D : Orders B K ι) [Fintype ι]
    {γ z : ι → F} (hg : ∀ i, γ i ≠ 0) (hz : ∀ i, z i ≠ 0)

def value (γ z : ι → F) (b : B) := ∏ i, (γ i / z i) ^ (D.ord b i)
def factor (γ z : ι → F) (g : G) := D.value γ z (D.upper g)

theorem fixed (k : K) : D.factor γ z k.val = 1 := by simp only [factor,value,D.compact,
  zpow_zero,Finset.prod_const_one]

theorem right_inv (g : G) (k : K) : D.factor γ z (g*k.val) = D.factor γ z g := by
  simp only [factor,value,D.right]

include hg hz in
theorem nonzero (g : G) : D.factor γ z g ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (div_ne_zero (hg i) (hz i))

include hg hz in
theorem mul (b c : B) : D.value γ z (b*c) = D.value γ z b * D.value γ z c := by
  simp only [value,D.add,zpow_add₀ (div_ne_zero (hg _) (hz _)),Finset.prod_mul_distrib]

def character (η : B →* F) (hg : ∀ i, γ i ≠ 0) (hz : ∀ i, z i ≠ 0) : B →* F where
  toFun b := η b * D.value γ z b
  map_one' := by simp [value,D.one]
  map_mul' b c := by rw [map_mul,D.mul hg hz];ring

include hg hz in
theorem left_inv (g : G) (b : B) :
    D.factor γ z (b.val*g) = D.value γ z b * D.factor γ z g := by
  unfold factor
  rw [← D.mul hg hz]
  simp only [value,D.left,D.add]

end Orders

end BUFM.Jacquet.Series

end
end


-- Positive.FixedEvaluation
section


/-! # One set of evaluation points for the entire unramified family -/
noncomputable section
namespace BUFM.Jacquet.Series
open Module Topology Filter Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F ι Y : Type u} [Group G] [Field F] {B K U N : Subgroup G}
    {η : B →* F} {s : G} {f : G → F}

namespace Orders
variable (D : Orders B K ι) [Fintype ι]
    {γ z : ι → F} (hg : ∀ i, γ i ≠ 0) (hz : ∀ i, z i ≠ 0)

variable (hu : U ≤ K)

def vary (hu : U ≤ K) (η : B →* F) (hg : ∀ i, γ i ≠ 0) (hz : ∀ i, z i ≠ 0) :
    atLevel η U ≃ₗ[F] atLevel (D.character η hg hz) U where
  toFun f := ⟨fun g ↦ D.factor γ z g * f.val g,by
    constructor
    · intro b g
      dsimp only
      rw [D.left_inv hg hz,f.prop.1 b]
      change _ = η b * D.value γ z b * _
      ring
    · intro u g
      dsimp only
      rw [D.right_inv g ⟨u.val,hu u.prop⟩,f.prop.2 u]⟩
  invFun f := ⟨fun g ↦ (D.factor γ z g)⁻¹ * f.val g,by
    constructor
    · intro b g
      dsimp only
      rw [D.left_inv hg hz,f.prop.1 b]
      have hv : D.value γ z b ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (div_ne_zero (hg i) (hz i))
      change _ * (η b * D.value γ z b * _) = _
      rw [mul_inv]
      field_simp [D.nonzero hg hz g,hv]
      ring
    · intro u g
      dsimp only
      rw [D.right_inv g ⟨u.val,hu u.prop⟩,f.prop.2 u]⟩
  left_inv f := Subtype.ext (funext fun g ↦ inv_mul_cancel_left₀ (D.nonzero hg hz g) _)
  right_inv f := Subtype.ext (funext fun g ↦ mul_inv_cancel_left₀ (D.nonzero hg hz g) _)
  map_add' f g := Subtype.ext (funext fun a ↦ mul_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun a ↦ mul_left_comm _ _ _)

def basis (C : Coordinates η K U Y) (hu : U ≤ K)
    (hg : ∀ i, γ i ≠ 0) (hz : ∀ i, z i ≠ 0) :=
  C.E.symm.trans (D.vary hu η hg hz)

theorem basis_read (C : Coordinates η K U Y) (v : Y → F) (y : Y) :
    (D.basis C hu hg hz v).val (C.x y).val = v y := by
  change D.factor γ z (C.x y).val * (C.E.symm v).val (C.x y).val = _
  rw [D.fixed,one_mul,← C.read,C.E.apply_symm_apply]

theorem basis_inverse (C : Coordinates η K U Y)
    (f : atLevel (D.character η hg hz) U) (y : Y) :
    (D.basis C hu hg hz).symm f y = f.val (C.x y).val := by
  rw [← D.basis_read hg hz hu C ((D.basis C hu hg hz).symm f) y,LinearEquiv.apply_symm_apply]

end Orders

end BUFM.Jacquet.Series

end
end


-- Positive.CompactFunctions
section



/-! # Laurent matrices of finite sums of translates of principal-series functions -/
noncomputable section
namespace BUFM.Jacquet.Series
open Module Topology Filter Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F ι Y : Type u} [Group G] [Field F] {B K U N : Subgroup G}
    {η : B →* F} {s : G} {f : G → F}

namespace Orders
variable (D : Orders B K ι) [Fintype ι]
    {γ z : ι → F} (hg : ∀ i, γ i ≠ 0) (hz : ∀ i, z i ≠ 0)

variable {I : Type u} [Fintype I] [DecidableEq Y] [Fintype Y]
    (C : Coordinates η K U Y) {hu : U ≤ K}

def model (C : Coordinates η K U Y) (γ : ι → F) : Compact G ι Y F where
  point i := (C.x i).val
  value z i g := D.factor γ z g * (C.E.symm (Pi.single i 1)).val g
  restrict i := (C.E.symm (Pi.single i 1)).val
  unit g := (D.integral g).val
  scale g := η (D.upper g)
  gamma := γ
  order g := D.ord (D.upper g)

omit [Fintype Y] in
theorem compact_formula (γ : ι → F) : (D.model C γ).formula := by
  intro z _ i g
  let f := C.E.symm (Pi.single i 1)
  have he : f.val g = η (D.upper g) * f.val (D.integral g).val :=
    (congrArg f.val (D.factors g)).trans (f.prop.1 _ _)
  change D.factor γ z g * f.val g = η (D.upper g) * D.factor γ z g * f.val (D.integral g).val
  rw [he,mul_left_comm,← mul_assoc]

def sumMatrix (D : Orders B K ι) (C : Coordinates η K U Y) (γ z : ι → F) (g : I → G) :
    Matrix Y Y F :=
  Matrix.of fun i j ↦ ∑ a, (D.model C γ).value z j ((C.x i).val * g a)

omit [Fintype Y] in
theorem sum_cosets (γ : ι → F) (g : I → G) (a : F) :
    (D.model C γ).cosets (fun z ↦ a • D.sumMatrix C γ z g) := by
  let e := Fintype.equivFin I
  refine ⟨_,g ∘ e.symm,a,?_⟩
  intro z _ i j
  dsimp only
  rw [Matrix.smul_apply,smul_eq_mul]
  apply congrArg (a * ·)
  rw [sumMatrix,Matrix.of_apply]
  apply Fintype.sum_equiv e
  intro y
  rw [Function.comp_apply,e.symm_apply_apply]
  rfl


end Orders

end BUFM.Jacquet.Series

end
end


-- Positive.EvaluationMatrix
section


/-! # Matrices of sums evaluated in fixed coordinates -/
noncomputable section
namespace BUFM.Jacquet.Series
open Module Topology Filter Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F ι Y : Type u} [Group G] [Field F] {B K U N : Subgroup G}
    {η : B →* F} {s : G} {f : G → F}

namespace Orders
variable (D : Orders B K ι) [Fintype ι]
    {γ z : ι → F} (hg : ∀ i, γ i ≠ 0) (hz : ∀ i, z i ≠ 0)

variable {I : Type u} [Fintype I] [DecidableEq Y] [Fintype Y]
    (C : Coordinates η K U Y) {hu : U ≤ K}

open Matrix
variable (inc : U ≤ K)

theorem sums (g : I → G) (v : Y → F) (y : Y) :
    (D.sumMatrix C γ z g *ᵥ v) y =
      ∑ i, (D.basis C inc hg hz v).val ((C.x y).val * g i) := by
  let ev (a : G) : (Y → F) →ₗ[F] F :=
    (evaluate (D.character η hg hz) U a).comp (D.basis C inc hg hz).toLinearMap
  have he : (D.sumMatrix C γ z g).mulVecLin =
      LinearMap.pi (fun i ↦ ∑ j, ev ((C.x i).val * g j)) := by
    apply (Pi.basisFun F Y).ext
    intro j
    funext i
    rw [Pi.basisFun_apply,mulVecLin_apply,mulVec_single_one,transpose_apply,
      LinearMap.pi_apply,LinearMap.sum_apply]
    rfl
  rw [← mulVecLin_apply,he,LinearMap.pi_apply,LinearMap.sum_apply]
  rfl

omit [Fintype Y] [DecidableEq Y] in
theorem compact_basis (x : K) (v : Y → F) :
    (D.basis C inc hg hz v).val x.val = (C.E.symm v).val x.val := by
  change D.factor γ z x.val * _ = _
  rw [D.fixed,one_mul]
  rfl

def unitMatrix (C : Coordinates η K U Y) (k : K) : Matrix Y Y F :=
  Matrix.of fun i j ↦ (C.E.symm (Pi.single j 1)).val ((C.x i).val * k.val)

theorem units (k : K) (v : Y → F) (i : Y) :
    (unitMatrix C k *ᵥ v) i = (D.basis C inc hg hz v).val ((C.x i).val * k.val) := by
  rw [show (C.x i).val * k.val = (C.x i * k).val from rfl,D.compact_basis]
  let ev (y : Y) := (evaluate η U (C.x y * k).val).comp C.E.symm.toLinearMap
  have he : (unitMatrix C k).mulVecLin = LinearMap.pi ev := by
    apply (Pi.basisFun F Y).ext
    intro j
    rw [Pi.basisFun_apply,mulVecLin_apply,mulVec_single_one]
    rfl
  rw [← mulVecLin_apply,he]
  rfl


end Orders

end BUFM.Jacquet.Series

end
end


-- Positive.InducedEmbedding
section


/-! # Embedding the compact coordinates into the smooth principal series -/
noncomputable section
namespace BUFM.Jacquet.Series
open Module Topology Filter Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F ι Y : Type u} [Group G] [Field F] {B K U N : Subgroup G}
    {η : B →* F} {s : G} {f : G → F}

namespace Orders
variable (D : Orders B K ι) [Fintype ι]
    {γ z : ι → F} (hg : ∀ i, γ i ≠ 0) (hz : ∀ i, z i ≠ 0)

variable {I : Type u} [Fintype I] [DecidableEq Y] [Fintype Y]
    (C : Coordinates η K U Y) {hu : U ≤ K}

open Matrix
variable (inc : U ≤ K)

variable [TopologicalSpace G] [IsTopologicalGroup G] (ho : IsOpen (U : Set G))

def embed (C : Coordinates η K U Y) (inc : U ≤ K)
    (ho : IsOpen (U : Set G)) (hg : ∀ i, γ i ≠ 0) (hz : ∀ i, z i ≠ 0) :=
  (Submodule.inclusion (atLevel_le (D.character η hg hz) ho)).comp
    (D.basis C inc hg hz).toLinearMap

omit [IsTopologicalGroup G] [Fintype Y] [DecidableEq Y] in
theorem inj : Function.Injective (D.embed C inc ho hg hz) :=
  (Submodule.inclusion_injective (atLevel_le (D.character η hg hz) ho)).comp (D.basis C inc hg hz).injective

omit [Fintype Y] [DecidableEq Y] in
theorem fixed_at (v : Y → F) (g : G) (h : g ∈ U) :
    action (D.character η hg hz) g (D.embed C inc ho hg hz v) = D.embed C inc ho hg hz v :=
  Subtype.ext (funext ((D.basis C inc hg hz v).prop.2 ⟨g,h⟩))

omit [Fintype Y] [DecidableEq Y] in
theorem read_at (v : Y → F) (y : induced (D.character η hg hz))
    (fix : ∀ g ∈ U, action (D.character η hg hz) g y = y)
    (h : ∀ i, v i = y.val (C.x i).val) : y = D.embed C inc ho hg hz v := by
  have hy : RightRule U y.val := fun u a ↦ congrFun (congrArg Subtype.val (fix _ u.prop)) a
  let y₀ : atLevel (D.character η hg hz) U := ⟨y.val,y.prop.1,hy⟩
  have he : (D.basis C inc hg hz).symm y₀ = v := by
    funext i
    rw [D.basis_inverse]
    exact (h i).symm
  exact Subtype.ext (congrArg (fun x : atLevel (D.character η hg hz) U ↦ x.val) ((D.basis C inc hg hz).symm_apply_eq.mp he))

theorem sum_action (g : I → G) (v : Y → F)
    (h : ∀ u ∈ U, ∃ e : Equiv.Perm I, ∀ i, ∃ a ∈ U, u*g i = g (e i)*a) :
    (∑ i, action (D.character η hg hz) (g i)) (D.embed C inc ho hg hz v) =
      D.embed C inc ho hg hz (D.sumMatrix C γ z g *ᵥ v) := by
  apply D.read_at
  · intro u hu
    obtain ⟨e,he⟩ := h u hu
    rw [LinearMap.sum_apply,map_sum]
    apply Fintype.sum_equiv e
    intro i
    obtain ⟨a,ha,eq⟩ := he i
    rw [← Module.End.mul_apply,← map_mul,eq,map_mul,Module.End.mul_apply,D.fixed_at hg hz C inc ho v a ha]
  intro i
  rw [D.sums hg hz C inc,LinearMap.sum_apply,Submodule.coe_sum,Finset.sum_apply]
  rfl


end Orders

end BUFM.Jacquet.Series

end
end


-- Positive.InducedUnits
section


/-! # Action of a compact normalizer on the fixed compact basis -/
noncomputable section
namespace BUFM.Jacquet.Series
open Module Topology Filter Control
universe u v w
set_option maxHeartbeats 1200000

variable {G F ι Y : Type u} [Group G] [Field F] {B K U N : Subgroup G}
    {η : B →* F} {s : G} {f : G → F}

namespace Orders
variable (D : Orders B K ι) [Fintype ι]
    {γ z : ι → F} (hg : ∀ i, γ i ≠ 0) (hz : ∀ i, z i ≠ 0)

variable {I : Type u} [Fintype I] [DecidableEq Y] [Fintype Y]
    (C : Coordinates η K U Y) {hu : U ≤ K}

open Matrix
variable (inc : U ≤ K)

variable [TopologicalSpace G] [IsTopologicalGroup G] (ho : IsOpen (U : Set G))

theorem unit_action (k : K) (h : k.val ∈ U.normalizer) (v : Y → F) :
    action (D.character η hg hz) k.val (D.embed C inc ho hg hz v) =
      D.embed C inc ho hg hz (unitMatrix C k *ᵥ v) := by
  apply D.read_at
  · intro u hu
    let a := k.val⁻¹ * u * k.val
    have ha : a ∈ U := by
      simpa only [inv_inv] using
        (Subgroup.mem_normalizer_iff.mp (U.normalizer.inv_mem h) u).mp hu
    have eq : u*k.val = k.val*a := by simp [a,mul_assoc]
    rw [← Module.End.mul_apply,← map_mul,eq,map_mul,Module.End.mul_apply,
      D.fixed_at hg hz C inc ho v a ha]
  intro i
  exact D.units hg hz C inc k v i

omit [Fintype Y] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem sum_identity (g : I → G) (hg : ∀ i, g i = 1)
    (hc : Fintype.card I = 1) (z γ : ι → F) :
    D.sumMatrix C γ z g = 1 := by
  ext a b
  rw [sumMatrix,Matrix.of_apply]
  simp only [hg,mul_one,Finset.sum_const,Finset.card_univ,hc,one_smul]
  change D.factor γ z (C.x a).val * (C.E.symm (Pi.single b 1)).val (C.x a).val = _
  rw [D.fixed,one_mul,← C.read,C.E.apply_symm_apply,Pi.single_apply,Matrix.one_apply]

end Orders

end BUFM.Jacquet.Series

end
end


-- Positive.TransportOfTheSmoothFunctionModel
section


/-! # Pulling a smooth induced function back along a continuous surjection -/
noncomputable section
namespace BUFM.Jacquet.Series
open Matrix Module Control Topology Filter
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 360000
variable {G H F : Type u} [Group G] [Group H] [Field F]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    {B : Subgroup G} {C : Subgroup H} {χ : B →* F} {ψ : C →* F} {e : G →* H}

/-- A compatible pair of inducing characters gives pullback on the
smooth function model. Continuity preserves the right stabilizer. -/
structure Pullback (e : G →* H) (χ : B →* F) (ψ : C →* F) : Prop where
  cont : Continuous e
  onto : Function.Surjective e
  left : ∀ b : B, e b.val ∈ C
  factor : ∀ b : B, ψ ⟨e b.val,left b⟩ = χ b

namespace Pullback
variable (a : Pullback e χ ψ)

def onFunctions (a : Pullback e χ ψ) : induced ψ →ₗ[F] induced χ where
  toFun f := ⟨fun x ↦ f.val (e x),by
    constructor
    · intro b x
      change f.val (e (b.val * x)) = χ b * f.val (e x)
      rw [map_mul,← a.factor]
      exact f.prop.1 ⟨_,a.left b⟩ _
    · have h : Tendsto e (𝓝 1) (𝓝 1) := (map_one e) ▸ a.cont.tendsto 1
      filter_upwards [h.eventually f.prop.2] with u hu
      intro g
      rw [map_mul]
      exact hu _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem injective : Function.Injective a.onFunctions := by
  intro f g h
  apply Subtype.ext
  funext x
  obtain ⟨y,rfl⟩ := a.onto x
  exact congrArg (fun z : induced χ ↦ z.val y) h

theorem intertwines (g : G) (f : induced ψ) :
    a.onFunctions (action ψ (e g) f) = action χ g (a.onFunctions f) := by
  apply Subtype.ext
  funext x
  exact congrArg f.val (map_mul e x g).symm

end Pullback

end BUFM.Jacquet.Series

end
end
