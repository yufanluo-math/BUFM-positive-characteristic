import CoreBatch00604
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Complex.Basic
import CoreBatch00113
import ContractRectangle
import LTheBruhatDecompositionUsingOnlyTheSelectedPivots
import CompactEnds
import CoreBatch10007
import CoreBatch00366
import CoreBatch00312


-- LInfinite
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


section
variable {I : Type w} {K V W : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

theorem throughSum {A B : Type u} [AddCommMonoid A] [AddCommMonoid B]
    (φ : A → B) (hz : φ 0 = 0) (ha : ∀ a b, φ (a + b) = φ a + φ b)
    {x : I → A} (hx : (Function.support x).Finite) :
    φ (∑ᶠ i, x i) = ∑ᶠ i, φ (x i) := by
  let f : A →+ B := ⟨⟨φ,hz⟩,ha⟩
  have h₁ : Function.support x ⊆ (hx.toFinset : Set I) := by simp
  have h₂ : Function.support (fun i ↦ φ (x i)) ⊆ (hx.toFinset : Set I) := by
    intro i hi
    apply h₁
    exact fun he ↦ hi (congrArg φ he |>.trans hz)
  rw [finsum_eq_sum_of_support_subset _ h₁,finsum_eq_sum_of_support_subset _ h₂]
  exact map_sum f x _

theorem linearSum (φ : V →ₗ[K] W) {x : I → V} (hx : (Function.support x).Finite) :
    φ (∑ᶠ i, x i) = ∑ᶠ i, φ (x i) := throughSum _ (map_zero φ) (map_add φ) hx

theorem weightedSupport {x : I → K} (hx : (Function.support x).Finite) (a : I → V) :
    (Function.support (fun i ↦ x i • a i)).Finite :=
  hx.subset fun i hi he ↦ hi (by simp only [he,zero_smul])

theorem finsumSub (A : Submodule K V) {x : I → V} (hx : (Function.support x).Finite)
    (h : ∀ i, x i ∈ A) : (∑ᶠ i, x i) ∈ A := by
  rw [finsum_eq_sum_of_support_subset _ (show Function.support x ⊆
    (hx.toFinset : Set I) by simp)]
  exact A.sum_mem (fun i _ ↦ h i)

variable (e : K ≃+* ℂ)
open scoped ComplexConjugate

def bar : K ≃+* K := (e.trans starRingAut).trans e.symm
@[simp] theorem bar_bar (a : K) : bar e (bar e a) = a := by simp [bar]
@[simp] theorem bar_val (a : K) : e (bar e a) = conj (e a) := by simp [bar]

theorem conjugateSupport {x : I → K} (hx : (Function.support x).Finite) :
    (Function.support (fun i ↦ bar e (x i))).Finite :=
  hx.subset fun i hi he ↦ hi (by simp only [he,map_zero])

theorem positivePair {x : I → K} (hx : (Function.support x).Finite)
    {j : I} (h : x j ≠ 0) : (∑ᶠ i, bar e (x i) * x i) ≠ 0 := by
  have hs : Function.support (fun i ↦ bar e (x i) * x i) ⊆ (hx.toFinset : Set I) := by
    intro i hi
    exact hx.mem_toFinset.mpr (fun he ↦ hi (by simp only [he,mul_zero]))
  rw [finsum_eq_sum_of_support_subset _ hs]
  intro hz
  have he := congrArg e hz
  rw [map_sum,map_zero] at he
  have hp : 0 < ∑ i ∈ hx.toFinset, Complex.normSq (e (x i)) := by
    refine Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _) ⟨j,hx.mem_toFinset.mpr h,?_⟩
    exact Complex.normSq_pos.mpr ((map_ne_zero_iff e e.injective).mpr h)
  apply hp.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_zero,← he]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,bar_val,mul_comm,Complex.mul_conj]

end

end BUFM.LLC
end

end


-- LDelta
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


open Jacquet
variable {K G V : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    {r : G →* End K V} {H J : Subgroup G} {A C : Submodule K V} {x : V}

def Stable (r : G →* End K V) (A : Submodule K V) : Prop :=
  ∀ g v, v ∈ A → r g v ∈ A

def Delta (r : G →* End K V) (H : Subgroup G) : Submodule K V :=
  differences (r.comp H.subtype)

theorem diff (r : G →* End K V) {g : G} (hg : g ∈ H) (v : V) :
    r g v - v ∈ Delta r H := Submodule.subset_span ⟨⟨_,hg⟩,v,rfl⟩

theorem delta_le {D : Submodule K V}
    (h : ∀ g ∈ H, ∀ v, r g v - v ∈ D) : Delta r H ≤ D := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g,v,rfl⟩
  exact h _ g.prop v

theorem delta_mono (r : G →* End K V) (h : H ≤ J) : Delta r H ≤ Delta r J :=
  delta_le fun _ hg ↦ diff r (h hg)

theorem delta_norm {g : G} (h : ∀ a ∈ H, g*a*g⁻¹ ∈ J)
    (hx : x ∈ Delta r H) : r g x ∈ Delta r J := by
  suffices Delta r H ≤ (Delta r J).comap (r g) from this hx
  refine delta_le ?_
  intro a ha v
  change r g (r a v - v) ∈ Delta r J
  rw [map_sub,← End.mul_apply,← map_mul]
  simpa only [← End.mul_apply,← map_mul,inv_mul_cancel_right] using diff r (h a ha) (r g v)

theorem delta_comp {L : Type u} [Group L] (r : G →* End K V) (f : L →* G)
    (H : Subgroup L) : Delta (r.comp f) H = Delta r (H.map f) := by
  apply le_antisymm
  · exact delta_le fun h hh ↦ diff r (H:=H.map f) ⟨h,hh,rfl⟩
  · refine delta_le ?_
    rintro _ ⟨g,hg,rfl⟩ v
    exact diff (r.comp f) hg v

def DeltaIn (r : G →* End K V) (H : Subgroup G) (C : Submodule K V) : Submodule K V :=
  Submodule.span K {w | ∃ g ∈ H, ∃ v ∈ C, r g v - v = w}

theorem diffIn (r : G →* End K V) {g : G} (hg : g ∈ H) (hv : x ∈ C) :
    r g x - x ∈ DeltaIn r H C := Submodule.subset_span ⟨g,hg,x,hv,rfl⟩

theorem deltaIn_le : DeltaIn r H C ≤ Delta r H := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_,hg,v,_,rfl⟩
  exact diff _ hg v

theorem compact_difference [CharZero K] (hs : Smooth (r.comp H.subtype))
    (hx : x ∈ C) (hd : x ∈ Delta r H) :
    x ∈ DeltaIn r H C := by
  let s := r.comp H.subtype
  obtain ⟨J,hf,he⟩ := hs x
  let N := J.normalCore
  letI := Fintype.ofFinite (H ⧸ N)
  let a := (Fintype.card (H ⧸ N) : K)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hv : total s N x - a • x ∈ DeltaIn r H C := by
    have eq : a • x = ∑ _ : H ⧸ N, x := by
      rw [Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
    rw [total,LinearMap.sum_apply,eq,← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun i _ ↦ diffIn r i.out.prop hx
  have hz := fixed_injective hs (v:=total s N x) (by
    simpa using (Delta r H).add_mem (deltaIn_le hv) ((Delta r H).smul_mem a hd))
    (average_fixed N (fun t ht ↦ he t (J.normalCore_le ht)))
  rw [hz,zero_sub,Submodule.neg_mem_iff] at hv
  exact (Submodule.smul_mem_iff _ ha).mp hv

theorem fixed_separate [CharZero K] (hs : Smooth (r.comp H.subtype))
    (hA : ∀ g ∈ H, ∀ v ∈ A, r g v ∈ A) (hx : x ∉ A) (hf : ∀ g ∈ H, r g x = x) :
    x ∉ A ⊔ Delta r H := by
  intro h
  obtain ⟨a,ha,d,hd,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨J,hJ,hg⟩ := hs a
  let N := J.normalCore
  letI := Fintype.ofFinite (H ⧸ N)
  let q := (Fintype.card (H ⧸ N) : K)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let s := r.comp H.subtype
  have h₁ : total s N a ∈ A := by
    rw [total,LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ ↦ hA _ i.out.prop a ha
  have h₂ : total s N d ∈ Delta r H := by
    rw [total,LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ ↦ delta_norm (g:=i.out.val)
      (fun b hb ↦ H.mul_mem (H.mul_mem i.out.prop hb) (H.inv_mem i.out.prop)) hd
  have h₃ : total s N x = q • x := by
    rw [total,LinearMap.sum_apply]
    simp only [s,MonoidHom.comp_apply,Subgroup.coe_subtype,hf _ (Subtype.property _),
      Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul K]
    rfl
  have h₄ : total s N a + total s N d = q • x := by rw [← map_add,he,h₃]
  have h₅ : total s N d = 0 := by
    apply fixed_injective hs h₂
    intro g
    have h := congrArg (s g) h₄
    rw [map_add,average_fixed N (fun t ht ↦ hg t (J.normalCore_le ht)) g,map_smul,
      show s g x = x from hf _ g.prop,← h₄] at h
    exact add_left_cancel h
  rw [h₅,add_zero] at h₄
  exact hx ((Submodule.smul_mem_iff _ hq).mp (h₄ ▸ h₁))

theorem dual_separate [CharZero K] (hs : Smooth (r.comp H.subtype))
    (hA : Stable r A) (hx : x ∉ A) (hf : ∀ g ∈ H, r g x = x) :
    ∃ ℓ : V →ₗ[K] K, ℓ x ≠ 0 ∧ (∀ v ∈ A, ℓ v = 0) ∧ ∀ g ∈ H, ∀ v, ℓ (r g v) = ℓ v := by
  have h := fixed_separate hs (fun g _ ↦ hA g) hx hf
  obtain ⟨ℓ,hl,he⟩ := Submodule.exists_dual_map_eq_bot_of_nmem h inferInstance
  have hz : ∀ v ∈ A ⊔ Delta r H, ℓ v = 0 := fun v hv ↦
    (show ℓ v ∈ (⊥ : Submodule K K) by
      rw [← he]; exact ⟨v,hv,rfl⟩)
  refine ⟨ℓ,hl,fun v hv ↦ hz v (Submodule.mem_sup_left hv),?_⟩
  intro g hg v
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hz _ (Submodule.mem_sup_right (diff r hg v))

end BUFM.LLC
end

end


-- LCosets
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


variable {K G V : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    {r : G →* End K V} {J : Subgroup G} {C : Submodule K V} {v : V} {ℓ : V →ₗ[K] K}

def Invariant (r : G →* End K V) (J : Subgroup G) (v : V) :=
  ∀ j ∈ J, r j v = v

def DualFixed (r : G →* End K V) (J : Subgroup G) (ℓ : V →ₗ[K] K) :=
  ∀ j ∈ J, ∀ x, ℓ (r j x) = ℓ x

theorem out_mul (g : G) (x : G ⧸ J) : (g • x).out⁻¹ * (g*x.out) ∈ J := by
  apply QuotientGroup.eq.mp
  rw [QuotientGroup.out_eq']
  exact (show (↑(g*x.out) : G ⧸ J) = g • x by
    change g • (↑x.out : G ⧸ J) = _
    rw [QuotientGroup.out_eq']).symm

theorem Invariant.out (h : Invariant r J v) (g : G) (x : G ⧸ J) :
    r (g • x).out v = r g (r x.out v) := by
  have he := congrArg (r (g • x).out) (h _ (out_mul g x))
  simpa only [← End.mul_apply,← map_mul,mul_inv_cancel_left] using he.symm

theorem Invariant.atOne (h : Invariant r J v) : r (↑(1:G) : G ⧸ J).out v = v := by
  apply h
  have hr : (1:G)⁻¹ * (↑(1:G) : G ⧸ J).out ∈ J :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm
  simpa using hr

theorem DualFixed.out (h : DualFixed r J ℓ) (g : G) (x : G ⧸ J) (v : V) :
    ℓ (r (g • x).out⁻¹ (r g v)) = ℓ (r x.out⁻¹ v) := by
  have he := h _ (out_mul g x) (r x.out⁻¹ v)
  simpa only [← End.mul_apply,← map_mul,mul_assoc,mul_inv_cancel,mul_one] using he

def Coef (r : G →* End K V) (ℓ : V →ₗ[K] K) (v : V) (x : G ⧸ J) :=
  ℓ (r x.out v)

def Back (r : G →* End K V) (ℓ : V →ₗ[K] K) (v : V) (x : G ⧸ J) :=
  ℓ (r x.out⁻¹ v)

def autocorr (e : K ≃+* ℂ) (r : G →* End K V) (J : Subgroup G)
    (ℓ : V →ₗ[K] K) (v : V) :=
  ∑ᶠ x : G ⧸ J, bar e (Coef r ℓ v x) • r x.out v

section
variable (e : K ≃+* ℂ) (hs : (Function.support (Coef (J:=J) r ℓ v)).Finite)
include hs

theorem autocorr_mem (hC : Stable r C) (hv : v ∈ C) : autocorr e r J ℓ v ∈ C :=
  finsumSub C (weightedSupport (conjugateSupport e hs) _)
    (fun x ↦ C.smul_mem _ (hC x.out v hv))

theorem autocorr_fixed (hv : Invariant r J v) (hℓ : DualFixed r J ℓ) :
    Invariant r J (autocorr e r J ℓ v) := by
  intro g hg
  unfold autocorr
  rw [linearSum (r g) (weightedSupport (conjugateSupport e hs) _)]
  apply finsum_eq_of_bijective _ (MulAction.toPerm g : Equiv.Perm (G ⧸ J)).bijective
  intro x
  change r g _ = bar e (ℓ (r (g • x).out v)) • r (g • x).out v
  rw [map_smul,hv.out,hℓ g hg]
  rfl

theorem autocorr_nonzero (hv : Invariant r J v) (h : ℓ v ≠ 0) :
    ℓ (autocorr e r J ℓ v) ≠ 0 := by
  unfold autocorr
  rw [linearSum ℓ (weightedSupport (conjugateSupport e hs) _)]
  simp only [map_smul,smul_eq_mul]
  exact positivePair e hs (j:=(↑(1:G) : G ⧸ J)) (by rw [Coef,hv.atOne]; exact h)

theorem autocorr_symm (hv : Invariant r J v) (g : G) :
    ℓ (r g⁻¹ (autocorr e r J ℓ v)) = bar e (ℓ (r g (autocorr e r J ℓ v))) := by
  let z (a : G) (x : G ⧸ J) := bar e (Coef r ℓ v x) * Coef r ℓ v (a • x)
  have hz (a : G) : ℓ (r a (autocorr e r J ℓ v)) = ∑ᶠ x, z a x := by
    unfold autocorr
    change ((ℓ.comp (r a)) (∑ᶠ x : G ⧸ J, bar e (Coef r ℓ v x) • r x.out v)) = _
    rw [linearSum _ (weightedSupport (conjugateSupport e hs) _)]
    simp only [z,Coef,hv.out,map_smul,LinearMap.comp_apply,smul_eq_mul]
  have hf : (Function.support (z g)).Finite :=
    (conjugateSupport e hs).subset (Function.support_mul_subset_left _ _)
  rw [hz,hz,throughSum (bar e) (map_zero _) (map_add _) hf]
  apply finsum_eq_of_bijective _ (MulAction.toPerm g⁻¹ : Equiv.Perm (G ⧸ J)).bijective
  intro x
  change z g⁻¹ x = bar e (z g (g⁻¹ • x))
  simp only [z,smul_inv_smul,map_mul,bar_bar]
  rw [mul_comm]
end

end BUFM.LLC
end

end


-- LCoefficient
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


variable {K G V : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    {r : G →* End K V} {J H : Subgroup G} {A C : Submodule K V}
    {v : V} {ℓ : V →ₗ[K] K}

def FiniteBack (r : G →* End K V) (J : Subgroup G) (ℓ : V →ₗ[K] K) (C : Submodule K V) :=
  ∀ v ∈ C, (Function.support (Back (J:=J) r ℓ v)).Finite

def coeffMap (hs : FiniteBack r J ℓ C) (v : V) : C →ₗ[K] V where
  toFun x := ∑ᶠ q : G ⧸ J, Back r ℓ x.val q • r q.out v
  map_add' x y := by
    simp only [Submodule.coe_add,Back,map_add,add_smul]
    exact finsum_add_distrib (weightedSupport (hs x x.prop) _) (weightedSupport (hs y y.prop) _)
  map_smul' a x := by
    simp only [RingHom.id_apply,Submodule.coe_smul,Back,map_smul,smul_eq_mul,mul_smul]
    rw [smul_finsum]

section
variable (hs : FiniteBack r J ℓ C) (hC : Stable r C) (hv : Invariant r J v)
    (hl : DualFixed r J ℓ) (hA : Stable r A) (hz : ∀ y ∈ A, ℓ y = 0)

include hs hC hv hl in
theorem coeffMap_intertwine (g : G) (x : C) :
    r g (coeffMap hs v x) = coeffMap hs v ⟨r g x,hC g _ x.prop⟩ := by
  change r g (∑ᶠ q : G ⧸ J, Back r ℓ x.val q • r q.out v) =
    ∑ᶠ q : G ⧸ J, Back r ℓ (r g x) q • r q.out v
  rw [linearSum (r g) (weightedSupport (hs x x.prop) _)]
  apply finsum_eq_of_bijective _ (MulAction.toPerm g : Equiv.Perm (G ⧸ J)).bijective
  intro q
  change r g _ = ℓ (r (g • q).out⁻¹ (r g x)) • r (g • q).out v
  rw [hl.out,hv.out,map_smul]
  rfl

include hA hz in
theorem coeffMap_ker (x : C) (hx : (x:V) ∈ A) (v : V) : coeffMap hs v x = 0 := by
  change (∑ᶠ q : G ⧸ J, ℓ (r q.out⁻¹ x) • r q.out v) = 0
  simp only [hz _ (hA _ x hx),zero_smul,finsum_zero]

include hC hv hl hA hz in
theorem coeffMap_zero (φ : V →ₗ[K] K) (hφ : ∀ g ∈ H, ∀ x, φ (r g x) = φ x)
    (h : C ≤ A ⊔ DeltaIn r H C) (hAC : A ≤ C) (x : C) :
    φ (coeffMap hs v x) = 0 := by
  let W := (LinearMap.ker (φ.comp (coeffMap hs v))).map C.subtype
  have hah : A ≤ W := by
    intro a ha
    exact ⟨⟨a,hAC ha⟩, by
      change φ (coeffMap hs v ⟨a,hAC ha⟩) = 0
      rw [coeffMap_ker hs hA hz _ ha,map_zero],rfl⟩
  have hd : DeltaIn r H C ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g,hg,y,hy,rfl⟩
    let a : C := ⟨r g y,hC g y hy⟩
    let b : C := ⟨y,hy⟩
    refine ⟨a-b,?_,rfl⟩
    change φ (coeffMap hs v (a-b)) = 0
    rw [map_sub,map_sub]
    change φ (coeffMap hs v ⟨r g b,hC g _ b.prop⟩) - _ = 0
    rw [← coeffMap_intertwine hs hC hv hl,hφ _ hg,sub_self]
  obtain ⟨y,hy,he⟩ := (sup_le hah hd) (h x.prop)
  have : y = x := Subtype.ext he
  rw [this] at hy
  exact hy

end

/-- Evaluation in the inducing space separates all translates. -/
def Detected (r : G →* End K V) (H : Subgroup G) : Prop :=
  ∃ φ : V →ₗ[K] K, (∀ g ∈ H, ∀ x, φ (r g x) = φ x) ∧
    ∀ v, (∀ g, φ (r g v) = 0) → v = 0

theorem matrix_obstruction (e : K ≃+* ℂ) (hAC : A ≤ C)
    (hA : Stable r A) (hC : Stable r C) (hφ : Detected r H)
    (hv : Invariant r J v) (hl : DualFixed r J ℓ)
    (hx : v ∈ C) (hℓ : ℓ v ≠ 0) (hz : ∀ y ∈ A, ℓ y = 0)
    (hs : FiniteBack r J ℓ C) (ht : (Function.support (Coef (J:=J) r ℓ v)).Finite) :
    ¬ C ≤ A ⊔ DeltaIn r H C := by
  intro h
  obtain ⟨φ,hφ,hφ'⟩ := hφ
  let w : C := ⟨autocorr e r J ℓ v,autocorr_mem e ht hC hx⟩
  have hw : Invariant r J w.val := autocorr_fixed e ht hv hl
  have hc : ℓ w.val ≠ 0 := autocorr_nonzero e ht hv hℓ
  have hem : coeffMap hs w.val w = 0 := by
    apply hφ'
    intro g
    rw [coeffMap_intertwine hs hC hw hl]
    exact coeffMap_zero hs hC hw hl hA hz φ hφ h hAC _
  have hsup : (Function.support (Coef (J:=J) r ℓ w.val)).Finite :=
    (hs _ w.prop).subset fun q hq he ↦ hq (by
      change ℓ (r q.out w.val) = 0
      change ℓ (r q.out⁻¹ w.val) = 0 at he
      have hh : ℓ (r q.out⁻¹ w.val) = bar e (ℓ (r q.out w.val)) := autocorr_symm e ht hv _
      rwa [hh,map_eq_zero_iff _ (bar e).injective] at he)
  have hm := congrArg ℓ hem
  change ℓ (∑ᶠ q : G ⧸ J, Back r ℓ w.val q • r q.out w.val) = ℓ 0 at hm
  rw [linearSum ℓ (weightedSupport (hs _ w.prop) _),map_zero] at hm
  have hb (q : G ⧸ J) : Back r ℓ w.val q = bar e (Coef r ℓ w.val q) :=
    autocorr_symm e ht hv _
  simp only [hb,map_smul,smul_eq_mul] at hm
  exact positivePair e hsup (j:=(↑(1:G) : G ⧸ J)) (by rw [Coef,hw.atOne]; exact hc) hm

end BUFM.LLC
end

end


-- LShape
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


open Matrix Jacquet.Factors Control
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {S : Set ι}

def Above (S : Set ι) (M : Matrix ι ι F) : Prop :=
  ∀ i j, (i ∉ S ∨ j ∈ S) → M i j = 0

theorem Above.mul {M N : Matrix ι ι F} (hm : Above S M) (hn : Above S N) :
    M * N = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k ∈ S
  · rw [hm _ _ (.inr h),zero_mul]
  rw [hn _ _ (.inl h),mul_zero]

def radical (S : Set ι) (F : Type u) [Field F] : Subgroup (GL ι F) where
  carrier := {g | Above S (g.val - 1)}
  one_mem' := by
    intro i j _
    simp
  mul_mem' := by
    intro a b ha hb
    change Above S (a.val - 1) at ha
    change Above S (b.val - 1) at hb
    have h := ha.mul hb
    rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,sub_eq_zero] at h
    have e : (a*b).val - 1 = (a.val-1) + (b.val-1) := by
      rw [Units.val_mul,sub_eq_iff_eq_add.mp h]
      abel
    change Above S ((a*b).val - 1)
    rw [e]
    intro i j hij
    rw [Matrix.add_apply,ha _ _ hij,hb _ _ hij,add_zero]
  inv_mem' := by
    intro a ha
    change Above S (a.val - 1) at ha
    have h : a⁻¹.val = 1 - (a.val - 1) := by
      apply (Units.mul_right_inj a).mp
      rw [Matrix.mul_sub,mul_one]
      have hs := ha.mul ha
      rw [Matrix.sub_mul,one_mul,sub_eq_zero] at hs
      rw [hs,sub_sub_cancel]
      exact a.val_inv
    change Above S (a⁻¹.val - 1)
    rw [h,sub_right_comm,sub_self,zero_sub]
    intro i j hij
    rw [Matrix.neg_apply,ha _ _ hij,neg_zero]

theorem radical_iff {a : GL ι F} : a ∈ radical S F ↔
    ∀ i j, (i ∉ S ∨ j ∈ S) → a.val i j = (1 : Matrix ι ι F) i j := by
  change Above S (a.val-1) ↔ _
  simp only [Above,Matrix.sub_apply,sub_eq_zero]

theorem rectangular {P : Panel.Place.{u}} {a : GL ι P.F} (h : a ∈ radical S P.F) :
    Rectangular (P:=P) S a := by
  refine ⟨fun i ↦ (radical_iff.mp h i i (or_iff_not_imp_left.mpr (fun h ↦ not_not.mp h))).trans
    (one_apply_eq _),?_⟩
  intro i j hij hn
  by_contra hp
  push_neg at hp
  exact hn ((radical_iff.mp h i j (or_iff_not_imp_left.mpr (fun k ↦ hp (not_not.mp k)))).trans (one_apply_ne hij))

theorem radical_commute {a b : GL ι F} (ha : a ∈ radical S F) (hb : b ∈ radical S F) :
    Commute a b := by
  change Above S (a.val - 1) at ha
  change Above S (b.val - 1) at hb
  have h := ha.mul hb
  have k := hb.mul ha
  rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,sub_eq_zero] at h k
  apply Units.ext
  rw [Units.val_mul, Units.val_mul,sub_eq_iff_eq_add.mp h,sub_eq_iff_eq_add.mp k]
  abel

theorem radical_weyl {a : GL ι F} {T : Set ι} (e : Equiv.Perm ι)
    (he : ∀ i, e i ∈ T ↔ i ∈ S) (ha : a ∈ radical S F) :
    Cells.weyl e * a * (Cells.weyl e)⁻¹ ∈ radical T F := by
  apply radical_iff.mpr
  intro i j h
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [he,he] at h
  rw [Cells.weyl_conjugate,radical_iff.mp ha _ _ h]
  simp only [Matrix.one_apply,Equiv.apply_eq_iff_eq]

def ProperCut (S : Set ι) := ProperSet S ∧ IsLowerSet S

theorem ProperCut.before (h : ProperCut S) {i j : ι} (hi : i ∈ S) (hj : j ∉ S) : i < j :=
  lt_of_not_ge fun hji ↦ hj (h.2 hji hi)

theorem sort_rect (h : ProperSet S) :
    ∃ T : Set ι, ProperCut T ∧ ∃ e : Equiv.Perm ι, ∀ i, e i ∈ S ↔ i ∈ T := by
  let D (b : Side.{u}) := {x : ι // color S x = b}
  let f : (Σ i, D i) ≃ ι := Equiv.sigmaFiberEquiv (color S)
  let e : ι ≃o (Σₗ i, D i) :=
    (Fintype.orderIsoFinOfCardEq ι (Fintype.card_congr (f.symm.trans toLex))).symm.trans
      (Fintype.orderIsoFinOfCardEq _ rfl)
  let p : Equiv.Perm ι := (e.toEquiv.trans ofLex).trans f
  have hp (i : ι) : color S (p i) = (ofLex (e i)).1 := (ofLex (e i)).2.property
  let T := p ⁻¹' S
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  refine ⟨T,⟨⟨⟨p.symm a,by simpa [T] using ha⟩,
    ⟨p.symm b,by simpa [T] using hb⟩⟩,?_⟩,p,fun _ ↦ Iff.rfl⟩
  intro i j hij hi
  have hle : color S (p j) ≤ color S (p i) := by
    rw [hp,hp]
    rcases Sigma.Lex.le_def.mp (e.monotone hij) with lt|⟨eq,_⟩
    · exact lt.le
    · exact eq.le
  change p j ∈ S
  change p i ∈ S at hi
  by_contra hn
  simp only [color,if_neg hn,if_pos hi] at hle
  exact (show ¬ true ≤ false by decide) hle

end BUFM.LLC
end

end


-- LGaps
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

def Vanish (P : Panel.Place.{u}) (r : GL ι P.F →* End K V) (A C : Submodule K V) :=
  ∀ S : Set ι, ProperSet S → C ≤ A ⊔ Delta r (radical S P.F)

theorem Vanish.gap (hr : Vanish P r A C) (hA : Stable r A)
    (T : PanelTopology P) (d : P.Valuation) (J : Subgroup (GL ι P.F))
    (ho : letI := T.top; IsOpen (J : Set (GL ι P.F)))
    (k : GL ι P.F) {x : V} (hx : x ∈ C) (S : Set ι) (hS : ProperSet S) :
    ∃ n : ℕ, ∀ a : ι → ℤ, Gap a S n →
      r (k * diagPower P a) x ∈ A ⊔ Delta r J := by
  letI := T.top
  letI := T.ring
  have hc : Continuous (MulAut.conj k).toMonoidHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  let U : OpenSubgroup (GL ι P.F) := (⟨J,ho⟩ : OpenSubgroup _).comap (MulAut.conj k).toMonoidHom hc
  obtain ⟨m,hm⟩ := T.cofinal d U
  let N := radical S P.F
  let L := A ⊔ Delta r J
  have step (y : V) (hy : y ∈ Delta r N) :
      ∃ n, ∀ a : ι → ℤ, Gap a S n → r (k * diagPower P a) y ∈ L := by
    induction hy using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨u,w,rfl⟩ := he
      obtain ⟨n,hn⟩ := contracts d (rectangular (P:=P) u.prop) m
      refine ⟨n,fun a ha ↦ ?_⟩
      let t := diagPower P a
      let v := k * (t * u.val * t⁻¹) * k⁻¹
      let b := k * t
      have hv : v ∈ J := hm _ (hn a ha)
      have eq : b * u.val = v * b := by unfold v b; group
      change r b (r u.val w - w) ∈ L
      rw [map_sub,← End.mul_apply,← map_mul,eq,map_mul,End.mul_apply]
      exact Submodule.mem_sup_right (diff r hv _)
    | zero => exact ⟨0,fun a _ ↦ by rw [map_zero]; exact L.zero_mem⟩
    | add _ _ _ _ hu hv =>
      obtain ⟨s,hs⟩ := hu
      obtain ⟨t,ht⟩ := hv
      refine ⟨max s t,fun a ha ↦ ?_⟩
      rw [map_add]
      exact L.add_mem (hs _ (ha.weaken (le_max_left ..))) (ht _ (ha.weaken (le_max_right ..)))
    | smul c _ _ hu =>
      obtain ⟨s,hs⟩ := hu
      refine ⟨s,fun a ha ↦ ?_⟩
      rw [map_smul]
      exact L.smul_mem c (hs _ ha)
  obtain ⟨v,hv,y,hy,rfl⟩ := Submodule.mem_sup.mp (hr S hS hx)
  obtain ⟨s,hs⟩ := step _ hy
  refine ⟨s,fun a ha ↦ ?_⟩
  rw [map_add]
  exact L.add_mem (Submodule.mem_sup_left (hA _ _ hv)) (hs a ha)

variable [Nonempty ι]
theorem Vanish.support (hr : Vanish P r A C) (hA : Stable r A)
    (T : PanelTopology P) (d : P.Valuation) (J : Subgroup (GL ι P.F))
    (ho : letI := T.top; IsOpen (J : Set (GL ι P.F))) (k : GL ι P.F)
    {x : V} (hx : x ∈ C) :
    ∃ S : Set (ι → ℤ), S.Finite ∧ ∀ a : ι → ℤ,
      r (k * diagPower P a) x ∈ A ⊔ Delta r J ∨
        ∃ b ∈ S, ∃ c : ℤ, ∀ i, a i = b i + c := by
  choose n hn using fun S : {S : Set ι // ProperSet S} ↦ hr.gap hA T d J ho k hx S.val S.prop
  let m := Finset.univ.sup n
  obtain ⟨S,hS,hs⟩ := boxes (ι:=ι) m
  refine ⟨S,hS,fun a ↦ ?_⟩
  by_cases h : ∃ A : Set ι, ProperSet A ∧ Gap a A m
  · obtain ⟨A,hA,he⟩ := h
    exact .inl (hn ⟨A,hA⟩ a (he.weaken (Finset.le_sup (f:=n) (Finset.mem_univ _))))
  exact .inr (hs a (fun A hA he ↦ h ⟨A,hA,he⟩))

theorem scalar_commute {F : Type u} [Field F] (x : Fˣ) (y : GL ι F) :
    Commute (scalarElement ι F x) y :=
  Units.ext (Matrix.scalar_commute x.val (fun _ ↦ Commute.all _ _) y.val).eq

theorem Vanish.bounded (hr : Vanish P r A C) (hA : Stable r A) (hC : Stable r C)
    (T : PanelTopology P) (d : P.Valuation) (J : Subgroup (GL ι P.F))
    (ho : letI := T.top; IsOpen (J : Set (GL ι P.F)))
    (hs : letI := T.top; letI := T.ring; LocallyFixed r)
    {ℓ : V →ₗ[K] K} (hℓ : DualFixed r J ℓ) (hz : ∀ y ∈ A, ℓ y = 0)
    {x : V} (hx : x ∈ C) :
    letI := T.top
    ∃ D : Set (GL ι P.F), IsCompact D ∧ ∀ g, ℓ (r g x) ≠ 0 →
      ∃ y ∈ D, ∃ z : P.Fˣ, g = y * scalarElement ι P.F z := by
  letI := T.top
  letI := T.ring
  let M := (P.hyp ι : Set (GL ι P.F))
  have hc := T.compact_gl ι
  obtain ⟨L,hL,h₁⟩ := finite_left M hc J ho
  obtain ⟨R,hR,h₂⟩ := finite_right M hc hs x
  choose D hd hb using fun k l : GL ι P.F ↦ hr.support hA T d J ho k (hC l x hx)
  let B := ⋃ k ∈ L, ⋃ l ∈ R, D k l
  have hB : B.Finite := hL.biUnion (fun k _ ↦ hR.biUnion (fun l _ ↦ hd k l))
  let E := (diagPower P) '' B
  have hE : IsCompact E := (hB.image _).isCompact
  open scoped Pointwise in
    refine ⟨M * E * M,(hc.mul hE).mul hc,?_⟩
  intro g hg
  obtain ⟨k,l,a,rfl⟩ := cartan d g
  obtain ⟨u,hu,j,hj,hk⟩ := h₁ k k.prop
  obtain ⟨v,hv,hl⟩ := h₂ l l.prop
  rcases hb u v a with h|⟨b,hb,c,hc⟩
  · have hz' : A ⊔ Delta r J ≤ LinearMap.ker ℓ := by
      refine sup_le (fun z h ↦ hz z h) (delta_le ?_)
      intro h hh w
      rw [LinearMap.mem_ker,map_sub,hℓ h hh,sub_self]
    exfalso
    apply hg
    rw [map_mul r _ l.val,End.mul_apply,hl,hk,mul_assoc j u,
      map_mul r j,End.mul_apply,hℓ _ hj]
    exact hz' h
  have he : diagPower P b ∈ E :=
    ⟨b,Set.mem_iUnion₂.mpr ⟨u,hu,Set.mem_iUnion₂.mpr ⟨v,hv,hb⟩⟩,rfl⟩
  refine ⟨_,⟨_,⟨_,k.prop,_,he,rfl⟩,_,l.prop,rfl⟩,P.uniformizer^c,?_⟩
  rw [diagPower_shift hc,← mul_assoc,mul_assoc _ _ l.val,
    (scalar_commute _ _).eq]
  simp only [mul_assoc]

end BUFM.LLC
end

end


-- LElliptic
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
section
variable {K G V : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [TopologicalSpace G] {r : G →* End K V} {H : Subgroup G}
    {A C : Submodule K V} {x : V}

def Elliptic (H : Subgroup G) : Prop :=
  ∀ F : Finset G, (∀ g ∈ F, g ∈ H) → ∃ J : Subgroup G, J ≤ H ∧ IsCompact (J : Set G) ∧
    ∀ g ∈ F, g ∈ J

omit [TopologicalSpace G] in
theorem finite_differences (h : x ∈ Delta r H) :
    ∃ F : Finset G, (∀ g ∈ F, g ∈ H) ∧ ∀ J : Subgroup G, (∀ g ∈ F, g ∈ J) → x ∈ Delta r J := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g,y,rfl⟩ := hy
    exact ⟨{g.val},by simp,fun J hj ↦ diff r (hj _ (Finset.mem_singleton_self _)) y⟩
  | zero => exact ⟨∅,by simp,fun J _ ↦ (Delta _ J).zero_mem⟩
  | add v w _ _ hv hw =>
    obtain ⟨F,hF,hv⟩ := hv
    obtain ⟨E,hE,hw⟩ := hw
    refine ⟨F ∪ E,?_,fun J hj ↦ (Delta _ J).add_mem
      (hv J (fun g hg ↦ hj g (Finset.mem_union_left _ hg)))
      (hw J (fun g hg ↦ hj g (Finset.mem_union_right _ hg)))⟩
    exact fun g hg ↦ (Finset.mem_union.mp hg).elim (hF g) (hE g)
  | smul t v _ hv =>
    obtain ⟨F,hF,hv⟩ := hv
    exact ⟨F,hF,fun J hj ↦ (Delta _ J).smul_mem t (hv _ hj)⟩

variable [IsTopologicalGroup G] [CharZero K]

theorem Elliptic.exact (he : Elliptic H) (hs : LocallyFixed r)
    (hx : x ∈ C) (hd : x ∈ Delta r H) : x ∈ DeltaIn r H C := by
  obtain ⟨F,hF,hx'⟩ := finite_differences hd
  obtain ⟨J,hJ,hc,hj⟩ := he F hF
  have hsub : DeltaIn r J C ≤ DeltaIn r H C := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g,hg,v,hv,rfl⟩
    exact diffIn r (hJ hg) hv
  exact hsub (compact_difference (hs.compact J hc) hx (hx' _ hj))

theorem Elliptic.restrict (he : Elliptic H) (hs : LocallyFixed r)
    (hAC : A ≤ C) (h : C ≤ A ⊔ Delta r H) : C ≤ A ⊔ DeltaIn r H C := by
  intro v hv
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (h hv)
  have hbc : b ∈ C := by simpa using C.sub_mem hv (hAC ha)
  exact Submodule.mem_sup.mpr ⟨a,ha,b,he.exact hs hbc hb,rfl⟩
end

section
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}

theorem closed_radical (T : PanelTopology P) (S : Set ι) :
    letI := T.top
    IsClosed (radical S P.F : Set (GL ι P.F)) := by
  letI := T.top
  letI := T.sep
  letI := T.ring
  change IsClosed {x : GL ι P.F | x ∈ radical S P.F}
  simp only [radical_iff,Set.setOf_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

theorem elliptic_contracted (T : PanelTopology P) (H : Subgroup (GL ι P.F))
    (hc : letI := T.top; IsClosed (H : Set (GL ι P.F)))
    (h : ∀ F : Finset (GL ι P.F), (∀ x ∈ F, x ∈ H) →
      ∃ g : GL ι P.F, ∀ x ∈ F, g * x * g⁻¹ ∈ P.hyp ι) :
    letI := T.top
    Elliptic H := by
  letI := T.top
  letI := T.ring
  intro F hF
  obtain ⟨g,hg⟩ := h F hF
  let J := (P.hyp ι).comap (MulAut.conj g).toMonoidHom
  have hJ : IsCompact (J : Set (GL ι P.F)) := by
    have he : (J : Set (GL ι P.F)) = (fun x ↦ g⁻¹ * x * g) '' (P.hyp ι : Set (GL ι P.F)) := by
      ext x
      change g * x * g⁻¹ ∈ P.hyp ι ↔ _
      exact ⟨fun hx ↦ ⟨_,hx,by group⟩,by
        rintro ⟨y,hy,rfl⟩; simpa [mul_assoc] using hy⟩
    rw [he]
    exact (T.compact_gl _).image ((continuous_const.mul continuous_id).mul continuous_const)
  exact ⟨J ⊓ H,inf_le_right,hJ.inter_right hc,fun x hx ↦ ⟨hg x hx,hF x hx⟩⟩

theorem elliptic_radical (T : PanelTopology P) (d : P.Valuation) (S : Set ι) :
    letI := T.top
    Elliptic (radical S P.F) := by
  apply elliptic_contracted T _ (closed_radical T S)
  intro F hF
  choose n hn using fun x : F ↦ contracts d (rectangular (P:=P) (hF x x.prop)) 1
  let m := Finset.univ.sup n
  let a : ι → ℤ := fun i ↦ if i ∈ S then m else 0
  have hgap : Gap a S m := by
    intro i hi j hj
    simp [a,hi,hj]
  refine ⟨diagPower P a,fun x hx ↦ ?_⟩
  exact PanelTopology.near_hyp (n:=0) (hn ⟨x,hx⟩ a
    (hgap.weaken (Finset.le_sup (f:=n) (Finset.mem_univ _))))
end

end BUFM.LLC
end

end


-- LSurvive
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


open Jacquet.Factors
variable {K G V W : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {s : G →* End K V} {r : G →* End K W} {H : Subgroup G}
    {A C D B X Y : Submodule K V} {E : Submodule K W}

def Survive (s : G →* End K V) (H : Subgroup G) (D : Submodule K V) :=
  ∀ A C : Submodule K V, Stable s A → Stable s C → D ≤ A → A ≤ C →
    C ≤ A ⊔ Delta s H → C ≤ A

theorem Stable.sup (ha : Stable s A) (hc : Stable s C) : Stable s (A ⊔ C) := by
  intro g v hv
  obtain ⟨a,ha',c,hc',rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,ha g _ ha',_,hc g _ hc',rfl⟩

theorem Stable.inf (ha : Stable s A) (hc : Stable s C) : Stable s (A ⊓ C) :=
  fun g v hv ↦ ⟨ha g v hv.1,hc g v hv.2⟩

theorem Stable.sup_error (ha : Stable s A) (h : ∀ g, ∀ v ∈ B, s g v ∈ A ⊔ B) :
    Stable s (A ⊔ B) := by
  intro g v hv
  obtain ⟨a,ha',b,hb,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (ha g a ha')) (h g b hb)

structure Absorbs (s : G →* End K V) (H : Subgroup G) (D X : Submodule K V) : Prop where
  stable : Stable s X
  absorb : ∀ A C : Submodule K V, Stable s A → Stable s C → D ≤ A → A ≤ C →
    C ≤ A ⊔ Delta s H → ∀ v ∈ C, v ∈ A ⊔ X → v ∈ A

theorem Absorbs.base (hd : Stable s D) : Absorbs s H D D :=
  ⟨hd,fun _ _ _ _ h _ _ _ _ hv ↦ (sup_le le_rfl h) hv⟩

theorem Absorbs.sup (hx : Absorbs s H D X) (hy : Absorbs s H D Y) :
    Absorbs s H D (X ⊔ Y) := by
  refine ⟨hx.stable.sup hy.stable,?_⟩
  intro A C ha hc hda hac hd v hv hx'
  apply hx.absorb A C ha hc hda hac hd v hv
  apply hy.absorb (A ⊔ X) (C ⊔ X) (ha.sup hx.stable) (hc.sup hx.stable)
    (hda.trans le_sup_left) (sup_le_sup hac le_rfl) _ v (Submodule.mem_sup_left hv)
  · rwa [sup_assoc]
  exact sup_le (hd.trans (sup_le_sup le_sup_left le_rfl)) (le_sup_right.trans le_sup_left)

theorem absorb_span {S : Set V} (hd : Stable s D)
    (hgen : (⊤ : Submodule K V) ≤ D ⊔ Submodule.span K S)
    (hg : ∀ x ∈ S, ∃ X : Submodule K V, Absorbs s H D X ∧ x ∈ X) :
    Survive s H D := by
  intro A C ha hc hda hac he v hv
  obtain ⟨a,ha',w,hw,rfl⟩ := Submodule.mem_sup.mp (hgen (Submodule.mem_top (x:=v)))
  have h : ∃ X : Submodule K V, Absorbs s H D X ∧ w ∈ X := by
    clear hv
    induction hw using Submodule.span_induction with
    | mem => exact hg _ ‹_›
    | zero => exact ⟨_,.base hd,D.zero_mem⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨X,hX,hx⟩ := hx
      obtain ⟨Y,hY,hy⟩ := hy
      exact ⟨_,hX.sup hY,Submodule.mem_sup.mpr ⟨_,hx,_,hy,rfl⟩⟩
    | smul t _ _ hx =>
      obtain ⟨X,hX,hx⟩ := hx
      exact ⟨X,hX,X.smul_mem t hx⟩
  obtain ⟨X,hX,hx⟩ := h
  exact hX.absorb _ _ ha hc hda hac he _ hv (Submodule.mem_sup.mpr ⟨_,hda ha',_,hx,rfl⟩)

structure ScaleMap (s : G →* End K V) (r : G →* End K W)
    (H : Subgroup G) (D : Submodule K V) (E : Submodule K W) (f : W →ₗ[K] V) : Prop where
  kills : ∀ v ∈ E, f v ∈ D
  scale : ∀ g, ∃ c : K, c ≠ 0 ∧ ∀ x, s g (f x) - c • f (r g x) ∈ D
  unip : ∀ g ∈ H, ∀ x, s g (f x) - f (r g x) ∈ D

namespace ScaleMap
variable {f : W →ₗ[K] V} (hf : ScaleMap s r H D E f)
include hf

theorem stable (ha : Stable s A) (hda : D ≤ A) : Stable s (A ⊔ LinearMap.range f) := by
  apply ha.sup_error
  rintro g _ ⟨v,rfl⟩
  obtain ⟨c,hc,h⟩ := hf.scale g
  exact Submodule.mem_sup.mpr ⟨_,hda (h v),_,⟨c • r g v,map_smul f _ _⟩,sub_add_cancel ..⟩

theorem preimage (ha : Stable s A) (hda : D ≤ A) : Stable r (A.comap f) := by
  intro g v hv
  obtain ⟨c,hc,h⟩ := hf.scale g
  change f (r g v) ∈ A
  apply (Submodule.smul_mem_iff A hc).mp
  simpa using A.sub_mem (ha g (f v) hv) (hda (h v))

theorem difference (ha : Stable s A) (hda : D ≤ A) :
    DeltaIn s H (A ⊔ LinearMap.range f) ≤ A ⊔ (Delta r H).map f := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g,hg,v,hv,rfl⟩
  obtain ⟨a,ha',_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  refine Submodule.mem_sup.mpr
    ⟨_,A.add_mem (A.sub_mem (ha g _ ha') ha') (hda (hf.unip g hg w)),
      f (r g w - w),⟨_,diff r hg _,rfl⟩,?_⟩
  rw [map_sub,map_add]
  abel

variable [TopologicalSpace G] [IsTopologicalGroup G] [CharZero K]
theorem absorbs (he : Elliptic H) (hs : LocallyFixed s)
    (hd : Stable s D) (h : Survive r H E) :
    Absorbs s H D (D ⊔ LinearMap.range f) := by
  refine ⟨hf.stable hd le_rfl,?_⟩
  intro A C ha hc hda hac hδ v hv hv'
  have hdc := hda.trans hac
  have hpre : C.comap f ≤ A.comap f := by
    apply h _ _ (hf.preimage ha hda) (hf.preimage hc hdc)
      (fun x hx ↦ hda (hf.kills x hx)) (Submodule.comap_mono hac)
    intro y hy
    obtain ⟨a,ha',d,hδ',he'⟩ := Submodule.mem_sup.mp (hδ (show f y ∈ C from hy))
    have hm : d ∈ A ⊔ LinearMap.range f := by
      have h1 : f y ∈ A ⊔ LinearMap.range f := Submodule.mem_sup_right ⟨y,rfl⟩
      have h2 := Submodule.sub_mem _ h1 (Submodule.mem_sup_left ha')
      rw [← he'] at h2
      simpa using h2
    obtain ⟨b,hb,_,⟨w,hw,rfl⟩,rfl⟩ :=
      Submodule.mem_sup.mp (hf.difference ha hda (he.exact hs hm hδ'))
    refine Submodule.mem_sup.mpr ⟨y-w,?_,w,hw,sub_add_cancel ..⟩
    change f (y-w) ∈ A
    rw [map_sub,← he',← add_assoc,add_sub_cancel_right]
    exact A.add_mem ha' hb
  rw [← sup_assoc,sup_eq_left.mpr hda] at hv'
  obtain ⟨a,ha',_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv'
  exact A.add_mem ha' (hpre (show w ∈ C.comap f from
    (show f w ∈ C by simpa using C.sub_mem hv (hac ha'))))
end ScaleMap

end BUFM.LLC
end

end


-- LCompact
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

section
variable {G K V : Type u} [Group G] [Field K] [AddCommGroup V] [Module K V]
    {J : Subgroup G} {r : G →* End K V} {x : V} {ℓ : V →ₗ[K] K}

def pairFix (r : G →* End K V) (x : V) (ℓ : V →ₗ[K] K) : Subgroup G where
  carrier := {g | r g x = x ∧ ∀ v, ℓ (r g v) = ℓ v}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    refine ⟨?_,fun v ↦ ?_⟩
    · rw [map_mul,End.mul_apply,hh.1,hg.1]
    · rw [map_mul,End.mul_apply,hg.2,hh.2]
  inv_mem' := by
    intro g hg
    refine ⟨?_,fun v ↦ ?_⟩
    · have h := congrArg (r g⁻¹) hg.1
      rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply] at h
      exact h.symm
    · have h := hg.2 (r g⁻¹ v)
      rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] at h
      exact h.symm

variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem compact_cosets {M : Set G} (hc : IsCompact M) (ho : IsOpen (J : Set G)) :
    Set.Finite ((fun g : G ↦ (↑g : G ⧸ J)) '' M) := by
  obtain ⟨A,hA,ha⟩ := finite_left (Inv.inv '' M) (hc.image continuous_inv) J ho
  apply (hA.image (fun g : G ↦ (↑(g⁻¹) : G ⧸ J))).subset
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨a,ha,j,hj,he⟩ := ha _ ⟨g,hg,rfl⟩
  have he' := congrArg Inv.inv he
  rw [inv_inv,_root_.mul_inv_rev] at he'
  exact ⟨_,ha,by dsimp only; rw [he',QuotientGroup.mk_mul_of_mem _ (J.inv_mem hj)]⟩

theorem nonzero_support {f : G → K} (ho : IsOpen (J : Set G))
    {D : Set G} (hd : IsCompact D)
    (h : ∀ g, f g ≠ 0 → ∃ y ∈ D, ∃ z ∈ J, g = y*z) :
    (Function.support (fun x : G ⧸ J ↦ f x.out)).Finite := by
  apply (compact_cosets hd ho).subset
  intro x hx
  obtain ⟨y,hy,z,hz,he⟩ := h x.out hx
  refine ⟨y,hy,?_⟩
  calc
    _ = (↑(y*z) : G ⧸ J) := (QuotientGroup.mk_mul_of_mem _ hz).symm
    _ = x := by rw [← he,QuotientGroup.out_eq']
end

section
variable {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

theorem Vanish.support_both (hr : Vanish P r A C) (hA : Stable r A) (hC : Stable r C)
    (T : PanelTopology P) (d : P.Valuation) (J : Subgroup (GL ι P.F))
    (ho : letI := T.top; IsOpen (J : Set (GL ι P.F)))
    (hs : letI := T.top; letI := T.ring; LocallyFixed r)
    (hc : ∀ z : P.Fˣ, scalarElement ι P.F z ∈ J)
    {ℓ : V →ₗ[K] K} (hℓ : DualFixed r J ℓ) (hz : ∀ y ∈ A, ℓ y = 0)
    {x : V} (hx : x ∈ C) :
    (Function.support (Coef (J:=J) r ℓ x)).Finite ∧
    (Function.support (Back (J:=J) r ℓ x)).Finite := by
  letI := T.top
  letI := T.ring
  obtain ⟨D,hD,hd⟩ := hr.bounded hA hC T d J ho hs hℓ hz hx
  constructor
  · refine nonzero_support (f:=fun g ↦ ℓ (r g x)) ho hD ?_
    intro g hg
    obtain ⟨y,hy,z,hz⟩ := hd g hg
    exact ⟨y,hy,_,hc z,hz⟩
  refine nonzero_support (f:=fun g ↦ ℓ (r g⁻¹ x)) ho (hD.image continuous_inv) ?_
  intro g hg
  obtain ⟨y,hy,z,he⟩ := hd g⁻¹ hg
  refine ⟨y⁻¹,⟨_,hy,rfl⟩,_,J.inv_mem (hc z),?_⟩
  rw [← _root_.mul_inv_rev,(scalar_commute _ _).eq,← he,inv_inv]

theorem Vanish.impossible [CharZero K] (e : K ≃+* ℂ)
    (hr : Vanish P r A C) (hA : Stable r A) (hC : Stable r C) (hAC : A < C)
    (T : PanelTopology P) (d : P.Valuation)
    (hs : letI := T.top; letI := T.ring; LocallyFixed r)
    (hc : ∀ z : P.Fˣ, ∀ v, r (scalarElement ι P.F z) v = v)
    {S : Set ι} (hS : ProperSet S) (hφ : Detected r (radical S P.F)) : False := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  obtain ⟨x,hx,h'⟩ := SetLike.exists_of_lt hAC
  obtain ⟨U,hU⟩ := hs.open_fix x
  let B := U.toSubgroup ⊓ P.hyp ι
  have hb : IsCompact (B : Set (GL ι P.F)) :=
    (T.compact_gl _).inter_left U.isClosed
  have ho : IsOpen (B : Set (GL ι P.F)) :=
    U.isOpen.inter (T.open_gl ι).isOpen_range
  have hf : Invariant r B x := fun g hg ↦ hU g hg.1
  obtain ⟨ℓ,hx',hz,hl⟩ := dual_separate (hs.compact _ hb) hA h' hf
  let J := pairFix r x ℓ
  have hj : IsOpen (J : Set (GL ι P.F)) :=
    Subgroup.isOpen_mono (show B ≤ J from fun g hg ↦ ⟨hf g hg,hl g hg⟩) ho
  have hJ : ∀ z : P.Fˣ, scalarElement ι P.F z ∈ J :=
    fun z ↦ ⟨hc z x,fun v ↦ congrArg ℓ (hc z v)⟩
  have hl' : DualFixed r J ℓ := fun g hg ↦ hg.2
  have hf' : Invariant r J x := fun g hg ↦ hg.1
  have hback : FiniteBack r J ℓ C := fun v hv ↦
    (hr.support_both hA hC T d J hj hs hJ hl' hz hv).2
  have he := (hr.support_both hA hC T d J hj hs hJ hl' hz hx).1
  exact matrix_obstruction e hAC.le hA hC hφ hf' hl' hx hx' hz hback he
    ((elliptic_radical T d S).restrict hs hAC.le (hr S hS))
end

end BUFM.LLC
end

end


-- LFlags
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
open Parabolic.Blocks Control.Steinberg
open scoped Topology

variable {ι F K : Type u} [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    {P : Panel.Place.{u}}

abbrev Fl (ι F K : Type u) [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    [TopologicalSpace F] := ↥(Rect.flags (lower ι F) K)

abbrev Drop (ι F K : Type u) [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    [TopologicalSpace F] := Rect.forget (lower ι F) (Rect.steps ι F) K

abbrev tr (ι F K : Type u) [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    [TopologicalSpace F] [IsTopologicalRing F] : GL ι F →* End K (Fl ι F K) :=
  Rect.shift (lower ι F) 1

section
variable [TopologicalSpace F] [IsTopologicalRing F]

theorem lower_invariant (f : Fl ι F K) {a : GL ι F} (ha : a ∈ lower ι F) (x : GL ι F) :
    f.val (a*x) = f.val x := by
  simpa only [MonoidHom.one_apply,one_mul] using f.property.1 ⟨a,ha⟩ x

@[simp] theorem tr_val (f : Fl ι F K) (g x : GL ι F) :
    (tr ι F K g f).val x = f.val (x*g) := by
  change (1 : GL ι F →* K) g * f.val (x*g) = _
  rw [MonoidHom.one_apply,one_mul]

theorem tr_smooth : LocallyFixed (tr ι F K) := by
  intro f
  filter_upwards [f.property.2] with g hg
  apply Subtype.ext
  funext x
  rw [tr_val,hg]

theorem scalar_lower (z : Fˣ) : scalarElement ι F z ∈ lower ι F := by
  apply lower_iff.mpr
  intro i j hij
  change Matrix.scalar ι z.val i j = 0
  rw [Matrix.scalar_apply,Matrix.diagonal_apply_ne _ hij.ne]

theorem tr_scalar (z : Fˣ) (v : Fl ι F K) : tr ι F K (scalarElement ι F z) v = v := by
  apply Subtype.ext
  funext x
  have hc : Commute (scalarElement ι F z) x :=
    Units.ext (Matrix.scalar_commute z.val (fun _ ↦ Commute.all _ _) x.val).eq
  rw [tr_val,← hc.eq,lower_invariant v (scalar_lower _)]

theorem tr_test {H : Subgroup (GL ι F)} (h : H ≤ lower ι F) : Detected (tr ι F K) H := by
  let ℓ : Fl ι F K →ₗ[K] K := {
    toFun f := f.val 1
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  refine ⟨ℓ,?_,?_⟩
  · intro g hg f
    change (tr ι F K g f).val 1 = f.val 1
    rw [tr_val,one_mul,← mul_one g,lower_invariant f (h hg)]
  · intro v hv
    apply Subtype.ext
    funext g
    have h' : (tr ι F K g v).val 1 = 0 := hv g
    rw [tr_val,one_mul] at h'
    exact h'

theorem drop_stable : Stable (tr ι F K) (Drop ι F K) :=
  fun g _ h ↦ Rect.shift_stable _ _ _ g h

end

theorem proper_radical_lower [Nontrivial ι] (F : Type u) [Field F] :
    ∃ S : Set ι, ProperSet S ∧ radical S F ≤ lower ι F := by
  obtain ⟨a,b,hab⟩ := exists_pair_lt ι
  refine ⟨Set.Ici b,⟨⟨b,le_rfl⟩,⟨a,not_le.mpr hab⟩⟩,?_⟩
  intro g hg
  apply lower_iff.mpr
  intro i j hij
  have h : i ∉ Set.Ici b ∨ j ∈ Set.Ici b :=
    or_iff_not_imp_left.mpr (fun h ↦ (not_not.mp h).trans hij.le)
  rw [radical_iff.mp hg _ _ h,Matrix.one_apply_ne hij.ne]

theorem Vanish.of_standard {V : Type u} [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V} (hA : Stable r A) (hC : Stable r C)
    (h : ∀ S : Set ι, ProperCut S → C ≤ A ⊔ Delta r (radical S P.F)) :
    Vanish P r A C := by
  intro S hS v hv
  obtain ⟨T,hT,e,he⟩ := sort_rect hS
  let g : GL ι P.F := Cells.weyl e
  obtain ⟨a,ha,d,hd,heq⟩ := Submodule.mem_sup.mp (h T hT (hC g⁻¹ v hv))
  refine Submodule.mem_sup.mpr ⟨_,hA g _ ha,_,delta_norm (g:=g)
    (fun _ hu ↦ radical_weyl e he hu) hd,?_⟩
  rw [← map_add,heq,← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]

theorem proper_jacquet [Nontrivial ι] [CharZero K] (T : PanelTopology P)
    (d : P.Valuation) (e : K ≃+* ℂ) :
    letI := T.top
    letI := T.ring
    ∀ A C : Submodule K (Fl ι P.F K), Stable (tr ι P.F K) A →
      Stable (tr ι P.F K) C → A < C → ∃ S : Set ι, ProperCut S ∧
      ¬ C ≤ A ⊔ Delta (tr ι P.F K) (radical S P.F) := by
  letI := T.top
  letI := T.ring
  intro A C hA hC hAC
  by_contra! h
  obtain ⟨S,hS,hb⟩ := proper_radical_lower (ι:=ι) P.F
  exact (Vanish.of_standard (P:=P) hA hC h).impossible e hA hC hAC T d tr_smooth
    tr_scalar hS (tr_test hb)

end BUFM.LLC
end

end


-- JBounded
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

variable [Nonempty ι]
theorem Vanish.bounded_exp (hr : Vanish P r A C) (hA : Stable r A) (hC : Stable r C)
    (T : PanelTopology P) (d : P.Valuation) (J : Subgroup (GL ι P.F))
    (ho : letI := T.top; IsOpen (J : Set (GL ι P.F)))
    (hs : letI := T.top; letI := T.ring; LocallyFixed r)
    {ℓ : V →ₗ[K] K} (hℓ : DualFixed r J ℓ) (hz : ∀ y ∈ A, ℓ y = 0)
    {x : V} (hx : x ∈ C) :
    letI := T.top
    ∃ D : Set (GL ι P.F), IsCompact D ∧ ∀ g, ℓ (r g x) ≠ 0 →
      ∃ y ∈ D, ∃ c : ℤ, g = y * scalarElement ι P.F (P.uniformizer^c) := by
  letI := T.top
  letI := T.ring
  let M := (P.hyp ι : Set (GL ι P.F))
  have hc := T.compact_gl ι
  obtain ⟨L,hL,h₁⟩ := finite_left M hc J ho
  obtain ⟨R,hR,h₂⟩ := finite_right M hc hs x
  choose D hd hb using fun k l : GL ι P.F ↦ hr.support hA T d J ho k (hC l x hx)
  let B := ⋃ k ∈ L, ⋃ l ∈ R, D k l
  have hB : B.Finite := hL.biUnion (fun k _ ↦ hR.biUnion (fun l _ ↦ hd k l))
  let E := (diagPower P) '' B
  have hE : IsCompact E := (hB.image _).isCompact
  open scoped Pointwise in
    refine ⟨M * E * M,(hc.mul hE).mul hc,?_⟩
  intro g hg
  obtain ⟨k,l,a,rfl⟩ := cartan d g
  obtain ⟨u,hu,j,hj,hk⟩ := h₁ k k.prop
  obtain ⟨v,hv,hl⟩ := h₂ l l.prop
  rcases hb u v a with h|⟨b,hb,c,hc⟩
  · have hz' : A ⊔ Delta r J ≤ LinearMap.ker ℓ := by
      refine sup_le (fun z h ↦ hz z h) (delta_le ?_)
      intro h hh w
      rw [LinearMap.mem_ker,map_sub,hℓ h hh,sub_self]
    exfalso
    apply hg
    rw [map_mul r _ l.val,End.mul_apply,hl,hk,mul_assoc j u,
      map_mul r j,End.mul_apply,hℓ _ hj]
    exact hz' h
  have he : diagPower P b ∈ E :=
    ⟨b,Set.mem_iUnion₂.mpr ⟨u,hu,Set.mem_iUnion₂.mpr ⟨v,hv,hb⟩⟩,rfl⟩
  refine ⟨_,⟨_,⟨_,k.prop,_,he,rfl⟩,_,l.prop,rfl⟩,c,?_⟩
  rw [diagPower_shift hc,← mul_assoc,mul_assoc _ _ l.val,
    (scalar_commute _ _).eq]
  simp only [mul_assoc]

end BUFM.LLC
end

end


-- JDegree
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

def indexOf (d : P.Valuation) : P.Fˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (d.order x)
  map_one' := congrArg Multiplicative.ofAdd d.toDiscrete.one
  map_mul' x y := congrArg Multiplicative.ofAdd (d.mul x y)

def height (d : P.Valuation) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    GL ι P.F →* Multiplicative ℤ := (indexOf d).comp GeneralLinearGroup.det

theorem height_hyp (d : P.Valuation) : P.hyp ι ≤ (height d ι).ker := by
  have hor (g : GL ι P.F) (h : g ∈ P.hyp ι) : (GeneralLinearGroup.det g).val ∈ P.O := by
    let m : Matrix ι ι P.O := Matrix.of fun a b ↦ ⟨g.val a b,Place.hyp_entry h a b⟩
    change g.val.det ∈ P.O
    rw [← show P.O.subtype.mapMatrix m = g.val from rfl,← RingHom.map_det]
    exact m.det.prop
  intro g h
  change d.order (GeneralLinearGroup.det g) = 0
  apply d.zero_if (hor g h)
  rw [← map_inv]
  exact hor g⁻¹ ((P.hyp ι).inv_mem h)

theorem height_radical (d : P.Valuation) (S : Set ι) :
    radical S P.F ≤ (height d ι).ker := by
  intro x hx
  obtain ⟨m,hm⟩ := contracts d (rectangular (P:=P) hx) 1
  let a : ι → ℤ := fun i ↦ if i ∈ S then m else 0
  have hgap : Gap a S m := by
    intro i hi j hj
    simp [a,hi,hj]
  have h := height_hyp d (PanelTopology.near_hyp (n:=0) (hm a hgap))
  rw [MonoidHom.mem_ker, map_mul,map_inv,map_mul,mul_comm _ (height d ι x),mul_inv_cancel_right] at h
  exact h

theorem height_scalar (d : P.Valuation) (c : ℤ) :
    height d ι (scalarElement ι P.F (P.uniformizer ^ c)) =
      Multiplicative.ofAdd (Fintype.card ι * c) := by
  have he (x : P.Fˣ) :
      GeneralLinearGroup.det (scalarElement ι P.F x) = x ^ Fintype.card ι := by
    apply Units.ext
    change Matrix.det (Matrix.scalar ι x.val) = _
    rw [Matrix.scalar_apply,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ,
      Units.val_pow_eq_pow_val]
  rw [height,MonoidHom.comp_apply,he,map_pow,map_zpow,
    show indexOf d P.uniformizer = Multiplicative.ofAdd (1:ℤ) from congrArg Multiplicative.ofAdd d.uniformizer]
  apply Multiplicative.toAdd.injective
  simp [smul_eq_mul]

theorem scale_inj [Nonempty ι] (d : P.Valuation) :
    Function.Injective (fun c : ℤ ↦ height d ι (scalarElement ι P.F (P.uniformizer ^ c))) := by
  intro x y h
  simp only [height_scalar] at h
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr Fintype.card_pos.ne')
    (Multiplicative.ofAdd.injective h)

end BUFM.LLC
end

end


-- JFinite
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


variable {G K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field K]
    {J : Subgroup G} {w : G →* Multiplicative ℤ} {a : ℤ → G} {f : G → K}

theorem compact_height (ho : IsOpen (J : Set G)) (hj : J ≤ w.ker)
    {D : Set G} (hd : IsCompact D) (h : ∀ g, f g ≠ 0 → ∃ y ∈ D, ∃ c, g = y * a c)
    (ha : Function.Injective (fun c ↦ w (a c))) (hc : ∀ c g, Commute (a c) g) :
    (Function.support (fun x : w.ker ⧸ J.subgroupOf w.ker ↦ f x.out.val)).Finite := by
  let B := Function.support (fun x : w.ker ⧸ J.subgroupOf w.ker ↦ f x.out.val)
  choose y hy c he using fun x : B ↦ h x.val.out.val x.prop
  let t (x : B) : ↥((fun g : G ↦ (↑g : G ⧸ J)) '' D) :=
    ⟨(↑(y x) : G ⧸ J),y x,hy x,rfl⟩
  have hi : Function.Injective t := by
    intro x z hx
    apply Subtype.ext
    have hs : (y x)⁻¹ * (y z) ∈ J := QuotientGroup.eq.mp (congrArg Subtype.val hx)
    have heq : w (y x) = w (y z) := by
      have hh := MonoidHom.mem_ker.mp (hj hs)
      rw [map_mul,map_inv] at hh
      exact inv_mul_eq_one.mp hh
    have hh (x : B) : w (y x) * w (a (c x)) = 1 := by
      rw [← map_mul,← he]
      exact x.val.out.prop
    have hp : c x = c z := ha (mul_left_cancel
      ((hh x).trans (by rw [heq,hh])))
    have hh' : x.val.out⁻¹ * z.val.out ∈ J.subgroupOf w.ker := by
      change x.val.out.val⁻¹ * z.val.out.val ∈ J
      rw [he,he,hp,← (hc _ _).eq, ← (hc _ (y z)).eq,mul_inv_rev,mul_assoc,
        inv_mul_cancel_left]
      exact hs
    simpa only [QuotientGroup.out_eq'] using QuotientGroup.eq.mpr hh'
  haveI := (compact_cosets hd ho).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective t hi)


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {V : Type u} [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

variable [Nonempty ι]

theorem Vanish.support_small (hr : Vanish P r A C) (hA : Stable r A) (hC : Stable r C)
    (T : PanelTopology P) (d : P.Valuation) (J : Subgroup (GL ι P.F))
    (ho : letI := T.top; IsOpen (J : Set (GL ι P.F)))
    (hs : letI := T.top; letI := T.ring; LocallyFixed r)
    (hj : J ≤ (height d ι).ker)
    {ℓ : V →ₗ[K] K} (hℓ : DualFixed r J ℓ) (hz : ∀ y ∈ A, ℓ y = 0)
    {x : V} (hx : x ∈ C) :
    let H := (height d ι).ker
    let s := r.comp H.subtype
    (Function.support (Coef (J:=J.subgroupOf H) s ℓ x)).Finite ∧
    (Function.support (Back (J:=J.subgroupOf H) s ℓ x)).Finite := by
  letI := T.top
  letI := T.ring
  obtain ⟨D,hD,hd⟩ := hr.bounded_exp hA hC T d J ho hs hℓ hz hx
  refine ⟨compact_height (f:=fun g ↦ ℓ (r g x)) ho hj hD hd (scale_inj d)
    (fun _ ↦ scalar_commute _),?_⟩
  apply compact_height (f:=fun g ↦ ℓ (r g⁻¹ x)) ho hj (hD.image continuous_inv) _
    (scale_inj d) (fun _ ↦ scalar_commute _)
  intro g hg
  obtain ⟨y,hy,c,he⟩ := hd g⁻¹ hg
  refine ⟨_,⟨_,hy,rfl⟩,-c,?_⟩
  have hm : scalarElement ι P.F (P.uniformizer ^ (-c)) =
      (scalarElement ι P.F (P.uniformizer ^ c))⁻¹ := by
    rw [_root_.zpow_neg]
    apply Units.ext
    rfl
  rw [hm,← _root_.mul_inv_rev,(scalar_commute _ _).eq,← he,inv_inv]

end BUFM.LLC
end

end


-- JLifting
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


section
variable {K G V : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    {r : G →* End K V} {J : Subgroup G} {A C : Submodule K V}
    {v : V} {ℓ : V →ₗ[K] K}

theorem pairing_lifts (e : K ≃+* ℂ) (hA : Stable r A) (hC : Stable r C)
    (hv : Invariant r J v) (hl : DualFixed r J ℓ)
    (hx : v ∈ C) (hℓ : ℓ v ≠ 0) (hz : ∀ y ∈ A, ℓ y = 0)
    (hs : FiniteBack r J ℓ C) (ht : (Function.support (Coef (J:=J) r ℓ v)).Finite) :
    ∃ L : C →ₗ[K] V, (∀ x, L x ∈ C) ∧
      (∀ x : C, x.val ∈ A → L x = 0) ∧
      (∀ g x, r g (L x) = L ⟨r g x.val,hC g _ x.prop⟩) ∧ ∃ x, L x ∉ A := by
  let w : C := ⟨autocorr e r J ℓ v,autocorr_mem e ht hC hx⟩
  have hw : Invariant r J w.val := autocorr_fixed e ht hv hl
  have hc : ℓ w.val ≠ 0 := autocorr_nonzero e ht hv hℓ
  refine ⟨coeffMap hs w.val,?_,fun x hx ↦ coeffMap_ker hs hA hz x hx _,
    coeffMap_intertwine hs hC hw hl,w,?_⟩
  · intro x
    exact finsumSub C (weightedSupport (hs _ x.prop) _)
      (fun q ↦ C.smul_mem _ (hC _ _ w.prop))
  intro he
  have hsup : (Function.support (Coef (J:=J) r ℓ w.val)).Finite :=
    (hs _ w.prop).subset fun q hq he ↦ hq (by
      change ℓ (r q.out w.val) = 0
      change ℓ (r q.out⁻¹ w.val) = 0 at he
      have hh : ℓ (r q.out⁻¹ w.val) = bar e (ℓ (r q.out w.val)) := autocorr_symm e ht hv _
      rwa [hh,map_eq_zero_iff _ (bar e).injective] at he)
  have hm := hz _ he
  change ℓ (∑ᶠ q : G ⧸ J, Back r ℓ w.val q • r q.out w.val) = 0 at hm
  rw [linearSum ℓ (weightedSupport (hs _ w.prop) _)] at hm
  have hb (q : G ⧸ J) : Back r ℓ w.val q = bar e (Coef r ℓ w.val q) :=
    autocorr_symm e ht hv _
  simp only [hb,map_smul,smul_eq_mul] at hm
  exact positivePair e hsup (j:=(↑(1:G) : G ⧸ J)) (by rw [Coef,hw.atOne]; exact hc) hm
end


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

variable [Nonempty ι] [CharZero K]

theorem Vanish.lift (e : K ≃+* ℂ)
    (hr : Vanish P r A C) (hA : Stable r A) (hC : Stable r C) (hAC : A < C)
    (T : PanelTopology P) (d : P.Valuation)
    (hs : letI := T.top; letI := T.ring; LocallyFixed r) :
    ∃ L : C →ₗ[K] V, (∀ x, L x ∈ C) ∧
      (∀ x : C, x.val ∈ A → L x = 0) ∧
      (∀ g ∈ (height d ι).ker, ∀ x : C, r g (L x) = L ⟨r g x.val,hC g _ x.prop⟩) ∧
      ∃ x, L x ∉ A := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  obtain ⟨x,hx,h'⟩ := SetLike.exists_of_lt hAC
  obtain ⟨U,hU⟩ := hs.open_fix x
  let B := U.toSubgroup ⊓ P.hyp ι
  have hb : IsCompact (B : Set (GL ι P.F)) :=
    (T.compact_gl _).inter_left U.isClosed
  have ho : IsOpen (B : Set (GL ι P.F)) :=
    U.isOpen.inter (T.open_gl ι).isOpen_range
  have hf : Invariant r B x := fun g hg ↦ hU g hg.1
  obtain ⟨ℓ,hx',hz,hl⟩ := dual_separate (hs.compact _ hb) hA h' hf
  let H := (height d ι).ker
  let s := r.comp H.subtype
  have hj : B ≤ H := le_trans inf_le_right (height_hyp d)
  have hs' (v : V) (hv : v ∈ C) := hr.support_small hA hC T d B ho hs hj hl hz hv
  obtain ⟨L,hL,hz',hk,x',hx'⟩ := pairing_lifts (r:=s) (A:=A) (C:=C) (J:=B.subgroupOf H)
    e (fun g ↦ hA g.val) (fun g ↦ hC g.val)
    (fun g ↦ hf g.val) (fun g ↦ hl g.val) hx hx' hz
    (fun v hv ↦ (hs' v hv).2) (hs' x hx).1
  exact ⟨L,hL,hz',fun g hg ↦ hk ⟨g,hg⟩,x',hx'⟩

end BUFM.LLC
end

end


-- JExclusion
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


section
variable {K G V W : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {r : G →* End K V} {H J : Subgroup G}
    {A C : Submodule K V}

theorem delta_class_zero (hC : Stable r C) (hAC : A ≤ C)
    (h : C ≤ A ⊔ DeltaIn r H C) (f : C →ₗ[K] W)
    (hz : ∀ x : C, x.val ∈ A → f x = 0)
    (hf : ∀ g ∈ H, ∀ x : C, f ⟨r g x.val,hC g _ x.prop⟩ = f x)
    (x : C) : f x = 0 := by
  let U := (LinearMap.ker f).map C.subtype
  have ha : A ≤ U := fun a h ↦ ⟨⟨a,hAC h⟩,hz _ h,rfl⟩
  have hd : DeltaIn r H C ≤ U := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g,hg,y,hy,rfl⟩
    let a : C := ⟨r g y,hC g y hy⟩
    let b : C := ⟨y,hy⟩
    refine ⟨a-b,?_,rfl⟩
    change f (a-b) = 0
    rw [map_sub,show f a = f b from hf g hg b,sub_self]
  obtain ⟨y,hy,he⟩ := (sup_le ha hd) (h x.prop)
  rw [← show y = x from Subtype.ext he]
  exact hy

open Jacquet.Parabolic Jacquet.Factors

theorem induction_fixed [TopologicalSpace G] [IsTopologicalGroup G] (t : H →* End K W) :
    LocallyFixed (translate t) := by
  intro x
  filter_upwards [x.prop.2] with g hg
  exact Subtype.ext (funext hg)

end


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

variable [Nonempty ι] [CharZero K] {W : Type u} [AddCommGroup W] [Module K W]

theorem Vanish.exclusion (e : K ≃+* ℂ)
    (hr : Vanish P r A C) (hA : Stable r A) (hC : Stable r C) (hAC : A < C)
    (T : PanelTopology P) (d : P.Valuation)
    (hs : letI := T.top; letI := T.ring; LocallyFixed r)
    {S : Set ι} (hS : ProperSet S) (φ : V →ₗ[K] W)
    (hφ : ∀ g ∈ radical S P.F, ∀ x, φ (r g x) = φ x)
    (he : ∀ v, (∀ g, φ (r g v) = 0) → v = 0) : False := by
  letI := T.top
  letI := T.ring
  obtain ⟨L,_,hz,hk,x,hx⟩ := hr.lift e hA hC hAC T d hs
  have hu := (elliptic_radical T d S).restrict hs hAC.le (hr S hS)
  have hx' : L x = 0 := by
    apply he
    intro g
    let f := ((φ.comp (r g)).comp L).comp ((r g⁻¹).restrict (hC g⁻¹))
    let y : C := ⟨r g x,hC g _ x.prop⟩
    have hy : (r g⁻¹).restrict (hC g⁻¹) y = x := by
      apply Subtype.ext
      change r g⁻¹ (r g x) = x.val
      rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]
    have hzy (a : C) (ha : a.val ∈ A) : f a = 0 := by
      change φ (r g (L _)) = 0
      rw [hz _ (hA _ _ ha),map_zero,map_zero]
    have hv (u) (hu : u ∈ radical S P.F) (a : C) :
        f ⟨r u a.val,hC u _ a.prop⟩ = f a := by
      let b := (r g⁻¹).restrict (hC g⁻¹) a
      let k := g⁻¹*u*g
      have hj : k ∈ (height d ι).ker := by
        have hm := MonoidHom.mem_ker.mp (height_radical d S hu)
        unfold k
        rw [MonoidHom.mem_ker,map_mul,map_mul,hm,mul_one,map_inv,inv_mul_cancel]
      have hp : (r g⁻¹).restrict (hC g⁻¹) ⟨r u a.val,hC u _ a.prop⟩ =
          (⟨r k b.val,hC k _ b.prop⟩ : C) := by
        apply Subtype.ext
        change r g⁻¹ (r u a.val) = r (g⁻¹*u*g) (r g⁻¹ a.val)
        rw [← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,mul_inv_cancel_right]
      dsimp only [f,LinearMap.comp_apply]
      rw [hp,← hk k hj,← End.mul_apply,← map_mul,show g * k = u * g by unfold k; group,
        map_mul,End.mul_apply,hφ u hu]
    have hq := delta_class_zero hC hAC.le hu f hzy hv y
    dsimp only [f,LinearMap.comp_apply] at hq
    rwa [hy] at hq
  exact hx (hx'.symm ▸ A.zero_mem)

open Jacquet.Parabolic

theorem induced_jacquet (e : K ≃+* ℂ) (T : PanelTopology P) (d : P.Valuation)
    {H : Subgroup (GL ι P.F)} (t : H →* End K W)
    {S : Set ι} (hS : ProperSet S) (hh : radical S P.F ≤ H)
    (ht : ∀ g (h : g ∈ radical S P.F), ∀ x, t ⟨g,hh h⟩ x = x) :
    letI := T.top
    letI := T.ring
    ∀ A C : Submodule K (smoothVectors t), Stable (translate t) A →
      Stable (translate t) C → A < C → ∃ S : Set ι, ProperCut S ∧
      ¬ C ≤ A ⊔ Delta (translate t) (radical S P.F) := by
  letI := T.top
  letI := T.ring
  intro A C hA hC hAC
  by_contra! h
  let φ : smoothVectors t →ₗ[K] W := (LinearMap.proj 1).comp (smoothVectors t).subtype
  apply (Vanish.of_standard (P:=P) hA hC h).exclusion e hA hC hAC T d (induction_fixed _) hS φ
  · intro g hg x
    change x.val (1*g) = x.val 1
    rw [one_mul,eval_rule x ⟨g,hh hg⟩,ht g hg]
  intro x hx
  apply Subtype.ext
  funext g
  have he : x.val (1*g) = 0 := hx g
  rw [one_mul] at he
  exact he

#print axioms induced_jacquet

end BUFM.LLC
end

end
