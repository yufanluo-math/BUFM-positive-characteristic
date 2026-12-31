import CoreBatch18126
import CoreBatch10248


-- BrRamRoot
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

open RootAction.Radical

def base (x : Kˣ) : Scalars K := Additive.ofMul (IntegralBoundary.scalar x)
lemma base_val (x : Kˣ) :
    valSc (base x) = algebraMap K (AlgebraicClosure K) (x:K) := rfl
lemma base_mul (x y : Kˣ) : base (x*y) = base x + base y := by
  apply sc_injective
  rw [valSc_add,base_val,base_val,base_val,Units.val_mul,map_mul]
lemma base_one : base (1 : Kˣ) = 0 := by
  simpa using (base_mul (1:Kˣ) 1).symm
lemma base_div (x y : Kˣ) : base (x/y) = base x - base y :=
  eq_sub_iff_add_eq.mpr (by rw [← base_mul,div_mul_cancel])
lemma base_zpow (x : Kˣ) (k : ℤ) : base (x^k) = k • base x := by
  let f : Kˣ →* Multiplicative (Scalars K) :=
    MonoidHom.mk' (fun y ↦ Multiplicative.ofAdd (base y)) (fun y z ↦ congrArg _ (base_mul y z))
  exact congrArg Multiplicative.toAdd (map_zpow f x k)
lemma base_pow (x : Kˣ) (k : ℕ) : base (x^k) = k • base x := by
  simpa using base_zpow x k
lemma base_sc (g : GK K) (x : Kˣ) : Sc K g (base x) = base x :=
  sc_injective (g.commutes (x:K))

lemma val_n (n : ℕ) (x : Scalars K) : valSc (n • x) = valSc x ^ n := by
  induction n with
  | zero => rw [zero_smul,pow_zero]; rfl
  | succ n ih => rw [succ_nsmul,valSc_add,ih,pow_succ]
lemma val_z (k : ℤ) (x : Scalars K) : valSc (k • x) = valSc x ^ k := by
  cases k with
  | ofNat n => simpa using val_n n x
  | negSucc n =>
    rw [Int.negSucc_eq,neg_smul,zpow_neg,← Nat.cast_succ,natCast_zsmul,zpow_natCast,← val_n]
    exact Units.val_inv_eq_inv_val _

def fixed (H : Subgroup (GK K)) : AddSubgroup (Scalars K) where
  carrier := {x | ∀ g ∈ H, Sc K g x = x}
  add_mem' := by intro a b ha hb g hg; rw [map_add,ha g hg,hb g hg]
  zero_mem' := fun g _ ↦ map_zero _
  neg_mem' := by intro a ha g hg; rw [map_neg,ha g hg]

def roots (n : ℕ) (H : Subgroup (GK K)) : AddSubgroup (Scalars K) :=
  (fixed H).map (nsmulAddMonoidHom (α:=Scalars K) n)

variable {H : Subgroup (GK K)} {a x y : Scalars K}
lemma rooted : a ∈ roots n H ↔ ∃ x ∈ fixed H, n • x = a := Iff.rfl
lemma roots_mono {H' : Subgroup (GK K)} (hh : H' ≤ H) : roots n H ≤ roots n H' := by
  rintro a ⟨x,hx,rfl⟩
  exact ⟨x,fun g hg ↦ hx g (hh hg),rfl⟩
lemma roots_le : roots n H ≤ fixed H := by
  rintro a ⟨x,hx,rfl⟩
  exact (fixed H).nsmul_mem hx n

lemma divisible (hn : n ≠ 0) (a : Scalars K) : ∃ x, n • x = a := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (valSc a) (Nat.pos_of_ne_zero hn)
  have hx' : x ≠ 0 := by
    intro h
    rw [h,zero_pow hn] at hx
    exact (Units.ne_zero a.toMul) hx.symm
  exact ⟨Additive.ofMul (Units.mk0 _ hx'),sc_injective ((val_n n _).trans hx)⟩

lemma pow_away (hw : Above w v) (hv : (p : OK K) ∉ v.val) (b : ℕ) :
    ((p^b:ℕ) : AInt K) ∉ w := by
  rw [Nat.cast_pow]
  intro h
  apply hv
  apply (hw.2 _).mpr
  refine ⟨p,hw.1.mem_of_pow_mem b h,?_⟩
  simp

lemma int_unity (hn : n ≠ 0) (hx : n • x = 0) :
    ∃ y : AInt K, y^n = 1 ∧ y.val = valSc x := by
  have h : valSc x ^ n = 1 := (val_n n x).symm.trans (congrArg valSc hx)
  have h' : IsIntegral ℤ (valSc x) :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (by rw [h];exact isIntegral_one)
  exact ⟨⟨_,h'⟩,Subtype.ext h,rfl⟩

lemma fix_unity (hw : Above w v) (hn : n ≠ 0) (hu : (n : AInt K) ∉ w) (hx : n • x = 0) :
    x ∈ fixed (Primes.inertia w) := by
  obtain ⟨y,hy,he⟩ := int_unity hn hx
  intro g hg
  apply sc_injective
  change actOn g (valSc x) = valSc x
  rw [← he]
  exact congrArg Subtype.val (fixes_unity hw.1 ⟨g,hg⟩ hu (Nat.pos_of_ne_zero hn) hy)

lemma fixed_of_root (hw : Above w v) (hn : n ≠ 0) (hu : (n : AInt K) ∉ w)
    (hx : n • x ∈ roots n (Primes.inertia w)) : x ∈ fixed (Primes.inertia w) := by
  obtain ⟨y,hy,e⟩ := rooted.mp hx
  have h := fix_unity hw hn hu (x:=x-y) (by rw [nsmul_sub,e,sub_self])
  simpa using (fixed (Primes.inertia w)).add_mem h hy

end KRam

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrRamLocal
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

open IsLocalRing

lemma prime_unit (hv : (p : OK K) ∉ v.val) (b : ℕ) : IsUnit ((p^b:ℕ) : O v) := by
  rw [Nat.cast_pow]
  apply IsUnit.pow
  by_contra h
  apply hv
  have he := PlaceRing.Split.incl_mem v 1 p
  rw [pow_one,pow_one,map_natCast] at he
  exact he.mp h

lemma zero_order (hw : Above w v) (hv : (p : OK K) ∉ v.val)
    {x : Kˣ} (hx : ord v x = 0) : base x ∈ roots (p^b) (Primes.inertia w) := by
  obtain ⟨u,hu⟩ := (localPart_zero _ _).mp hx
  rw [Fundamental.local_principal] at hu
  obtain ⟨C⟩ := AlgebraicUnits.chart_exists hw
  have hn : 0 < p^b := pow_pos (Fact.out : p.Prime).pos _
  let z := Radical.root hn x
  refine ⟨Additive.ofMul (Units.mk0 z.z z.nz),?_,?_⟩
  · intro g hg
    obtain ⟨σ,hσ⟩ := (C.onto hw).surjective ⟨g,inertia_le _ hg⟩
    have hs := (C.inertia_iff hw σ).mpr (by rw [hσ]; exact hg)
    have he := congrArg Units.val (Radical.local_action hn C z (prime_unit hv b)
      ⟨u,congrArg Units.val hu⟩ σ hs)
    have hρ : C.ρ σ = g := congrArg Subtype.val hσ
    rw [hρ] at he
    exact sc_injective ((div_eq_one_iff_eq z.nz).mp he)
  · exact sc_injective ((val_n _ _).trans z.eq)

lemma parameter_exists (v : Place K) :
    ∃ t : OK K, t ∈ v.val ∧ t ∉ v.val ^ 2 := by
  haveI : IsDedekindDomain (OK K) := inferInstanceAs (IsDedekindDomain (𝓞 K))
  simpa using Ideal.exists_mem_pow_not_mem_pow_succ v.val v.property.2
    v.property.1.ne_top 1

def par (v : Place K) := (parameter_exists v).choose
lemma par_in (v : Place K) : par v ∈ v.val := (parameter_exists v).choose_spec.1
lemma par_out (v : Place K) : par v ∉ v.val^2 := (parameter_exists v).choose_spec.2
lemma par_nz (v : Place K) : par v ≠ 0 := fun e ↦ par_out v (e ▸ (v.val^2).zero_mem)
def unif (v : Place K) : Kˣ := Units.mk0 (par v).val (fun e ↦ par_nz v (Subtype.ext e))

lemma par_order (v : Place K) : ord v (unif v) = 1 := by
  have h := PlaceRing.Split.incl_mem v 1 (par v)
  rw [pow_one,pow_one,(π_irreducible v).maximalIdeal_eq,Ideal.mem_span_singleton] at h
  obtain ⟨u,hu⟩ := h.mpr (par_in v)
  have hunit : IsUnit u := by
    by_contra e
    apply par_out v
    rw [← PlaceRing.Split.incl_mem,hu,pow_two]
    refine Ideal.mul_mem_mul ?_ e
    rw [(π_irreducible v).maximalIdeal_eq,Ideal.mem_span_singleton]
  have ht : localization v (unif v) =
      (panel v).uniformizer * (show Locals v from unitsInto (O v) hunit.unit) := by
    apply Units.ext
    change atField v (algebraMap (OK K) K (par v)) = into (O v) (π v) * into (O v) u
    rw [atField_int,hu,map_mul]
  rw [← lv_localization,ht,lv,map_mul,toAdd_mul]
  change lv v _ + lv v (unitsInto (O v) hunit.unit) = _
  rw [lv_pi,lv_unit,add_zero]

end KRam

end BUFM.PositiveBG.GlobalBrauer
end

end


-- BrRamGenerator
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

theorem prime_below (hv : (p : OK K) ∉ v.val) : Primes.below v ≠ p := by
  intro h
  apply hv
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast,← h]
  exact ringChar.Nat.cast_ringChar

theorem tame_control (hw : Above w v) (hv : (p : OK K) ∉ v.val) :
    ∃ τ : Primes.inertia w, ∀ {M : Type u} [AddCommGroup M] (b : ℕ)
    (f : Primes.inertia w → M), (∀ x, p^b • f x = 0) → IsLocallyConstant f →
    (∀ x y, f (x*y) = f x + f y) → ∀ x, ∃ k : ℤ, k • f τ = f x := by
  obtain ⟨a,ha⟩ := IntegralLevels.frobenius v w hw
  obtain ⟨T⟩ := Published.deriveTame.localTame.quotients K p Fact.out ⟨v,w,a,ha⟩
    (prime_below hv)
  let τ : Primes.inertia w := ⟨T.τ.val,T.inert⟩
  let i := Subgroup.inclusion (inertia_le w)
  let j : T.β.ker →* Primes.inertia w :=
    MonoidHom.mk' (fun x ↦ ⟨x.val.val,T.inertia _ x.property⟩) (fun _ _ ↦ rfl)
  have cj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine ⟨τ,?_⟩
  intro M _ b f he hf hm x
  let f' : Primes.inertia w → Signed.Slice.tors (p^b) M := fun x ↦ ⟨_,he x⟩
  have hf' : IsLocallyConstant f' := IsLocallyConstant.desc _ Subtype.val hf Subtype.val_injective
  have hk (g : T.β.ker) : f (j g) = 0 := congrArg Subtype.val (T.ker.vanish (b:=b)
    (fun x : Signed.Slice.tors (p^b) M ↦ Subtype.ext x.property) (hf'.comp_continuous cj)
      (fun u v ↦ Subtype.ext (hm (j u) (j v))) g)
  let C := {y | f y ∈ AddSubgroup.zmultiples (f τ)}
  haveI : T2Space (GK K) := inferInstanceAs (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  haveI := compact_inertia w
  have hc : IsClosed C := isOpen_compl_iff.mp (hf (↑(AddSubgroup.zmultiples (f τ)) : Set M)ᶜ)
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hd : IsClosed (i '' C) := (hc.isCompact.image hi).isClosed
  let F : Primes.inertia w →* Multiplicative M :=
    MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (f g)) (fun u v ↦ congrArg _ (hm u v))
  have hs : T.β ⁻¹' (Subgroup.zpowers (T.β T.τ) : Set T.H) ⊆ i '' C := by
    intro y hy
    obtain ⟨k,hk'⟩ := Subgroup.mem_zpowers_iff.mp
      (show T.β y ∈ Subgroup.zpowers (T.β T.τ) from hy)
    let g : T.β.ker := ⟨y * (T.τ^k)⁻¹,by
      rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,hk',mul_inv_cancel]⟩
    refine ⟨j g * τ^k,?_,?_⟩
    · apply AddSubgroup.mem_zmultiples_iff.mpr
      refine ⟨k,?_⟩
      rw [hm,hk,zero_add]
      exact congrArg Multiplicative.toAdd (map_zpow F τ k).symm
    · change y * (T.τ^k)⁻¹ * T.τ^k = y
      group
  obtain ⟨y,hy,h⟩ := closure_minimal hs hd
    ((GlobalSymbol.open_image _ T.onto).preimage_closure_subset_closure_preimage
      (s:=(Subgroup.zpowers (T.β T.τ) : Set T.H)) (a:=i x) (T.generated (i x) x.property))
  have e : y = x := Subgroup.inclusion_injective _ h
  exact AddSubgroup.mem_zmultiples_iff.mp (e ▸ hy : x ∈ C)

end KRam

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrRamValue
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {a x y : Scalars K}
open RootAction.Radical

lemma primepow_ne (p b : ℕ) [Fact p.Prime] : p^b ≠ 0 :=
  pow_ne_zero _ (Fact.out : p.Prime).ne_zero

lemma mixed (n : ℕ) (k : ℤ) (x : Scalars K) : n • k • x = k • n • x :=
  map_zsmul (nsmulAddMonoidHom n) k x

lemma realizes (hw : Above w v) (hv : (p : OK K) ∉ v.val) (b : ℕ) :
    ∃ y : Scalars K, p^b • y = base (unif v) ∧
      ∀ x : Scalars K, p^b • x = 0 → ∃ g : Primes.inertia w, Sc K g.val y - y = x := by
  haveI : NeZero (p^b) := ⟨primepow_ne p b⟩
  obtain ⟨r,hr⟩ := root_int (m:=p^b) (par v)
  have he : r.val ^ (p^b) = valSc (base (unif v)) := congrArg Subtype.val hr
  have hn : r.val ≠ 0 := by
    intro h
    rw [h,zero_pow (primepow_ne p b)] at he
    exact (Units.ne_zero (base (unif v)).toMul) he.symm
  let y := Additive.ofMul (Units.mk0 _ hn)
  refine ⟨y,sc_injective ((val_n _ _).trans he),?_⟩
  intro z hz
  obtain ⟨c,hc,hz'⟩ := int_unity (primepow_ne p b) hz
  obtain ⟨g,hg⟩ := RootAction.Radical.onto hw.1 (pow_away hw hv b) (par_nz v) hw
    (par_in v) (par_out v) hr (rootsOfUnity.mkOfPowEq c hc)
  refine ⟨g,sub_eq_iff_eq_add'.mpr ?_⟩
  apply sc_injective
  rw [valSc_add,← hz']
  have h := factor_at hw.1 (pow_away hw hv b) (par_nz v) hr g
  rw [hg] at h
  exact congrArg Subtype.val h

def difference (w : RootIdeal K) (a : Scalars K) (g : Primes.inertia w) :=
  Sc K g.val a - a

lemma moves (hw : Above w v) (hv : (p : OK K) ∉ v.val)
    (hx : p^b • x ∈ fixed (Primes.inertia w)) :
    (∀ g, p^b • difference w x g = 0) ∧ IsLocallyConstant (difference w x) ∧
    ∀ g h, difference w x (g*h) = difference w x g + difference w x h := by
  have he (g : Primes.inertia w) : p^b • difference w x g = 0 := by
    rw [difference,nsmul_sub,← map_nsmul,hx g.val g.property,sub_self]
  refine ⟨he,((smoothSc x).comp_continuous continuous_subtype_val).sub
    (IsLocallyConstant.const x),?_⟩
  intro g h
  have hh := fix_unity hw (primepow_ne p b) (pow_away hw hv b) (he h) g.val g.property
  unfold difference at *
  rw [map_sub] at hh
  change Sc K (g.val*h.val) x - x = _
  rw [map_mul,← hh]
  change Sc K g.val (Sc K h.val x) - x = _
  abel

lemma tame_exists (hw : Above w v) (hv : (p : OK K) ∉ v.val)
    (ha : a ∈ fixed (Primes.inertia w)) (b : ℕ) :
    ∃ k : ℤ, a - k • base (unif v) ∈ roots (p^b) (Primes.inertia w) := by
  obtain ⟨x,hx⟩ := divisible (primepow_ne p b) a
  obtain ⟨y,hy,h⟩ := realizes hw hv b
  obtain ⟨τ,hτ⟩ := tame_control hw hv
  obtain ⟨hx₁,hx₂,hx₃⟩ := moves hw hv (x:=x) (b:=b) (by rwa [hx])
  obtain ⟨hy₁,hy₂,hy₃⟩ := moves hw hv (x:=y) (b:=b) (by rw [hy];exact fun g _ ↦ base_sc g _)
  obtain ⟨g,hg⟩ := h _ (hx₁ τ)
  obtain ⟨k,hk⟩ := hτ b _ hy₁ hy₂ hy₃ g
  have hk' : k • difference w y τ = difference w x τ := hk.trans hg
  refine ⟨k,x-k • y,?_,?_⟩
  · have hf := moves hw hv (b:=b) (x:=x-k • y) (by
      rw [nsmul_sub,mixed (p^b) k,hx,hy]
      exact (fixed _).sub_mem ha ((fixed _).zsmul_mem (fun g _ ↦ base_sc g _) k))
    intro g hg
    obtain ⟨i,hi⟩ := hτ b _ hf.1 hf.2.1 hf.2.2 ⟨g,hg⟩
    have h₀ : difference w (x - k • y) τ = 0 := by
      unfold difference at *
      rw [map_sub,map_zsmul]
      rw [zsmul_sub] at hk'
      rw [← sub_eq_zero] at hk'
      exact Eq.trans (by abel) (neg_eq_zero.mpr hk')
    rw [h₀,smul_zero] at hi
    exact sub_eq_zero.mp hi.symm
  change p^b • (x-k • y) = _
  rw [nsmul_sub,mixed (p^b) k,hx,hy]

lemma uniformizer_test (hw : Above w v) (hv : (p : OK K) ∉ v.val) (k : ℤ) :
    k • base (unif v) ∈ roots (p^b) (Primes.inertia w) ↔ ((p^b:ℕ):ℤ) ∣ k := by
  constructor
  · intro h
    obtain ⟨y,hy,hs⟩ := realizes hw hv b
    have h₁ : k • y ∈ fixed (Primes.inertia w) :=
      fixed_of_root hw (primepow_ne p b) (pow_away hw hv b) (by rw [mixed,hy];exact h)
    haveI : NeZero (p^b) := ⟨primepow_ne p b⟩
    obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p^b)
    let x : Scalars K := Additive.ofMul (hζ.isUnit (Nat.pos_of_ne_zero (primepow_ne p b))).unit
    have hx : p^b • x = 0 := sc_injective ((val_n _ _).trans hζ.pow_eq_one)
    obtain ⟨g,hg⟩ := hs x hx
    have hk : k • x = 0 := by rw [← hg,zsmul_sub,← map_zsmul,h₁ g.val g.property,sub_self]
    exact (hζ.zpow_eq_one_iff_dvd k).mp ((val_z k x).symm.trans (congrArg valSc hk))
  · rintro ⟨j,rfl⟩
    rw [mul_zsmul,natCast_zsmul]
    exact ⟨_,(fixed _).zsmul_mem (fun g _ ↦ base_sc g _) j,rfl⟩

lemma order_test (hw : Above w v) (hv : (p : OK K) ∉ v.val) (x : Kˣ) :
    base x ∈ roots (p^b) (Primes.inertia w) ↔ ((p^b:ℕ):ℤ) ∣ ord v x := by
  have he := zero_order (b:=b) hw hv (x:=x / unif v ^ ord v x)
    (by rw [ord_div,ord_zpow,par_order,mul_one,sub_self])
  rw [base_div,base_zpow] at he
  rw [← uniformizer_test hw hv]
  constructor
  · intro h
    simpa using (roots _ _).sub_mem h he
  · intro h
    simpa using (roots _ _).add_mem he h

end KRam

end BUFM.PositiveBG.GlobalBrauer
end

end


-- BrRamAway
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {G : Type u} [Group G] [TopologicalSpace G] {S : Set (Place K)}
    {π : GK K →* G} {a x y : Scalars K} {H J : Subgroup (GK K)}

lemma sc_one (x : Scalars K) : Sc K 1 x = x := by rw [map_one];rfl

lemma conjugate_fixed (s : GK K) (hs : ∀ g ∈ J, s⁻¹ * g * s ∈ H)
    (hx : x ∈ fixed H) : Sc K s x ∈ fixed J := by
  intro g hg
  rw [← act_mul,← show s * (s⁻¹ * g * s) = g * s by group,act_mul,hx _ (hs g hg)]

lemma conjugate_root (s : GK K) (hs : ∀ g ∈ J, s⁻¹ * g * s ∈ H)
    (hx : x ∈ roots n H) : Sc K s x ∈ roots n J := by
  obtain ⟨t,ht,rfl⟩ := rooted.mp hx
  exact rooted.mpr ⟨_,conjugate_fixed s hs ht,(map_nsmul _ _ _).symm⟩

lemma normal_fixed [H.Normal] (s : GK K) (hx : x ∈ fixed H) : Sc K s x ∈ fixed H :=
  conjugate_fixed s (fun g hg ↦ by
    simpa only [inv_inv] using Subgroup.Normal.conj_mem (H:=H) inferInstance g hg s⁻¹) hx

lemma normal_root [H.Normal] (s : GK K) (hx : x ∈ roots n H) : Sc K s x ∈ roots n H :=
  conjugate_root s (fun g hg ↦ by
    simpa only [inv_inv] using Subgroup.Normal.conj_mem (H:=H) inferInstance g hg s⁻¹) hx

lemma base_fixed (H : Subgroup (GK K)) (a : Kˣ) : base a ∈ fixed H := fun g _ ↦ base_sc g a

lemma move_above (hw : Above w v) (s : GK K) :
    ∃ l : RootIdeal K, Above l v ∧ ∀ g ∈ Primes.inertia w,
      s⁻¹ * g * s ∈ Primes.inertia l := by
  let α := (RootAction.Radical.absAct K).act s
  let l := w.comap α
  haveI := hw.1
  refine ⟨l,⟨Ideal.comap_isPrime _ _,?_⟩,fun g hg ↦ move_inertia (fun _ ↦ Iff.rfl) hg⟩
  intro a
  have h (x : AInt K) (hx : x.val = algebraMap K (AlgebraicClosure K) a.val) : α x = x := by
    apply Subtype.ext
    change actOn s x.val = x.val
    rw [hx,AlgEquiv.commutes]
  rw [hw.2]
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨x,show α x ∈ w by rwa [h x he],he⟩
  · rintro ⟨x,hx,he⟩
    change α x ∈ w at hx
    exact ⟨x,by rwa [h x he] at hx,he⟩

lemma ram_le (q : Restricted S π) (hv : v ∉ S) (hw : Above w v) :
    Primes.inertia w ≤ π.ker := fun g hg ↦ q.unramified hv w hw g hg

lemma fixed_iff (q : Restricted S π) :
    x ∈ fixed π.ker ↔ ∀ v ∉ S, ∀ w : RootIdeal K, Above w v → x ∈ fixed (Primes.inertia w) := by
  refine ⟨fun h v hv w hw g hg ↦ h g (ram_le q hv hw hg),?_⟩
  intro h
  let B : Subgroup (GK K) := {
    carrier := {g | Sc K g x = x}
    one_mem' := sc_one x
    mul_mem' := by
      intro g k hg hk
      exact (act_mul _ g k x).trans ((congrArg (Sc K g) hk).trans hg)
    inv_mem' := by
      intro g hg
      exact (congrArg (Sc K g⁻¹) hg).symm.trans (by rw [← act_mul,inv_mul_cancel,sc_one]) }
  have hc : IsClosed (B : Set (GK K)) := (smoothSc x).isClosed_fiber x
  suffices π.ker ≤ B.normalCore from fun g hg ↦ B.normalCore_le (this hg)
  rw [q.kernel]
  apply (rel_le (B.normalCore_isClosed hc)).mpr
  rintro g ⟨v,hv,w,hw,hg⟩ s
  obtain ⟨l,hl,he⟩ := move_above hw s⁻¹
  exact h v hv l hl _ (by simpa only [inv_inv] using he g hg)

lemma roots_iff (q : Restricted S π) (hs : ContainsP S p) :
    x ∈ roots (p^b) π.ker ↔
      ∀ v ∉ S, ∀ w : RootIdeal K, Above w v → x ∈ roots (p^b) (Primes.inertia w) := by
  refine ⟨fun h v hv w hw ↦ roots_mono (ram_le q hv hw) h,?_⟩
  intro h
  obtain ⟨y,hy⟩ := divisible (primepow_ne p b) x
  refine rooted.mpr ⟨y,(fixed_iff q).mpr ?_,hy⟩
  intro v hv w hw
  exact fixed_of_root hw (primepow_ne p b) (pow_away hw (mt (hs v) hv) b)
    (hy.symm ▸ h v hv w hw)

lemma late (x : Scalars K) (hn : n ≠ 0) :
    ∀ᶠ v : Place K in cofinite, ∀ w, Above w v → x ∈ roots n (Primes.inertia w) := by
  haveI := compact_galois (K:=K)
  haveI : TotallyDisconnectedSpace (GK K) := inferInstanceAs
    (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨y,hy⟩ := divisible hn x
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one
    ((smoothSc y).isOpen_fiber y) (sc_one y)
  obtain ⟨T,hT,h⟩ := InertialSupport.support N
  have hout : ∀ᶠ v in cofinite, v ∉ T := eventually_cofinite.mpr (by simpa using hT)
  filter_upwards [hout] with v hv w hw
  exact rooted.mpr ⟨y,fun g hg ↦ hN (h v hv w hw _ hg),hy⟩

theorem base_test (q : Restricted S π) (hs : ContainsP S p) (x : Kˣ) :
    base x ∈ roots (p^b) π.ker ↔ ∀ v ∉ S, ((p^b:ℕ):ℤ) ∣ ord v x := by
  rw [roots_iff q hs]
  constructor
  · intro h v hv
    obtain ⟨w,hw⟩ := prime_above v
    exact (order_test hw (mt (hs v) hv) x).mp (h v hv w hw)
  · intro h v hv w hw
    exact (order_test hw (mt (hs v) hv) x).mpr (h v hv)

end KRam

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrRamDiv
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {G : Type u} [Group G] [TopologicalSpace G] {S : Set (Place K)}
    {π : GK K →* G} {a x y : Scalars K} {H J : Subgroup (GK K)}

abbrev Away (S : Set (Place K)) := {v : Place K // v ∉ S}
abbrev Div (S : Set (Place K)) := Away S →₀ ℤ

lemma finite_ord (S : Set (Place K)) (a : Kˣ) :
    (Function.support (fun v : Away S ↦ ord v.val a)).Finite :=
  (IdeleOrder.support (diagonal K a)).preimage
    (f:=fun v : Away S ↦ v.val) Subtype.val_injective.injOn

def principal (S : Set (Place K)) : Additive Kˣ →+ Div S :=
  AddMonoidHom.mk' (fun a ↦ Finsupp.ofSupportFinite _ (finite_ord S a.toMul))
    (fun x y ↦ Finsupp.ext fun v ↦ by
      rw [Finsupp.add_apply,Finsupp.ofSupportFinite_coe,Finsupp.ofSupportFinite_coe,
        Finsupp.ofSupportFinite_coe]
      exact ord_mul v.val x.toMul y.toMul)

lemma principal_apply (S : Set (Place K)) (a : Additive Kˣ) (v : Away S) :
    principal S a v = ord v.val a.toMul :=
  congrFun Finsupp.ofSupportFinite_coe v

abbrev ClassS (S : Set (Place K)) := Div S ⧸ (principal S).range

def Labels (n : ℕ) (a : Scalars K) (D : Div S) : Prop :=
  ∀ v : Away S, ∀ w, Above w v.val →
    a - D v • base (unif v.val) ∈ roots n (Primes.inertia w)

variable {D E : Div S}

lemma Labels.add (h : Labels n a D) (h' : Labels n x E) : Labels n (a+x) (D+E) := by
  intro v w hw
  rw [Finsupp.add_apply,add_zsmul,add_sub_add_comm]
  exact (roots _ _).add_mem (h v w hw) (h' v w hw)

lemma Labels.sub (h : Labels n a D) (h' : Labels n x E) : Labels n (a-x) (D-E) := by
  intro v w hw
  rw [Finsupp.sub_apply,sub_zsmul,← sub_eq_add_neg,sub_sub_sub_comm]
  exact (roots _ _).sub_mem (h v w hw) (h' v w hw)

lemma Labels.scale (h : Labels n a D) (k : ℤ) : Labels n (k • a) (k • D) := by
  intro v w hw
  rw [Finsupp.smul_apply,zsmul_eq_mul,Int.cast_id,mul_zsmul,← zsmul_sub]
  exact (roots _ _).zsmul_mem (h v w hw) k

lemma Labels.principal (S : Set (Place K)) (hs : ContainsP S p) (a : Kˣ) :
    Labels (p^b) (base a) (principal S (Additive.ofMul a)) := by
  intro v w hw
  rw [principal_apply,← base_zpow,← base_div]
  apply zero_order hw (mt (hs v.val) v.prop)
  rw [ord_div,ord_zpow,par_order,mul_one]
  exact sub_self _

lemma Labels.congr (hs : ContainsP S p) (h : Labels (p^b) a D) (h' : Labels (p^b) a E)
    (v : Away S) : ((p^b:ℕ):ℤ) ∣ D v - E v := by
  obtain ⟨w,hw⟩ := prime_above v.val
  have he := h'.sub h v w hw
  rw [sub_self,zero_sub,← neg_zsmul,Finsupp.sub_apply,neg_sub] at he
  exact (uniformizer_test hw (mt (hs v.val) v.prop) _).mp he

end KRam

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrRamFrom
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {G : Type u} [Group G] [TopologicalSpace G] {S : Set (Place K)}
    {π : GK K →* G} {a x y : Scalars K} {H J : Subgroup (GK K)}

variable {D E : Div S}

lemma all_above {t : Place K} {l : RootIdeal K}
    (q : Restricted S π) (ht : t ∉ S)
    (h : ∀ g : GK K, Sc K g a - a ∈ roots n π.ker)
    (hw : Above w t) (hl : Above l t)
    {k : ℤ} (hk : a - k • base (unif t) ∈ roots n (Primes.inertia w)) :
    a - k • base (unif t) ∈ roots n (Primes.inertia l) := by
  obtain ⟨s,hs⟩ := IntegralLevels.transitive t w l hw hl
  have he : Sc K s (a - k • base (unif t)) ∈ roots n (Primes.inertia l) :=
    conjugate_root s (fun _ hg ↦ move_inertia hs hg) hk
  rw [map_sub,map_zsmul,base_sc] at he
  have hx := (roots n (Primes.inertia l)).sub_mem he
    (roots_mono (ram_le q ht hl) (h s))
  rwa [sub_sub_sub_cancel_left] at hx

lemma from_action (q : Restricted S π) (hs : ContainsP S p)
    (ha : a ∈ fixed π.ker)
    (h : ∀ g : GK K, Sc K g a - a ∈ roots (p^b) π.ker) :
    ∃ D : Div S, Labels (p^b) a D := by
  let P (v : Place K) (k : ℤ) := ∀ w, Above w v →
    a - k • base (unif v) ∈ roots (p^b) (Primes.inertia w)
  have h₁ (v : Away S) : ∃ k, P v.val k ∧ (P v.val 0 → k = 0) := by
    by_cases he : P v.val 0
    · exact ⟨0,he,fun _ ↦ rfl⟩
    obtain ⟨w,hw⟩ := prime_above v.val
    obtain ⟨k,hk⟩ := tame_exists hw (mt (hs v.val) v.prop)
      ((fixed_iff q).mp ha v.val v.prop w hw) b
    exact ⟨k,fun l hl ↦ all_above q v.prop h hw hl hk,fun hh ↦ (he hh).elim⟩
  choose k hk hz using h₁
  have h₂ : ∀ᶠ v in cofinite, P v 0 := by
    filter_upwards [late a (primepow_ne p b)] with v hv w hw
    simpa using hv w hw
  have hf : (Function.support k).Finite := by
    apply ((eventually_cofinite.mp h₂).preimage
      (f:=fun v : Away S ↦ v.val) Subtype.val_injective.injOn).subset
    exact fun v hv e ↦ hv (hz v e)
  refine ⟨Finsupp.ofSupportFinite k hf,?_⟩
  rw [Labels,Finsupp.ofSupportFinite_coe]
  exact hk

end KRam

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrRamLift
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {G : Type u} [Group G] [TopologicalSpace G] {S : Set (Place K)}
    {π : GK K →* G} {a x y : Scalars K} {H J : Subgroup (GK K)}

variable {D E : Div S}

lemma Labels.invariant (q : Restricted S π) (h : Labels n a D) :
    a ∈ fixed π.ker := by
  apply (fixed_iff q).mpr
  intro v hv w hw
  have hx := roots_le (h ⟨v,hv⟩ w hw)
  simpa using (fixed (Primes.inertia w)).add_mem hx
    ((fixed _).zsmul_mem (base_fixed _ (unif v)) (D ⟨v,hv⟩))

lemma Labels.transport (h : Labels n a D) (s : GK K) : Labels n (Sc K s a) D := by
  intro v w hw
  obtain ⟨l,hl,he⟩ := move_above hw s
  have hv := conjugate_root s he (h v l hl)
  rwa [map_sub,map_zsmul,base_sc] at hv

lemma Labels.same (q : Restricted S π) (hs : ContainsP S p)
    (h : Labels (p^b) a D) (h' : Labels (p^b) x D) : a - x ∈ roots (p^b) π.ker := by
  apply (roots_iff q hs).mpr
  intro v hv w hw
  simpa using h.sub h' ⟨v,hv⟩ w hw

lemma Labels.correction (q : Restricted S π) (hs : ContainsP S p)
    (h : Labels (p^b) a D) (g : GK K) : Sc K g a - a ∈ roots (p^b) π.ker :=
  Labels.same q hs (h.transport g) h

lemma Labels.change (q : Restricted S π) (h : Labels n a D) (hx : x ∈ roots n π.ker) :
    Labels n (a - x) D := by
  intro v w hw
  rw [sub_right_comm]
  exact (roots _ _).sub_mem (h v w hw) (roots_mono (ram_le q v.prop hw) hx)

lemma Labels.relabel (hs : ContainsP S p) (h : Labels (p^b) a D)
    (he : ∀ v, ((p^b:ℕ):ℤ) ∣ D v - E v) : Labels (p^b) a E := by
  intro v w hw
  have hz := (uniformizer_test hw (mt (hs v.val) v.prop) _).mpr (he v)
  rw [sub_zsmul,← sub_eq_add_neg] at hz
  simpa using (roots _ _).add_mem (h v w hw) hz

lemma Labels.drop (hs : ContainsP S p) (r : ℕ)
    (h : Labels (p^(b+r)) (p^r • a) (p^r • D)) : Labels (p^b) a D := by
  intro v w hw
  obtain ⟨t,ht⟩ := divisible (primepow_ne p b) (a - D v • base (unif v.val))
  rw [← ht]
  refine rooted.mpr ⟨t,?_,rfl⟩
  apply fixed_of_root hw (primepow_ne p (b+r)) (pow_away hw (mt (hs v.val) v.prop) _)
  have hl := h v w hw
  rw [Finsupp.smul_apply,nsmul_eq_mul,mul_zsmul,natCast_zsmul] at hl
  rw [pow_add,mul_nsmul,ht,nsmul_sub,← pow_add]
  exact hl

lemma div_multiple (D : Div S) : (∀ v, (n:ℤ) ∣ D v) ↔ ∃ E, n • E = D := by
  constructor
  · intro h
    refine ⟨D.mapRange (fun k => k / n) (Int.zero_ediv _), Finsupp.ext fun v ↦ ?_⟩
    rw [Finsupp.smul_apply,nsmul_eq_mul,Finsupp.mapRange_apply,Int.mul_ediv_cancel' (h v)]
  · rintro ⟨E,rfl⟩ v
    rw [Finsupp.smul_apply,nsmul_eq_mul]
    exact dvd_mul_right _ _

lemma Labels.congr_iff (hs : ContainsP S p) (h : Labels (p^b) a D) :
    Labels (p^b) a E ↔ ∃ F, p^b • F = D - E := by
  rw [← div_multiple]
  simp only [Finsupp.sub_apply]
  exact ⟨Labels.congr hs h,Labels.relabel hs h⟩

lemma reduce_exponent {m : ℤ} (hm : m ≠ 0) (p b : ℕ) [Fact p.Prime] :
    ∃ (r : ℕ) (k : ℤ), ((p^(b+r):ℕ):ℤ) ∣ k*m - ((p^r:ℕ):ℤ) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r,e,he,he'⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hm) p hp.ne_one
  have h : IsCoprime (p:ℤ) (e:ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).coprime_iff_not_dvd.mpr
      (mt Int.natCast_dvd_natCast.mp he)
  obtain ⟨k,j,hk⟩ := h.symm.pow_right (n:=b)
  refine ⟨r,k*m.sign,-j,?_⟩
  have hm' : m.sign * m = m.natAbs := by
    rcases le_or_gt 0 m with h₀ | h₀
    · rw [Int.sign_eq_one_of_pos (lt_of_le_of_ne h₀ hm.symm),one_mul,Int.natCast_natAbs,abs_of_nonneg h₀]
    · rw [Int.sign_eq_neg_one_of_neg h₀,neg_one_mul,Int.natCast_natAbs,abs_of_neg h₀]
  rw [mul_assoc,hm',he',pow_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_pow]
  have hk' : k * ↑e + j * ((p^b:ℕ):ℤ) = 1 := by rw [Int.natCast_pow];exact hk
  linear_combination ((p:ℤ)^r) * hk'

lemma label_single (hs : ContainsP S p) (b : ℕ) (v : Away S) (m : ℤ) :
    ∃ a, Labels (p^b) a (Finsupp.single v m) := by
  obtain ⟨x,hx,hx',_⟩ := choose_step v.val (Finset.mem_singleton_self v.val)
  obtain ⟨r,k,hk⟩ := reduce_exponent hx' p b
  obtain ⟨a,ha⟩ := divisible (primepow_ne p r) (base (x ^ k))
  let D : Div S := Finsupp.single v 1
  have h : Labels (p^(b+r)) (p^r • a) (p^r • D) := by
    rw [ha]
    apply Labels.relabel hs (Labels.principal S hs _)
    intro t
    rw [principal_apply,Finsupp.smul_apply,nsmul_eq_mul]
    change _ ∣ ord t.val (x^k) - _ * Finsupp.single v (1:ℤ) t
    rw [ord_zpow,Finsupp.single_apply]
    split
    · next e => subst t; rwa [mul_one]
    · next e =>
        have hz : ord t.val x = 0 :=
          hx t.val (by rw [Finset.mem_singleton];exact fun h ↦ e (Subtype.ext h.symm))
        rw [hz,mul_zero,mul_zero,sub_zero]
        exact dvd_zero _
  refine ⟨m • a,?_⟩
  simpa only [D,Finsupp.smul_single,zsmul_eq_mul,Int.cast_id,mul_one] using
    (Labels.drop hs r h).scale m

theorem label_exists (hs : ContainsP S p) (b : ℕ) (D : Div S) :
    ∃ a, Labels (p^b) a D := by
  induction D using Finsupp.induction with
  | zero =>
    refine ⟨0,fun v w _ ↦ ?_⟩
    simpa only [Finsupp.zero_apply,zero_smul,sub_zero] using (roots (p^b) (Primes.inertia w)).zero_mem
  | single_add v m D _ _ ih =>
    obtain ⟨x,hx⟩ := label_single hs b v m
    obtain ⟨y,hy⟩ := ih
    exact ⟨_,hx.add hy⟩

end KRam

end BUFM.PositiveBG.GlobalBrauer
end





end


-- BrRamDown
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {G : Type u} [Group G] [TopologicalSpace G] {S : Set (Place K)}
    {π : GK K →* G} {a x y : Scalars K} {H J : Subgroup (GK K)}

variable {D E : Div S}

variable {W : CompactSupport.Action G (Mu K p b)}
    {z y₀ : ZTwo W} {f r : GK K → Scalars K} {Z : ZTwo (Sc K)}

structure Down (π : GK K →* G) (f : GK K → Scalars K) : Prop where
  lc : IsLocallyConstant f
  same : ∀ g h, π g = π h → f g = f h
  fixed' : ∀ g, f g ∈ fixed π.ker

lemma Down.add (hf : Down π f) (hr : Down π r) : Down π (fun g ↦ f g + r g) :=
  ⟨hf.lc.add hr.lc,fun g k h ↦ congrArg₂ (·+·) (hf.same g k h) (hr.same g k h),
    fun _ ↦ (fixed _).add_mem (hf.fixed' _) (hr.fixed' _)⟩

lemma Down.sub (hf : Down π f) (hr : Down π r) : Down π (fun g ↦ f g - r g) :=
  ⟨hf.lc.sub hr.lc,fun g k h ↦ congrArg₂ (·-·) (hf.same g k h) (hr.same g k h),
    fun _ ↦ (fixed _).sub_mem (hf.fixed' _) (hr.fixed' _)⟩

lemma Down.d0 (ha : a ∈ fixed π.ker) : Down π (d₀ (Sc K) a) := by
  refine ⟨(smoothSc a).sub (IsLocallyConstant.const a),?_,
    fun g ↦ (fixed _).sub_mem (normal_fixed g ha) ha⟩
  intro g k h
  have he := ha (g⁻¹*k) (by rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel])
  have he' := congrArg (Sc K g) he
  rw [← act_mul,mul_inv_cancel_left] at he'
  exact congrArg (· - a) he'.symm

lemma Down.bound (hf : Down π f) (g k : GK K) (h : k ∈ π.ker) :
    d₁ (Sc K) f g k = Sc K g (f 1) ∧ d₁ (Sc K) f k g = f 1 := by
  have he : π k = 1 := h
  rw [d₁,d₁,hf.same k 1 (he.trans (map_one π).symm),hf.fixed' g k h,
    hf.same (g*k) g (by rw [map_mul,he,mul_one]),
    hf.same (k*g) g (by rw [map_mul,he,one_mul])]
  simp

lemma Down.divide (hf : Down π f) (hr : ∀ g, f g ∈ roots n π.ker) :
    ∃ t, Down π t ∧ (∀ g, n • t g = f g) ∧ (f 1 = 0 → t 1 = 0) := by
  have he (x : Scalars K) : ∃ y : Scalars K,
      y ∈ fixed π.ker ∧ (x ∈ roots n π.ker → n • y = x) ∧ (x = 0 → y = 0) := by
    by_cases hx : x = 0
    · exact ⟨0,(fixed _).zero_mem,fun _ ↦ (smul_zero _).trans hx.symm,fun _ ↦ rfl⟩
    by_cases h : x ∈ roots n π.ker
    · obtain ⟨y,hy,ey⟩ := rooted.mp h
      exact ⟨y,hy,fun _ ↦ ey,fun h' ↦ (hx h').elim⟩
    exact ⟨0,(fixed _).zero_mem,fun h' ↦ (h h').elim,fun _ ↦ rfl⟩
  choose y hy ey hz using he
  exact ⟨y ∘ f,⟨hf.lc.comp y,fun g k h ↦ congrArg y (hf.same g k h),fun g ↦ hy _⟩,
    fun g ↦ ey _ (hr g),hz _⟩

lemma Down.descend (q : Restricted S π) (hf : Down π f)
    (hn : ∀ g, p^b • f g = 0) :
    ∃ u : G → Mu K p b, IsLocallyConstant u ∧ ∀ g, (u (π g)).val = f g := by
  obtain ⟨s,hs⟩ := q.quotient.surjective.hasRightInverse
  let u : G → Mu K p b := fun g ↦ ⟨f (s g),hn _⟩
  have he (g : GK K) : (u (π g)).val = f g := hf.same _ _ (hs (π g))
  refine ⟨u,IsLocallyConstant.desc _ Subtype.val ?_ Subtype.val_injective,he⟩
  intro U
  apply q.quotient.isOpen_preimage.mp
  change IsOpen (((Subtype.val ∘ u) ∘ π) ⁻¹' U)
  rw [show (Subtype.val ∘ u) ∘ π = f from funext he]
  exact hf.lc U

end KRam

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrRamInflate
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {G : Type u} [Group G] [TopologicalSpace G] {S : Set (Place K)}
    {π : GK K →* G} {a x y : Scalars K} {H J : Subgroup (GK K)}

variable {D E : Div S}

variable {W : CompactSupport.Action G (Mu K p b)}
    {z y₀ : ZTwo W} {f r : GK K → Scalars K} {Z : ZTwo (Sc K)}

def Compatible (π : GK K →* G) (W : CompactSupport.Action G (Mu K p b)) : Prop :=
  ∀ g t, (W (π g) t).val = Sc K g t.val

lemma abs_h90 {f : GK K → Scalars K} (hf : Z₁ (Sc K) f) :
    ∃ a, f = d₀ (Sc K) a := by
  haveI := compact_galois (K:=K)
  exact absolute_hilbert_ninety (l:=MonoidHom.id _) continuous_id Function.injective_id hf

lemma base_onto (ha : ∀ g, Sc K g a = a) : ∃ x : Kˣ, a = base x := by
  have h : valSc a ∈ IntermediateField.fixedField
      (⊤ : Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) :=
    (IntermediateField.mem_fixedField_iff _ _).mpr (fun g _ ↦ congrArg valSc (ha g))
  rw [InfiniteGalois.fixedField_bot,IntermediateField.mem_bot] at h
  obtain ⟨x,hx⟩ := h
  have hn : x ≠ 0 := by
    intro e
    rw [e,map_zero] at hx
    exact Units.ne_zero a.toMul hx.symm
  exact ⟨Units.mk0 _ hn,sc_injective hx.symm⟩

lemma equivariant (h : Compatible π W) :
    LocalRank.Equivariant (W.comp π) (Sc K) (Mu K p b).subtype := h

def infZ (q : Restricted S π) (h : Compatible π W) : ZTwo W →+ ZTwo (Sc K) :=
  AddMonoidHom.mk' (fun z ↦ LocalRank.push (equivariant h)
    (inflation π q.quotient.continuous z)) (fun _ _ ↦ rfl)

lemma infZ_eq (q : Restricted S π) (h : Compatible π W)
    (z : ZTwo W) (g k : GK K) :
    (infZ q h z).val g k = (z.val (π g) (π k)).val := rfl

lemma infZ_zero (q : Restricted S π) (h : Compatible π W)
    (z : ZTwo W) (hz : qTwo W z = 0) :
    qTwo _ (infZ q h z) = 0 := by
  obtain ⟨u,hu,he⟩ := (zero_iff _).mp hz
  apply (zero_iff _).mpr
  refine ⟨fun g ↦ (u (π g)).val, (hu.comp Subtype.val).comp_continuous q.quotient.continuous,
    funext fun g ↦ funext fun k ↦ ?_⟩
  rw [infZ_eq,he,d₁,d₁,map_mul]
  change (u (π g)).val + (W (π g) _).val - _ = _
  rw [h g]
  
def image (q : Restricted S π) (h : Compatible π W) : HTwo W →+ Br K :=
  Segment.descent (Z:=Br K) (qTwo W) (Segment.onto _ _) ((qTwo (Sc K)).comp (infZ q h)) (infZ_zero q h)

lemma image_eq (q : Restricted S π) (h : Compatible π W) (z : ZTwo W) :
    image q h (qTwo W z) = qTwo _ (infZ q h z) :=
  by rw [image,Segment.descent_apply]; rfl

lemma image_killed [IsTopologicalGroup G] (q : Restricted S π) (h : Compatible π W)
    (a : HTwo W) : p^b • image q h a = 0 := by
  rw [← map_nsmul,Signed.Tunnel.two_killed W (p:=p^b)
    (fun x ↦ Subtype.ext x.property) a,map_zero]

lemma abs_kummer (hn : n ≠ 0) : Signed.Kummer n (Sc K) :=
  ⟨smoothSc,divisible hn,fun _ h ↦ abs_h90 h⟩

def bd (hf : IsLocallyConstant f) : ZTwo (Sc K) :=
  ⟨d₁ (Sc K) f,(abs_kummer one_ne_zero).d_lc hf,d₂_d₁ _ _⟩

lemma bd_zero (hf : IsLocallyConstant f) : qTwo _ (bd hf) = 0 :=
  (zero_iff _).mpr ⟨f,hf,rfl⟩

end KRam

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrRamAdjust
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {G : Type u} [Group G] [TopologicalSpace G] {S : Set (Place K)}
    {π : GK K →* G} {a x y : Scalars K} {H J : Subgroup (GK K)}

variable {D E : Div S}

variable {W : CompactSupport.Action G (Mu K p b)}
    {z y₀ : ZTwo W} {f r : GK K → Scalars K} {Z : ZTwo (Sc K)}

section
variable {T : Type u} [Group T] [TopologicalSpace T] {l : T →* GK K}
  {U : Subgroup T} {F B : T → Scalars K}

lemma sub_d1 (l : T →* GK K) (F B : T → Scalars K) (g k : T) :
    d₁ (algebraic l) (fun x ↦ F x - B x) g k =
      d₁ (algebraic l) F g k - d₁ (algebraic l) B g k := by
  simp only [d₁,map_sub]
  abel

lemma add_d1 (l : T →* GK K) (F B : T → Scalars K) (g k : T) :
    d₁ (algebraic l) (fun x ↦ F x + B x) g k =
      d₁ (algebraic l) F g k + d₁ (algebraic l) B g k := by
  simp only [d₁,map_add]
  abel

lemma left_at_one (l : T →* GK K) (F : T → Scalars K) (k : T) :
    d₁ (algebraic l) F 1 k = F 1 := by
  rw [d₁,one_mul,map_one]
  exact add_sub_cancel_right _ _

lemma right_at_one (l : T →* GK K) (F : T → Scalars K) (g : T) :
    d₁ (algebraic l) F g 1 = algebraic l g (F 1) := by
  rw [d₁,mul_one,add_sub_cancel_left]

lemma adjust [IsTopologicalGroup T] [CompactSpace U]
    (hl : Continuous l) (hi : Function.Injective l) (hf : IsLocallyConstant F)
    (h : ∀ g k, g ∈ U → k ∈ U →
      d₁ (algebraic l) F g k = d₁ (algebraic l) F g 1) :
    ∃ u : T → Scalars K, IsLocallyConstant u ∧
      (∀ g k, d₁ (algebraic l) u g k = d₁ (algebraic l) F g k) ∧
      ∀ g ∈ U, u g = F 1 := by
  have hz : Z₁ (algebraic (l.comp U.subtype)) (fun g : U ↦ F g.val - F 1) := by
    refine ⟨(hf.comp_continuous continuous_subtype_val).sub (IsLocallyConstant.const _),?_⟩
    intro g k
    change d₁ (algebraic l) (fun x ↦ F x - F 1) g.val k.val = 0
    rw [sub_d1,h _ _ g.property k.property,right_at_one,d₁,add_sub_cancel_left,sub_self]
  obtain ⟨x,hx⟩ := absolute_hilbert_ninety (l:=l.comp U.subtype) (hl.comp continuous_subtype_val)
    (hi.comp Subtype.val_injective) hz
  refine ⟨fun g ↦ F g - d₀ (algebraic l) x g,
    hf.sub (((smoothSc x).comp_continuous hl).sub (IsLocallyConstant.const _)),?_,?_⟩
  · intro g k
    rw [sub_d1,d₁_d₀,sub_zero]
  · intro g hg
    have he : F g - F 1 = d₀ (algebraic l) x g := congrFun hx ⟨g,hg⟩
    exact sub_eq_iff_eq_add.mpr (by rw [← he];abel)

end

lemma sc_sub_d1 (f r : GK K → Scalars K) (g k : GK K) :
    d₁ (Sc K) (fun x ↦ f x - r x) g k =
      d₁ (Sc K) f g k - d₁ (Sc K) r g k := sub_d1 (MonoidHom.id _) _ _ _ _

lemma sc_add_d1 (f r : GK K → Scalars K) (g k : GK K) :
    d₁ (Sc K) (fun x ↦ f x + r x) g k =
      d₁ (Sc K) f g k + d₁ (Sc K) r g k := add_d1 (MonoidHom.id _) _ _ _ _

lemma kernel_compact (q : Restricted S π) : CompactSpace π.ker := by
  haveI := compact_galois (K:=K)
  rw [q.kernel]
  exact isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact

end KRam

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrRamDescend
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {G : Type u} [Group G] [TopologicalSpace G] {S : Set (Place K)}
    {π : GK K →* G} {a x y : Scalars K} {H J : Subgroup (GK K)}

variable {D E : Div S}

variable {W : CompactSupport.Action G (Mu K p b)}
    {z y₀ : ZTwo W} {f r : GK K → Scalars K} {Z : ZTwo (Sc K)}

lemma relative_on_fibres (hz : Relative Z π.ker)
    {g k i j : GK K} (hg : π g = π i) (hk : π k = π j) : Z.val g k = Z.val i j := by
  have hx : g⁻¹*i ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,hg,inv_mul_cancel]
  have he := hz.first g _ hx k
  rw [mul_inv_cancel_left] at he
  rw [← he]
  exact right_coset hz.right i (QuotientGroup.eq.mpr (by
    rw [MonoidHom.mem_ker,map_mul,map_inv,hk,inv_mul_cancel]))

lemma descend_two (q : Restricted S π) (h : Compatible π W)
    (hz : Relative Z π.ker) (hn : ∀ g k, p^b • Z.val g k = 0) :
    ∃ z, infZ q h z = Z := by
  obtain ⟨s,hs⟩ := q.quotient.surjective.hasRightInverse
  let u : G → G → Mu K p b := fun g k ↦ ⟨Z.val (s g) (s k),hn _ _⟩
  have he (g k : GK K) : (u (π g) (π k)).val = Z.val g k :=
    relative_on_fibres hz (hs (π g)) (hs (π k))
  have hl : LC₂ u := by
    apply IsLocallyConstant.desc _ Subtype.val _ Subtype.val_injective
    have ho := GlobalSymbol.open_image π q.quotient
    have hq := (ho.prodMap ho).isQuotientMap
      (q.quotient.continuous.prodMap q.quotient.continuous)
      (q.quotient.surjective.prodMap q.quotient.surjective)
    intro U
    apply hq.isOpen_preimage.mp
    change IsOpen ((fun t : GK K × GK K ↦ (u (π t.1) (π t.2)).val) ⁻¹' U)
    simp only [he]
    exact Z.property.1 U
  have hz' (g k l : G) : d₂ W u g k l = 0 := by
    obtain ⟨g,rfl⟩ := q.quotient.surjective g
    obtain ⟨k,rfl⟩ := q.quotient.surjective k
    obtain ⟨l,rfl⟩ := q.quotient.surjective l
    apply Subtype.ext
    change (W (π g) (u (π k) (π l))).val - (u (π g*π k) (π l)).val +
      (u (π g) (π k*π l)).val - (u (π g) (π k)).val = 0
    rw [h g,← map_mul,← map_mul,he,he,he,he]
    exact Z.property.2 g k l
  exact ⟨⟨u,hl,hz'⟩,Subtype.ext (funext fun g ↦ funext (he g))⟩

lemma Down.relative (hf : Down π f) (h₁ : f 1 = 0) : Relative (bd hf.lc) π.ker :=
  ⟨fun g k hk ↦ (hf.bound g k hk).1.trans (by rw [h₁,map_zero]),
   fun k g hk ↦ (hf.bound g k hk).2.trans h₁⟩

lemma Down.trivial (q : Restricted S π) (h : Compatible π W) (hf : Down π f)
    (he : ∀ g, p^b • f g = 0) (hz : ∀ g k, (z.val (π g) (π k)).val = d₁ (Sc K) f g k) :
    qTwo W z = 0 := by
  obtain ⟨u,hu,eu⟩ := hf.descend q he
  apply (zero_iff _).mpr
  refine ⟨u,hu,funext fun g ↦ funext fun k ↦ ?_⟩
  obtain ⟨g,rfl⟩ := q.quotient.surjective g
  obtain ⟨k,rfl⟩ := q.quotient.surjective k
  apply Subtype.ext
  change (z.val (π g) (π k)).val =
    (u (π g)).val + (W (π g) (u (π k))).val - (u (π g*π k)).val
  rw [h g,← map_mul,eu,eu,eu]
  exact hz g k

end KRam

end BUFM.PositiveBG.GlobalBrauer
end

end


-- BrRamClean
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

namespace KRam
variable {p b n : ℕ} [Fact p.Prime]

variable {G : Type u} [Group G] [TopologicalSpace G] {S : Set (Place K)}
    {π : GK K →* G} {a x y : Scalars K} {H J : Subgroup (GK K)}

variable {D E : Div S}

variable {W : CompactSupport.Action G (Mu K p b)}
    {z y₀ : ZTwo W} {f r : GK K → Scalars K} {Z : ZTwo (Sc K)}

lemma clean [CompactSpace π.ker] (hf : IsLocallyConstant f)
    (h : ∀ g k, k ∈ π.ker →
      d₁ (Sc K) f g k = d₁ (Sc K) f g 1 ∧ d₁ (Sc K) f k g = d₁ (Sc K) f 1 g) :
    ∃ u, Down π u ∧ ∀ g k, d₁ (Sc K) u g k = d₁ (Sc K) f g k := by
  obtain ⟨u,hu,e,hu'⟩ := adjust (F:=f) (U:=π.ker) (l:=MonoidHom.id _)
    continuous_id Function.injective_id hf (fun g k _ hk ↦ (h g k hk).1)
  have he (g k) : d₁ (Sc K) u g k = d₁ (Sc K) f g k := e _ _
  have hs (g k : GK K) (hk : k ∈ π.ker) : u (g*k) = u g := by
    have hb := (he g k).trans (h g k hk).1
    rw [d₁,hu' k hk] at hb
    have hr : d₁ (Sc K) f g 1 = Sc K g (f 1) := right_at_one _ _ _
    rw [hr] at hb
    rw [add_comm,add_sub_assoc,add_eq_left,sub_eq_zero] at hb
    exact hb.symm
  have hm (g k) (hg : π g = π k) : u g = u k := by
    have hk : g⁻¹*k ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,hg,inv_mul_cancel]
    simpa only [mul_inv_cancel_left] using (hs g _ hk).symm
  refine ⟨u,⟨hu,hm,?_⟩,he⟩
  intro g k hk
  have hb := (he k g).trans (h g k hk).2
  have hl : d₁ (Sc K) f 1 g = f 1 := left_at_one _ _ _
  rw [hl,d₁,hu' k hk,hm (k*g) g (by rw [map_mul,show π k = 1 from hk,one_mul]),
    add_sub_assoc,add_eq_left,sub_eq_zero] at hb
  exact hb

lemma inf_clean (q : Restricted S π) (h : Compatible π W)
    (hz : image q h (qTwo W z) = 0) :
    ∃ f, Down π f ∧ ∀ g k, (z.val (π g) (π k)).val = d₁ (Sc K) f g k := by
  haveI := kernel_compact q
  rw [image_eq] at hz
  obtain ⟨t,ht,e⟩ := (zero_iff _).mp hz
  have he (g k) : d₁ (Sc K) t g k = (z.val (π g) (π k)).val :=
    congrFun (congrFun e.symm g) k
  obtain ⟨f,hf,hf'⟩ := clean (π:=π) ht (by
    intro g k hk
    simp only [he,show π k = 1 from hk,map_one,and_self])
  exact ⟨f,hf,fun g k ↦ (he _ _).symm.trans (hf' g k).symm⟩

lemma potential (hf : Down π f) (hm : ∀ g k, n • d₁ (Sc K) f g k = 0) :
    ∃ a ∈ fixed π.ker, ∀ g, n • f g = Sc K g a - a := by
  obtain ⟨a,ha⟩ := abs_h90 (f:=fun g ↦ n • f g)
    ⟨hf.lc.comp _,fun g k ↦ (Signed.Kummer.mult_d1 _ _ _ _).trans (hm g k)⟩
  have he (g) : n • f g = Sc K g a - a := congrFun ha g
  refine ⟨a,?_,he⟩
  intro g hg
  rw [← sub_eq_zero,← he,hf.same g 1
    ((show π g = 1 from hg).trans (map_one π).symm),he,sc_one,sub_self]

end KRam

end BUFM.PositiveBG.GlobalBrauer
end


end
