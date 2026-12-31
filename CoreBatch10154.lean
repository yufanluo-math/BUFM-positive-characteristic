import CoreBatch10148
import CoreBatch10144
import CoreBatch10088
import CoreBatch10102
import CoreBatch10093
import CoreBatch10127
import CoreBatch00575
import CoreBatch00500
import JThreshold
import CoreBatch10131


-- VDerivative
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

open Matrix Multiplicative Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
namespace Root
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
  {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [CharZero K] [IsAlgClosed K]
  (T : PanelTopology P) (d : P.Valuation)
  {r : GL ι P.F →* End K V} {f : Dual K V} {ψ : Multiplicative P.F →* Kˣ}
  {i j : ι} {x : V}

def Witness (r : GL ι P.F →* End K V) (ψ : Multiplicative P.F →* Kˣ) (j : ι) : Prop :=
  ∃ (f : Dual K V) (x : V), f x ≠ 0 ∧ High r ψ f j

def Last (r : GL ι P.F →* End K V) (ψ : Multiplicative P.F →* Kˣ) (j : ι) : Prop :=
  Witness r ψ j ∧ ∀ i, i < j → ¬Witness r ψ i

theorem has_last [Nonempty ι] [Nontrivial V] (r : GL ι P.F →* End K V)
    (ψ : Multiplicative P.F →* Kˣ) : ∃ j, Last r ψ j := by
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  obtain ⟨f,hf,_⟩ := Submodule.exists_dual_map_eq_bot_of_nmem
    (show x ∉ (⊥:Submodule K V) from hx) (Module.Free.of_divisionRing _ _)
  let j := Finset.univ.max' (Finset.univ_nonempty (α:=ι))
  let S := Finset.univ.filter (Witness r ψ)
  have hs (a) : a ∈ S ↔ Witness r ψ a := by simp [S]
  have hj : j ∈ S := (hs j).mpr ⟨f,x,hf,fun _ b hb ↦
    False.elim (not_le.mpr hb (Finset.le_max' Finset.univ b (Finset.mem_univ b)))⟩
  let u := S.min' ⟨_,hj⟩
  exact ⟨u,(hs _).mp (Finset.min'_mem _ _),fun a ha hu ↦
    not_le.mpr ha (Finset.min'_le _ _ ((hs a).mpr hu))⟩

theorem predecessor (hi : i < j) : ∃ a, a ⋖ j := by
  let S := Finset.univ.filter (· < j)
  have hs (a) : a ∈ S ↔ a < j := by simp [S]
  let k := S.max' ⟨i,(hs i).mpr hi⟩
  exact ⟨k,(hs k).mp (Finset.max'_mem _ _),fun {_} hl hu ↦
    not_le.mpr hl (Finset.le_max' _ _ ((hs _).mpr hu))⟩

include d in
theorem Last.full (hj : Last r ψ j) (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1)
    (hr : letI := T.top; letI := T.ring; LocallyFixed r)
    (h : High r ψ f j) (hf : f x ≠ 0) :
    ∃ p : Dual K V, p x ≠ 0 ∧ High r ψ p j ∧
      (∀ a b, a < j → j ≤ b → One r ψ p a b 0) := by
  obtain ⟨c,p,hp,hp',hs⟩ := column T d hψ hn hr h hf
  refine ⟨p,hp,hp',fun a b ha hb ↦ ?_⟩
  rcases hb.eq_or_lt with rfl|h'
  · have he : c a = 0 := by
      by_contra he
      obtain ⟨i,hi⟩ := predecessor ha
      exact hj.2 _ hi.lt (normalized hp' hp hs ⟨a,ha,he⟩ hi)
    rw [← he]
    exact hs a ha
  have hh := hp' a b h' (ha.trans h')
  rwa [weight_skip ha h'] at hh

def Standard (r : GL ι P.F →* End K V) (ψ : Multiplicative P.F →* Kˣ)
    (f : Dual K V) : Prop :=
  ∀ g : GL ι P.F, (∀ i j, j < i → g.val i j = 0) → (∀ i, g.val i i = 1) →
    ∀ v, f (r g v) = (ψ (ofAdd (form (weight P.F) g.val))).val * f v

theorem standard (h : High r ψ f j) (hj : ∀ a, j ≤ a) :
    Standard r ψ f := by
  intro g hg h₀ x
  apply generated _ _ x
  · intro i
    exact if_neg (fun H : i ⋖ i ↦ lt_irrefl i H.lt)
  intro a b hab
  have hh := mem_pos.mp hab
  have he : a < b := by
    rcases lt_trichotomy a b with hl|rfl|hl
    · exact hl
    · exact False.elim (hh ((h₀ a).trans (Matrix.one_apply_eq _).symm))
    exact False.elim (hh ((hg _ _ hl).trans (Matrix.one_apply_ne hl.ne').symm))
  exact ⟨he,h _ _ ((hj a).trans_lt he) he⟩

end Root
end BUFM.LLC
end

end


-- VCuspidal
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

open Matrix Multiplicative Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
namespace Root
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
  {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [CharZero K] [IsAlgClosed K]
  (T : PanelTopology P) (d : P.Valuation)
  {r : GL ι P.F →* End K V} {f : Dual K V} {ψ : Multiplicative P.F →* Kˣ}
  {i j : ι} {x : V}

theorem zero_radical (h : ∀ a b, a < j → j ≤ b → One r ψ f a b 0) :
    Delta r (radical {a | a < j} P.F) ≤ LinearMap.ker f := by
  apply delta_le
  intro g hg v
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  let z : ι → ι → P.F := fun _ _ ↦ 0
  have hz : form z g.val = 0 := by simp [form,z]
  have hh : ∀ a b, (a,b) ∈ positions g → a < b ∧ One r ψ f a b (z a b) := by
    intro a b hab
    have hn := mem_pos.mp hab
    have ha : a < j := by
      by_contra he
      exact hn (radical_iff.mp hg a b (.inl he))
    have hb : j ≤ b := le_of_not_gt (fun he ↦ hn (radical_iff.mp hg a b (.inr he)))
    exact ⟨ha.trans_le hb,h a b ha hb⟩
  have he := generated (fun _ ↦ rfl) hh v
  rwa [hz,ofAdd_zero,map_one,Units.val_one,one_mul] at he

include d in
theorem Last.is_first (hj : Last r ψ j) (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1)
    (hr : letI := T.top; letI := T.ring; LocallyFixed r)
    (hc : Factors.Cuspidal P r) : ∀ a, j ≤ a := by
  obtain ⟨f,x,hf,h⟩ := hj.1
  obtain ⟨p,hp,_,hs⟩ := hj.full T d hψ hn hr h hf
  intro a
  by_contra! ha
  have hA : ProperSet {a | a < j} := ⟨⟨a,ha⟩,⟨j,lt_irrefl j⟩⟩
  exact hp (zero_radical hs (show x ∈ Delta r (radical {a | a < j} P.F) by
    rw [cusp_radical hc hA]; trivial))

include d in
theorem cuspidal_standard [Nonempty ι] [Nontrivial V]
    (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1)
    (hr : letI := T.top; letI := T.ring; LocallyFixed r)
    (hc : Factors.Cuspidal P r) : ∃ f : Dual K V, f ≠ 0 ∧ Standard r ψ f := by
  obtain ⟨j,hj⟩ := has_last r ψ
  obtain ⟨f,x,hf,h⟩ := hj.1
  exact ⟨f,fun he ↦ hf (by rw [he]; rfl), standard h (hj.is_first T d hψ hn hr hc)⟩

#print axioms cuspidal_standard

end Root
end BUFM.LLC
end

end


-- RTails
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

open Matrix Jacquet Jacquet.Factors Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace Orbit
variable {ι F K : Type u} [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    {P : Panel.Place.{u}} {j p i a b : ι}

open Root Twisted
variable {V W : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {r : GL ι P.F →* End K V} {s : GL ι P.F →* End K W}
    {ψ : Multiplicative P.F →* Kˣ} {f : Dual K V}

def tails (r : GL ι P.F →* End K V) (ψ : Multiplicative P.F →* Kˣ) (j : ι) : Submodule K V where
  carrier := {x | ∀ f : Dual K V, High r ψ f j → f x = 0}
  zero_mem' := fun f _ ↦ map_zero _
  add_mem' := fun {_ _} hx hy f hf ↦ by rw [map_add,hx f hf,hy f hf,add_zero]
  smul_mem' := fun c _ hx f hf ↦ by rw [map_smul,hx f hf,smul_zero]

theorem tails_dual : tails r ψ j ≤ LinearMap.ker f ↔ High r ψ f j := by
  refine ⟨fun h a b hb ha e t x ↦ ?_,fun h _ hx ↦ hx _ h⟩
  have hh : r (X e t) x - (ψ (ofAdd (Root.weight P.F a b*t))).val • x ∈ tails r ψ j := by
    intro g hg
    rw [map_sub,map_smul,smul_eq_mul,hg a b hb ha,sub_self]
  have he := LinearMap.mem_ker.mp (h hh)
  rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he

theorem equal_dual {A C : Submodule K V}
    (h : ∀ f : Dual K V, A ≤ LinearMap.ker f ↔ C ≤ LinearMap.ker f) : A = C := by
  apply le_antisymm
  · intro x hx
    by_contra hh
    obtain ⟨f,hf,hf'⟩ := Small.separate hh
    exact hf ((h f).mpr hf' hx)
  intro x hx
  by_contra hh
  obtain ⟨f,hf,hf'⟩ := Small.separate hh
  exact hf ((h f).mp hf' hx)

theorem tails_at_top (h : ∀ b, b ≤ j) : tails r ψ j = ⊥ := by
  apply equal_dual
  intro f
  rw [tails_dual,iff_true_intro bot_le,iff_true]
  exact fun _ b hb ↦ False.elim (not_le.mpr hb (h b))

theorem tails_not_top (hj : Last r ψ j) : tails r ψ j ≠ ⊤ := by
  obtain ⟨f,x,hx,h⟩ := hj.1
  exact fun he ↦ hx (tails_dual.mpr h (show x ∈ tails r ψ j by rw [he]; trivial))

theorem tails_radical [CharZero K] [IsAlgClosed K] (T : PanelTopology P) (d : P.Valuation)
    (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1)
    (hr : letI := T.top; letI := T.ring; LocallyFixed r) (hj : Last r ψ j) :
    Delta r (radical {a | a < j} P.F) ≤ tails r ψ j := by
  intro x hx f hf
  by_contra h
  obtain ⟨p,hp,_,he⟩ := hj.full T d hψ hn hr hf h
  exact hp (zero_radical he hx)

end Orbit
end BUFM.LLC
end

end


-- VWeight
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

open Matrix Multiplicative 
namespace Root
variable {ι F : Type u} [Fintype ι] [LinearOrder ι] [Field F] {a b i j : ι}

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] {r : GL ι F →* End K V}
    {f : Dual K V} {ψ : Multiplicative F →* Kˣ} {s t : F}

open Filter Topology
theorem entry_mul {x y : Nplus ι F} (h : i ⋖ j) :
    (x.val * y.val).val i j = x.val.val i j + y.val.val i j := by
  rw [Units.val_mul,Matrix.mul_apply]
  have hh : i ≠ j := h.lt.ne
  have ht : ∑ k ∈ ({i,j}:Finset ι), x.val.val i k * y.val.val k j =
      x.val.val i j + y.val.val i j := by
    rw [Finset.sum_pair hh,(nplus_iff.mp x.prop).2,(nplus_iff.mp y.prop).2,one_mul,mul_one,
      add_comm]
  rw [← ht]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  have hn : k ≠ i ∧ k ≠ j := by simpa [not_or] using hk
  rcases lt_or_gt_of_ne hn.1 with he|he
  · rw [(nplus_iff.mp x.prop).1 _ _ he,zero_mul]
  have hj : j < k := lt_of_not_ge (fun hl ↦ h.2 he (lt_of_le_of_ne hl hn.2))
  rw [(nplus_iff.mp y.prop).1 _ _ hj,mul_zero]

theorem form_mul (x y : Nplus ι F) :
    form (weight F) (x.val * y.val).val =
      form (weight F) x.val.val + form (weight F) y.val.val := by
  unfold form
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i ⋖ j
  · rw [entry_mul h,_root_.mul_add]
  simp [weight,h]

def standardChar (ι : Type u) [Fintype ι] [LinearOrder ι] (ψ : Multiplicative F →* Kˣ) :
    Nplus ι F →* Kˣ :=
  MonoidHom.mk' (fun x ↦ ψ (ofAdd (form (weight F) x.val.val))) fun x y ↦ by
    dsimp only
    rw [Subgroup.coe_mul,form_mul,ofAdd_add,map_mul ψ]

theorem X_upper (h : i < j) (t : F) : X h.ne t ∈ Nplus ι F := by
  apply nplus_iff.mpr
  constructor
  · intro a b hb
    change transvection i j t a b = 0
    have hh : ¬ (i=a ∧ j=b) := by rintro ⟨rfl,rfl⟩; exact h.asymm hb
    rw [transvection,Matrix.add_apply,Matrix.one_apply_ne hb.ne',
      StdBasisMatrix.apply_of_ne _ _ _ _ _ hh,zero_add]
  intro a
  change transvection i j t a a = 1
  have hh : ¬ (i=a ∧ j=a) := by rintro ⟨rfl,he⟩; exact h.ne he.symm
  rw [transvection,Matrix.add_apply,Matrix.one_apply_eq,
    StdBasisMatrix.apply_of_ne _ _ _ _ _ hh,add_zero]

theorem standard_X (h : i < j) (t : F) :
    standardChar ι ψ ⟨X h.ne t,X_upper h t⟩ = ψ (ofAdd (weight F i j * t)) := by
  have h₀ : form (weight F) (1:Matrix ι ι F) = 0 := by
    unfold form
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      by_cases he : a=b
      · subst b; simp [weight,show ¬ a ⋖ a from fun h ↦ lt_irrefl _ h.lt]
      rw [Matrix.one_apply_ne he,mul_zero]
  change ψ (ofAdd (form (weight F) (transvection i j t))) = _
  rw [transvection,form_add,h₀,add_zero]

theorem standard_open [TopologicalSpace F] [IsTopologicalRing F] 
    (hψ : ∀ᶠ x in 𝓝 (0:F), ψ (ofAdd x) = 1) :
    ∀ᶠ x in 𝓝 (1:Nplus ι F), standardChar ι ψ x = 1 := by
  let A (x : Nplus ι F) := form (weight F) x.val.val
  have hc : Continuous A := by
    unfold A form
    exact continuous_finset_sum _ fun i _ ↦ continuous_finset_sum _ fun j _ ↦
      continuous_const.mul ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j)
  have he : A 1 = 0 := by
    have hh := form_mul (1:Nplus ι F) 1
    change A (1*1) = A 1 + A 1 at hh
    rw [one_mul] at hh
    exact add_left_cancel (hh.symm.trans (add_zero (A 1)).symm)
  exact ((show Tendsto A (𝓝 1) (𝓝 0) by simpa [he] using hc.tendsto 1)).eventually hψ

end Root
end BUFM.LLC
end

end


-- VSort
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

namespace Root

theorem anti_steps {f : ι → I} (h : ∀ i j, i ⋖ j → f j ≤ f i) : Antitone f := by
  intro i j hij
  induction j using WellFounded.induction (wellFounded_lt (α:=ι)) with
  | h j ih =>
    rcases hij.eq_or_lt with rfl|hl
    · exact le_rfl
    obtain ⟨k,hk⟩ := predecessor hl
    have hi : i ≤ k := le_of_not_gt (fun h ↦ hk.2 h hl)
    exact (h _ _ hk).trans (ih _ hk.lt hi)

theorem anti_compare {f : ι → I} {σ τ : Equiv.Perm ι}
    (hσ : Antitone (fun x ↦ f (σ x))) (hτ : Antitone (fun x ↦ f (τ x))) (x : ι) :
    f (σ x) ≤ f (τ x) := by
  by_contra! hh
  let S (e : Equiv.Perm ι) := Finset.univ.filter fun i ↦ f (σ x) ≤ f (e i)
  have he : (S σ).card = (S τ).card := by
    apply Finset.card_bij' (fun i _ ↦ τ.symm (σ i)) (fun i _ ↦ σ.symm (τ i))
    · intro i hi
      simpa [S] using hi
    · intro i hi
      simpa [S] using hi
    · intro i hi; simp
    · intro i hi; simp
  have hd : S τ ⊂ S σ := by
    constructor
    · intro i hi
      have hle := (Finset.mem_filter.mp hi).2
      have hil : i < x := lt_of_not_ge (fun h ↦ (not_le.mpr hh) (hle.trans (hτ h)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hσ hil.le⟩
    intro h
    exact (not_le.mpr hh) (Finset.mem_filter.mp (h (show x ∈ S σ by simp [S]))).2
  exact (Finset.card_lt_card hd).ne he.symm

theorem tag_same {σ τ : Equiv.Perm ι}
    (hσ : Antitone (fun x ↦ b.tag (σ x))) (hτ : Antitone (fun x ↦ b.tag (τ x))) (x : ι) :
    b.tag (σ x) = b.tag (τ x) :=
  le_antisymm (anti_compare hσ hτ _) (anti_compare hτ hσ _)

theorem sorted_slot (h : Antitone (fun x ↦ b.tag (σ x))) (i : I) :
    ∃ ρ : Equiv.Perm (D i),
      StrictMono (fun x ↦ σ.symm (b.row i (ρ x))) ∧ ∀ x y, x ⋖ y →
        σ.symm (b.row i (ρ x)) ⋖ σ.symm (b.row i (ρ y)) := by
  let f := fun x ↦ σ.symm (b.row i x)
  let e := Equiv.ofInjective f (σ.symm.injective.comp (b.row i).injective)
  let m : D i ≃o Set.range f :=
    (Fintype.orderIsoFinOfCardEq (D i) rfl).symm.trans
      (Fintype.orderIsoFinOfCardEq _ (Fintype.card_congr e.symm))
  let ρ := m.toEquiv.trans e.symm
  have he (x) : f (ρ x) = (m x).val := congrArg Subtype.val (e.apply_symm_apply (m x))
  have hm : StrictMono (fun x ↦ f (ρ x)) := by
    intro x y hxy
    dsimp only
    rw [he,he]
    exact m.strictMono hxy
  have hf (x) : b.tag (σ (f x)) = i := by simp [f]
  refine ⟨ρ,hm,fun x y hxy ↦ ⟨hm hxy.lt,?_⟩⟩
  intro z hz hw
  have hh : b.tag (σ z) = i :=
    le_antisymm ((h hz.le).trans_eq (hf _)) ((hf _).symm.trans_le (h hw.le))
  obtain ⟨k,hk⟩ := b.exists_row hh
  obtain ⟨t,rfl⟩ := ρ.surjective k
  have ht : f (ρ t) = z := (σ.symm_apply_eq.mpr hk)
  rw [← ht] at hz hw
  exact hxy.2 (hm.lt_iff_lt.mp hz) (hm.lt_iff_lt.mp hw)

end Root
end BUFM.LLC
end

end


-- VPermute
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

namespace Root

theorem permute_X {i j : ι} (h : i ≠ j) (t : P.F) :
    Cells.weyl σ * X h t * (Cells.weyl σ)⁻¹ = X (σ.injective.ne h) t := by
  apply Units.ext
  apply Matrix.ext
  intro k l
  obtain ⟨k,rfl⟩ := σ.surjective k
  obtain ⟨l,rfl⟩ := σ.surjective l
  rw [Cells.weyl_conjugate]
  change transvection i j t k l = transvection (σ i) (σ j) t (σ k) (σ l)
  simp [transvection,stdBasisMatrix,Matrix.one_apply]

theorem insert_X {i : I} {x y : D i} (h : x ≠ y) (t : P.F) :
    (b.insert P i (X h t)).val = X ((b.row i).injective.ne h) t := by
  apply Units.ext
  apply Matrix.ext
  intro k l
  by_cases he : (b.insert P i (X h t)).val.val k l ≠ (1:Matrix ι ι P.F) k l ∨
      b.row i x = k ∧ b.row i y = l
  · obtain ⟨u,v,rfl,rfl⟩ : ∃ u v, b.row i u = k ∧ b.row i v = l := by
      rcases he with h' | h'
      · obtain ⟨a,c,ha,hc,_⟩ := insert_aux b _ _ _ h'
        exact ⟨a,c,ha,hc⟩
      exact ⟨x,y,h'⟩
    change (b.project P i (b.insert P i (X h t))).val u v =
      transvection (b.row i x) (b.row i y) t (b.row i u) (b.row i v)
    rw [b.at_insert]
    change transvection x y t u v = _
    simp [transvection,stdBasisMatrix,Matrix.one_apply]
  rw [not_or,not_not] at he
  change _ = transvection (b.row i x) (b.row i y) t k l
  rw [transvection,Matrix.add_apply,StdBasisMatrix.apply_of_ne _ _ _ _ _ he.2,add_zero]
  exact he.1

theorem height_X {i j : ι} (h : i ≠ j) (t : P.F) :
    height d ι (X h t) = 1 := by
  have he : GeneralLinearGroup.det (X h t) = 1 :=
    Units.ext (Matrix.det_transvection_of_ne i j h t)
  rw [height,MonoidHom.comp_apply,he,map_one]

theorem radical_X {i j : ι} (h : b.tag i < b.tag j) (t : P.F) :
    X (ne_of_apply_ne b.tag h.ne) t ∈ b.unipotentPart P := by
  apply (b.entry_rule _).mpr
  constructor
  · intro k l hkl he
    have hn : ¬ (i=k ∧ j=l) := by rintro ⟨rfl,rfl⟩; exact not_le.mpr h hkl
    change transvection i j t k l = 0
    rw [transvection,Matrix.add_apply,Matrix.one_apply_ne he.symm,
      StdBasisMatrix.apply_of_ne _ _ _ _ _ hn,zero_add]
  intro k
  have hn : ¬ (i=k ∧ j=k) := by rintro ⟨rfl,rfl⟩; exact lt_irrefl _ h
  change transvection i j t k k = 1
  rw [transvection,Matrix.add_apply,Matrix.one_apply_eq,
    StdBasisMatrix.apply_of_ne _ _ _ _ _ hn,add_zero]

theorem permutes {τ : Equiv.Perm ι} (hσ : Antitone (fun x ↦ b.tag (σ x)))
    (hτ : Antitone (fun x ↦ b.tag (τ x))) :
    Cells.weyl σ * (Cells.weyl τ)⁻¹ ∈ b.group P := by
  intro i j h
  change (Cells.permutation σ *
    Cells.permutation τ.symm : Matrix ι ι P.F) i j = 0
  rw [Cells.right_permutation,Cells.permutation,
    Matrix.of_apply]
  apply if_neg
  intro he
  have hh := tag_same b hσ hτ (τ.symm j)
  rw [← he,τ.apply_symm_apply] at hh
  exact h.ne hh.symm

end Root
end BUFM.LLC
end

end


-- VUnique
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

namespace Root

open Twisted Multiplicative
variable (ψ : Multiplicative P.F →* Kˣ)

def Whittaker (r : GL ι P.F →* End K V) (ψ : Multiplicative P.F →* Kˣ)
    (f : Dual K V) : Prop :=
  ∀ i j, i < j → One r ψ f i j (weight P.F i j)

def MultiplicityOne (r : GL ι P.F →* End K V) (ψ : Multiplicative P.F →* Kˣ) : Prop :=
  ∀ f g : Dual K V, Whittaker r ψ f → Whittaker r ψ g → g ≠ 0 → ∃ c : K, f = c • g

theorem transform_whittaker (f : Dual K V)
    (he : ∀ k l (h : k < l) (t : P.F) v, f (r (X (σ.injective.ne h.ne) t) v -
        (ψ (ofAdd (weight P.F k l * t))).val • v) = 0) :
    Whittaker r ψ (f.comp (r (Cells.weyl σ))) := by
  intro k l h _ t v
  have hh := he k l h t (r (Cells.weyl σ) v)
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,← End.mul_apply,← map_mul r,
    ← permute_X,inv_mul_cancel_right] at hh
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← End.mul_apply,← map_mul r]
  exact hh

theorem permuted_small (h : MultiplicityOne r ψ)
    (he : ∀ k l (h : k < l) (t : P.F) v, r (X (σ.injective.ne h.ne) t) v -
        (ψ (ofAdd (weight P.F k l * t))).val • v ∈ A) :
    Small A := by
  apply Small.from_dual
  intro f g hf hg hn
  let w : GL ι P.F := Cells.weyl σ
  have inj : Function.Injective (fun z : Dual K V ↦ z.comp (r w)) := by
    intro f g he
    apply LinearMap.ext
    intro x
    have he' : f (r w (r w⁻¹ x)) = g (r w (r w⁻¹ x)) := LinearMap.congr_fun he _
    rwa [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] at he'
  have hh : g.comp (r w) ≠ 0 := fun h ↦ hn (inj (h.trans (LinearMap.zero_comp _).symm))
  obtain ⟨z,hz⟩ := h _ _ (transform_whittaker σ ψ f (fun k l h t v ↦ hf (he k l h t v)))
    (transform_whittaker σ ψ g (fun k l h t v ↦ hg (he k l h t v))) hh
  exact ⟨z,inj hz⟩

theorem Whittaker.standard_form {ψ : Multiplicative P.F →* Kˣ} {f : Dual K V}
    (h : Whittaker r ψ f) : Standard r ψ f := by
  intro g hg hd x
  apply generated _ _ x
  · exact fun i ↦ if_neg (fun H : i ⋖ i ↦ lt_irrefl i H.lt)
  intro a b hab
  have hh := mem_pos.mp hab
  have he : a < b := by
    rcases lt_trichotomy a b with hl|rfl|hl
    · exact hl
    · exact False.elim (hh ((hd a).trans (Matrix.one_apply_eq _).symm))
    exact False.elim (hh ((hg _ _ hl).trans (Matrix.one_apply_ne hl.ne').symm))
  exact ⟨he,h _ _ he⟩

end Root
end BUFM.LLC
end

end


-- VLocal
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

namespace Root

open Twisted Multiplicative
variable (ψ : Multiplicative P.F →* Kˣ)

def blockRel (ψ : Multiplicative P.F →* Kˣ) :=
  let t := b.tensor L s (b.normalize P d a) μ
  let H := cross (b.group P) (Nplus ι P.F) (Cells.weyl σ)
  rel (t.comp (move (b.group P) (Nplus ι P.F) (Cells.weyl σ)))
      ((standardChar ι ψ).comp H.subtype)

theorem key_rel {i j : ι} (h : i < j) (t : P.F) (g : b.group P)
    (hg : g.val = X (σ.injective.ne h.ne) t) (v : ⨂[K] k, (L k).space) :
    b.tensor L s (b.normalize P d a) μ g v - (ψ (ofAdd (weight P.F i j * t))).val • v ∈
      blockRel b L s d a μ σ ψ := by
  let H := cross (b.group P) (Nplus ι P.F) (Cells.weyl σ)
  let n : Nplus ι P.F := ⟨X h.ne t,X_upper h t⟩
  have he : Cells.weyl σ * n.val * (Cells.weyl σ)⁻¹ = g.val :=
    (permute_X σ h.ne t).trans hg.symm
  have hn : n ∈ H := show Cells.weyl σ * n.val * (Cells.weyl σ)⁻¹ ∈ b.group P from he.symm ▸ g.prop
  let y : H := ⟨n,hn⟩
  have hy : move (b.group P) (Nplus ι P.F) (Cells.weyl σ) y = g := Subtype.ext he
  rw [← hy,← standard_X h t]
  exact Twisted.generator _ _ y v

theorem anti_of_ne (hn : ψ ≠ 1) (he : blockRel b L s d a μ σ ψ ≠ ⊤) :
    Antitone (fun x ↦ b.tag (σ x)) := by
  apply anti_steps
  intro i j h
  by_contra! h'
  obtain ⟨y,hy⟩ : ∃ y : P.F, ψ (ofAdd y) ≠ 1 := by
    by_contra! hb
    exact hn (MonoidHom.ext fun x ↦ hb x.toAdd)
  let x := X (σ.injective.ne h.lt.ne) y
  have hx : x ∈ b.unipotentPart P := radical_X b h' y
  apply he
  apply top_unique
  intro v _
  have hv := key_rel b L s d a μ σ ψ h.lt y ⟨x,b.contained P hx⟩ rfl v
  rw [tensor_on_radical b L s d a μ ⟨x,hx⟩,End.one_apply,weight,if_pos h,one_mul,
    ← one_smul K v,smul_smul,mul_one,← sub_smul] at hv
  exact ((blockRel b L s d a μ σ ψ).smul_mem_iff (sub_ne_zero.mpr
    (fun h ↦ hy (Units.ext h.symm)))).mp hv

theorem axis_rel (i : I) (ρ : Equiv.Perm (D i))
    (hm : StrictMono (fun x ↦ σ.symm (b.row i (ρ x))))
    (hc : ∀ x y, x ⋖ y → σ.symm (b.row i (ρ x)) ⋖ σ.symm (b.row i (ρ y)))
    (v : ∀ i, (L i).space) (k l : D i) (h : k < l) (t : P.F) (z : (L i).space) :
    onAxis L v i (s i (X (ρ.injective.ne h.ne) t) z -
      (ψ (ofAdd (weight P.F k l * t))).val • z) ∈ blockRel b L s d a μ σ ψ := by
  let f := fun x ↦ σ.symm (b.row i (ρ x))
  have he : weight P.F (f k) (f l) = weight P.F k l := by
    have ho : f k ⋖ f l ↔ k ⋖ l := by
      refine ⟨fun h' ↦ ⟨h,?_⟩,hc _ _⟩
      intro a h₁ h₂
      exact h'.2 (hm h₁) (hm h₂)
    simp only [weight,ho]
  rw [map_sub,map_smul,← tensor_insert b L s d a μ (height_X d _ _),← he]
  apply key_rel b L s d a μ σ ψ (hm h) t _ _ _
  rw [insert_X]
  simp only [Equiv.apply_symm_apply]

end Root
end BUFM.LLC
end

end


-- VOpenCell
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

namespace Root

open Twisted Multiplicative
variable (ψ : Multiplicative P.F →* Kˣ)

theorem block_small (h : Antitone (fun x ↦ b.tag (σ x))) (hm : ∀ i, MultiplicityOne (s i) ψ) :
    Small (blockRel b L s d a μ σ ψ) := by
  apply tensor_small
  intro i
  obtain ⟨ρ,hr,hc⟩ := sorted_slot b σ h i
  let M := blockRel b L s d a μ σ ψ
  let A := ⨅ v, M.comap (onAxis L v i)
  refine ⟨A,permuted_small ρ ψ (hm i) ?_,fun v ↦ iInf_le _ v⟩
  intro k l h t z
  exact (Submodule.mem_iInf _).mpr fun v ↦ axis_rel b L s d a μ σ ψ i ρ hr hc v k l h t z

theorem plus_closed (T : PanelTopology P) :
    letI := T.top
    IsClosed (Nplus ι P.F : Set (GL ι P.F)) := by
  letI := T.top
  letI := T.sep
  change IsClosed {g : GL ι P.F | g ∈ Nplus ι P.F}
  simp only [nplus_iff,Set.setOf_and,Set.setOf_forall]
  exact IsClosed.inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const)
    (isClosed_iInter fun i ↦ isClosed_eq (Units.continuous_val.matrix_elem i i) continuous_const)

theorem plus_bounded (T : PanelTopology P) (l : Local.Factors P) :
    letI := T.top
    Mackey.LocallyBounded (⊤:Subgroup (Nplus ι P.F)) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := matrix_local_compact T ι
  let c := chamber T l ι
  have he := Mackey.exhaust_compacts c.U c.compact c.mono
    (fun _ h ↦ c.exhaust _ h) (plus_closed (ι:=ι) T)
  have ht : c.N.subgroupOf (Nplus ι P.F) = ⊤ := top_unique fun x _ ↦ x.prop
  rw [← ht]
  exact Mackey.inside_bound he (le_refl (Nplus ι P.F))

def plus_cells (T : PanelTopology P) (d : P.Valuation) :
    letI := T.top
    Mackey.Cells (GL ι P.F) (Equiv.Perm ι) := by
  letI := T.top
  letI := T.ring
  letI := matrix_local_compact T ι
  letI := matrix_sigma T d ι
  apply Mackey.double (b.group P) (Nplus ι P.F) Cells.weyl
    (block_closed T b) (plus_closed T)
  intro x
  obtain ⟨w,g,h,hg,hh,hd,he⟩ := Cells.bruhat x
  exact ⟨w,g,b.upper P hg,h⁻¹,(Nplus ι P.F).inv_mem (nplus_iff.mpr ⟨fun _ _ h ↦ hh h,hd⟩),he⟩

theorem plus_subset (T : PanelTopology P) {τ : Equiv.Perm ι}
    (hσ : Antitone (fun x ↦ b.tag (σ x))) (hτ : Antitone (fun x ↦ b.tag (τ x))) :
    letI := T.top
    (plus_cells b T d).orbit σ ⊆ (plus_cells b T d).orbit τ := by
  letI := T.top
  rintro _ ⟨g,hg,n,hn,rfl⟩
  change g ∈ b.group P at hg
  refine ⟨_,(b.group P).mul_mem hg (permutes b σ hσ hτ),n,hn,?_⟩
  change g * Cells.weyl σ * n = g * (Cells.weyl σ * (Cells.weyl τ)⁻¹) * Cells.weyl τ * n
  group

end Root
end BUFM.LLC
end

end


-- VInduction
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

namespace Root

open Twisted Multiplicative
variable (ψ : Multiplicative P.F →* Kˣ)

theorem induction_whittaker [CharZero K] (T : PanelTopology P) (l : Local.Factors P)
    (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1)
    (hs : letI := T.top; letI := T.ring; ∀ i, LocallyFixed (s i))
    (hm : ∀ i, MultiplicityOne (s i) ψ) :
    letI := T.top
    letI := T.ring
    let t := b.tensor L s (b.normalize P d a) μ
    Small (rel ((translate t).comp (Nplus ι P.F).subtype) (standardChar ι ψ)) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := matrix_local_compact T ι
  let C := plus_cells b T d
  let t := b.tensor L s (b.normalize P d a) μ
  have hh (σ : Equiv.Perm ι) (h : C.localRel t (standardChar ι ψ) σ ≠ ⊤) :
      Antitone (fun x ↦ b.tag (σ x)) := anti_of_ne b L s d a μ σ ψ hn h
  apply C.small (σ:=t) (χ:=standardChar ι ψ)
    (plus_bounded T l) (standard_open hψ) (block_compact b T d) (tensor_fixed b L s d a μ T hs)
  · exact fun i hi ↦ block_small b L s d a μ i ψ (hh i hi) hm
  exact fun i j hi hj ↦ Set.Subset.antisymm (plus_subset b d i T (hh i hi) (hh j hj))
    (plus_subset b d j T (hh j hj) (hh i hi))

#print axioms induction_whittaker

end Root
end BUFM.LLC
end

end


-- VNumbered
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

open Matrix Multiplicative Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
namespace Root
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
  {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [CharZero K] [IsAlgClosed K]
  (T : PanelTopology P) (d : P.Valuation)
  {r : GL ι P.F →* End K V} {f : Dual K V} {ψ : Multiplicative P.F →* Kˣ}
  {i j : ι} {x : V}

open PositiveBG.FormTests PositiveBG.ChangeBasis
local instance (priority := 4000) (n : ℕ) : DecidableEq (Index.{u} n) := LinearOrder.toDecidableEq

variable {m : ℕ} (e : Index.{u} m ≃o ι)

theorem number_iff (x y : Index.{u} m) :
    e x ⋖ e y ↔ y.down.val = x.down.val + 1 := by
  constructor
  · intro h
    have hx : x.down.val < y.down.val := e.lt_iff_lt.mp h.lt
    by_contra he
    let a : Index.{u} m := ⟨⟨x.down.val+1,by omega⟩⟩
    have ha : x < a := Nat.lt_succ_self _
    have hb : a < y := by change x.down.val+1 < y.down.val; omega
    exact h.2 (e.strictMono ha) (e.strictMono hb)
  intro h
  have hx : x < y := by change x.down.val < y.down.val; omega
  refine ⟨e.strictMono hx,?_⟩
  intro z hz hw
  obtain ⟨z,rfl⟩ := e.surjective z
  have h₁ : x.down.val < z.down.val := e.lt_iff_lt.mp hz
  have h₂ : z.down.val < y.down.val := e.lt_iff_lt.mp hw
  omega

theorem numbered_form (g : GL (Index.{u} m) P.F) :
    form (weight P.F) (gl e.toEquiv P.F g).val = simpleSum g := by
  unfold form simpleSum
  apply Fintype.sum_equiv e.toEquiv.symm
  intro i
  apply Fintype.sum_equiv e.toEquiv.symm
  intro j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [weight,number_iff,entry,OrderIso.toEquiv_symm,
    OrderIso.symm_apply_apply]
  simp

theorem numbered (h : Standard r ψ f) (g : GL (Index.{u} m) P.F) (hg : UnitUpper g) (v : V) :
    f (r (gl e.toEquiv P.F g) v) = (ψ (ofAdd (simpleSum g))).val * f v := by
  have ht : ∀ i j, j < i → (gl e.toEquiv P.F g).val i j = 0 :=
    fun i j h ↦ hg.below _ _ (e.symm.strictMono h)
  have hd : ∀ i, (gl e.toEquiv P.F g).val i i = 1 := fun i ↦ hg.diagonal _
  rw [h _ ht hd,numbered_form]

end Root
end BUFM.LLC
end

end


-- JSend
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

variable {r : G →* End K W} {s : G →* End K Z}

theorem to_cell (M : Member r s) (f : Z →ₗ[K] smoothVectors t) (hf : Function.Injective f)
    (ef : ∀ g x, f (s g x) = translate t g (f x)) :
    ∃ N : Member (r.comp B.subtype) t, M.kernel ≤ N.kernel ∧ N.A = M.A := by
  let p : W →ₗ[K] V :=
    (LinearMap.proj 1).comp ((smoothVectors t).subtype.comp (f.comp M.p))
  have he (g : G) (x) (hx : x ∈ M.A) : p (r g x) = (f (M.p x)).val g := by
    change (f (M.p (r g x))).val 1 = _
    rw [M.law _ _ hx,ef]
    change (f (M.p x)).val (1*g) = _
    rw [one_mul]
  refine ⟨⟨M.A,fun b ↦ M.stable b.val,p,?_,?_,fun _ _ ↦ trivial⟩,?_,rfl⟩
  · intro b x hx
    exact (he b.val x hx).trans (eval_rule _ b)
  · obtain ⟨x,hx,hz⟩ := M.ne
    have h : ∃ g, (f (M.p x)).val g ≠ 0 := by
      by_contra! hh
      exact hz (hf ((show f (M.p x) = 0 from Subtype.ext (funext hh)).trans (map_zero f).symm))
    obtain ⟨g,hg⟩ := h
    exact ⟨_,M.stable g _ hx,by rwa [he _ _ hx]⟩
  intro x hx
  refine ⟨hx.1,?_⟩
  change (f (M.p x)).val 1 = 0
  rw [show M.p x = 0 from hx.2,map_zero]; rfl

end Mackey

end BUFM.LLC
end

end


-- UProject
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


open Jacquet Jacquet.Factors
namespace Layers
variable {K G V : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    {r : G →* End K V} {A C : Submodule K V}

theorem opposite_projection (ha : Stable r A) (hc : Stable r C)
    (hd : Disjoint A C) (hn : C ≠ ⊥) :
    ∃ M : Member r r, A ≤ M.kernel ∧ M.A = A ⊔ C := by
  obtain ⟨p,hp⟩ := through_map A.mkQ LinearMap.id C (by
    intro x hx he
    exact (Submodule.disjoint_def.mp hd x ((Submodule.Quotient.mk_eq_zero _).mp he) hx))
  let q := p.comp A.mkQ
  have hh (x) (hx : x ∈ A) : q x = 0 := by
    rw [LinearMap.comp_apply,show A.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx,map_zero]
  have he (x) (hx : x ∈ C) : q x = x := hp x hx
  have hs : Stable r (A ⊔ C) := by
    intro g x hx
    obtain ⟨a,ha',c,hc',rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,ha g _ ha',_,hc g _ hc',rfl⟩
  refine ⟨⟨A ⊔ C,hs,q,?_,?_,fun _ _ ↦ trivial⟩,
    fun x hx ↦ ⟨Submodule.mem_sup_left hx,hh x hx⟩,rfl⟩
  · intro g x hx
    obtain ⟨a,ha',c,hc',rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,map_add,hh _ (ha g _ ha'),he _ (hc g _ hc'),zero_add,map_add,
      hh _ ha',he _ hc',zero_add]
  obtain ⟨c,hc',hne⟩ := (Submodule.ne_bot_iff _).mp hn
  exact ⟨c,Submodule.mem_sup_right hc',by rwa [he c hc']⟩

end Layers
end BUFM.LLC
end

end


-- UMinimal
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


open Jacquet Jacquet.Factors
namespace Layers
variable {K G V : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    {r : G →* End K V} {A C : Submodule K V}

structure Bottom (r : G →* End K V) (A : Submodule K V) : Prop where
  stable : Stable r A
  nonzero : A ≠ ⊥
  least : ∀ C, Stable r C → C ≠ ⊥ → A ≤ C

theorem least [Nontrivial V] (h : Graded r)
    (hi : ∀ A C, Stable r A → Stable r C → A ≠ ⊥ → C ≠ ⊥ → ¬ Disjoint A C) :
    ∃ A, Bottom r A := by
  obtain ⟨m,hm⟩ := h
  let P (n : ℕ) := ∃ A, Stable r A ∧ A ≠ ⊥ ∧ m A = n
  have hp : ∃ n, P n := ⟨m ⊤,⊤,fun _ _ _ ↦ trivial,top_ne_bot,rfl⟩
  obtain ⟨A,ha,hn,he⟩ := Nat.find_spec hp
  refine ⟨A,ha,hn,fun C hc hc' ↦ ?_⟩
  have hs : Stable r (A ⊓ C) :=
    fun g x hx ↦ ⟨ha g x hx.1,hc g x hx.2⟩
  have hh : A ⊓ C ≠ ⊥ := mt disjoint_iff.mpr (hi A C ha hc hn hc')
  have hl := Nat.find_min' hp (show P (m (A ⊓ C)) from ⟨_,hs,hh,rfl⟩)
  by_contra h
  have ht : A ⊓ C < A := ⟨inf_le_left,fun e ↦ h (e.trans inf_le_right)⟩
  exact not_le_of_gt (hm _ _ hs ha ht) (he.symm ▸ hl)

theorem Bottom.jump (h : Bottom r A) : Jump r ⊥ A := by
  refine ⟨bot_lt_iff_ne_bot.mpr h.nonzero,fun B hb _ he ↦ ?_⟩
  exact (show B = ⊥ from Classical.byContradiction fun hn ↦
    (not_le_of_gt he (h.least B hb hn))).le

theorem Bottom.unique (h : Bottom r A) (h' : Bottom r C) : A = C :=
  le_antisymm (h.least C h'.stable h'.nonzero) (h'.least A h.stable h.nonzero)

end Layers
end BUFM.LLC
end

end


-- YUnipotent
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

namespace Shuffle

open PositiveBG.ChangeBasis
variable (φ : J → I) (i : I)

variable {b c σ φ i}
namespace Frame
variable (m : Frame b c σ φ i)

open Census Isobaric.Chamber

theorem at_radical {g : m.part.group P} (h : g ∈ radicalIn m.part P) :
    height d (D i) (gl m.spin P.F g.val) = 1 ∧ m.mid P g ∈ radicalIn c P := by
  constructor
  · obtain ⟨ht,hh⟩ := (m.part.entry_rule _).mp h
    have hm : g.val.val.BlockTriangular id := by
      intro v z hz
      exact ht _ _ (m.part.sorted (le_of_lt hz)) (ne_of_lt hz)
    have he : GeneralLinearGroup.det (gl m.spin P.F g.val) = 1 := by
      apply Units.ext
      change (reindex m.spin m.spin g.val.val).det = 1
      rw [Matrix.det_reindex_self,Matrix.det_of_upperTriangular hm]
      exact Finset.prod_eq_one fun v _ ↦ hh _
    rw [height,MonoidHom.comp_apply,he,map_one]
  apply (c.mem_unipotentPart (P:=P) _).mpr
  refine ⟨(m.mid P g).prop,fun j ↦ ?_⟩
  change c.project P j (m.mid P g) = 1
  by_cases hj : φ j = i
  · exact (m.mid_at g ⟨j,hj⟩).trans (m.part.identity_blocks (P:=P) ⟨_,h⟩ _)
  exact m.mid_off g j hj

theorem ratio_trivial [CharZero K] (T : PanelTopology P) (l : Local.Factors P)
    {x : overlap b c σ P} (hx : x.val ∈ radicalIn c P) : ratio b c σ K T x = 1 := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := normal_unipotent (P:=P) c
  have hl := integral_chunk c T
  have hb := cross_closed (block_closed T b) (c.group P) (Cells.weyl σ)
  have hu := inside_bound (unipotent_bounded c T l) (c.contained P)
  obtain ⟨N,hn,hc,hs⟩ := hu _ (hl.compact.union (isCompact_singleton (x:=x.val)))
    (Set.union_subset hl.le (Set.singleton_subset_iff.mpr hx))
  have he : Chunk (radicalIn c P) N :=
    ⟨hn,hc,Subgroup.isOpen_mono (fun _ h ↦ hs (Or.inl h)) hl.isOpen⟩
  have hh : x.val ∈ N := hs (Or.inr rfl)
  have hi : carry x.val N = N := by
    ext y
    rw [carry_iff]
    constructor
    · intro hy
      simpa [mul_assoc] using N.mul_mem (N.mul_mem hh hy) (N.inv_mem hh)
    exact fun hy ↦ N.mul_mem (N.mul_mem (N.inv_mem hh) hy) hh
  apply mul_right_cancel₀ (he.mass_ne (K:=K) hb hl)
  rw [one_mul]
  change transfer hb hl x * mass _ _ _ _ = _
  rw [← transfer_change hb hl he,hi]

end Frame
end Shuffle
end BUFM.LLC
end

end


-- YScalar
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

namespace Shuffle

open PositiveBG.ChangeBasis
variable (φ : J → I) (i : I)

variable {b c σ φ i}
namespace Frame
variable (m : Frame b c σ φ i)

open Census Isobaric.Chamber
variable [CharZero K] (T : PanelTopology P) (l : Local.Factors P)
    (hμ : (μ (Multiplicative.ofAdd 2)).val = (Fintype.card P.K : K))
    (h : ∀ v, b.tag (σ v) = φ (c.tag v))

include l hμ h

theorem norm_eq :
    (ratio b c σ K T).comp (m.factor P) * (normChar b μ P d 0).comp (m.inner P) *
      normChar m.part μ P d 0 = (normChar c μ P d 0).comp (m.mid P) := by
  apply parabolic_chars d m.part
  · intro g hg
    obtain ⟨h₁,h₂⟩ := m.at_radical d hg
    change ratio b c σ K T (m.factor P g) * (μ (b.normalize P d 0 (m.inner P g))).val *
      (μ (m.part.normalize P d 0 g)).val = (μ (c.normalize P d 0 (m.mid P g))).val
    have hn : b.normalize P d 0 (m.inner P g) = 1 := normalize_insert b d 0 h₁
    rw [ratio_trivial T l (x:=m.factor P g) h₂,hn,
      norm_on_radical m.part d 0 ⟨g.val,hg⟩,norm_on_radical c d 0 ⟨(m.mid P g).val,h₂⟩]
    simp
  · intro g hg
    obtain ⟨h₁,h₂⟩ := m.at_compact hg
    change ratio b c σ K T (m.factor P g) * (μ (b.normalize P d 0 (m.inner P g))).val *
      (μ (m.part.normalize P d 0 g)).val = (μ (c.normalize P d 0 (m.mid P g))).val
    rw [ratio_hyp b c σ T (x:=m.factor P g) h₂,normalize_hyp b d 0 h₁,
      normalize_hyp m.part d 0 hg,normalize_hyp c d 0 h₂]
    simp
  intro v g he
  obtain ⟨h₁,h₂⟩ := m.at_step he
  change ratio b c σ K T (m.factor P g) * (μ (b.normalize P d 0 (m.inner P g))).val *
    (μ (m.part.normalize P d 0 g)).val = (μ (c.normalize P d 0 (m.mid P g))).val
  rw [ratio_axis b c σ T (x:=m.factor P g) (i:=m.loc v) h₂,root_power μ hμ,
    normalized_step d b h₁,normalized_step d m.part he,normalized_step d c h₂,
    ← Units.val_mul,← Units.val_mul,← map_mul,← map_mul]
  change (μ (Multiplicative.ofAdd (2 * (weight (ahead c) (m.loc v) - weight (compatible b c σ) (m.loc v)) +
    (weight (ahead b) (b.row i (m.spin v)) + 0) + (weight (ahead m.part) v + 0)))).val =
    (μ (Multiplicative.ofAdd (weight (ahead c) (m.loc v) + 0))).val
  congr 3
  have hh := m.balanced h v
  omega

end Frame
end Shuffle
end BUFM.LLC
end

end
