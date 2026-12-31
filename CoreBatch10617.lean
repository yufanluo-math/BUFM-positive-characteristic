import RedMTailShift
import CoreBatch10607
import CoreBatch10233
import CoreBatch00745
import CoreBatch10596
import CoreBatch00746
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.LinearAlgebra.Dual.Lemmas


-- RedMLeading
section

/-! # The two changes of the leading pair -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Ordinary Ordinary.Relation
variable {T Q H : Type u} [Group T] [Group Q]
    {N U V : Subgroup T} {p q : ℕ}

variable {π : T →* Q} {x w : Letters H → T} {a b v z d : T} [Fintype H]

def leading (w : Letters H → T) (b : Bool) (v : T) :=
  Function.update w (none,b) (v*w (none,b))

omit [Fintype H] in
theorem near_leading (hw : Near V x w) (b : Bool) (hv : v ∈ V) : Near V x (leading w b v) := by
  apply hw.trans
  intro j
  by_cases h : j = (none,b)
  · exact ⟨v,hv,by rw [leading,h,Function.update_self]⟩
  exact ⟨1,V.one_mem,by rw [leading,Function.update_of_ne h,one_mul]⟩

omit [Fintype H] in
theorem leading_blocks (w : Letters H → T) (b : Bool) (v : T) (s : List H) :
    blocks (leading w b v) s = blocks w s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change piece (leading w b v) i * blocks (leading w b v) s = piece w i * blocks w s
    rw [ih]
    simp [piece,leading]

theorem from_leading (w : Letters H → T) (d : T) :
    (relation H q).word (leading w false d) = (d*w (none,false))^q *
      (bracket (d*w (none,false)) (w (none,true)) * blocks w Finset.univ.toList) := by
  rw [word_eq,leading_blocks]
  simp [leading]

theorem from_mate (w : Letters H → T) (d : T) :
    (relation H q).word (leading w true d) = (w (none,false))^q *
      (bracket (w (none,false)) (d*w (none,true)) * blocks w Finset.univ.toList) := by
  rw [word_eq,leading_blocks]
  simp [leading]

namespace Stage
variable (s : Stage p π N V)
include s

theorem central_twist (hd : d ∈ V) (a : T) (ha : a ∈ N) (b : T) :
    Commute (π (bracket d b)) (π a) := by
  rw [bracket_rev d b,map_inv]
  exact (s.central _ _ hd _ ha).inv_left

theorem lead_change [sN : N.Normal] (hd : d ∈ V) (hd' : ∀ t ∈ N, Commute (π d) (π t)) (ha : a ∈ N)
    (hz : z ∈ V) (hpow : π d ^ q = 1) (b : T) :
    π ((d*a)^q) = π (a^q) ∧
    π (bracket (d*a) (z*b)) = π (bracket a (z*b)) * π (bracket d b) := by
  have ht : π (bracket d (z*b)) = π (bracket d b) := by
    rw [bracket_right,map_mul,map_mul,map_mul,map_inv,bracket_eq_one.mpr (s.abelian d hd z hz),
      mul_one,inv_mul_cancel,mul_one]
  refine ⟨by rw [map_pow,map_mul,(hd' _ ha).mul_pow,hpow,one_mul,map_pow],?_⟩
  rw [bracket_left,map_mul,map_mul,map_mul,map_inv,ht,shift_cancel (s.central_twist hd _ ha b)]
  have hh : bracket a (z*b) ∈ N := by
    have he := (sN.conj_mem' _ ha (z*b))
    simpa [bracket,mul_assoc] using N.mul_mem (N.inv_mem ha) he
  exact (s.central_twist hd _ hh b).eq
end Stage

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMHeadShift
section

/-! # Increments from the torsion letter and its partner -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Ordinary Ordinary.Relation
variable {T Q H : Type u} [Group T] [Group Q]
    {N U V : Subgroup T} {p q : ℕ}

variable {π : T →* Q} {x w : Letters H → T} {a b v z d : T} [Fintype H]

omit [Fintype H] in
theorem tail_lift (h : Adapted N x) (hs : V ≤ N) (hw : Near V x w) (s : List H) :
    blocks w s ∈ N := blocks_mem (fun i b ↦ hw.mem hs (h.tail i b)) _

namespace Stage
variable (s : Stage p π N V) [sN : N.Normal] [sV : V.Normal]
include s

theorem head_shift (ha : Adapted N x) (hq : p ∣ q) (hn : a ∈ N) (hv : v ∈ V) :
    Changes V x (result π q) (π (bracket (bracket a v) (x (none,true)))) := by
  intro w hw
  let d := bracket a v
  have hd : d ∈ V := Subgroup.commutator_le_right N V (bracket_mem hn hv)
  have hp : (π d)^q = 1 := by
    obtain ⟨m,hm⟩ := hq
    rw [hm,pow_mul,s.order hn hv,one_pow]
  have hz := hw.mem s.small ha.root
  obtain ⟨z,hz',he⟩ := hw (none,true)
  obtain ⟨hp',h₁⟩ := s.lead_change hd (s.central a v hv) hz hz' hp (x (none,true))
  have ht := s.central_twist hd _ (tail_lift ha s.small hw Finset.univ.toList) (x (none,true))
  refine ⟨leading w false d,near_leading hw _ hd,?_⟩
  unfold result
  rw [from_leading,word_eq,he,map_mul,map_mul _ (bracket _ _),hp',h₁, mul_assoc (π (bracket _ _)),
    ht.eq,map_mul,map_mul _ (bracket _ _),mul_assoc,mul_assoc]

theorem mate_shift [Finite Q] (ha : Adapted N x) (hq : p ∣ q) (hv : v ∈ V) :
    Changes V x (result π q) (π (bracket (x (none,false)) v)) := by
  let d := bracket (x (none,false)) v
  have hd : d ∈ V := Subgroup.commutator_le_right N V (bracket_mem ha.root hv)
  let t := x (none,true)
  have hs : Changes V x (result π q) (π (bracket d t)) := s.head_shift ha hq ha.root hv
  have he : Changes V x (result π q) (π d * π (bracket d t)) := by
    intro w hw
    obtain ⟨z,hz,he⟩ := hw (none,false)
    obtain ⟨u,hu,he'⟩ := hw (none,true)
    have h₀ : π (bracket (w (none,false)) v) = π d := by
      rw [he,s.unchanged_vector hv ha.root hz]
    have he₁ : π (bracket d (w (none,true))) = π (bracket d t) := by
      rw [he',bracket_right,map_mul,map_mul,map_mul,map_inv,
        bracket_eq_one.mpr (s.abelian _ hd _ hu),mul_one,inv_mul_cancel,mul_one]
    have h₁ : π (bracket (w (none,false)) (v*w (none,true))) =
        π (bracket (w (none,false)) (w (none,true))) * (π d * π (bracket d t)) := by
      rw [bracket_right,map_mul,map_mul,map_mul,map_inv,h₀,←map_inv,←map_mul,←map_mul,twist,map_mul,he₁]
    have ht := tail_lift ha s.small hw Finset.univ.toList
    have hc := (s.central (x (none,false)) v hv _ ht).mul_left (s.central_twist hd _ ht t)
    refine ⟨leading w true v,near_leading hw _ hv,?_⟩
    unfold result
    rw [from_mate,word_eq,map_mul,map_mul _ (bracket _ _),h₁,mul_assoc (π (bracket _ _)),hc.eq,
      map_mul,map_mul _ (bracket _ _)]
    simp only [mul_assoc,d]
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using he.mul hs.inv
end Stage

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMCorrect
section

/-! # Solving the Demuškin relation in a finite p-group by central corrections -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Ordinary Ordinary.Relation
variable {T Q H : Type u} [Group T] [Group Q]
    {N U V : Subgroup T} {p q : ℕ}

variable {π : T →* Q} [Fintype H] [N.Normal] [V.Normal] {x : Letters H → T}

theorem Stage.kill [Finite Q] (s : Stage p π N V)
    (ha : Adapted N x) (hq : p ∣ q) (hw : (relation H q).word x ∈ ⁅N,V⁆) :
    ∃ y, Near V x y ∧ π ((relation H q).word y) = 1 := by
  let S := increments V x (result π q)
  have he : ⁅N,V⁆ ≤ S.comap π := s.exhaust ha S
    (fun _ hn _ hv ↦ s.head_shift ha hq hn hv)
    (fun _ hv ↦ s.mate_shift ha hq hv)
    (fun i b _ hv ↦ s.tail_shift ha i b hv q)
  have h : Changes V x (result π q) (result π q x) := he hw
  obtain ⟨y,hy,he'⟩ := h.inv x (Near.refl _)
  exact ⟨y,hy,he'.trans (mul_inv_cancel _)⟩

theorem step [Finite T] (h : Layer p V U) (hV : V ≤ N)
    (ha : Adapted N x) (hq : p ∣ q) (hw : (relation H q).word x ∈ ⁅N,V⁆) :
    ∃ y, Near V x y ∧ (relation H q).word y ∈ ⁅N,U⁆ := by
  haveI := h.normal
  let π := QuotientGroup.mk' ⁅N,U⁆
  have hk : ⁅N,U⁆ ≤ π.ker := (QuotientGroup.ker_mk' ⁅N,U⁆).ge
  obtain ⟨y,hy,he⟩ := (stage h hV hk).kill ha hq hw
  exact ⟨y,hy,(QuotientGroup.eq_one_iff _).mp he⟩

omit [V.Normal] in
theorem correct [ Fact p.Prime] [Finite T] (hp : IsPGroup p T) (hn : V.Normal) (hV : V ≤ N)
    (ha : ∀ w, Near V x w → Adapted N w)
    (hq : p ∣ q) (hw : (relation H q).word x ∈ ⁅N,V⁆) :
    ∃ y, Near V x y ∧ (relation H q).word y = 1 := by
  induction V using WellFoundedLT.induction generalizing x with
  | ind V ih =>
    by_cases hv : V = ⊥
    · rw [hv,Subgroup.commutator_bot_right,Subgroup.mem_bot] at hw
      exact ⟨x,Near.refl _,hw⟩
    haveI := hn
    obtain ⟨U,hU⟩ := layer hp hv
    haveI := hU.normal
    obtain ⟨w,h₁,h₂⟩ := step hU hV (ha _ (Near.refl _)) hq hw
    obtain ⟨y,h₃,h₄⟩ := ih U hU.lt (x:=w) hU.normal (hU.lt.le.trans hV)
      (fun y h ↦ ha _ (h₁.trans (h.mono hU.lt.le))) h₂
    exact ⟨y,h₁.trans (h₃.mono hU.lt.le),h₄⟩

#print axioms BUFM.PositiveBG.ProPresentation.correct

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMExhaust
section


/-! # Normal generation of the cyclotomic kernel -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Ordinary Ordinary.Relation
variable {T Q H : Type u} [Group T] [Group Q]
    {N U V : Subgroup T} {p q : ℕ}

variable {x : Letters H → T}

def Generates (x : Letters H → T) := ∀ B : Subgroup T, (∀ i, x i ∈ B) → B = ⊤

theorem adapted [hN : N.Normal] (gen : Generates x)
    (root : x (none,false) ∈ N) (tail : ∀ i : H, ∀ b, x (some i,b) ∈ N)
    (split : ∀ n : ℤ, x (none,true)^n ∈ N → x (none,true)^n = 1) : Adapted N x := by
  refine ⟨root,tail,?_⟩
  intro B hB h₀ ht hs
  let y := x (none,true)
  haveI : B.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply gen
    rintro ⟨_|i,b⟩
    · cases b
      · exact Subgroup.le_normalizer h₀
      rw [Subgroup.mem_normalizer_iff'']
      intro g
      by_cases hg : g ∈ N
      · exact hs g hg
      constructor
      · intro hm
        exact (hg (hB hm)).elim
      intro hm
      have h := hN.conj_mem _ (hB hm) (x (none,true))
      simp only [←mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at h
      exact (hg h).elim
    exact Subgroup.le_normalizer (ht i b)
  let π := QuotientGroup.mk' B
  have he : (Subgroup.zpowers (π y)).comap π = ⊤ := by
    apply gen
    rintro ⟨_|i,b⟩
    · cases b
      · rw [Subgroup.mem_comap,show π (x (none,false)) = 1 from (QuotientGroup.eq_one_iff _).mpr h₀]
        exact Subgroup.one_mem _
      exact Subgroup.mem_zpowers _
    rw [Subgroup.mem_comap,show π (x (some i,b)) = 1 from (QuotientGroup.eq_one_iff _).mpr (ht i b)]
    exact Subgroup.one_mem _
  intro g hg
  have h : π g ∈ Subgroup.zpowers (π y) :=
    show g ∈ (Subgroup.zpowers (π y)).comap π from he.ge (Subgroup.mem_top _)
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [←map_zpow] at hn
  have hk : g⁻¹*y^n ∈ B := (QuotientGroup.eq_one_iff _).mp
    (show π (g⁻¹*y^n) = 1 by rw [map_mul,map_inv,hn,inv_mul_cancel])
  have h' : y^n ∈ N := (N.mul_mem_cancel_left (N.inv_mem hg)).mp (hB hk)
  have he' : y^n = 1 := split n h'
  rwa [he',mul_one,Subgroup.inv_mem_iff] at hk

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMSolve
section

/-! # Finite solvability from the cyclotomic abelianization relation -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Ordinary Ordinary.Relation
variable {T Q H : Type u} [Group T] [Group Q]
    {N U V : Subgroup T} {p q : ℕ}

variable [Fintype H] {x : Letters H → T}
namespace Recorder
variable (R : Recorder p H T)

def array : T →* (Letters H → Multiplicative (ZMod p)) :=
  MonoidHom.mk' (fun t i ↦ .ofAdd (R.χ i t)) fun g k ↦
    funext fun i ↦ congrArg Multiplicative.ofAdd (R.add i g k)

theorem ker_iff {a : T} : a ∈ R.array.ker ↔ R.silent a := by
  constructor
  · exact fun h i ↦ congrArg Multiplicative.toAdd (congrFun (MonoidHom.mem_ker.mp h) i)
  exact fun h ↦ MonoidHom.mem_ker.mpr (funext fun i ↦ congrArg Multiplicative.ofAdd (h i))

theorem slice [hN : N.Normal] : Slice p N (N ⊓ R.array.ker) := by
  refine ⟨inf_le_left,?_,?_⟩
  · intro t n hn
    refine ⟨?_,R.ker_iff.mpr (R.bracket_silent t n)⟩
    exact N.mul_mem (hN.conj_mem' _ (N.inv_mem hn) _) hn
  intro n hn
  refine ⟨N.pow_mem hn _,R.ker_iff.mpr ?_⟩
  intro i
  have he : (R.array (n^p) i).toAdd = (0 : ZMod p) := by
    rw [map_pow,Pi.pow_apply,toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  exact he

theorem solve [N.Normal] [Finite T] [Fact p.Prime]
    (hp : IsPGroup p T) (hq : p ∣ q) (hx : R.dual x)
    (gen : ∀ w, R.dual w → Generates w)
    (root : x (none,false) ∈ N) (tail : ∀ i : H, ∀ b, x (some i,b) ∈ N)
    (split : ∀ v ∈ N, ∀ n : ℤ, (v*x (none,true))^n ∈ N → (v*x (none,true))^n = 1)
    (hw : (relation H q).word x ∈ ⁅N,N⁆) :
    ∃ y, R.dual y ∧ (relation H q).word y = 1 := by
  let V := N ⊓ R.array.ker
  have ht (w) (h : Near V x w) : R.dual w := by
    intro i j
    obtain ⟨v,hv,hv'⟩ := h j
    rw [hv',R.add,(R.ker_iff.mp hv.2) _,zero_add,hx]
  have ha (w) (h : Near V x w) : Adapted N w := by
    have hm (i : Letters H) (hi : x i ∈ N) : w i ∈ N := by
      obtain ⟨v,hv,hv'⟩ := h i
      rw [hv']
      exact N.mul_mem hv.1 hi
    refine adapted (gen w (ht w h)) (hm _ root) (fun i b ↦ hm _ (tail i b)) ?_
    obtain ⟨v,hv,hv'⟩ := h (none,true)
    rw [hv']
    exact split v hv.1
  have hd := congruence hx R.slice (ha _ (Near.refl x))
    (fun _ hv ↦ R.ker_iff.mp hv.2) hq hw
  obtain ⟨y,hy,he⟩ := correct hp (inferInstance : V.Normal) inf_le_left ha hq hd
  exact ⟨y,ht y hy,he⟩
end Recorder

#print axioms BUFM.PositiveBG.ProPresentation.Recorder.solve

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMDetermined
section


/-! # Determination by the character coordinates on every finite p-group -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ} [Fact p.Prime]

open AtCoefficient.Demushkin.Primary
variable [Finite T] {x : H → G}

theorem Detects.image (hx : Detects p x) (hp : IsPGroup p T) (f : G →* T)
    (hf : IsLocallyConstant f) (S : Subgroup T) (h : ∀ i, f (x i) ∈ S) :
    f.range ≤ S := by
  let r := f.rangeRestrict
  have hr : IsLocallyConstant r := by
    rw [IsLocallyConstant.iff_exists_open] at hf ⊢
    intro g
    obtain ⟨U,hU,hg,hf⟩ := hf g
    exact ⟨U,hU,hg,fun k hk ↦ Subtype.ext (hf k hk)⟩
  let B := S.comap f.range.subtype
  rcases eq_top_or_exists_le_coatom B with hd|⟨C,hC,hBC⟩
  · exact fun y hy ↦ show (⟨y,hy⟩ : f.range) ∈ B from hd.ge (Subgroup.mem_top _)
  obtain ⟨χ,he⟩ := FiniteTest.maximal_character (hp.to_subgroup _) hC
  let a := Ch.ofHom (f:=χ.comp r) (hr.comp χ)
  have ha : a = 0 := by
    apply hx
    intro i
    have ht : r (x i) ∈ χ.ker := by rw [he];exact hBC (h i)
    exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp ht)
  exfalso
  apply hC.1
  apply top_unique
  intro y _
  obtain ⟨g,rfl⟩ := f.rangeRestrict_surjective y
  rw [←he,MonoidHom.mem_ker]
  exact Multiplicative.toAdd.injective (congrArg (fun b : Ch p G ↦ b.val g) ha)

theorem Detects.unique (hx : Detects p x) (hp : IsPGroup p T) {f h : G →* T}
    (hf : IsLocallyConstant f) (hh : IsLocallyConstant h) (he : ∀ i, f (x i) = h (x i)) :
    f = h := by
  let D : Subgroup (T × T) :=
    { carrier := {v | v.1 = v.2}
      one_mem' := rfl
      mul_mem' := fun {_ _} ha hb ↦ congrArg₂ (· * ·) ha hb
      inv_mem' := fun {_} ha ↦ congrArg Inv.inv ha }
  have hd := hx.image (product hp hp) (f.prod h) (hf.comp₂ hh Prod.mk) D he
  exact MonoidHom.ext (fun g ↦ hd ⟨g,rfl⟩)

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMUniversal
section



/-! # The one-relator universal property from a single spanning cup class -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ} [Fact p.Prime]

open Ordinary Ordinary.Relation
variable [Fintype H]

open AtCoefficient.Demushkin.Primary
variable {x : Letters H → G} [IsTopologicalGroup G]

structure MarkedCup (x : Letters H → G) (p : ℕ) where
  a : Ch p G
  b : Ch p G
  first : a.val (x (none,false)) = 1
  second : b.val (x (none,true)) = 1
  cross : b.val (x (none,false)) = 0
  tail : ∀ i : H, ∀ t, a.val (x (some i,t)) = 0
  spans : SpansSecond a b
  free : FreeValues p x
  detects : Detects p x

def Holds (p q : ℕ) (x : Letters H → G) : Prop :=
  ∀ t : Test p G, (relation H q).word (t.f ∘ x) = 1

namespace MarkedCup
variable (M : MarkedCup x p) (hq : p ∣ q) (hw : Holds p q x) [Finite T]

include M hq hw

theorem lift_step (hp : IsPGroup p T) (C : Centre p T) (y : Letters H → T)
    (hy : (relation H q).word y = 1) (φ : G →* (T ⧸ C.Z))
    (hf : IsLocallyConstant φ) (he : ∀ i, φ (x i) = C.quotient (y i)) :
    ∃ f : G →* T, IsLocallyConstant f ∧ ∀ i, f (x i) = y i := by
  obtain ⟨v,c,hv,hφ,h⟩ := C.reduced M.spans φ hf
  let t : Test p G :=
    { T := C.Cover c
      primary := Centre.Cover.primary C c hp
      f := Centre.Cover.realize (a:=M.a) (b:=M.b) h
      locally := Centre.Cover.realize_lc h hv }
  have hrel : (relation H q).word (v ∘ x) = 1 :=
    (C.word_lifts (r:=relation H q) hq (x:=v ∘ x) (y:=y)
      (fun i ↦ (hφ _).trans (he i))).trans hy
  let w : Letters H → C.Cover c := t.f ∘ x
  have hh : (relation H q).word w = 1 := hw t
  have hs := Centre.Cover.val_word w M.first M.cross M.second M.tail q
  change ((relation H q).word w).val = C.i (-c) * (relation H q).word (v ∘ x) at hs
  rw [hh,hrel,mul_one] at hs
  have hz : c = 0 := neg_eq_zero.mp (C.inj_i (hs.symm.trans C.zero.symm))
  have hf' : ∀ g k, v (g*k) = v g*v k := by
    intro g k
    rw [h,hz]
    simp only [zero_mul,C.zero,one_mul]
  exact C.prescribe M.free (MonoidHom.mk' v hf') hv (fun i ↦ (hφ _).trans (he i))

theorem lift (hp : IsPGroup p T) (y : Letters H → T) (hy : (relation H q).word y = 1) :
    ∃ f : G →* T, IsLocallyConstant f ∧ ∀ i, f (x i) = y i := by
  generalize hcard : Nat.card T = n
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    cases subsingleton_or_nontrivial T with
    | inl hs => exact ⟨1,IsLocallyConstant.const _,fun _ ↦ Subsingleton.elim _ _⟩
    | inr ht =>
      obtain ⟨C⟩ := centre_exists hp
      have he : (relation H q).word (C.quotient ∘ y) = 1 := by rw [←word_map,hy,map_one]
      obtain ⟨φ,hf,hφ⟩ := ih _ (C.smaller.trans_eq hcard) (hp.to_quotient C.Z) _ he rfl
      exact M.lift_step hq hw hp C y hy φ hf hφ

theorem universal : Relator p (relation H q) x := by
  refine ⟨hw,?_⟩
  intro T _ _ hp y hy
  obtain ⟨f,hf,he⟩ := M.lift hq hw hp y hy
  refine ⟨f,⟨hf,he⟩,?_⟩
  rintro g ⟨hg,eg⟩
  exact M.detects.unique hp hg hf (fun i ↦ (eg i).trans (he i).symm)

theorem presentation [CompactSpace G] :
    Presented p (relation H q) (π p G ∘ x) := (M.universal hq hw).presentation
end MarkedCup

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMCompact
section


/-! # Compactness of the marked solution space -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ} [Fact p.Prime]

open Ordinary Ordinary.Relation AtCoefficient.Demushkin.Primary
variable [Fintype H] [IsTopologicalGroup G]

omit [Fintype H] in
theorem word_continuous (r : Relation H) : Continuous (r.word : (H → G) → G) := by
  have hc (s : List (H × H)) : Continuous (fun x : H → G ↦ handles x s) := by
    induction s with
    | nil => exact continuous_const
    | cons a s ih =>
      exact ((((continuous_apply a.1).inv.mul (continuous_apply a.2).inv).mul
        (continuous_apply a.1)).mul (continuous_apply a.2)).mul ih
  exact ((continuous_apply r.torsion).pow _).mul (hc _)

theorem compact [CompactSpace G] (R : Recorder p H G) (hl : ∀ i, IsLocallyConstant (R.χ i))
    (h : ∀ t : Test p G, ∃ x, R.dual x ∧ (relation H q).word (t.f ∘ x) = 1) :
    ∃ x, R.dual x ∧ Holds p q x := by
  let U := {x : Letters H → G | R.dual x}
  have hu : IsClosed U := by
    change IsClosed {x : Letters H → G | ∀ i j, R.χ i (x j) = delta p i j}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      ((hl i).comp_continuous (continuous_apply j)).isClosed_fiber _
  let r := relation H q
  let s := r.word '' U
  have hs : IsCompact s := hu.isCompact.image (word_continuous _)
  by_contra! hc
  have hn : ∀ a ∈ s, π p G a ≠ π p G 1 := by
    rintro _ ⟨x,hx,rfl⟩ he
    apply hc x hx
    intro t
    rw [←word_map]
    exact ((indistinguishable _ _).mp he t).trans (map_one _)
  obtain ⟨t,ht⟩ := separate hs hn
  obtain ⟨x,hx,he⟩ := h t
  exact ht _ ⟨x,hx,rfl⟩ (by rw [word_map,map_one];exact he)

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMRecordTest
section



/-! # Recording all first and second coordinates on a finite p-quotient -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ} [Fact p.Prime]

open Ordinary Ordinary.Relation AtCoefficient.Demushkin.Primary
variable [Fintype H]

theorem finiteCurrying {A B : Type u} {Y : Type v} [TopologicalSpace A] [Finite B]
    {f : A → B → Y} (h : ∀ b, IsLocallyConstant (fun a ↦ f a b)) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro a
  let S := fun b ↦ {z | f z b = f a b}
  exact ⟨⋂ b, S b,isOpen_iInter_of_finite fun b ↦ (h b).isOpen_fiber _,
    Set.mem_iInter.mpr fun _ ↦ rfl,fun z hz ↦ funext fun b ↦ Set.mem_iInter.mp hz b⟩

namespace Recorder
variable (R : Recorder p H G)

def signature (g : G) : (Letters H → ZMod p) × (Letters H → Letters H → ZMod p) :=
  (fun i ↦ R.χ i g,fun i j ↦ R.β i j g)

def congruent : Con G where
  toSetoid := Setoid.ker R.signature
  mul' := by
    intro w x y z hw hy
    change R.signature w = R.signature x at hw
    change R.signature y = R.signature z at hy
    have hw₁ (i) : R.χ i w = R.χ i x := congrFun (congrArg Prod.fst hw) i
    have hw₂ (i j) : R.β i j w = R.β i j x := congrFun (congrFun (congrArg Prod.snd hw) i) j
    have hy₁ (i) : R.χ i y = R.χ i z := congrFun (congrArg Prod.fst hy) i
    have hy₂ (i j) : R.β i j y = R.β i j z := congrFun (congrFun (congrArg Prod.snd hy) i) j
    change R.signature (w*y) = R.signature (x*z)
    exact Prod.ext (funext fun i ↦ by
      change R.χ i (w*y) = R.χ i (x*z)
      rw [R.add,R.add,hw₁,hy₁]) (funext fun i ↦ funext fun j ↦ by
      change R.β i j (w*y) = R.β i j (x*z)
      rw [R.mul,R.mul,hw₁,hw₁,hy₁,hy₁,hw₂,hy₂])

omit [TopologicalSpace G] in
theorem quotient_finite : Finite R.congruent.Quotient := by
  obtain ⟨σ,hσ⟩ := (Con.mk'_surjective (c := R.congruent)).hasRightInverse
  refine Finite.of_injective (R.signature ∘ σ) ?_
  intro a b h
  have e : R.congruent.mk' (σ a) = R.congruent.mk' (σ b) := R.congruent.eq.mpr h
  rwa [hσ a,hσ b] at e

omit [TopologicalSpace G] in
theorem quotient_primary : IsPGroup p R.congruent.Quotient := by
  intro a
  obtain ⟨g,rfl⟩ := R.congruent.mk'_surjective a
  refine ⟨2,?_⟩
  rw [pow_two,pow_mul,←map_pow,←map_pow,←map_one R.congruent.mk']
  apply R.congruent.eq.mpr
  have hp (a : G) : R.silent (a^p) := by
    apply R.ker_iff.mp
    rw [MonoidHom.mem_ker,map_pow]
    ext i
    apply Multiplicative.toAdd.injective
    rw [Pi.pow_apply,toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    rfl
  change R.signature ((g^p)^p) = R.signature 1
  refine Prod.ext (funext fun i ↦ (hp _ _).trans (R.one i).symm) ?_
  funext i j
  have e (n : ℕ) : R.β i j ((g^p)^n) = (n : ZMod p) * R.β i j (g^p) := by
    induction n with
    | zero => rw [pow_zero,R.zero,Nat.cast_zero,zero_mul]
    | succ n ih => rw [pow_succ,R.shift i j (hp g),ih,Nat.cast_succ,add_mul,one_mul]
  change R.β i j ((g^p)^p) = R.β i j 1
  rw [e,ZMod.natCast_self,zero_mul,R.zero]

omit [Fact p.Prime] in
theorem quotient_lc (hl : ∀ i, IsLocallyConstant (R.χ i))
    (hb : ∀ i j, IsLocallyConstant (R.β i j)) : IsLocallyConstant R.congruent.mk' := by
  have h : IsLocallyConstant R.signature :=
    (finiteCurrying (f:=fun g i ↦ R.χ i g) hl).prodMk
      (finiteCurrying (f:=fun g i j ↦ R.β i j g)
        (fun i ↦ finiteCurrying (f:=fun g j ↦ R.β i j g) (hb i)))
  rw [IsLocallyConstant.iff_exists_open] at h ⊢
  intro g
  obtain ⟨U,hU,hg,he⟩ := h g
  exact ⟨U,hU,hg,fun k hk ↦ R.congruent.eq.mpr (he k hk)⟩
end Recorder

end BUFM.PositiveBG.ProPresentation
end

end


-- LocalGroupRedMDescend
section

/-! # Refining a finite test to carry all coordinates -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ} [Fact p.Prime]

open Ordinary Ordinary.Relation AtCoefficient.Demushkin.Primary
variable [Fintype H]

namespace Recorder
variable {R : Recorder p H G} {f : G →* T}

omit [Fact p.Prime] [TopologicalSpace G] in
theorem descend (hs : Function.Surjective f)
    (h : ∀ g h : G, f g = f h → R.signature g = R.signature h) :
    ∃ S : Recorder p H T, ∀ i g, S.χ i (f g) = R.χ i g := by
  obtain ⟨σ,hσ⟩ := hs.hasRightInverse
  have he (g : G) : R.signature (σ (f g)) = R.signature g := h _ _ (hσ _)
  have hc (i) (g : G) : R.χ i (σ (f g)) = R.χ i g := congrFun (congrArg Prod.fst (he g)) i
  have hb (i j) (g : G) : R.β i j (σ (f g)) = R.β i j g :=
    congrFun (congrFun (congrArg Prod.snd (he g)) i) j
  refine ⟨⟨fun i t ↦ R.χ i (σ t),?_,fun i j t ↦ R.β i j (σ t),?_⟩,hc⟩
  · intro i a b
    obtain ⟨g,rfl⟩ := hs a
    obtain ⟨k,rfl⟩ := hs b
    simp only [←map_mul,hc,R.add]
  intro i j a b
  obtain ⟨g,rfl⟩ := hs a
  obtain ⟨k,rfl⟩ := hs b
  simp only [←map_mul,hb,hc,R.mul]

variable (R : Recorder p H G)
def extendTest (t : Test p G) (hl : ∀ i, IsLocallyConstant (R.χ i))
    (hb : ∀ i j, IsLocallyConstant (R.β i j)) : Test p G :=
  { T := t.T × R.congruent.Quotient
    finite := by haveI := R.quotient_finite;infer_instance
    primary := product t.primary R.quotient_primary
    f := t.f.prod R.congruent.mk'
    locally := t.locally.prodMk (R.quotient_lc hl hb) }
end Recorder

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMSkew
section

/-! # A dual solution in every finite quotient -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ} [Fact p.Prime]

open Ordinary Ordinary.Relation AtCoefficient.Demushkin.Primary
variable [Fintype H]

def Marked (χ : Letters H → G → ZMod p) (x : Letters H → G) : Prop :=
  ∀ i j, χ i (x j) = delta p i j

def Skew (q : ℕ) (χ : Letters H → G → ZMod p) : Prop :=
  ∀ t : Test p G, ∃ s : Test p G, Function.Surjective s.f ∧
    (∀ g h, s.f g = s.f h → t.f g = t.f h) ∧
    ∃ N : Subgroup s.T, N.Normal ∧ ∃ x : Letters H → G, Marked χ x ∧
      s.f (x (none,false)) ∈ N ∧ (∀ i : H, ∀ b, s.f (x (some i,b)) ∈ N) ∧
      (∀ v ∈ N, ∀ n : ℤ,
         (v*s.f (x (none,true)))^n ∈ N → (v*s.f (x (none,true)))^n = 1) ∧
      s.f ((relation H q).word x) ∈ ⁅N,N⁆

namespace Recorder
variable {R : Recorder p H G}
theorem each (hq : p ∣ q) (hl : ∀ i, IsLocallyConstant (R.χ i))
    (hb : ∀ i j, IsLocallyConstant (R.β i j))
    (hd : ∀ w, R.dual w → Detects p w)
    (hk : Skew q R.χ) (t : Test p G) :
    ∃ x, R.dual x ∧ (relation H q).word (t.f ∘ x) = 1 := by
  obtain ⟨s,hs,he,N,hN,x,hx,h₀,h₁,h₂,h₃⟩ := hk (R.extendTest t hl hb)
  have hsig (g k : G) (h : s.f g = s.f k) : R.signature g = R.signature k :=
    R.congruent.eq.mp (congrArg Prod.snd (he g k h))
  obtain ⟨S,hS⟩ := descend hs hsig
  have hm (w : Letters H → G) : S.dual (s.f ∘ w) ↔ R.dual w := by
    unfold dual
    simp only [Function.comp_apply,hS]
  have hg (w) (hw : S.dual w) : Generates w := by
    choose z hz using fun i ↦ hs (w i)
    have hz' : s.f ∘ z = w := funext hz
    have hw' := hd z ((hm z).mp (hz'.symm ▸ hw))
    intro B hB
    have h := hw'.image s.primary s.f s.locally B (fun i ↦ by rw [hz];exact hB i)
    exact top_unique ((s.f.range_eq_top_of_surjective hs).ge.trans h)
  rw [word_map] at h₃
  obtain ⟨y,hy,hw⟩ := S.solve s.primary hq ((hm x).mpr hx) hg h₀ h₁ h₂ h₃
  choose z hz using fun i ↦ hs (y i)
  have hz' : s.f ∘ z = y := funext hz
  refine ⟨z,(hm z).mp (hz'.symm ▸ hy),?_⟩
  rw [←word_map,←map_one t.f]
  exact congrArg Prod.fst (he _ _ (by rw [word_map,hz',hw,map_one]))
end Recorder

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMFrame
section

/-! # A presentation criterion via first characters and the cyclotomic abelianizations -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ} [Fact p.Prime]

open Ordinary Ordinary.Relation AtCoefficient.Demushkin.Primary
variable [Fintype H]

abbrev Coordinates (p : ℕ) (H G : Type u) [Group G] [TopologicalSpace G] [Fintype H] :=
  Basis (Letters H) (ZMod p) (Ch p G)

namespace Coordinates
variable (A : Coordinates p H G)

def χ (i : Letters H) := (A i).val

theorem eval_sum (w : Letters H → G) (hw : Marked A.χ w) (c : Letters H → ZMod p) (j : Letters H) :
    Ch.eval (w j) (∑ i, c i • A i) = c j := by
  have he (i) : Ch.eval (w j) (A i) = delta p i j := hw i j
  simp [map_sum,map_smul,he,delta,mul_ite]

theorem free (w : Letters H → G) (hw : Marked A.χ w) : FreeValues p w :=
  fun c ↦ ⟨∑ i, c i • A i,A.eval_sum w hw c⟩

theorem eval_repr (w : Letters H → G) (hw : Marked A.χ w) (a : Ch p G) (j : Letters H) :
    a.val (w j) = A.repr a j := by
  have h := A.eval_sum w hw (A.repr a) j
  rw [A.sum_repr] at h
  exact h

theorem detects (w : Letters H → G) (hw : Marked A.χ w) : Detects p w := by
  intro a ha
  apply A.repr.injective
  rw [map_zero]
  ext j
  exact (A.eval_repr w hw a j).symm.trans (ha j)

def Standard : Prop := ∀ i j, Primitive (fun g h ↦
  A.χ i g * A.χ j h - eps p i j * A.χ (none,false) g * A.χ (none,true) h)

theorem recorded (h : A.Standard) :
    ∃ R : Recorder p H G, R.χ = A.χ ∧ ∀ i j, IsLocallyConstant (R.β i j) := by
  choose b hl hh using (show ∀ i j, ∃ b : G → ZMod p, IsLocallyConstant b ∧ ∀ g k,
      A.χ i g * A.χ j k - eps p i j * A.χ (none,false) g * A.χ (none,true) k =
        b g + b k - b (g*k) from h)
  refine ⟨⟨A.χ,fun i ↦ Ch.mul (A i),fun i j g ↦ -(b i j g),?_⟩,rfl,fun i j ↦ (hl i j).neg⟩
  intro i j g k
  have he := hh i j g k
  change -(b i j (g*k)) = -(b i j g) + -(b i j k) + A.χ i g * A.χ j k -
    eps p i j * A.χ (none,false) g * A.χ (none,true) k
  rw [add_sub_assoc,he]
  abel

theorem presentation [CompactSpace G] [IsTopologicalGroup G] (hq : p ∣ q)
    (hs : A.Standard)
    (hz : SpansSecond (A (none,false)) (A (none,true))) (hk : Skew q A.χ) :
    ∃ x : Letters H → Q p G, Presented p (relation H q) x := by
  obtain ⟨R,he,hb⟩ := A.recorded hs
  have hl : ∀ i, IsLocallyConstant (R.χ i) := he.symm ▸ fun i ↦ Ch.lc (A i)
  have hd : ∀ w, R.dual w → Detects p w := by
    intro w hw
    apply A.detects w
    rw [←he]
    exact hw
  obtain ⟨w,hw,hw'⟩ := compact R hl (Recorder.each hq hl hb hd (he.symm ▸ hk))
  have hm : Marked A.χ w := by rw [←he];exact hw
  let M : MarkedCup w p :=
    ⟨A (none,false),A (none,true), (hm _ _).trans (if_pos rfl),
      (hm _ _).trans (if_pos rfl),(hm _ _).trans (if_neg (by simp)),
      fun i b ↦ (hm _ _).trans (if_neg (by simp)),hz,A.free w hm,A.detects w hm⟩
  exact ⟨_,M.presentation hq hw'⟩
end Coordinates

#print axioms BUFM.PositiveBG.ProPresentation.Coordinates.presentation

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMPoints
section


/-! # Every prime-field character functional is represented by a group element -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ} [Fact p.Prime]

open Ordinary Ordinary.Relation AtCoefficient.Demushkin.Primary
variable [Fintype H]

namespace Coordinates
variable (A : Coordinates p H G)

omit [Fintype H] in
theorem point [FiniteDimensional (ZMod p) (Ch p G)] (c : Module.Dual (ZMod p) (Ch p G)) :
    ∃ g : G, Ch.eval g = c := by
  let E : Additive G →+ Module.Dual (ZMod p) (Ch p G) := AddMonoidHom.mk'
    (fun g ↦ Ch.eval g.toMul) fun g h ↦ LinearMap.ext fun a ↦ Ch.mul a _ _
  let W := AddSubgroup.toZModSubmodule p E.range
  have hW : W = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply bot_unique
    intro φ hφ
    obtain ⟨a,rfl⟩ := (Module.evalEquiv (ZMod p) (Ch p G)).surjective φ
    have ha : a = 0 := by
      apply Subtype.ext
      funext g
      exact (W.mem_dualAnnihilator _).mp hφ (Ch.eval g) ⟨.ofMul g,rfl⟩
    rw [ha,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨g,hg⟩ := (show c ∈ E.range from show c ∈ W from hW.ge Submodule.mem_top)
  exact ⟨g.toMul,hg⟩

theorem has_marked : ∃ x, Marked A.χ x := by
  haveI : FiniteDimensional (ZMod p) (Ch p G) := Module.Finite.of_basis A
  choose x hx using fun i ↦ point (A.coord i)
  refine ⟨x,fun i j ↦ ?_⟩
  change Ch.eval (x j) (A i) = _
  rw [hx]
  change A.repr (A i) j = _
  simp [delta,Finsupp.single_apply]
end Coordinates

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMRung
section

/-! # The cyclic quotient on an oriented Kummer character -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ} [Fact p.Prime]

open Ordinary Ordinary.Relation AtCoefficient.Demushkin.Primary
variable [Fintype H] {k m : ℕ} {U : Subgroup G} {y : G} {a : Ch p G}

structure Rung (k : ℕ) (a : Ch p G) (U : Subgroup G) (y : G) : Prop where
  normal : U.Normal
  opened : IsOpen (U : Set G)
  full : ∀ g : G, ∃ n : ℕ, (g*(y^n)⁻¹) ∈ U
  order : ∀ n : ℕ, y^n ∈ U ↔ p^k ∣ n
  invisible : ∀ z ∈ U, a.val z = 0
  first : a.val y = 1

namespace Rung
variable (h : Rung k a U y)
include h

theorem adjust (g t : G) (he : a.val g = a.val t) :
    ∃ v ∈ U, ∀ c : Ch p G, c.val (v*t) = c.val g := by
  obtain ⟨n,hn⟩ := h.full (g*t⁻¹)
  refine ⟨_,hn,?_⟩
  have hz := h.invisible _ hn
  rw [Ch.mul,Ch.mul,Ch.inv,Ch.inv,Ch.pow,he,h.first,add_neg_cancel,
    zero_add,mul_one,neg_eq_zero] at hz
  intro c
  rw [Ch.mul,Ch.mul,Ch.mul,Ch.inv,Ch.inv,Ch.pow,hz,zero_mul]
  abel

theorem quotient_pow : ∀ g : G, g^(p^k) ∈ U := by
  haveI := h.normal
  let f := QuotientGroup.mk' U
  intro g
  obtain ⟨n,hn⟩ := h.full g
  have he : f (g*(y^n)⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hn
  rw [map_mul,map_inv,mul_inv_eq_one] at he
  have hy : f (y^(p^k)) = 1 := (QuotientGroup.eq_one_iff _).mpr ((h.order _).mpr dvd_rfl)
  apply (QuotientGroup.eq_one_iff _).mp
  change f _ = _
  rw [map_pow,he,map_pow,←pow_mul,mul_comm n,pow_mul,←map_pow,hy,one_pow]

theorem divides (v : G) (hv : v ∈ U) (n : ℕ) (hn : (v*y)^n ∈ U) : p^k ∣ n := by
  haveI := h.normal
  let f := QuotientGroup.mk' U
  have he : f ((v*y)^n) = 1 := (QuotientGroup.eq_one_iff _).mpr hn
  rw [map_pow,map_mul,show f v = 1 from (QuotientGroup.eq_one_iff _).mpr hv,
    one_mul,←map_pow] at he
  exact (h.order _).mp ((QuotientGroup.eq_one_iff _).mp he)
end Rung

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMRefinement
section

/-! # An oriented quotient whose generator has its prescribed order on every lift -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ} [Fact p.Prime]

open Ordinary Ordinary.Relation AtCoefficient.Demushkin.Primary
variable [Fintype H] {k m : ℕ} {U : Subgroup G} {y : G} {a : Ch p G}

omit [Fact p.Prime] in
theorem finite_epi [CompactSpace G] {f : G →* T}
    (hl : IsLocallyConstant f) (hs : Function.Surjective f) : Finite T :=
  Set.finite_univ_iff.mp (hs.range_eq ▸ hl.range_finite)

omit [Fact p.Prime] in
theorem lc_mk [IsTopologicalGroup G] (W : Subgroup G) [W.Normal] (ho : IsOpen (W : Set G)) :
    IsLocallyConstant (QuotientGroup.mk' W) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨{t : G | t*g⁻¹ ∈ W},ho.preimage (continuous_id.mul (continuous_const (y:=g⁻¹))),
    show g*g⁻¹ ∈ W by rw [mul_inv_cancel];exact W.one_mem,?_⟩
  intro z hz
  have he : QuotientGroup.mk' W (z*g⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hz
  rwa [map_mul,map_inv,mul_inv_eq_one] at he

theorem uniform_bound (t : Test p G) : ∃ m : ℕ, ∀ k ≥ m, ∀ g : G, t.f g^(p^k) = 1 := by
  obtain ⟨m,hm⟩ := t.primary.exists_card_eq
  refine ⟨m,fun k hk g ↦ ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add,←hm,pow_mul,pow_card_eq_one',one_pow]

theorem Rung.refinement [IsTopologicalGroup G] [CompactSpace G] (h : Rung k a U y)
    (t : Test p G) (hk : ∀ g : G, t.f g^(p^k) = 1) :
    ∃ s : Test p G, Function.Surjective s.f ∧
      (∀ g h, s.f g = s.f h → t.f g = t.f h) ∧ s.f.ker ≤ U ∧
      ∀ z : s.T, z^(p^k) = 1 := by
  haveI := h.normal
  let W := U ⊓ t.f.ker
  let f := QuotientGroup.mk' W
  have ho : IsOpen (W : Set G) := h.opened.inter (t.locally.isOpen_fiber 1)
  have hl : IsLocallyConstant f := lc_mk W ho
  have hs : Function.Surjective f := QuotientGroup.mk'_surjective _
  haveI : Finite (G ⧸ W) := finite_epi hl hs
  have he : ∀ z : G ⧸ W, z^(p^k) = 1 := by
    intro z
    obtain ⟨g,rfl⟩ := hs z
    rw [←map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨h.quotient_pow g,
      MonoidHom.mem_ker.mpr (by rw [map_pow,hk])⟩
  refine ⟨⟨_,fun z ↦ ⟨k,he z⟩,f,hl⟩,hs,?_,?_,he⟩
  · intro g w e
    have hv : g*w⁻¹ ∈ W := (QuotientGroup.eq_one_iff _).mp (show f (g*w⁻¹)=1 by
      rw [map_mul,map_inv,e,mul_inv_cancel])
    have h' := MonoidHom.mem_ker.mp hv.2
    rwa [map_mul,map_inv,mul_inv_eq_one] at h'
  exact (QuotientGroup.ker_mk' W).le.trans inf_le_left

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMOriented
section

/-! # The split cyclic lift and the abelianized relation on any marked tuple -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ} [Fact p.Prime]

open Ordinary Ordinary.Relation AtCoefficient.Demushkin.Primary
variable [Fintype H] {k m : ℕ} {U : Subgroup G} {y : G} {a : Ch p G}

theorem Rung.disjoint (h : Rung k a U y) {f : G →* T}
    (hf : f.ker ≤ U) (hk : ∀ z : T, z^(p^k) = 1)
    (v : T) (hv : v ∈ U.map f) (n : ℤ) (hn : (v*f y)^n ∈ U.map f) :
    (v*f y)^n = 1 := by
  obtain ⟨b,hb,rfl⟩ := hv
  have he (j : ℕ) (hj : (f b*f y)^j ∈ U.map f) : (f b*f y)^j = 1 := by
    rw [←map_mul,←map_pow] at hj
    have hu : (b*y)^j ∈ U := (Subgroup.comap_map_eq_self hf).le hj
    obtain ⟨r,rfl⟩ := h.divides b hb j hu
    rw [pow_mul,hk,one_pow]
  cases n with
  | ofNat j => rw [Int.ofNat_eq_coe,zpow_natCast] at hn ⊢;exact he j hn
  | negSucc j =>
    rw [zpow_negSucc,Subgroup.inv_mem_iff] at hn
    rw [zpow_negSucc,he _ hn,inv_one]

omit [Fact p.Prime] [Fintype H] in
theorem derived_blocks {N : Subgroup T} {x : Letters H → T}
    (ht : ∀ i : H, ∀ b, x (some i,b) ∈ N) (s : List H) :
    blocks x s ∈ ⁅N,N⁆ := by
  induction s with
  | nil => exact Subgroup.one_mem _
  | cons a s ih => exact Subgroup.mul_mem _ (bracket_mem (ht a false) (ht a true)) ih

omit [Fact p.Prime] in
theorem derived_word {N : Subgroup T} [N.Normal] {x : Letters H → T}
    (hx : x (none,false) ∈ N) (ht : ∀ i : H, ∀ b, x (some i,b) ∈ N)
    {z v : T} (hv : v ∈ N) (he : x (none,true) = v*z)
    (hw : x (none,false)^q * bracket (x (none,false)) z ∈ ⁅N,N⁆) :
    (relation H q).word x ∈ ⁅N,N⁆ := by
  rw [word_eq,he,bracket_right,←mul_assoc,←mul_assoc]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hw
    ((inferInstance : ⁅N,N⁆.Normal).conj_mem' _ (bracket_mem hx hv) z)) (derived_blocks ht _)

end BUFM.PositiveBG.ProPresentation
end

end
