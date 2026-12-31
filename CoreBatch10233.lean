import KDHighLift
import KDBidual
import CoreBatch10112
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import BUFM.MaximalCharacter
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Group
import BUFM.DemuWord
import BUFM.DemuSlots
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace


-- KDWeight
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}

variable (W : Marks G) {i : M →+ N} {q : N →+ L}

def Marks.weight (A : Action G M) := ratio A / W.score A

lemma Marks.weight_pos [Finite M] (a : Bounded A) : 0 < W.weight A :=
  div_pos a.pos (W.score_pos _)

lemma Marks.correct_iff [Finite M] (a : Bounded A) : W.Correct A ↔ W.weight A = 1 :=
  ⟨fun h => (div_eq_one_iff_eq (W.score_pos _).ne').mpr h.2,
    fun h => ⟨a,(div_eq_one_iff_eq (W.score_pos _).ne').mp h⟩⟩

namespace Sequence
variable (s : Sequence A B C i q)
include s

lemma defect_of_lift (h : Liftable W s) (o : W.Onto C) :
    s.defect = Nat.card (s.Missing W) := by
  have hi : Function.Injective (s.gap W) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    obtain ⟨y,rfl⟩ := onto _ _ z
    intro hy
    have he : s.residue W y = 0 := (s.measure_eval W y).symm.trans hy
    exact (QuotientAddGroup.eq_zero_iff _).mpr (h y ((s.residue_zero W _).mp he))
  exact Nat.card_congr (Equiv.ofBijective _ ⟨hi,s.gap_onto W o⟩)

lemma weight_of_lift (a : Bounded A) (c : Bounded C)
    (h : Liftable W s) (o : W.Onto C) : W.weight B = W.weight A * W.weight C := by
  unfold Marks.weight
  rw [div_mul_div_comm,← s.ratio_mul a c,← s.score_mul,← s.defect_of_lift W h o]
  exact (mul_div_mul_right _ _ (by exact_mod_cast (s.defect_pos c).ne')).symm

lemma correct [Finite M] [Finite N] [Finite L] (a : W.Correct A) (c : W.Correct C)
    (h : High W A) (o : W.Onto C) : W.Correct B := by
  rw [W.correct_iff (s.bounded a.1 c.1),s.weight_of_lift W a.1 c.1 (s.lift_of_high W h) o,
    (W.correct_iff a.1).mp a,(W.correct_iff c.1).mp c,mul_one]

lemma split_lift (r : L →+ N) (hr : LocalRank.Equivariant C B r)
    (he : ∀ x, q (r x) = x) : Liftable W s := by
  intro z _
  refine ⟨qTwo _ (push hr z),?_⟩
  rw [down_apply]
  exact congrArg (qTwo C) (Subtype.ext (funext fun g => funext fun k => he _))

lemma split_defect (r : L →+ N) (hr : LocalRank.Equivariant C B r)
    (he : ∀ x, q (r x) = x) : s.defect = 1 := by
  rw [s.defect_eq]
  intro x
  obtain ⟨z,rfl⟩ := onto _ _ x
  exact ⟨qTwo _ (push hr z),by
    rw [down_apply]
    exact congrArg (qTwo C) (Subtype.ext (funext fun g => funext fun k => he _))⟩

lemma split_missing (r : L →+ N) (hr : LocalRank.Equivariant C B r)
    (he : ∀ x, q (r x) = x) : Nat.card (s.Missing W) = 1 := by
  rw [Missing,Nat.card_pi]
  apply Finset.prod_eq_one
  intro y _
  change (s.fixedMap W y).range.index = 1
  rw [AddSubgroup.index_eq_one,AddMonoidHom.range_eq_top]
  intro x
  exact ⟨⟨r x.val,(W.plus_iff _ _ _).mpr ((hr _ _).symm.trans
    (congrArg r ((W.plus_iff _ _ _).mp x.property)))⟩,Subtype.ext (he _)⟩

lemma split_correct (a : W.Correct A) (c : W.Correct C)
    (r : L →+ N) (hr : LocalRank.Equivariant C B r)
    (he : ∀ x, q (r x) = x) : W.Correct B := by
  refine ⟨s.bounded a.1 c.1,?_⟩
  have e := s.ratio_mul a.1 c.1
  rw [a.2,c.2,← s.score_mul W,s.split_defect r hr he,s.split_missing W r hr he,
    Nat.cast_one,mul_one,mul_one] at e
  exact e

end Sequence
end BUFM.PositiveBG.Signed
end

end


-- KDAdjust
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
variable {i : M →+ N} {q : N →+ L} {b : G → G → N} {c : G → G → G → N}
namespace Sequence
variable (s : Sequence A B C i q)
include s

lemma discrepancy (W : Marks G) (hc : ∀ y, VanishesAt B c (W.t y))
    (eb : ∀ g h k, q (d₂ B b g h k) = q (c g h k)) :
    ∃ m : W.Y → N, (∀ y, B (W.t y) (m y) - m y =
      Delta c (W.t y) - Delta (d₂ B b) (W.t y)) ∧
      ∀ y, q (m y) ∈ W.plus C y := by
  choose m hm using hc
  let x := fun y => b (W.t y) (W.t y) - B (W.t y) (b 1 1)
  have he (y : W.Y) : B (W.t y) (m y - x y) - (m y - x y) =
      Delta c (W.t y) - Delta (d₂ B b) (W.t y) := by
    rw [← hm,← delta_bound B _ (W.sq y),map_sub]
    unfold x
    abel
  refine ⟨fun y => m y - x y,he,fun y => ?_⟩
  rw [W.plus_iff,← s.right,← sub_eq_zero,← map_sub,he]
  simp only [Delta,map_sub,map_add,eb,sub_self]

lemma correct_one {t : G} (ht : t*t = 1) (d : G → G → N) (m : N) (r : L)
    (he : B t m - m = Delta c t - Delta (d₂ B b) t)
    (hr : q (d t t) - C t (q (d 1 1)) - q m = r + C t r) :
    ∃ x : M, i (A t x - x) = Delta c t - Delta (d₂ B (b + d)) t := by
  obtain ⟨a,rfl⟩ := s.sur r
  let w := m - (d t t - B t (d 1 1)) + (a + B t a)
  have hw : q w = 0 := by
    unfold w
    rw [map_add,map_sub,map_sub,map_add,s.right,s.right] 
    rw [← sub_eq_zero] at hr
    exact Eq.trans (by abel) (neg_eq_zero.mpr hr)
  obtain ⟨x,hx⟩ := (s.seq _).mp hw
  refine ⟨x,?_⟩
  rw [map_sub,s.left,hx,← delta_bound B _ ht]
  rw [← delta_bound B _ ht,← sub_eq_zero] at he
  rw [← sub_eq_zero]
  simp only [w,Pi.add_apply,map_sub,map_add,← act_mul,ht,map_one,AddMonoid.End.one_apply] at he ⊢
  exact Eq.trans (by abel) he

lemma adjust (W : Marks G) (o : W.Onto C) (hc : ∀ y, VanishesAt B c (W.t y))
    (hb : LC₂ b) (eb : ∀ g h k, q (d₂ B b g h k) = q (c g h k)) :
    ∃ d, LC₂ d ∧ (∀ g h k, q (d₂ B d g h k) = q (c g h k)) ∧
      ∀ y, W.t y ≠ 1 → ∃ x : M, i (A (W.t y) x - x) =
        Delta c (W.t y) - Delta (d₂ B d) (W.t y) := by
  obtain ⟨m,hm,hm'⟩ := s.discrepancy W hc eb
  obtain ⟨z,hz⟩ := o (fun y => ⟨q (m y),hm' y⟩)
  choose r hr using s.sur
  let d := fun g h => r (z.val g h)
  have hd : LC₂ d := z.property.1.comp r
  refine ⟨b+d,hb.add hd,?_,?_⟩
  · intro g h k
    rw [← eb]
    have he := z.property.2 g h k
    simp only [d₂,d,Pi.add_apply,map_sub,map_add,s.right _ _,hr] at he ⊢
    rw [← sub_eq_zero]
    exact Eq.trans (by abel) he
  · intro y hy
    obtain ⟨a,ha⟩ := hz y hy
    apply s.correct_one (W.sq y) d (m y) a (hm y)
    unfold d
    rw [hr,hr]
    exact ha
end Sequence
end BUFM.PositiveBG.Signed
end

end


-- KDHighExt
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
variable {i : M →+ N} {q : N →+ L} {c : G → G → G → N}
namespace Sequence
variable (s : Sequence A B C i q)
include s

lemma first_lift (W : Marks G) (hC : High W C)
    (hc : LC₃ c) (he : ∀ g h k l, d₃ B c g h k l = 0)
    (hv : ∀ y, VanishesAt B c (W.t y)) :
    ∃ b, LC₂ b ∧ ∀ g h k, q (d₂ B b g h k) = q (c g h k) := by
  let d := fun g h k => q (c g h k)
  have hd (g h k l : G) : d₃ C d g h k l = 0 := by
    simpa only [d₃,d,map_add,map_sub,s.right _ _,map_zero] using congrArg q (he g h k l)
  have hw (y : W.Y) : VanishesAt C d (W.t y) := by
    obtain ⟨m,hm⟩ := hv y
    refine ⟨q m,?_⟩
    rw [← s.right,← map_sub,hm]
    simp only [Delta,d,map_add]
  obtain ⟨a,ha,ea⟩ := hC d (hc.comp q) hd hw
  choose r hr using s.sur
  refine ⟨fun g h => r (a g h),ha.comp r,?_⟩
  intro g h k
  simp only [d₂,map_sub,map_add,s.right _ _,hr]
  exact congrFun (congrFun (congrFun ea g) h) k

theorem high (W : Marks G) (hA : High W A) (hC : High W C) (o : W.Onto C) :
    High W B := by
  intro c hc he hv
  obtain ⟨b,hb,eb⟩ := s.first_lift W hC hc he hv
  obtain ⟨d,hd,ed,ht⟩ := s.adjust W o hv hb eb
  let a := fun g h k => Function.invFun i (c g h k - d₂ B d g h k)
  have ha : LC₃ a := (hc.sub (d_two_lc s.lc hd)).comp (Function.invFun i)
  have ea (g h k : G) : i (a g h k) = c g h k - d₂ B d g h k :=
    Function.invFun_eq ((s.seq _).mp (by rw [map_sub,ed,sub_self]))
  have he' (g h k l : G) : d₃ A a g h k l = 0 := by
    apply s.inj
    have u := (congrArg₂ (· - ·) (he g h k l) (d₃_d₂ B d g h k l)).trans (sub_zero _)
    simp only [d₃,map_zero,map_add,map_sub,s.left _ _,ea] at u ⊢
    exact Eq.trans (by abel) u
  have hv' (y : W.Y) : VanishesAt A a (W.t y) := by
    by_cases h : W.t y = 1
    · rw [h]
      exact at_one _ he'
    obtain ⟨m,hm⟩ := ht y h
    refine ⟨m,s.inj ?_⟩
    rw [hm]
    simp only [Delta,map_add,ea]
    abel
  obtain ⟨f,hf,ef⟩ := hA a ha he' hv'
  refine ⟨fun g h => d g h + i (f g h),hd.add (hf.comp i),?_⟩
  funext g h k
  have eq := ea g h k
  rw [← ef,← sub_eq_zero] at eq
  rw [← sub_eq_zero]
  simp only [d₂,map_sub,map_add,s.left _ _] at eq ⊢
  exact Eq.trans (by abel) eq

end Sequence
#print axioms Sequence.high
end BUFM.PositiveBG.Signed
end

end


-- KDPrimary
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
variable (A : Action G M) (n : ℕ)
def multiples : AddSubgroup M := (n • AddMonoidHom.id M).range
lemma times (m : M) : n • m ∈ multiples (M:=M) n := ⟨m,rfl⟩

def timesAction : Action G (multiples (M:=M) n) where
  toFun g := {
    toFun := fun m => ⟨A g m.val,by
      obtain ⟨x,hx⟩ := m.property
      rw [← hx]
      exact ⟨A g x,(map_nsmul (A g) n x).symm⟩⟩
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
    map_zero' := Subtype.ext (map_zero _) }
  map_one' := by
    apply AddMonoidHom.ext
    intro m
    exact Subtype.ext (DFunLike.congr_fun (map_one A) _)
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro m
    exact Subtype.ext (act_mul A g h m.val)

lemma times_lc (ha : IsLocallyConstant A) : IsLocallyConstant (timesAction A n) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨_,ha.isOpen_fiber (A x),rfl,?_⟩
  intro y hy
  exact AddMonoidHom.ext fun z => Subtype.ext (DFunLike.congr_fun (show A y = A x from hy) _)

lemma times_eq : LocalRank.Equivariant (timesAction A n) A (multiples n).subtype :=
  fun _ _ => rfl

theorem p_extension {p b : ℕ} [Finite M] (ha : IsLocallyConstant A)
    (hm : ∀ x, p^(b+1) • x = (0:M)) :
    ∃ (N : Type u) (_ : AddCommGroup N) (_ : Finite N) (L : Type u)
      (_ : AddCommGroup L) (_ : Finite L) (B : Action G N) (C : Action G L)
      (i : N →+ M) (q : M →+ L),
      Sequence B A C i q ∧ IsLocallyConstant B ∧ IsLocallyConstant C ∧
      (∀ x, p^b • x = (0:N)) ∧ ∀ x, p^1 • x = (0:L) := by
  let h := times_eq A p
  let f : multiples p →+ M := (multiples p).subtype
  have s := inducedSequence h Subtype.val_injective ha
  refine ⟨_,_,inferInstance,_,_,inferInstance,_,_,_,_,s,times_lc A p ha,induced_lc h ha,?_,?_⟩
  · intro x
    obtain ⟨m,he⟩ := x.property
    apply Subtype.ext
    change p^b • x.val = (0:M)
    rw [← he]
    change p^b • p • m = 0
    rw [← mul_smul,← pow_succ,hm]
  · intro x
    obtain ⟨m,rfl⟩ := s.sur x
    rw [pow_one,← map_nsmul]
    exact (s.seq _).mpr ⟨⟨_,times p m⟩,rfl⟩

variable {A} {p : ℕ} [Fact p.Prime] {W : Marks G}
def All (W : Marks G) (p b : ℕ) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M),
    IsLocallyConstant A → (∀ x, p^b • x = (0:M)) → W.Correct A

def AllHigh (W : Marks G) (p b : ℕ) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M),
    IsLocallyConstant A → (∀ x, p^b • x = (0:M)) → High W A

theorem higher (o : Marked W p 1) (h : AllHigh W p 1) : ∀ {b : ℕ}, 0 < b → AllHigh W p b := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => exact h
  | succ b _ ih =>
    intro M _ _ A ha hm
    obtain ⟨N,iN,fN,L,iL,fL,B,C,i,q,t,hB,hC,hn,hl⟩ := p_extension A ha hm
    exact t.high W (ih _ _ hB hn) (h _ _ hC hl) (o _ _ hC hl)

theorem primary (o : Marked W p 1) (h : AllHigh W p 1) (e : All W p 1) :
    ∀ {b : ℕ}, 0 < b → All W p b := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => exact e
  | succ b hb ih =>
    intro M _ _ A ha hm
    obtain ⟨N,iN,fN,L,iL,fL,B,C,i,q,t,hB,hC,hn,hl⟩ := p_extension A ha hm
    exact t.correct W (ih _ _ hB hn) (e _ _ hC hl) (higher o h hb _ _ hB hn) (o _ _ hC hl)

#print axioms higher
#print axioms primary
end BUFM.PositiveBG.Signed
end

end


-- KDPerfect
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Mirror
variable {p : ℕ} [Fact p.Prime]
def basis (hn : Nat.card N = p) : N ≃+ ZMod p := by
  have h := (zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card hn)).symm
  rwa [hn] at h

lemma scalar_k (hn : Nat.card N = p) : Killed p N := by
  intro n
  rw [← hn]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)

def evaluation (M N : Type u) [AddCommGroup M] [AddCommGroup N] :
    M →+ (M →+ N) →+ N :=
  AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun f => f m) (fun _ _ => rfl))
    fun x y => AddMonoidHom.ext fun f => map_add f x y

def transform {T : Type*} [AddCommGroup T] (M : Type u) [AddCommGroup M] (e : N ≃+ T) :
    (M →+ N) ≃+ (M →+ T) where
  toFun f := e.toAddMonoidHom.comp f
  invFun g := e.symm.toAddMonoidHom.comp g
  left_inv f := AddMonoidHom.ext fun x => e.symm_apply_apply _
  right_inv f := AddMonoidHom.ext fun x => e.apply_symm_apply _
  map_add' f g := AddMonoidHom.ext fun x => map_add e (f x) (g x)

lemma perfect [Finite M] (h : Killed p M) (hn : Nat.card N = p) :
    Function.Bijective (evaluation M N) := by
  let e := basis hn
  let t := transform M e
  have r := Orbit.reflexive p h
  constructor
  · intro x y hx
    apply r.1
    apply AddMonoidHom.ext
    intro f
    obtain ⟨f,rfl⟩ := t.surjective f
    exact congrArg e (DFunLike.congr_fun hx f)
  · intro g
    obtain ⟨x,hx⟩ := r.2 (e.toAddMonoidHom.comp (g.comp t.symm.toAddMonoidHom))
    refine ⟨x,AddMonoidHom.ext fun f => e.injective ?_⟩
    have h' := DFunLike.congr_fun hx (t f)
    change e (f x) = e (g (t.symm (t f))) at h'
    rw [t.symm_apply_apply] at h'
    exact h'

lemma eq (A : Action G M) (B : Action G N) :
    LocalRank.Equivariant A (dual (dual A B) B) (evaluation M N) := by
  intro g m
  apply AddMonoidHom.ext
  intro f
  change f (A g m) = B g (B g⁻¹ (f (A g⁻¹⁻¹ m)))
  rw [← act_mul,mul_inv_cancel,inv_inv,map_one,AddMonoid.End.one_apply]
end Mirror
end BUFM.PositiveBG.Signed
end

end


-- DyadCount
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
variable {G : Type u} [Group G] {a b c g x y z : G}

variable [Finite G]
abbrev cn (a : G) := Nat.card (cen a)
abbrev nn (a : G) := Nat.card (cen a).normalizer

theorem club_subset (a : G) : club a ⊆ (Set.univ \ {1} : Set G) :=
  fun _ h ↦ ⟨trivial,h.1⟩

theorem cn_dvd_nn (a : G) : cn a ∣ nn a := Subgroup.card_dvd_of_le (cen a).le_normalizer

theorem cn_le (a : G) : cn a ≤ Nat.card G :=
  Nat.card_le_card_of_injective _ (Subtype.val_injective (p:=fun x ↦ x ∈ cen a))

theorem cn_min (ha : a ≠ 1) : 2 ≤ cn a := by
  have ne : (1 : cen a) ≠ ⟨a, mem_cen.mpr rfl⟩ := fun h ↦ ha (congrArg Subtype.val h).symm
  haveI := nontrivial_of_ne _ _ ne
  letI := Fintype.ofFinite (cen a)
  rw [cn,Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance

theorem club_bound (h : TransitiveCommute G) (ha : a ≠ 1) (hb : b ≠ 1)
    (e : b ∉ club a) : (club a).ncard + (club b).ncard < Nat.card G := by
  have m := Set.ncard_le_ncard (Set.union_subset (club_subset a) (club_subset b))
  rw [Set.ncard_union_eq (h.disjoint ha hb e),
    Set.ncard_diff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ] at m
  have := Nat.card_pos (α:=G)
  omega

theorem cn_mul (h : TransitiveCommute G) (ha : a ≠ 1) :
    (club a).ncard * nn a + Nat.card G = Nat.card G * cn a := by
  have c := h.club_card ha
  change (club a).ncard * nn a = Nat.card G * (cn a - 1) at c
  rw [c,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ cn a from le_trans (by decide) (cn_min ha))]

theorem odd_commute (h : TransitiveCommute G) (n : ∀ a : G, a ≠ 1 → nn a = cn a)
    (x y : G) : x*y = y*x := by
  by_cases hx : x = 1
  · simp [hx]
  have lower (a : G) (ha : a ≠ 1) : Nat.card G ≤ 2*(club a).ncard := by
    have e := cn_mul h ha
    rw [n a ha] at e
    have ge := Nat.mul_le_mul_left (Nat.card G) (cn_min ha)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < cn a by have := cn_min ha; omega)
    nlinarith
  have eq : club x = Set.univ \ {1} := by
    apply Set.Subset.antisymm (club_subset _)
    intro z hz
    have hn : z ≠ 1 := hz.2
    apply Classical.byContradiction
    intro he
    have bad := club_bound h hx hn he
    have blo := lower z hn
    have alo := lower x hx
    omega
  have e := cn_mul h hx
  rw [n x hx,eq,Set.ncard_diff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ] at e
  have all : Nat.card G = cn x := by
    have a := Nat.card_pos (α:=G)
    rw [← Nat.sub_add_cancel (show 1 ≤ Nat.card G by omega)] at e
    simp only [Nat.add_sub_cancel] at e
    have b : Nat.card G - 1 + 1 = Nat.card G := by omega
    nlinarith
  have eq' : (cen x : Set G) = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ]
    exact all.le
  exact mem_cen.mp (show y ∈ (cen x : Set G) from eq' ▸ trivial)

theorem third_lower (h : TransitiveCommute G) (hx : x ≠ 1) (c : 3 ≤ cn x)
    (d : nn x ≤ 2*cn x) : Nat.card G ≤ 3*(club x).ncard := by
  have e := cn_mul h hx
  have l := Nat.mul_le_mul_left (club x).ncard d
  have g := Nat.mul_le_mul_left (Nat.card G) c
  apply Nat.le_of_mul_le_mul_right _ (show 0 < cn x by omega)
  nlinarith

theorem twice (h : TransitiveCommute G) (hx : x ≠ 1) (c : 3 ≤ cn x)
    (d : nn x ≤ 2*cn x) (sm : 2*(club x).ncard < Nat.card G) : nn x = 2*cn x := by
  have e := cn_mul h hx
  have g := Nat.mul_le_mul_left (Nat.card G) c
  have gt : cn x < nn x := by
    by_contra! h'
    nlinarith [Nat.mul_le_mul_left (club x).ncard h', Nat.mul_lt_mul_of_pos_right sm
      (show 0 < cn x by omega)]
  obtain ⟨r,hr⟩ := cn_dvd_nn x
  have t : 1 < r := by
    by_contra! t
    nlinarith
  exact le_antisymm d (by rw [hr,mul_comm 2]; exact Nat.mul_le_mul_left _ t)

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadMatrix
section





set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
variable {G : Type u} [Group G] {a b c g x y z : G}
open Matrix
abbrev M₂ (k : Type u) := Matrix (Fin 2) (Fin 2) k
variable {k : Type v} [Field k] [CharP k 2]
    {X Y Z : M₂ k}

theorem matrix_ext₂ (a : X 0 0 = Y 0 0) (b : X 0 1 = Y 0 1) (c : X 1 0 = Y 1 0)
    (d : X 1 1 = Y 1 1) : X = Y := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [a,b,c,d]

theorem tr_identity : (1 : M₂ k).trace = 0 := by
  rw [trace_fin_two,one_apply_eq,one_apply_eq,CharTwo.add_self_eq_zero]

theorem sub_eq_tr (X : M₂ k) : X 0 0 - X 1 1 = X.trace := by
  rw [trace_fin_two,CharTwo.sub_eq_add]

theorem scalar_eq (d : X.det = 1) (a : X 0 1 = 0) (b : X 1 0 = 0)
    (c : X.trace = 0) : X = 1 := by
  have h : X 0 0 = X 1 1 := sub_eq_zero.mp ((sub_eq_tr X).trans c)
  rw [det_fin_two,a,h,zero_mul,sub_zero] at d
  have t : X 1 1 = 1 := by
    apply sub_eq_zero.mp
    exact sq_eq_zero_iff.mp (by
      rw [sub_sq,sq,d,one_pow,CharTwo.two_eq_zero,zero_mul,zero_mul,sub_zero,
        CharTwo.add_self_eq_zero])
  exact matrix_ext₂ (by rw [h,t,one_apply_eq]) (by simp [a])
    (by simp [b]) (by simp [t])

theorem comm_parameters (d : X.det = 1) (n : X ≠ 1) (e : X*Y=Y*X) :
    ∃ t : k, Y 0 1 = t*X 0 1 ∧ Y 1 0 = t*X 1 0 ∧ Y.trace = t*X.trace := by
  have a := congrArg (fun W : M₂ k ↦ W 0 0) e
  have b := congrArg (fun W : M₂ k ↦ W 0 1) e
  have c := congrArg (fun W : M₂ k ↦ W 1 0) e
  simp only [mul_apply,Fin.sum_univ_two] at a b c
  have f : X 0 1 * Y 1 0 = X 1 0 * Y 0 1 := by linear_combination a
  have g : X 0 1 * Y.trace = X.trace * Y 0 1 := by
    rw [← sub_eq_tr,← sub_eq_tr]
    linear_combination -b
  have h : X 1 0 * Y.trace = X.trace * Y 1 0 := by
    rw [← sub_eq_tr,← sub_eq_tr]
    linear_combination c
  by_cases s : X.trace = 0
  · by_cases p : X 0 1 = 0
    · have q : X 1 0 ≠ 0 := fun h ↦ n (scalar_eq d p h s)
      refine ⟨Y 1 0/X 1 0,?_,(div_mul_cancel₀ _ q).symm,?_⟩
      · rw [div_mul_eq_mul_div,eq_div_iff q,mul_comm,mul_comm (Y 1 0),f]
      · rw [div_mul_eq_mul_div,eq_div_iff q,mul_comm,mul_comm (Y 1 0),h]
    refine ⟨Y 0 1/X 0 1,(div_mul_cancel₀ _ p).symm,?_,?_⟩
    · rw [div_mul_eq_mul_div,eq_div_iff p,mul_comm,mul_comm (Y 0 1),f]
    · rw [div_mul_eq_mul_div,eq_div_iff p,mul_comm,mul_comm (Y 0 1),g]
  refine ⟨Y.trace/X.trace,?_,?_,(div_mul_cancel₀ _ s).symm⟩
  · rw [div_mul_eq_mul_div,eq_div_iff s,mul_comm,mul_comm Y.trace,g]
  · rw [div_mul_eq_mul_div,eq_div_iff s,mul_comm,mul_comm Y.trace,h]

theorem matrix_parameter {t : k} (e : Y 0 1 = t*X 0 1) (f : Y 1 0 = t*X 1 0)
    (g : Y.trace = t*X.trace) : ∃ u : k, Y=t • X + u • (1 : M₂ k) := by
  rw [← sub_eq_tr,← sub_eq_tr] at g
  refine ⟨Y 0 0 - t*X 0 0,matrix_ext₂ (by simp) (by simp [e]) (by simp [f]) ?_⟩
  simp only [add_apply,smul_apply,smul_eq_mul,one_apply_eq,mul_one]
  linear_combination -g

theorem comm_transfer (d : X.det = 1) (n : X ≠ 1) (e : X*Y=Y*X)
    (f : X*Z=Z*X) : Y*Z=Z*Y := by
  obtain ⟨t,h,i,j⟩ := comm_parameters d n e
  obtain ⟨u,rfl⟩ := matrix_parameter h i j
  rw [add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
    f,mul_one,one_mul]

theorem quadratic (d : X.det = 1) : X*X = X.trace • X + 1 := by
  have q : X 0 0 * X 1 1 - X 0 1 * X 1 0 = 1 := by rwa [← det_fin_two]
  rw [← sub_eq_tr]
  apply matrix_ext₂ <;> simp [mul_apply,Fin.sum_univ_two]
  · rw [CharTwo.sub_eq_add] at q ⊢
    linear_combination q - X 0 0 * CharTwo.add_self_eq_zero (X 1 1)
  · rw [CharTwo.sub_eq_add]; ring
  · rw [CharTwo.sub_eq_add]; ring
  · rw [CharTwo.sub_eq_add] at q ⊢
    linear_combination q - X 1 1 * CharTwo.add_self_eq_zero (X 0 0)

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadSL
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
variable {G : Type u} [Group G] {a b c g x y z : G}
open Matrix
variable {k : Type v} [Field k] [CharP k 2]
    {X Y Z : M₂ k}

theorem tr_shift {a : k} (d : X.det = 1) (d' : (X + a • (1 : M₂ k)).det = 1) :
    a = 0 ∨ a = X.trace := by
  simp [det_fin_two] at d d'
  rw [← sub_eq_zero (a:=a) (b:=X.trace),CharTwo.sub_eq_add,← mul_eq_zero,trace_fin_two]
  linear_combination d' - d

theorem comm_trace (d : X.det = 1) (d' : Y.det = 1) (n : X.trace ≠ 0)
    (h : X*Y=Y*X) (t : Y.trace = X.trace) : Y=X ∨ X*Y=1 := by
  obtain ⟨r,a,b,c⟩ := comm_parameters d (fun e ↦ n (e ▸ tr_identity)) h
  obtain rfl : r = 1 := mul_right_cancel₀ n (by rw [one_mul,← c,t])
  obtain ⟨u,h⟩ := matrix_parameter a b c
  rw [one_smul] at h
  subst Y
  rcases tr_shift d d' with rfl|rfl
  · exact .inl (by simp)
  right
  rw [mul_add,mul_smul_comm,mul_one,quadratic d,add_right_comm,← add_smul,
    CharTwo.add_self_eq_zero,zero_smul,zero_add]

structure Rep (G : Type u) (k : Type v) [Group G] [Field k] where
  a : G →* M₂ k
  inj : Injective a
  det : ∀ x, (a x).det = 1

namespace Rep
variable (ρ : Rep G k)

abbrev tr (x : G) := (ρ.a x).trace

theorem tr_conj (x g : G) : ρ.tr (g*x*g⁻¹) = ρ.tr x := by
  unfold tr
  rw [map_mul,map_mul,trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

theorem mul_iff {x y : G} : ρ.a x * ρ.a y = ρ.a y * ρ.a x ↔ x*y=y*x := by
  rw [← map_mul,← map_mul,ρ.inj.eq_iff]

include ρ in
theorem transitive : TransitiveCommute G := by
  intro x y hx hy e
  have n : ρ.a x ≠ 1 := fun h ↦ hx (ρ.inj (h.trans (map_one _).symm))
  have m : ρ.a y ≠ 1 := fun h ↦ hy (ρ.inj (h.trans (map_one _).symm))
  have p := ρ.mul_iff.mpr (mem_cen.mp e)
  ext z
  rw [mem_cen,mem_cen,← ρ.mul_iff,← ρ.mul_iff (x:=x)]
  exact ⟨comm_transfer (ρ.det _) m p.symm,comm_transfer (ρ.det _) n p⟩

theorem involution (x : G) : x*x = 1 ↔ ρ.tr x = 0 := by
  rw [← ρ.inj.eq_iff,map_mul,map_one,quadratic (ρ.det _),add_eq_right,smul_eq_zero]
  exact or_iff_left (show ρ.a x ≠ 0 from fun h ↦ by
    have := ρ.det x;rw [h,det_zero (by infer_instance)] at this;exact zero_ne_one this)

theorem regular (hx : ρ.tr x ≠ 0) : x ≠ 1 := by
  rintro rfl
  exact hx ((ρ.involution _).mp (by simp))

theorem cen_reg (hx : ρ.tr x ≠ 0) (hy : y ≠ 1) (he : y ∈ cen x) : ρ.tr y ≠ 0 := by
  intro h
  have n : ρ.a y ≠ 1 := fun h' ↦ hy (ρ.inj (h'.trans (map_one _).symm))
  obtain ⟨t,_,_,ht⟩ := comm_parameters (ρ.det y) n
    (ρ.mul_iff.mpr (mem_cen.mp he).symm)
  exact hx (ht.trans (by change t * ρ.tr y = 0; rw [h,mul_zero]))

theorem conjugate_options (hx : ρ.tr x ≠ 0) (hg : g ∈ (cen x).normalizer) :
    g ∈ cen x ∨ g*x*g⁻¹ = x⁻¹ := by
  have e : g*x*g⁻¹ ∈ cen x := (Subgroup.mem_normalizer_iff.mp hg x).mp (mem_cen.mpr rfl)
  rcases comm_trace (ρ.det x) (ρ.det _) hx (ρ.mul_iff.mpr (mem_cen.mp e))
      (ρ.tr_conj x g) with h|h
  · left
    exact mem_cen.mpr (eq_mul_inv_iff_mul_eq.mp (ρ.inj h).symm)
  right
  exact eq_inv_of_mul_eq_one_right (ρ.inj (by rw [map_mul,h,map_one]))

end Rep

end BUFM.Dwork.Pencils.Dyad
end


end


-- DyadOrder
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Dwork.Pencils.Dyad
universe u v w
open scoped Classical
open Function
variable {G : Type u} [Group G] {a b c g x y z : G}

theorem split_arithmetic {e m n a b r : ℕ} (he : 4 ≤ e) (hn : 3 ≤ n)
    (mdef : m = n * (e * (e-1)))
    (ea : a*(e*(e-1)) + m = m*e)
    (eb : b*(2*(e-1)) + m = m*(e-1))
    (er : a+b+r+1 = m) :
    0 < r ∧ 2*r < m ∧ ∀ c : ℕ, r*(2*c)+m=m*c → n=e+1 := by
  have aeq : a=n*(e-1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < e*(e-1) by
      have : 0 < e-1 := by omega
      positivity)
    have : e-1+1=e := by omega
    rw [mdef] at ea
    linarith only [ea,congrArg (fun z : ℕ ↦ n * (e*(e-1)) * z) this]
  have beq : 2*b=n*e*(e-2) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < e-1 by omega)
    rw [mdef] at eb
    have he' : e-2+1=e-1 := by omega
    linarith only [eb,congrArg (fun z : ℕ ↦ n * (e*(e-1)) * z) he']
  have me : m + n*e = n*e*e := by
    rw [mdef]
    linarith only [congrArg (fun z : ℕ ↦ n*e*z) (show e-1+1=e by omega)]
  have ae : a+n=n*e := by
    rw [aeq]
    linarith only [congrArg (fun z : ℕ ↦ n*z) (show e-1+1=e by omega)]
  have be : 2*b+2*(n*e)=n*e*e := by
    rw [beq]
    linarith only [congrArg (fun z : ℕ ↦ n*e*z) (show e-2+2=e by omega)]
  have e' : 2*r + n*(e-2)+2=m := by
    linarith only [er,be,ae,me,congrArg (fun z : ℕ ↦ n*z) (show e-2+2=e by omega)]
  refine ⟨?_,by omega,fun c hc ↦ ?_⟩
  · linarith only [hn,er,be,ae,me,Nat.mul_le_mul_left (n*e) he,Nat.mul_le_mul_left n he]
  · have c' : c*(n*(e-2)+2)=m := by
      linarith only [hc,congrArg (fun z : ℕ ↦ z*c) e']
    have h1 : e < c := by
      apply lt_of_not_ge
      intro bad
      have h := Nat.mul_le_mul_right (n*(e-2)+2) bad
      linarith only [c',h,me,Nat.mul_le_mul_left e hn,he,congrArg (fun z : ℕ ↦ n*e*z) (show e-2+2=e by omega)]
    have h2 : c < e+2 := by
      apply lt_of_not_ge
      intro bad
      have h := Nat.mul_le_mul_right (n*(e-2)+2) bad
      linarith only [c',h,me,Nat.mul_le_mul_left n he,he,congrArg (fun z : ℕ ↦ n*e*z) (show e-2+2=e by omega),
        congrArg (fun z : ℕ ↦ n*z) (show e-2+2=e by omega)]
    rw [show c=e+1 by omega] at c'
    linarith only [c',me,congrArg (fun z : ℕ ↦ n*e*z) (show e-2+2=e by omega),
      congrArg (fun z : ℕ ↦ n*z) (show e-2+2=e by omega)]

variable [Finite G]

theorem exact_order (h : TransitiveCommute G) {e : ℕ} (he : 4 ≤ e)
    (ha : a ≠ 1) (hb : b ≠ 1) (out : b ∉ club a)
    (ca : cn a = e) (na : nn a = e*(e-1))
    (cb : cn b = e-1) (nb : nn b = 2*(e-1))
    (big : 2*(e*(e-1)) < Nat.card G)
    (residual : ∀ x : G, x ≠ 1 → x ∉ club a → 3 ≤ cn x ∧ nn x ≤ 2*cn x) :
    Nat.card G = (e+1)*(e*(e-1)) := by
  let T := club a ∪ club b
  let U : Set G := Set.univ \ {1}
  let R := U \ T
  have sub : T ⊆ U := Set.union_subset (club_subset a) (club_subset b)
  have eR : (club a).ncard + (club b).ncard + R.ncard + 1 = Nat.card G := by
    have eT : T.ncard + R.ncard = U.ncard := by
      rw [← Set.ncard_union_eq (show Disjoint T R from
        Set.disjoint_left.mpr fun _ ht hr ↦ hr.2 ht)]
      exact congrArg Set.ncard (Set.union_diff_cancel sub)
    rw [show T.ncard = _ from Set.ncard_union_eq (h.disjoint ha hb out),
      show U.ncard = Nat.card G - 1 by
        rw [show U=Set.univ \ {(1:G)} from rfl,
          Set.ncard_diff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ]] at eT
    omega
  have hd : nn a ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
  rw [na] at hd
  obtain ⟨n,hn⟩ := hd
  have m : Nat.card G = n*(e*(e-1)) := hn.trans (mul_comm _ _)
  have hn' : 3 ≤ n := by
    by_contra! h'
    have := Nat.mul_le_mul_right (e*(e-1)) (show n ≤ 2 by omega)
    omega
  have ea := cn_mul h ha
  have eb := cn_mul h hb
  rw [na,ca] at ea
  rw [nb,cb] at eb
  obtain ⟨pos,sm,eq⟩ := split_arithmetic he hn' m ea eb eR
  obtain ⟨x,hx⟩ := (Set.ncard_pos (s:=R)).mp pos
  have lift (z : G) (hz : z ∈ R) : club z ⊆ R := by
    intro r hr
    refine ⟨club_subset _ hr,?_⟩
    rintro (l|l)
    · exact Set.disjoint_left.mp (h.disjoint ha hz.1.2 (fun e ↦ hz.2 (.inl e))) l hr
    · exact Set.disjoint_left.mp (h.disjoint hb hz.1.2 (fun e ↦ hz.2 (.inr e))) l hr
  have props (z : G) (hz : z ∈ R) := residual z hz.1.2 (fun e ↦ hz.2 (.inl e))
  have full : club x = R := by
    refine Set.Subset.antisymm (lift x hx) ?_
    intro y hy
    apply Classical.byContradiction
    intro ex
    have l := third_lower h (show x ≠ 1 from hx.1.2) (props x hx).1 (props x hx).2
    have l' := third_lower h (show y ≠ 1 from hy.1.2) (props y hy).1 (props y hy).2
    have j := Set.ncard_le_ncard (Set.union_subset (lift x hx) (lift y hy))
    rw [Set.ncard_union_eq (h.disjoint hx.1.2 hy.1.2 ex)] at j
    omega
  have m' := cn_mul h (show x ≠ 1 from hx.1.2)
  rw [twice h hx.1.2 (props x hx).1 (props x hx).2 (by rw [full];exact sm),full] at m'
  rw [m,eq _ m']

end BUFM.Dwork.Pencils.Dyad
end


end


-- RedMChars
section


/-! # The continuous prime-field character space and its evaluations -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {G T H : Type u} [Group G] [TopologicalSpace G] [Group T]
    {p q : ℕ}

def chars (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] :
    Submodule (ZMod p) (G → ZMod p) where
  carrier := { f | IsLocallyConstant f ∧ ∀ g k, f (g*k) = f g + f k }
  zero_mem' := ⟨IsLocallyConstant.const _,fun _ _ ↦ (zero_add _).symm⟩
  add_mem' {f h} hf hh := ⟨hf.1.add hh.1,fun g k ↦ by
    simp only [Pi.add_apply,hf.2,hh.2]
    abel⟩
  smul_mem' a f hf := ⟨hf.1.comp (a • ·),fun g k ↦ by
    simp only [Pi.smul_apply,hf.2,smul_add]⟩

abbrev Ch (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] := ↥(chars p G)

namespace Ch
variable (χ : Ch p G)

def hom : G →* Multiplicative (ZMod p) :=
  MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (χ.val g)) (fun _ _ ↦ congrArg _ (χ.property.2 _ _))

theorem lc : IsLocallyConstant χ.val := χ.property.1
theorem mul (g h : G) : χ.val (g*h) = χ.val g + χ.val h := χ.property.2 _ _
theorem one : χ.val 1 = 0 := congrArg Multiplicative.toAdd (map_one (hom χ))
theorem inv (g : G) : χ.val g⁻¹ = -χ.val g := congrArg Multiplicative.toAdd (map_inv (hom χ) g)
theorem pow (g : G) (n : ℕ) : χ.val (g^n) = (n : ZMod p) * χ.val g := by
  change (hom χ (g^n)).toAdd = _
  rw [map_pow,toAdd_pow,nsmul_eq_mul]
  rfl

def ofHom {f : G →* Multiplicative (ZMod p)} (hf : IsLocallyConstant f) : Ch p G :=
  ⟨fun g ↦ (f g).toAdd,hf.comp Multiplicative.toAdd,fun g h ↦ by simp only [map_mul,toAdd_mul]⟩

def eval (x : G) : Ch p G →ₗ[ZMod p] ZMod p where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end Ch

def Cocy (z : G → G → ZMod p) : Prop :=
  IsLocallyConstant (fun t : G × G ↦ z t.1 t.2) ∧
    ∀ g h k, z g h + z (g*h) k = z h k + z g (h*k)

def Primitive (z : G → G → ZMod p) : Prop :=
  ∃ b : G → ZMod p, IsLocallyConstant b ∧ ∀ g h, z g h = b g + b h - b (g*h)

def SpansSecond (a b : Ch p G) : Prop :=
  ∀ z : G → G → ZMod p, Cocy z →
    ∃ c : ZMod p, Primitive fun g h ↦ z g h - c * a.val g * b.val h

def Detects (p : ℕ) (x : H → G) : Prop :=
  ∀ a : Ch p G, (∀ i, a.val (x i) = 0) → a = 0

def FreeValues (p : ℕ) (x : H → G) : Prop :=
  ∀ y : H → ZMod p, ∃ a : Ch p G, ∀ i, a.val (x i) = y i

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMChief
section


/-! # A central cyclic layer of a given finite normal p-subgroup -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {T : Type u} [Group T] {V : Subgroup T} {p : ℕ} [Fact p.Prime]
abbrev LinearChar (p : ℕ) (T : Type u) [Group T] := T →* Multiplicative (ZMod p)

def conjugate (V : Subgroup T) [h : V.Normal] (g : T) : V →* V :=
  MonoidHom.mk' (fun v ↦ ⟨g⁻¹*v.val*g,h.conj_mem' _ v.property _⟩)
    (fun x y ↦ Subtype.ext (show g⁻¹*(x.val*y.val)*g = (g⁻¹*x.val*g)*(g⁻¹*y.val*g) by group))

def charAction (p : ℕ) (V : Subgroup T) [V.Normal] : MulAction T (LinearChar p V) where
  smul g f := f.comp (conjugate V g)
  one_smul f := by
    ext v
    exact congrArg f (Subtype.ext (show (1:T)⁻¹*v.val*1=v.val by group))
  mul_smul g h f := by
    apply MonoidHom.ext
    intro v
    exact congrArg f (Subtype.ext
      (show (g*h)⁻¹*v.val*(g*h) = h⁻¹*(g⁻¹*v.val*g)*h by group))

theorem prime_chars : IsPGroup p (LinearChar p T) := by
  intro f
  refine ⟨1,?_⟩
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.pow_apply,pow_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rfl

theorem char_surjective (f : LinearChar p T) (hf : f ≠ 1) :
    Function.Surjective f := by
  obtain ⟨x,hx⟩ : ∃ x, (f x).toAdd ≠ 0 := by
    by_contra! h
    exact hf (MonoidHom.ext fun a ↦ Multiplicative.toAdd.injective (h a))
  intro a
  refine ⟨x ^ (a.toAdd / (f x).toAdd).val,?_⟩
  apply Multiplicative.toAdd.injective
  rw [map_pow,toAdd_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ hx]

theorem central_character [Finite T] [V.Normal] (hp : IsPGroup p T) (hn : V ≠ ⊥) :
    ∃ χ : LinearChar p V, Function.Surjective χ ∧
      ∀ (g : T) (v : V), χ (conjugate V g v) = χ v := by
  letI := charAction p V
  haveI : Nontrivial V := V.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨B,hB,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup V)).resolve_left bot_ne_top
  obtain ⟨f,hf⟩ := FiniteTest.maximal_character (hp.to_subgroup _) hB
  haveI : Nontrivial (LinearChar p V) := by
    refine ⟨1,f,fun h ↦ hB.1 ?_⟩
    rw [←hf,←h]
    exact top_unique fun _ _ ↦ rfl
  haveI : Finite (LinearChar p V) := Finite.of_injective (fun f : LinearChar p V ↦ (f : V → _)) DFunLike.coe_injective
  have hd : p ∣ Nat.card (LinearChar p V) :=
    (prime_chars (p:=p) (T:=V)).card_eq_or_dvd.resolve_left (ne_of_gt Finite.one_lt_card)
  obtain ⟨χ,hχ,he⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hd
    (a:=(1:LinearChar p V)) (fun _ ↦ MonoidHom.ext fun _ ↦ rfl)
  exact ⟨χ,char_surjective _ he.symm,fun g v ↦ DFunLike.congr_fun (hχ g) v⟩

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMLayer
section


/-! # Removing one central factor from a normal p-subgroup -/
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

structure Layer (p : ℕ) (V U : Subgroup T) : Prop where
  lt : U < V
  normal : U.Normal
  central : ∀ x : T, ∀ y ∈ V, bracket x y ∈ U
  power : ∀ y ∈ V, y^p ∈ U
  cyclic : ∃ t ∈ V, ∀ y ∈ V, ∃ j : ℕ, y*(t^j)⁻¹ ∈ U

theorem layer [Fact p.Prime] [Finite T] [V.Normal] (hp : IsPGroup p T) (hv : V ≠ ⊥) :
    ∃ U : Subgroup T, Layer p V U := by
  obtain ⟨χ,hχ,hi⟩ := central_character hp hv
  obtain ⟨t,ht⟩ := hχ (.ofAdd 1)
  let U := χ.ker.map V.subtype
  have he (x : V) : x.val ∈ U ↔ χ x = 1 := by
    constructor
    · rintro ⟨y,hy,hy'⟩
      exact (congrArg χ (Subtype.ext hy'.symm)).trans hy
    exact fun hx ↦ ⟨x,hx,rfl⟩
  have hu : U ≤ V := by rintro _ ⟨x,_,rfl⟩;exact x.property
  refine ⟨U,⟨⟨hu,?_⟩,?_,?_,?_,t.val,t.property,?_⟩⟩
  · intro h
    have h₀ := (he t).mp (h t.property)
    rw [ht] at h₀
    exact one_ne_zero (α:=ZMod p) (congrArg Multiplicative.toAdd h₀)
  · constructor
    intro x hx g
    let a : V := ⟨x,hu hx⟩
    have h := (he (conjugate V g⁻¹ a)).mpr ((hi _ a).trans ((he a).mp hx))
    change (g⁻¹)⁻¹*x*g⁻¹ ∈ U at h
    rwa [inv_inv] at h
  · intro g x hx
    let a : V := ⟨x,hx⟩
    have h : (conjugate V g a)⁻¹*a ∈ χ.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,hi,inv_mul_cancel]
    have h₀ : (g⁻¹*x*g)⁻¹*x ∈ U := (he _).mpr h
    rw [show bracket g x = (g⁻¹*x*g)⁻¹*x by unfold bracket; group]
    exact h₀
  · intro x hx
    let a : V := ⟨x,hx⟩
    apply (he (a^p)).mpr
    apply Multiplicative.toAdd.injective
    rw [map_pow,toAdd_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,toAdd_one]
  intro x hx
  let a : V := ⟨x,hx⟩
  let j := (χ a).toAdd.val
  refine ⟨j,(he (a*(t^j)⁻¹)).mpr ?_⟩
  rw [map_mul,map_inv,mul_inv_eq_one,map_pow,ht]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,toAdd_ofAdd,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

theorem bracket_mem {x y : T} (hx : x ∈ N) (hy : y ∈ V) : bracket x y ∈ ⁅N,V⁆ := by
  have h := Subgroup.commutator_mem_commutator (N.inv_mem hx) (V.inv_mem hy)
  simpa [commutatorElement_def,bracket] using h

theorem bracket_le {D : Subgroup T} (h : ∀ x ∈ N, ∀ y ∈ V, bracket x y ∈ D) : ⁅N,V⁆ ≤ D := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  simpa [bracket,commutatorElement_def] using h _ (N.inv_mem hx) _ (V.inv_mem hy)

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMStage
section

/-! # The class two identities after killing commutators with one deeper subgroup -/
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

variable {π : T →* Q}

structure Stage (p : ℕ) (π : T →* Q) (N V : Subgroup T) : Prop where
  small : V ≤ N
  central : ∀ t, ∀ v ∈ V, ∀ n ∈ N, Commute (π (bracket t v)) (π n)
  powers : ∀ v ∈ V, ∀ n ∈ N, Commute (π (v^p)) (π n)
  abelian : ∀ v ∈ V, ∀ w ∈ V, Commute (π v) (π w)

theorem bracket_eq_one {x y : T} :
    π (bracket x y) = 1 ↔ Commute (π x) (π y) := by
  rw [bracket,←mul_inv_rev,mul_assoc _ x y, map_mul,map_inv,
    inv_mul_eq_one,map_mul,map_mul,eq_comm]
  rfl

theorem stage (h : Layer p V U) (hv : V ≤ N) (hπ : ⁅N,U⁆ ≤ π.ker) :
    Stage p π N V := by
  have hu (u : T) (hu : u ∈ U) (n : T) (hn : n ∈ N) : Commute (π u) (π n) :=
    ((bracket_eq_one).mp (MonoidHom.mem_ker.mp (hπ (bracket_mem hn hu)))).symm
  refine ⟨hv,fun t v hv' ↦ hu _ (h.central t _ hv'),fun v hm ↦ hu _ (h.power _ hm),?_⟩
  obtain ⟨t,ht,he⟩ := h.cyclic
  intro v hv' w hw
  obtain ⟨a,ha⟩ := he _ hv'
  obtain ⟨b,hb⟩ := he _ hw
  have ht' : Commute (π (t^a)) (π (t^b)) := by
    rw [map_pow,map_pow]
    exact (Commute.refl _).pow_pow _ _
  have h₁ : Commute (π (t^a)) (π w) := by
    have hc := (hu _ hb _ (hv (V.pow_mem ht a))).symm.mul_right ht'
    rwa [←map_mul,inv_mul_cancel_right] at hc
  have hc := (hu _ ha _ (hv hw)).mul_left h₁
  rwa [←map_mul,inv_mul_cancel_right] at hc

theorem shift_cancel {x y : T} (h : Commute x y) : y⁻¹*x*y = x := by
  rw [mul_assoc,h.eq,inv_mul_cancel_left]

theorem bracket_left (x y v : T) :
    bracket (x*y) v = y⁻¹ * bracket x v * y * bracket y v := by
  unfold bracket
  group

theorem bracket_right (x y v : T) :
    bracket x (y*v) = bracket x v * (v⁻¹ * bracket x y * v) := by
  unfold bracket
  group

namespace Stage
variable (s : Stage p π N V) {x y v w : T}
include s

theorem mul (_hx : x ∈ N) (hy : y ∈ N) (hv : v ∈ V) :
    π (bracket (x*y) v) = π (bracket x v) * π (bracket y v) := by
  rw [bracket_left,map_mul,map_mul,map_mul,map_inv,shift_cancel (s.central _ _ hv _ hy)]

theorem times (_hx : x ∈ N) (hv : v ∈ V) (hw : w ∈ V) :
    π (bracket x (v*w)) = π (bracket x w) * π (bracket x v) := by
  rw [bracket_right,map_mul,map_mul,map_mul,map_inv,shift_cancel (s.central _ _ hv _ (s.small hw))]

theorem order (hx : x ∈ N) (hv : v ∈ V) : π (bracket x v)^p = 1 := by
  have he (n : ℕ) : π (bracket x (v^n)) = π (bracket x v)^n := by
    induction n with
    | zero => simp [bracket]
    | succ n ih => rw [pow_succ,s.times hx (V.pow_mem hv n) hv,ih,←pow_succ']
  rw [←he,bracket_eq_one]
  exact (s.powers _ hv _ hx).symm
end Stage

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMSaturation
section


/-! # Recovering all mixed commutators from the changes on the displayed letters -/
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

structure Adapted (N : Subgroup T) (x : Letters H → T) : Prop where
  root : x (none,false) ∈ N
  tail : ∀ i : H, ∀ b, x (some i,b) ∈ N
  exhaust : ∀ B : Subgroup T, B ≤ N → x (none,false) ∈ B →
    (∀ i : H, ∀ b, x (some i,b) ∈ B) →
    (∀ n ∈ N, n ∈ B ↔ (x (none,true))⁻¹*n*x (none,true) ∈ B) → N ≤ B

theorem bracket_rev (x y : T) : bracket x y = (bracket y x)⁻¹ := by
  unfold bracket
  group

theorem twist (x y : T) : y⁻¹*x*y = x*bracket x y := by unfold bracket;group

variable {π : T →* Q} [vn : V.Normal] [nn : N.Normal]

namespace Stage
variable (s : Stage p π N V) {x : Letters H → T} {v n : T}
include s

theorem conjugated (hn : n ∈ N) (hv : v ∈ V) (y : T) :
    π (bracket (y⁻¹*n*y) v) = π (bracket n v) * π (bracket (bracket n v) y) := by
  let g := y⁻¹*n*y
  have hg : g ∈ N := nn.conj_mem' _ hn _
  have hu : bracket v y ∈ V := by
    rw [bracket, mul_assoc _ _ v, mul_assoc]
    have h := vn.conj_mem' _ hv y
    simpa [mul_assoc] using V.mul_mem (V.inv_mem hv) h
  have hz : π (bracket g (bracket v y)) = 1 := by
    rw [bracket_eq_one,bracket_rev v y,map_inv]
    exact ((s.central y v hv g hg).inv_left).symm
  have he : bracket g (y⁻¹*v*y) = y⁻¹*bracket n v*y := by
    unfold g bracket
    group
  rw [←map_mul,←twist,←he,twist v,s.times hg hv hu,hz,one_mul]

theorem exhaust (ha : Adapted N x) (S : Subgroup Q)
    (h₁ : ∀ n ∈ N, ∀ v ∈ V, π (bracket (bracket n v) (x (none,true))) ∈ S)
    (h₂ : ∀ v ∈ V, π (bracket (x (none,false)) v) ∈ S)
    (h₃ : ∀ i : H, ∀ b, ∀ v ∈ V, π (bracket (x (some i,b)) v) ∈ S) : ⁅N,V⁆ ≤ S.comap π := by
  apply bracket_le
  intro n hn v hv
  let L : N →* Q := MonoidHom.mk' (fun a ↦ π (bracket a.val v))
    (fun a b ↦ s.mul a.property b.property hv)
  let B := (S.comap L).map N.subtype
  have hB : B ≤ N := by rintro _ ⟨g,_,rfl⟩;exact g.property
  have iffB (g : T) (hg : g ∈ N) : g ∈ B ↔ π (bracket g v) ∈ S := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    exact fun hm ↦ ⟨⟨g,hg⟩,hm,rfl⟩
  apply (iffB n hn).mp
  refine ha.exhaust B hB ((iffB _ ha.root).mpr (h₂ v hv))
    (fun i b ↦ (iffB _ (ha.tail i b)).mpr (h₃ _ _ _ hv)) ?_ hn
  intro w hw
  rw [iffB _ hw,iffB _ (nn.conj_mem' w hw _),s.conjugated hw hv,
    S.mul_mem_cancel_right (h₁ _ hw _ hv)]
end Stage

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMChanges
section

/-! # The subgroup of increments attainable from every tuple in a fixed coset -/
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

def Near (V : Subgroup T) (x w : H → T) : Prop := ∀ i, ∃ v ∈ V, w i = v*x i

namespace Near
variable {x w y : H → T}

theorem refl (x : H → T) : Near V x x := fun i ↦ ⟨1,V.one_mem,(one_mul _).symm⟩

theorem trans (h : Near V x w) (h' : Near V w y) : Near V x y := by
  intro i
  obtain ⟨v,hv,h₁⟩ := h i
  obtain ⟨u,hu,h₂⟩ := h' i
  exact ⟨u*v,V.mul_mem hu hv,by rw [h₂,h₁,mul_assoc]⟩

theorem mono (h : Near V x w) (hv : V ≤ N) : Near N x w := by
  intro i
  obtain ⟨v,hv',h₁⟩ := h i
  exact ⟨v,hv hv',h₁⟩

theorem mem (h : Near V x w) (hv : V ≤ N) {i : H} (hi : x i ∈ N) : w i ∈ N := by
  obtain ⟨v,hv',h₁⟩ := h i
  rw [h₁]
  exact N.mul_mem (hv hv') hi

theorem change (h : Near V x w) (i : H) {v : T} (hv : v ∈ V) :
    Near V x (Function.update w i (v*w i)) := by
  apply h.trans
  intro j
  by_cases he : j = i
  · exact ⟨v,hv,by rw [he,Function.update_self]⟩
  exact ⟨1,V.one_mem,by rw [Function.update_of_ne he,one_mul]⟩
end Near

def Changes (V : Subgroup T) (x : H → T) (f : (H → T) → Q) (d : Q) : Prop :=
  ∀ w, Near V x w → ∃ y, Near V x y ∧ f y = f w * d

variable {x : H → T} {f : (H → T) → Q}
theorem Changes.one : Changes V x f 1 := fun w hw ↦ ⟨w,hw,(mul_one _).symm⟩
theorem Changes.mul {a b : Q} (ha : Changes V x f a) (hb : Changes V x f b) :
    Changes V x f (a*b) := by
  intro w hw
  obtain ⟨v,hv,h₁⟩ := ha w hw
  obtain ⟨u,hu,h₂⟩ := hb v hv
  exact ⟨u,hu,by rw [h₂,h₁,mul_assoc]⟩

theorem Changes.pow {a : Q} (ha : Changes V x f a) (n : ℕ) : Changes V x f (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Changes.one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem Changes.inv [Finite Q] {a : Q} (ha : Changes V x f a) : Changes V x f a⁻¹ := by
  have he : a^(orderOf a - 1) = a⁻¹ := by
    apply mul_right_cancel (b:=a)
    rw [←pow_succ,Nat.sub_add_cancel (orderOf_pos a),pow_orderOf_eq_one,inv_mul_cancel]
  rw [←he]
  exact ha.pow _

def increments [Finite Q] (V : Subgroup T) (x : H → T) (f : (H → T) → Q) :
    Subgroup Q where
  carrier := {d | Changes V x f d}
  one_mem' := Changes.one
  mul_mem' := Changes.mul
  inv_mem' := Changes.inv

end BUFM.PositiveBG.ProPresentation
end

end


-- RedMRelative
section



/-! # Relative prime-field characters separate an elementary abelian section -/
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

def tests (p : ℕ) (C D : Subgroup T) : Submodule (ZMod p) (T → ZMod p) where
  carrier := {f | (∀ x ∈ C, ∀ y ∈ C, f (x*y) = f x + f y) ∧ ∀ d ∈ D, f d = 0}
  zero_mem' := ⟨fun _ _ _ _ ↦ (zero_add _).symm,fun _ _ ↦ rfl⟩
  add_mem' {f g} hf hg := by
    constructor
    · intro x hx y hy
      rw [Pi.add_apply,hf.1 _ hx _ hy,hg.1 _ hx _ hy,Pi.add_apply,Pi.add_apply]
      abel
    intro d hd
    rw [Pi.add_apply,hf.2 _ hd,hg.2 _ hd,zero_add]
  smul_mem' a f hf := by
    constructor
    · intro x hx y hy
      rw [Pi.smul_apply,hf.1 _ hx _ hy,smul_add,Pi.smul_apply,Pi.smul_apply]
    intro d hd
    rw [Pi.smul_apply,hf.2 _ hd,smul_zero]

theorem vector_separates {k : Type v} [Field k] {A : Type u} [AddCommGroup A] [Module k A]
    (x : A) (h : ∀ f : A → k, (∀ g t, f (g+t) = f g + f t) → f x = 0) : x = 0 := by
  let B := Basis.ofVectorSpace k A
  apply B.repr.injective
  rw [map_zero]
  ext i
  exact h (B.coord i) (B.coord i).map_add

theorem elementary_separates [Fact p.Prime] {T : Type u} [CommGroup T] (hp : ∀ t : T, t^p = 1)
    (x : T) (h : ∀ f : T → ZMod p, (∀ g k, f (g*k) = f g + f k) → f x = 0) : x = 1 := by
  have hz (a : Additive T) : p • a = 0 := Additive.toMul.injective (by rw [toMul_nsmul,hp];rfl)
  letI : Module (ZMod p) (Additive T) := AddCommGroup.zmodModule hz
  apply Additive.ofMul.injective
  rw [ofMul_one]
  apply vector_separates (k := ZMod p)
  intro f hf
  exact h (fun y ↦ f (Additive.ofMul y)) (fun g k ↦ hf (.ofMul g) (.ofMul k))

variable {C D : Subgroup T} {π : T →* Q}

theorem relative_separates [Fact p.Prime] (hπ : π.ker = D)
    (hc : ∀ x ∈ C, ∀ y ∈ C, Commute (π x) (π y))
    (hp : ∀ y ∈ C, (π y)^p = 1) (hD : D ≤ C)
    {x : T} (hx : x ∈ C) (h : ∀ f ∈ tests p C D, f x = 0) : x ∈ D := by
  let E := C.map π
  letI : CommGroup E :=
    { (inferInstance : Group E) with
      mul_comm := by
        rintro ⟨_,a,ha,rfl⟩ ⟨_,b,hb,rfl⟩
        exact Subtype.ext (hc _ ha _ hb).eq }
  have he (y : E) : y^p = 1 := by
    obtain ⟨_,a,ha,rfl⟩ := y
    exact Subtype.ext (hp _ ha)
  let z : E := ⟨π x,x,hx,rfl⟩
  suffices hz : z = 1 from hπ.le (show π x = 1 from congrArg Subtype.val hz)
  apply elementary_separates he
  intro f hf
  let a := fun y : T ↦ if hy : y ∈ C then f ⟨π y,y,hy,rfl⟩ else 0
  have ha (y : T) (hy : y ∈ C) : a y = f ⟨π y,y,hy,rfl⟩ := dif_pos hy
  have ht : a ∈ tests p C D := by
    constructor
    · intro g hg k hk
      rw [ha _ (C.mul_mem hg hk),ha _ hg,ha _ hk,←hf]
      exact congrArg f (Subtype.ext (map_mul π g k))
    intro d hd
    have h₁ : f 1 = 0 := by simpa using (hf 1 1).symm
    rw [ha _ (hD hd),←h₁]
    exact congrArg f (Subtype.ext (MonoidHom.mem_ker.mp (hπ.ge hd)))
  exact (ha x hx).symm.trans (h a ht)

end BUFM.PositiveBG.ProPresentation
end

end
