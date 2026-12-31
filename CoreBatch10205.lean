import KDRatio
import CoreBatch10139


-- KDMarks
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

/-- One involution for each archimedean prime (the identity at a complex prime).
The local version uses an empty set of marks. -/
structure Marks (G : Type u) [Group G] where
  Y : Type u
  [finite : Fintype Y]
  t : Y → G
  sq : ∀ y, t y * t y = 1
  degree : ℕ

attribute [instance] Marks.finite

variable (W : Marks G) (A : Action G M)
namespace Marks

def plus (y : W.Y) : AddSubgroup M := (A (W.t y) - 1).ker

lemma plus_iff (y : W.Y) (m : M) : m ∈ W.plus A y ↔ A (W.t y) m = m :=
  sub_eq_zero

def trace (y : W.Y) (m : M) := m + A (W.t y) m

lemma trace_mem (y : W.Y) (m : M) : W.trace A y m ∈ W.plus A y := by
  rw [plus_iff,trace,map_add,← act_mul,W.sq,map_one,AddMonoid.End.one_apply,add_comm]

def score (A : Action G M) : ℚ :=
  ((∏ y, Nat.card (W.plus A y) : ℕ) : ℚ) / (Nat.card M : ℚ)^W.degree

lemma score_pos [Finite M] : 0 < W.score A := by
  have he : 0 < ∏ y, Nat.card (W.plus A y) := Finset.prod_pos fun _ _ => Nat.card_pos
  exact div_pos (by exact_mod_cast he) (pow_pos (by exact_mod_cast Nat.card_pos) _)

variable {A}

lemma fixed_eval (z : ZTwo A) (y : W.Y) :
    z.val (W.t y) (W.t y) - A (W.t y) (z.val 1 1) ∈ W.plus A y := by
  let c := W.t y
  have he : c*c = 1 := W.sq y
  have h₁ := z.property.2 1 1 c
  have h₂ := z.property.2 c 1 1
  have h₃ := z.property.2 c c c
  simp only [d₂,map_one,one_mul,mul_one,AddMonoid.End.one_apply,he] at h₁ h₂ h₃
  rw [W.plus_iff,map_sub,← act_mul,W.sq,map_one,AddMonoid.End.one_apply]
  change A c (z.val c c) - z.val 1 1 = z.val c c - A c (z.val 1 1)
  have e := congrArg₂ (· + ·) (congrArg₂ (· + ·) h₁ h₂) h₃
  simp only [add_zero] at e
  rw [← sub_eq_zero]
  exact Eq.trans (by abel) e

def eval (y : W.Y) : ZTwo A →+ W.plus A y where
  toFun z := ⟨_,W.fixed_eval z y⟩
  map_zero' := Subtype.ext (by simp)
  map_add' z w := Subtype.ext (by
    simp only [AddSubgroup.coe_add,Pi.add_apply,map_add]
    abel)

lemma eval_zero (z : ZTwo A) (h : qTwo A z = 0) (y : W.Y) :
    ∃ m, (W.eval y z).val = W.trace A y m := by
  obtain ⟨b,hb,he⟩ := (zero_iff _).mp h
  refine ⟨b (W.t y) - b 1,?_⟩
  change z.val _ _ - A (W.t y) (z.val 1 1) = _
  rw [he]
  simp only [d₁,trace,W.sq,one_mul,map_one,AddMonoid.End.one_apply,map_sub,map_add]
  abel

variable (A)

def Onto : Prop :=
  ∀ t : ∀ y, W.plus A y, ∃ z : ZTwo A, ∀ y, W.t y ≠ 1 →
    ∃ m : M, (W.eval y z).val - (t y).val = W.trace A y m

def Correct : Prop := Bounded A ∧ ratio A = W.score A

end Marks
end BUFM.PositiveBG.Signed
end

end


-- KDObstruction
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
namespace Sequence
variable (s : Sequence A B C i q)

def fixedMap (y : W.Y) : W.plus B y →+ W.plus C y :=
  (q.comp (W.plus B y).subtype).codRestrict _ (fun n =>
    (W.plus_iff _ _ _).mpr ((s.right _ _).symm.trans
      (congrArg q ((W.plus_iff _ _ _).mp n.property))))

def fixedKer (y : W.Y) : (s.fixedMap W y).ker ≃ W.plus A y := by
  let f : W.plus A y → (s.fixedMap W y).ker := fun x =>
    ⟨⟨i x.val,(W.plus_iff _ _ _).mpr ((s.left _ _).symm.trans
      (congrArg i ((W.plus_iff _ _ _).mp x.property)))⟩, Subtype.ext (s.zero _)⟩
  refine (Equiv.ofBijective f ⟨fun x z h => Subtype.ext (s.inj
    (congrArg (fun a : (s.fixedMap W y).ker => a.val.val) h)),?_⟩).symm
  rintro ⟨⟨x,hx⟩,he⟩
  have hq : q x = 0 := congrArg Subtype.val (show s.fixedMap W y ⟨x,hx⟩ = 0 from he)
  obtain ⟨m,rfl⟩ := (s.seq x).mp hq
  exact ⟨⟨m,(W.plus_iff _ _ _).mpr (s.inj ((s.left _ _).trans
    ((W.plus_iff _ _ _).mp hx)))⟩,rfl⟩

abbrev Omit (s : Sequence A B C i q) (y : W.Y) :=
  W.plus C y ⧸ (s.fixedMap W y).range

lemma plus_size (y : W.Y) : Nat.card (W.plus B y) * Nat.card (s.Omit W y) =
    Nat.card (W.plus A y) * Nat.card (W.plus C y) := by
  let f := s.fixedMap W y
  have hk := Nat.card_congr (s.fixedKer W y)
  rw [card_hom f,hk,f.range.card_eq_card_quotient_mul_card_addSubgroup]
  change Nat.card f.range * Nat.card (W.plus A y) * Nat.card (s.Omit W y) =
    Nat.card (W.plus A y) * (Nat.card (s.Omit W y) * Nat.card f.range)
  ac_rfl

abbrev Missing (s : Sequence A B C i q) := ∀ y, s.Omit W y

def residue (s : Sequence A B C i q) : ZTwo C →+ s.Missing W :=
  { toFun := fun z y => QuotientAddGroup.mk' (s.fixedMap W y).range (W.eval y z)
    map_zero' := funext fun y => by rw [map_zero,map_zero]; rfl
    map_add' := fun z w => funext fun y => by rw [map_add,map_add]; rfl }

lemma residue_zero (x : ZTwo C) :
    s.residue W x = 0 ↔ ∀ y, ∃ n : W.plus B y, q n.val = (W.eval y x).val := by
  rw [funext_iff]
  refine forall_congr' fun y => ?_
  have ht : s.residue W x y = 0 ↔ W.eval y x ∈ (s.fixedMap W y).range :=
    QuotientAddGroup.eq_zero_iff _
  exact ht.trans
    ⟨fun ⟨n,hn⟩ => ⟨n,congrArg Subtype.val hn⟩, fun ⟨n,hn⟩ => ⟨n,Subtype.ext hn⟩⟩

lemma residue_lift (x : ZTwo C) (h : ∀ y, W.t y ≠ 1 →
    ∃ m, (W.eval y x).val = W.trace C y m) : s.residue W x = 0 := by
  apply (s.residue_zero W _).mpr
  intro y
  by_cases e : W.t y = 1
  · obtain ⟨n,hn⟩ := s.sur (W.eval y x).val
    exact ⟨⟨n,(W.plus_iff _ _ _).mpr (by rw [e,map_one,AddMonoid.End.one_apply])⟩,hn⟩
  obtain ⟨m,hm⟩ := h y e
  obtain ⟨n,rfl⟩ := s.sur m
  exact ⟨⟨_,W.trace_mem B y n⟩,by
    change q (W.trace B y n) = _
    rw [hm]
    simp only [Marks.trace,map_add,s.right _ _]⟩

end Sequence
end BUFM.PositiveBG.Signed
end

end


-- KDIndex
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
namespace Sequence
variable (s : Sequence A B C i q)

lemma residue_onto (a : W.Onto C) : Function.Surjective (s.residue W) := by
  intro y
  choose b hb using fun v => QuotientAddGroup.mk'_surjective (s.fixedMap W v).range (y v)
  obtain ⟨x,hx⟩ := a b
  refine ⟨x,funext fun v => ?_⟩
  rw [← hb]
  change QuotientAddGroup.mk' (s.fixedMap W v).range (W.eval v x) = _
  rw [← sub_eq_zero,← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  by_cases e : W.t v = 1
  · obtain ⟨n,hn⟩ := s.sur (W.eval v x - b v).val
    exact ⟨⟨n,(W.plus_iff _ _ _).mpr (by rw [e,map_one,AddMonoid.End.one_apply])⟩,Subtype.ext hn⟩
  obtain ⟨m,hm⟩ := hx v e
  obtain ⟨n,rfl⟩ := s.sur m
  refine ⟨⟨_,W.trace_mem B v n⟩,Subtype.ext ?_⟩
  change q (W.trace B v n) = (W.eval v x).val - (b v).val
  rw [hm]
  simp only [Marks.trace,map_add,s.right _ _]

def measure : HTwo C →+ s.Missing W :=
  descent (qTwo C) (onto _ _) (s.residue W)
    (fun x h => s.residue_lift W x (fun y _ => W.eval_zero x h y))

lemma measure_eval (x : ZTwo C) : s.measure W (qTwo _ x) = s.residue W x :=
  descent_apply _ _ _ _ _

lemma vanishes (y : HTwo B) : s.measure W (down s.right y) = 0 := by
  obtain ⟨z,rfl⟩ := onto _ _ y
  rw [down_apply,s.measure_eval,s.residue_zero]
  intro v
  refine ⟨W.eval v z,?_⟩
  change q (z.val _ _ - B (W.t v) (z.val 1 1)) =
    q (z.val _ _) - C (W.t v) (q (z.val 1 1))
  rw [map_sub,s.right]

def gap : (HTwo C ⧸ (down s.right).range) →+ s.Missing W :=
  QuotientAddGroup.lift _ (s.measure W) (by rintro _ ⟨y,rfl⟩; exact s.vanishes _ y)

lemma gap_onto (a : W.Onto C) : Function.Surjective (s.gap W) := by
  intro y
  obtain ⟨z,rfl⟩ := s.residue_onto W a y
  exact ⟨QuotientAddGroup.mk' _ (qTwo C z),s.measure_eval W z⟩

lemma index_le (a : W.Onto C) (h : Bounded C) : Nat.card (s.Missing W) ≤ s.defect := by
  haveI := h.two
  exact Nat.card_le_card_of_surjective _ (s.gap_onto W a)

lemma index_eq (a : W.Onto C) (h : Bounded C) (he : s.defect = Nat.card (s.Missing W)) :
    ∀ z : ZTwo C, (∀ y, ∃ n : W.plus B y, q n.val = (W.eval y z).val) →
      ∃ y, down s.right y = qTwo _ z := by
  haveI := h.two
  have hbij := (Nat.bijective_iff_surjective_and_card (s.gap W)).mpr ⟨s.gap_onto W a,he⟩
  intro z hz
  have hm : QuotientAddGroup.mk' (down s.right).range (qTwo _ z) = 0 := by
    apply hbij.1
    rw [map_zero]
    exact (s.measure_eval W z).trans ((s.residue_zero W z).mpr hz)
  exact (QuotientAddGroup.eq_zero_iff _).mp hm

end Sequence
end BUFM.PositiveBG.Signed
end

end


-- KDSubadd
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

def Marks.Upper (A : Action G M) := Bounded A ∧ ratio A ≤ W.score A

lemma Marks.Correct.upper {W : Marks G} (h : W.Correct A) : W.Upper A := ⟨h.1,h.2.le⟩

namespace Sequence
variable (s : Sequence A B C i q)

lemma score_mul : W.score B * Nat.card (s.Missing W) = W.score A * W.score C := by
  have h : (∏ y, Nat.card (W.plus B y)) * Nat.card (s.Missing W) =
      (∏ y, Nat.card (W.plus A y)) * (∏ y, Nat.card (W.plus C y)) := by
    rw [Missing,Nat.card_pi,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun y _ => s.plus_size W y
  unfold Marks.score
  rw [div_mul_eq_mul_div,div_mul_div_comm,← Nat.cast_mul,← Nat.cast_mul,h,s.abelian,
    Nat.cast_mul,Nat.cast_mul,mul_pow,mul_comm ((Nat.card L : ℚ) ^ W.degree)]

variable [Finite M] [Finite N] [Finite L]
include s

lemma upper (a : W.Upper A) (c : W.Upper C) (o : W.Onto C) : W.Upper B := by
  have b := s.bounded a.1 c.1
  have hi : (Nat.card (s.Missing W) : ℚ) ≤ s.defect := by exact_mod_cast s.index_le W o c.1
  have hp : 0 < (Nat.card (s.Missing W) : ℚ) := by exact_mod_cast Nat.card_pos
  refine ⟨b,le_of_mul_le_mul_right ?_ hp⟩
  calc
    _ ≤ ratio B * s.defect := mul_le_mul_of_nonneg_left hi b.pos.le
    _ = _ := s.ratio_mul a.1 c.1
    _ ≤ W.score A * W.score C := mul_le_mul a.2 c.2 c.1.pos.le (W.score_pos A).le
    _ = _ := (s.score_mul W).symm

lemma lower (b : W.Correct B) (a : W.Upper A) (c : W.Upper C) (o : W.Onto C) :
    W.Correct A ∧ W.Correct C := by
  have hi : (Nat.card (s.Missing W) : ℚ) ≤ s.defect := by exact_mod_cast s.index_le W o c.1
  have he : W.score A * W.score C ≤ ratio A * ratio C := by
    rw [← s.score_mul,← s.ratio_mul a.1 c.1,b.2]
    exact mul_le_mul_of_nonneg_left hi (W.score_pos B).le
  constructor
  · refine ⟨a.1,le_antisymm a.2 (le_of_mul_le_mul_right ?_ (W.score_pos C))⟩
    exact he.trans (mul_le_mul_of_nonneg_left c.2 a.1.pos.le)
  · refine ⟨c.1,le_antisymm c.2 (le_of_mul_le_mul_left ?_ (W.score_pos A))⟩
    exact he.trans (mul_le_mul_of_nonneg_right a.2 c.1.pos.le)

lemma defect_formula (a : W.Correct A) (b : W.Correct B) (c : W.Correct C) :
    s.defect = Nat.card (s.Missing W) := by
  have he := s.ratio_mul a.1 c.1
  rw [a.2,b.2,c.2,← s.score_mul] at he
  exact_mod_cast mul_left_cancel₀ (W.score_pos B).ne' he

lemma lifts (a : W.Correct A) (b : W.Correct B) (c : W.Correct C) (o : W.Onto C)
    (z : ZTwo C) (h : ∀ y, ∃ n : W.plus B y, q n.val = (W.eval y z).val) :
    ∃ y, down s.right y = qTwo _ z :=
  s.index_eq W o c.1 (s.defect_formula W a b c) z h

end Sequence
end BUFM.PositiveBG.Signed
end

end


-- KDPrimeFlag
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
variable (W : Marks G) {p : ℕ} [Fact p.Prime] {b : ℕ}
    {P : Type u} [Group P]

lemma zero_correct [Subsingleton M] (A : Action G M) : W.Correct A := by
  haveI : Subsingleton (HTwo A) :=
    Function.Surjective.subsingleton (onto (twoBoundaries A) (ZTwo A))
  refine ⟨⟨inferInstance,inferInstance⟩,?_⟩
  simp [ratio,Marks.score,Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩]

lemma prime_part (x : M) (hx : x ≠ 0) (h : p^b • x = 0) :
    ∃ n : ℕ, n • x ≠ 0 ∧ p • n • x = 0 := by
  induction b with
  | zero => simp [hx] at h
  | succ b ih =>
    rw [pow_succ',mul_smul] at h
    by_cases e : p^b • x = 0
    · exact ih e
    exact ⟨_,e,h⟩

lemma fixed_primary (hp : IsPGroup p P) [Finite M] [Nontrivial M]
    (D : Action P M) (hm : ∀ x : M, p^b • x = 0) :
    ∃ L : AddSubgroup M, Nat.card L = p ∧ ∀ g (x : L), D g x = x := by
  letI : MulAction P M :=
    { smul := fun g x => D g x
      one_smul := fun x => by change D 1 x = x; rw [map_one];rfl
      mul_smul := fun g h x => act_mul D g h x }
  have hd : p ∣ Nat.card M := by
    obtain ⟨x,hx⟩ := exists_ne (0:M)
    obtain ⟨n,hn,he⟩ := prime_part x hx (hm x)
    rw [← addOrderOf_eq_prime he hn]
    exact addOrderOf_dvd_natCard _
  have h0 : (0:M) ∈ MulAction.fixedPoints P M := fun g => map_zero (D g)
  obtain ⟨x,hx,hn⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hd h0
  obtain ⟨n,hne,he⟩ := prime_part x hn.symm (hm x)
  refine ⟨AddSubgroup.zmultiples (n • x), by rw [Nat.card_zmultiples,
    addOrderOf_eq_prime he hne],?_⟩
  intro g y
  obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp y.property
  rw [← ha,map_zsmul,map_nsmul,show D g x = x from hx g]

def Marked (p b : ℕ) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M),
    IsLocallyConstant A → (∀ m, p^b • m = (0:M)) → W.Onto A

def Scalar (p : ℕ) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Finite M], Nat.card M = p →
    W.Correct (trivial G M)

theorem upper_flag (o : Marked W p b) (e : Scalar W p) (hp : IsPGroup p P)
    (π : G →* P) (hc : IsLocallyConstant π) [Finite M] (D : Action P M)
    (hm : ∀ x : M, p^b • x = 0) : W.Upper (D.comp π) := by
  suffices hr : ∀ n : ℕ, ∀ (X : Type u) [AddCommGroup X] [Finite X], Nat.card X = n →
      ∀ B : Action P X, (∀ x : X, p^b • x = 0) → W.Upper (B.comp π) from hr _ M rfl D hm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ hM' B hm
    subst n
    rcases subsingleton_or_nontrivial M with hM|hM
    · exact (zero_correct W _).upper
    obtain ⟨L,hL,hf⟩ := fixed_primary hp B hm
    let f := QuotientAddGroup.mk' L
    let C := onQuotient B L hf
    have hq : Nat.card (M ⧸ L) < Nat.card M := by
      have hc' := L.card_eq_card_quotient_mul_card_addSubgroup
      rw [hL] at hc'
      rw [hc']
      exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt
    have hm' : ∀ y : M ⧸ L, p^b • y = 0 := by
      intro y
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective L y
      rw [← map_nsmul,hm,map_zero]
    have s : Sequence (trivial G L) (B.comp π) (C.comp π) L.subtype f := {
      left := fun g x => (hf (π g) x).symm
      right := fun g x => (onQuotient_mk B L hf _ _).symm
      inj := Subtype.val_injective
      sur := QuotientAddGroup.mk'_surjective L
      seq := fun x => (QuotientAddGroup.eq_zero_iff _).trans
        ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨m,hm⟩ => hm ▸ m.property⟩
      lc := hc.comp B }
    exact s.upper W (e L hL).upper (ih _ hq _ rfl C hm') (o _ _ (hc.comp C) hm')
end BUFM.PositiveBG.Signed
end

end


-- KDQuot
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

variable {i : M →+ N}

def inducedQuot (h : LocalRank.Equivariant A B i) : Action G (N ⧸ i.range) where
  toFun g := QuotientAddGroup.map i.range i.range (B g) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨A g x,h _ _⟩)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨n,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    rw [QuotientAddGroup.map_mk',map_one]
    rfl
  map_mul' g k := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨n,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    rw [QuotientAddGroup.map_mk',map_mul]
    rfl

lemma inducedSequence (h : LocalRank.Equivariant A B i) (hi : Function.Injective i)
    (hB : IsLocallyConstant B) :
    Sequence A B (inducedQuot h) i (QuotientAddGroup.mk' i.range) :=
  ⟨h,fun _ _ => rfl,hi,QuotientAddGroup.mk'_surjective _,fun _ =>
    QuotientAddGroup.eq_zero_iff _,hB⟩

lemma induced_lc (h : LocalRank.Equivariant A B i) (hB : IsLocallyConstant B) :
    IsLocallyConstant (inducedQuot h) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro x
  apply isOpen_iff_forall_mem_open.mpr
  intro g hg
  refine ⟨{k | B k = B g},?_,hB.isOpen_fiber _,rfl⟩
  intro k hk
  change inducedQuot h k = x
  rw [← (show inducedQuot h g = x from hg)]
  apply AddMonoidHom.ext
  intro y
  obtain ⟨n,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  exact congrArg (fun a : AddMonoid.End N => QuotientAddGroup.mk' i.range (a n)) hk

def Factors {P : Type u} [Group P] (π : G →* P) (A : Action G M) :=
  ∀ g, π g = 1 → A g = 1

lemma Factors.quot {P : Type u} [Group P] {π : G →* P} (h : Factors π B)
    (e : LocalRank.Equivariant A B i) : Factors π (inducedQuot e) := by
  intro g hg
  apply AddMonoidHom.ext
  intro y
  obtain ⟨n,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  exact congrArg (fun a : AddMonoid.End N => QuotientAddGroup.mk' i.range (a n)) (h g hg)

lemma Factors.model {P : Type u} [Group P] {π : G →* P} (h : Factors π A)
    (hs : Function.Surjective π) : ∃ D : Action P M, D.comp π = A := by
  let v : {f : G →* (AddMonoid.End M)ˣ // π.ker ≤ f.ker} :=
    ⟨A.toHomUnits,fun {x} hx => Units.ext (h x hx)⟩
  refine ⟨(Units.coeHom _).comp (MonoidHom.liftOfSurjective π hs v),?_⟩
  have e := congrArg Subtype.val ((MonoidHom.liftOfSurjective π hs).symm_apply_apply v)
  exact congrArg ((Units.coeHom _).comp) e

lemma Factors.upper {P : Type u} [Group P] {π : G →* P}
    (h : Factors π A) {p b : ℕ} [Fact p.Prime] (hp : IsPGroup p P)
    (hs : Function.Surjective π) (hc : IsLocallyConstant π) [Finite M]
    (W : Marks G) (o : Marked W p b) (e : Scalar W p)
    (hm : ∀ x : M, p^b • x = 0) : W.Upper A := by
  obtain ⟨D,rfl⟩ := h.model hs
  exact upper_flag W o e hp π hc D hm
end BUFM.PositiveBG.Signed
end

end


-- KDAdjoint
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
namespace Vector
variable (H : Subgroup G) (A : Action G M)

def unit : M →+ (X₀ H → M) where
  toFun m x := A (rep H x)⁻¹ m
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma unit_at (m : M) : unit H A m (origin H) = m := by
  change A (rep H (origin H))⁻¹ m = m
  rw [rep_origin,inv_one,map_one,AddMonoid.End.one_apply]

lemma unit_inj : Function.Injective (unit H A) :=
  Function.LeftInverse.injective (g:=fun m : X₀ H → M => m (origin H)) (unit_at H A)

lemma unit_eq : LocalRank.Equivariant A (act (A.comp H.subtype)) (unit H A) := by
  intro g m
  funext x
  obtain ⟨x,rfl⟩ := MulAction.surjective g x
  change unit H A (A g m) (g • x) = act _ g (unit H A m) (g • x)
  rw [step]
  change A (rep H (g • x))⁻¹ (A g m) = A (f H g x).val (A (rep H x)⁻¹ m)
  rw [← act_mul,← act_mul]
  have he : (rep H (g • x))⁻¹ * g = (f H g x).val * (rep H x)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq,mul_assoc,← mul_f H,inv_mul_cancel_left]
  rw [he]

variable [Finite (X₀ H)]

def counit : (X₀ H → M) →+ M :=
  letI := Fintype.ofFinite (X₀ H)
  { toFun := fun x => ∑ i, A (rep H i) (x i)
    map_zero' := by simp
    map_add' := fun x y => by simp [Finset.sum_add_distrib] }

lemma counit_eq : LocalRank.Equivariant (act (A.comp H.subtype)) A (counit H A) := by
  letI := Fintype.ofFinite (X₀ H)
  intro g m
  change (∑ x, A (rep H x) (act (A.comp H.subtype) g m x)) = A g (∑ x, A (rep H x) (m x))
  rw [← Equiv.sum_comp (MulAction.toPerm g),map_sum]
  apply Finset.sum_congr rfl
  intro x _
  change A (rep H (g • x)) (act (A.comp H.subtype) g m (g • x)) = _
  rw [step,MonoidHom.comp_apply,Subgroup.subtype_apply,← act_mul,mul_f,act_mul]

lemma counit_unit (m : M) : counit H A (unit H A m) = H.index • m := by
  letI := Fintype.ofFinite (X₀ H)
  change (∑ x, A (rep H x) (A (rep H x)⁻¹ m)) = _
  simp only [act_inv,Finset.sum_const,Finset.card_univ,Subgroup.index_eq_card,Nat.card_eq_fintype_card]

lemma counit_push (z : ZTwo A) :
    down (counit_eq H A) (qTwo _ (push (unit_eq H A) z)) = H.index • qTwo _ z := by
  rw [down_apply,← map_nsmul]
  exact congrArg (qTwo A) (Subtype.ext (funext fun g => funext fun k => counit_unit H A _))

end Vector
end BUFM.PositiveBG.Signed
end

end


-- KDRegular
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

variable (W : Marks G) {p b : ℕ} [Fact p.Prime]
    {P : Type u} [Group P] {π : G →* P} {H : Subgroup G}

/-- The Euler formula on modules induced from a trivial action. -/
def RegularAt (p b : ℕ) (H : Subgroup G) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Finite M], (∀ m, p^b • m = (0:M)) →
    W.Correct (Vector.act (trivial H M))

lemma Factors.regular (h : Factors π A) (r : RegularAt W p b π.ker) [Finite M]
    (hm : ∀ m, p^b • m = (0:M)) :
    W.Correct (Vector.act (A.comp π.ker.subtype)) := by
  have e : A.comp π.ker.subtype = trivial π.ker M :=
    MonoidHom.ext fun g => h g g.property
  rw [e]
  exact r M hm

lemma through_move (x : G ⧸ π.ker) (g : G) (hg : π g = 1) : g • x = x := by
  obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective x
  rw [MulAction.Quotient.smul_mk,smul_eq_mul]
  apply QuotientGroup.eq.mpr
  rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,hg,one_mul,inv_mul_cancel]

lemma Factors.vector (h : Factors π A) : Factors π (Vector.act (A.comp π.ker.subtype)) := by
  intro g hg
  apply AddMonoidHom.ext
  intro m
  funext x
  let a := Vector.f π.ker g (g⁻¹ • x)
  change A a.val (m (g⁻¹ • x)) = m x
  rw [h a.val a.property,through_move x _ (by rw [map_inv,hg,inv_one]),AddMonoid.End.one_apply]

lemma sub_primary {n : ℕ} (i : M →+ N) (h : Function.Injective i)
    (hm : ∀ x : N, n • x = 0) : ∀ x : M, n • x = 0 :=
  fun x => h (by rw [map_nsmul,hm,map_zero])

lemma quotient_primary {n : ℕ} (q : M →+ N) (h : Function.Surjective q)
    (hm : ∀ x : M, n • x = 0) : ∀ x : N, n • x = 0 := by
  intro y
  obtain ⟨x,rfl⟩ := h y
  rw [← map_nsmul,hm,map_zero]

theorem Factors.correct [Finite (G ⧸ π.ker)] [Finite M] (h : Factors π A)
    (hp : IsPGroup p P) (hs : Function.Surjective π) (hc : IsLocallyConstant π)
    (o : Marked W p b) (e : Scalar W p) (r : RegularAt W p b π.ker)
    (hm : ∀ m, p^b • m = (0:M)) : W.Correct A := by
  let B := Vector.act (A.comp π.ker.subtype)
  let f := Vector.unit π.ker A
  have hf := Vector.unit_eq π.ker A
  let q := QuotientAddGroup.mk' f.range
  have hB : IsLocallyConstant B := by
    obtain ⟨D,hD⟩ := h.vector.model hs
    unfold B
    rw [← hD]
    exact hc.comp D
  have t := inducedSequence hf (Vector.unit_inj π.ker A) hB
  have hb : ∀ m : Vector.X₀ π.ker → M, p^b • m = 0 := fun _ => funext fun _ => hm _
  have hq := quotient_primary q t.sur hb
  exact (t.lower W (h.regular W r hm) (h.upper hp hs hc W o e hm)
    ((h.vector.quot hf).upper hp hs hc W o e hq) (o _ _ (induced_lc hf hB) hq)).1
end BUFM.PositiveBG.Signed
end

end


-- KDAverage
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
namespace Vector
variable {H : Subgroup G} [Finite (X₀ H)] {q : N →+ L}

def restrict (H : Subgroup G) (z : ZTwo C) : ZTwo (C.comp H.subtype) :=
  readTwo (push (unit_eq H C) z)

lemma restrict_val (z : ZTwo C) (g k : H) :
    (restrict H z).val g k = z.val g.val k.val := unit_at H C _

def core (ho : IsOpen (H:Set G)) (z : ZTwo (C.comp H.subtype)) : ZTwo C :=
  push (counit_eq H C) (expand₂ ho z)

lemma core_eq (ho : IsOpen (H:Set G)) (z y : ZTwo (C.comp H.subtype))
    (h : qTwo _ z = qTwo _ y) : qTwo _ (core ho z) = qTwo _ (core ho y) := by
  have he : qTwo _ (expand₂ ho z) = qTwo _ (expand₂ ho y) := by
    rw [← sub_eq_zero,← map_sub,← read_two_zero ho,map_sub,read_expand₂,read_expand₂,
      map_sub,h,sub_self]
  unfold core
  rw [← down_apply,← down_apply,he]

lemma core_restrict (ho : IsOpen (H:Set G)) (z : ZTwo C) :
    qTwo _ (core ho (restrict H z)) = H.index • qTwo _ z := by
  have he : qTwo _ (expand₂ ho (restrict H z)) = qTwo _ (push (unit_eq H C) z) := by
    rw [← sub_eq_zero,← map_sub,← read_two_zero ho,map_sub,read_expand₂]
    rw [map_sub]
    exact sub_eq_zero.mpr rfl
  unfold core
  rw [← down_apply,he,counit_push]

lemma core_map (ho : IsOpen (H:Set G)) (z : ZTwo (B.comp H.subtype))
    (hq : LocalRank.Equivariant B C q) :
    push hq (core ho z) =
      core (C:=C) ho (push (show LocalRank.Equivariant (B.comp H.subtype) (C.comp H.subtype) q
        from fun g x => hq g.val x) z) := by
  letI := Fintype.ofFinite (X₀ H)
  apply Subtype.ext
  funext g k
  let a := expand₂ ho z
  change q (∑ x, B (rep H x) (a.val g k x)) =
    ∑ x, C (rep H x) (q (a.val g k x))
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => hq _ _

lemma core_lift (ho : IsOpen (H:Set G)) (hq : LocalRank.Equivariant B C q)
    {n : ℕ} (hn : n.Coprime H.index) (hm : ∀ x : L, n • x = 0) (z : ZTwo C)
    (h : ∃ y, down (show LocalRank.Equivariant (B.comp H.subtype) (C.comp H.subtype) q
      from fun g x => hq g.val x) y = qTwo _ (restrict H z)) :
    ∃ y, down hq y = qTwo _ z := by
  let R := (down hq).range
  let t := QuotientAddGroup.mk' R
  obtain ⟨y,hy⟩ := h
  obtain ⟨w,rfl⟩ := onto _ _ y
  rw [down_apply] at hy
  have he : H.index • qTwo _ z ∈ R := by
    refine ⟨qTwo _ (core ho w),?_⟩
    rw [down_apply,core_map ho _ hq,← core_restrict ho z]
    exact core_eq ho _ _ hy
  have he' : H.index • t (qTwo _ z) = 0 := by
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr he
  have hn' : n • t (qTwo _ z) = 0 := by
    rw [← map_nsmul,← map_nsmul,show n • z = 0 from Subtype.ext
      (funext fun g => funext fun k => hm _),map_zero,map_zero]
  have h := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn')
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr he')
  rw [hn.gcd_eq_one] at h
  have ht := addOrderOf_dvd_iff_nsmul_eq_zero.mp h
  rw [one_nsmul] at ht
  exact (QuotientAddGroup.eq_zero_iff _).mp ht

end Vector
end BUFM.PositiveBG.Signed
end

end


-- KDRealTransport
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

def note (z : ZTwo C) (g h : G) := z.val g h - C g (z.val 1 1)

lemma note_id (z : ZTwo C) (g : G) : note z 1 g = 0 ∧ note z g 1 = 0 := by
  have he := z.property.2 1 1 g
  have hf := z.property.2 g 1 1
  simp only [d₂,map_one,one_mul,mul_one,AddMonoid.End.one_apply,sub_self,zero_add,
    sub_add_cancel] at he hf
  rw [note,note,map_one,AddMonoid.End.one_apply]
  exact ⟨he,sub_eq_zero.mpr (sub_eq_zero.mp hf).symm⟩

lemma note_closed (z : ZTwo C) (g h k : G) : d₂ C (note z) g h k = 0 := by
  refine Eq.trans ?_ (z.property.2 g h k)
  simp only [d₂,note,map_sub,act_mul]
  abel

lemma note_move (z : ZTwo C) (s t g : G) (hs : s*s = 1) (ht : t*t = 1) (he : s*g = g*t) :
    ∃ x, note z s s = C g (note z t t) + (x + C s x) := by
  refine ⟨note z s g - note z g t,?_⟩
  have e₁ := note_closed z s s g
  have e₂ := note_closed z s g t
  have e₃ := note_closed z g t t
  rw [d₂,hs,he,(note_id _ _).1] at e₁
  rw [d₂,he] at e₂
  rw [d₂,ht,(note_id _ _).2] at e₃
  have h := congrArg₂ (· + ·) (congrArg₂ (· - ·) e₁ e₂) e₃
  simp only [sub_zero,add_zero] at h
  rw [map_sub,← sub_eq_zero]
  exact Eq.trans (by abel) (neg_eq_zero.mpr h)

variable {i : M →+ N} {q : N →+ L}
namespace Sequence
variable (a : Sequence A B C i q)
include a

lemma transfer_fixed (z : ZTwo C) (s t g : G) (hs : s*s = 1) (ht : t*t = 1)
    (he : s*g = g*t) (h : ∃ n, B t n = n ∧ q n = note z t t) :
    ∃ n, B s n = n ∧ q n = note z s s := by
  obtain ⟨m,hm,hm'⟩ := h
  obtain ⟨x,hx⟩ := note_move z _ _ _ hs ht he
  obtain ⟨n,rfl⟩ := a.sur x
  refine ⟨B g m + (n + B s n),?_,?_⟩
  · rw [map_add,map_add,← act_mul,← act_mul,he,hs,map_one,AddMonoid.End.one_apply,
      act_mul,hm,add_comm (B s n)]
  · rw [map_add,map_add,a.right,a.right,hm',hx]

def sub (a : Sequence A B C i q) (H : Subgroup G) :
    Sequence (A.comp H.subtype) (B.comp H.subtype) (C.comp H.subtype) i q :=
  ⟨fun g => a.left g.val,fun g => a.right g.val,a.inj,a.sur,a.seq,
    a.lc.comp_continuous continuous_subtype_val⟩

end Sequence

namespace Marks
variable (W : Marks G) {H : Subgroup G} (V : Marks H)

def LiesOver : Prop :=
  ∀ v, V.t v ≠ 1 → ∃ y g, (V.t v).val * g = g * W.t y

lemma descend [Finite (G ⧸ H)] (a : Sequence A B C i q) (h : LiesOver W V)
    (z : ZTwo C) (hz : ∀ y, ∃ n : W.plus B y, q n.val = (W.eval y z).val) :
    ∀ v, ∃ n : V.plus (B.comp H.subtype) v,
      q n.val = (V.eval v (Vector.restrict H z)).val := by
  intro v
  by_cases hv : V.t v = 1
  · obtain ⟨n,hn⟩ := a.sur (V.eval v (Vector.restrict H z)).val
    exact ⟨⟨n,(V.plus_iff _ _ _).mpr (by rw [hv,map_one,AddMonoid.End.one_apply])⟩,hn⟩
  obtain ⟨y,g,he⟩ := h v hv
  obtain ⟨n,hn⟩ := hz y
  have hs : (V.t v).val * (V.t v).val = 1 :=
    congrArg Subtype.val (V.sq v)
  obtain ⟨m,hm,hm'⟩ := a.transfer_fixed z _ _ _ hs (W.sq y) he
    ⟨n.val,(W.plus_iff _ _ _).mp n.property,hn⟩
  refine ⟨⟨m,(V.plus_iff _ _ _).mpr hm⟩,?_⟩
  change q m = note (Vector.restrict H z) (V.t v) (V.t v)
  rw [hm',note,note,Vector.restrict_val,Vector.restrict_val]
  rfl

end Marks
end BUFM.PositiveBG.Signed
end

end


-- KDSylow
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
variable {p b : ℕ} [Fact p.Prime] {Z : Type} [Group Z] [Finite Z]

structure Family (W : Marks G) (p b : ℕ) : Prop where
  marked : Marked W p b
  scalar : Scalar W p
  regular : ∀ H : Subgroup G, H.Normal → IsOpen (H:Set G) → Finite (G ⧸ H) →
    RegularAt W p b H

structure Subfields (W : Marks G) (p b : ℕ) (s : G →* Z) : Prop where
  lc : IsLocallyConstant s
  small : p.Coprime (Nat.card Z)
  above : ∀ (H : Subgroup G), IsOpen (H:Set G) → H ≤ s.ker →
    ∃ V : Marks H, W.LiesOver V ∧ Family V p b

variable {W : Marks G} {s : G →* Z}

theorem Subfields.reduction (E : Subfields W p b s)
    [Finite M] (A : Action G M) (ha : IsLocallyConstant A) :
    ∃ (H : Subgroup G), Finite (G ⧸ H) ∧ IsOpen (H:Set G) ∧ p.Coprime H.index ∧
      ∃ V : Marks H, W.LiesOver V ∧ Family V p b ∧
      ∃ (P : Type u) (_ : Group P) (_ : Finite P) (π : H →* P),
        IsPGroup p P ∧ Function.Surjective π ∧ IsLocallyConstant π ∧ Factors π (A.comp H.subtype) := by
  let r := A.toHomUnits.prod s
  have hr : IsLocallyConstant r := (Polar.units_constant A ha).prodMk E.lc
  haveI : Finite (AddMonoid.End M) := Finite.of_injective
    (fun f : AddMonoid.End M => (f : M → M)) DFunLike.coe_injective
  let P : Sylow p r.range := Classical.arbitrary _
  let B : Subgroup r.range := P.toSubgroup
  let H := B.comap r.rangeRestrict
  have he : H.index = B.index := B.index_comap_of_surjective r.rangeRestrict_surjective
  have hq : p.Coprime H.index := by
    rw [he,(Fact.out : p.Prime).coprime_iff_not_dvd]
    exact P.not_dvd_index
  haveI : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by
    rw [← Subgroup.index_eq_card, he,Subgroup.index_eq_card]
    exact Nat.card_pos.ne')
  have hr' : IsLocallyConstant r.rangeRestrict :=
    IsLocallyConstant.desc _ Subtype.val hr Subtype.val_injective
  have ho : IsOpen (H:Set G) := hr' (B:Set r.range)
  let π : H →* B := (r.rangeRestrict.comp H.subtype).codRestrict B (fun x => x.property)
  have hπ : IsLocallyConstant π :=
    IsLocallyConstant.desc _ Subtype.val (hr'.comp_continuous continuous_subtype_val)
      Subtype.val_injective
  let cross : B →* Z := (MonoidHom.snd _ _).comp (r.range.subtype.comp B.subtype)
  let D : Action B M :=
    (Units.coeHom _).comp ((MonoidHom.fst _ _).comp (r.range.subtype.comp B.subtype))
  have ht : H ≤ s.ker := by
    intro g hg
    obtain ⟨n,hn⟩ := P.isPGroup' (π ⟨g,hg⟩)
    have a : s g ^ (p^n) = 1 := (map_pow cross _ _).symm.trans
      ((congrArg cross hn).trans (map_one cross))
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one a) (orderOf_dvd_natCard (s g))
    rw [(E.small.pow_left n).gcd_eq_one] at hd
    exact (pow_one _).symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd)
  obtain ⟨V,e,m⟩ := E.above H ho ht
  refine ⟨H,inferInstance,ho,hq,V,e,m,B,inferInstance,inferInstance,π,P.isPGroup',?_,hπ,?_⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := r.rangeRestrict_surjective y
    exact ⟨⟨x,hy⟩,rfl⟩
  · intro x hx
    exact (congrArg D hx).trans (map_one D)

lemma Family.correct (e : Family W p b) {P : Type u} [Group P] [Finite P]
    {π : G →* P} (hp : IsPGroup p P) (hs : Function.Surjective π)
    (hc : IsLocallyConstant π) [Finite M] (h : Factors π A) (hm : ∀ x, p^b • x = (0:M)) :
    W.Correct A := by
  haveI : Finite (G ⧸ π.ker) :=
    Finite.of_injective _ (QuotientGroup.quotientKerEquivOfSurjective π hs).injective
  exact h.correct W hp hs hc e.marked e.scalar
    (e.regular π.ker inferInstance (hc.isOpen_fiber _) inferInstance) hm
end BUFM.PositiveBG.Signed
end

end


-- KDLifting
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

variable {p b : ℕ} [Fact p.Prime] {Z : Type} [Group Z] [Finite Z]
    {W : Marks G} {s : G →* Z} {i : M →+ N} {q : N →+ L}

lemma Vector.retract [Finite M] {H : Subgroup G} [Finite (G ⧸ H)] (ho : IsOpen (H:Set G))
    {n : ℕ} (hn : n.Coprime H.index)
    (hA : IsLocallyConstant A) (h : Bounded (A.comp H.subtype)) (hm : ∀ x : M, n • x = 0) :
    Bounded A := by
  have b := (transfer ho (D:=A.comp H.subtype)
    (hA.comp_continuous continuous_subtype_val) h).1
  haveI := b.one
  haveI := b.two
  constructor
  · apply Finite.of_injective (oneMap (unit_eq H A))
    exact fun x y he => Subtype.ext (funext fun g =>
      unit_inj H A (congrFun (congrArg Subtype.val he) g))
  · apply Finite.of_injective (down (unit_eq H A))
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z,rfl⟩ := onto _ _ y
    rw [down_apply] at hy
    have hi := counit_push H A z
    rw [hy,map_zero] at hi
    have hn' : n • qTwo _ z = 0 := by
      rw [← map_nsmul,show n • z = 0 from Subtype.ext
        (funext fun g => funext fun k => hm _),map_zero]
    have he := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn')
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hi.symm)
    rw [hn.gcd_eq_one] at he
    have ht := addOrderOf_dvd_iff_nsmul_eq_zero.mp he
    rwa [one_nsmul] at ht

theorem Subfields.bounded (E : Subfields W p b s)
    [Finite M] (ha : IsLocallyConstant A) (hm : ∀ x : M, p^b • x = 0) : Bounded A := by
  obtain ⟨H,hF,ho,hi,V,e,v,P,g,f,π,hp,hs,hc,h⟩ := E.reduction A ha
  exact Vector.retract ho (hi.pow_left b) ha (v.correct hp hs hc h hm).1 hm

def Liftable (W : Marks G) (a : Sequence A B C i q) : Prop :=
  ∀ z : ZTwo C, (∀ y, ∃ n : W.plus B y, q n.val = (W.eval y z).val) →
    ∃ y, down a.right y = qTwo _ z

theorem Subfields.lift (E : Subfields W p b s)
    [Finite M] [Finite N] [Finite L] (a : Sequence A B C i q)
    (hm : ∀ x : N, p^b • x = 0) : Liftable W a := by
  obtain ⟨H,hF,ho,hi,V,e,v,P,g,f,π,hp,hs,hc,h⟩ := E.reduction B a.lc
  let t := a.sub H
  have h' : Factors π (A.comp H.subtype) := by
    intro x hx
    apply AddMonoidHom.ext
    intro m
    apply a.inj
    rw [t.left,h _ hx]
    rfl
  have h'' : Factors π (C.comp H.subtype) := by
    intro x hx
    apply AddMonoidHom.ext
    intro l
    obtain ⟨m,rfl⟩ := a.sur l
    rw [← t.right,h _ hx]
    rfl
  have ha := sub_primary i a.inj hm
  have hq := quotient_primary q a.sur hm
  obtain ⟨D,hD⟩ := h''.model hs
  have hC : IsLocallyConstant (C.comp H.subtype) := by rw [← hD]; exact hc.comp D
  intro z hz
  apply Vector.core_lift ho a.right (hi.pow_left b) hq z
  exact t.lifts V (v.correct hp hs hc h' ha) (v.correct hp hs hc h hm)
    (v.correct hp hs hc h'' hq) (v.marked _ _ hC hq) _
      (W.descend V a e z hz)

#print axioms Subfields.lift
#print axioms Subfields.bounded
end BUFM.PositiveBG.Signed
end

end


-- KDPartition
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

lemma curry_lc {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {f : X → Y → Z} (h : IsLocallyConstant (Function.uncurry f)) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  let s := {z : X × Y | f z.1 z.2 = f x z.2}
  have hs : IsOpen s := (h.prodMk (h.comp_continuous
    ((continuous_const (y:=x)).prodMk continuous_snd))) {p | p.1 = p.2}
  have he : ({x} : Set X) ×ˢ (Set.univ : Set Y) ⊆ s := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact congrArg (fun w => f w b) (show a = x from ha)
  obtain ⟨u,v,hu,_,hx,hv,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hs he
  exact ⟨u,hu,hx rfl,fun a ha => funext fun b => h (a:=(a,b)) ⟨ha,hv (Set.mem_univ _)⟩⟩

structure Partition (G : Type u) [Group G] [TopologicalSpace G] where
  T : Type u
  [finite : Finite T]
  cl : G → T
  sur : Function.Surjective cl
  lc : IsLocallyConstant cl
  stable : ∀ g h, cl g = cl h → ∀ k, cl (g*k) = cl (h*k)

attribute [instance] Partition.finite

lemma partition [CompactSpace G] {Z : Type u} {f : G → Z} (hf : IsLocallyConstant f) :
    ∃ r : Partition G, ∀ g h, r.cl g = r.cl h → f g = f h := by
  let a := fun (g k : G) => f (g*k)
  have ha : IsLocallyConstant a :=
    curry_lc (hf.comp_continuous (continuous_fst.mul continuous_snd))
  haveI : Finite (Set.range a) := ha.range_finite
  refine ⟨⟨Set.range a,Set.rangeFactorization a,(by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩),
    IsLocallyConstant.desc _ Subtype.val ha Subtype.val_injective,?_⟩,?_⟩
  · intro g h e k
    have he : a g = a h := congrArg Subtype.val e
    exact Subtype.ext (funext fun x => by
      change f ((g*k)*x) = f ((h*k)*x)
      rw [mul_assoc,mul_assoc]
      exact congrFun he (k*x))
  · intro g h e
    have he : a g = a h := congrArg Subtype.val e
    simpa only [a,mul_one] using congrFun he 1

namespace Partition
variable (r : Partition G)
def rep : r.T → G := Function.surjInv r.sur
lemma cls (x : r.T) : r.cl (r.rep x) = x := Function.surjInv_eq r.sur x

def act (M : Type u) [AddCommGroup M] : Action G (r.T → M) where
  toFun g := {
    toFun := fun x t => x (r.cl (r.rep t * g))
    map_add' := fun _ _ => rfl
    map_zero' := rfl }
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    funext t
    exact congrArg x ((congrArg r.cl (mul_one _)).trans (r.cls t))
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    funext t
    exact congrArg x ((congrArg r.cl (mul_assoc _ _ _).symm).trans
      (r.stable _ _ (r.cls _).symm h))

lemma step (x : r.T → M) (g k : G) : r.act M g x (r.cl k) = x (r.cl (k*g)) :=
  congrArg x (r.stable _ _ (r.cls _) g)

lemma act_lc (M : Type u) [AddCommGroup M] : IsLocallyConstant (r.act M) := by
  let a := fun (g : G) t => r.cl (r.rep t * g)
  have ha : IsLocallyConstant a := Vector.lc_pi fun t =>
    r.lc.comp_continuous (continuous_const.mul continuous_id)
  exact IsLocallyConstant.desc _ (fun z : AddMonoid.End (r.T → M) => (z : _ → _))
    (ha.comp fun t (x : r.T → M) => x ∘ t) DFunLike.coe_injective
end Partition
end BUFM.PositiveBG.Signed
end

end


-- KDEfface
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

variable {c : G → G → G → M}
lemma third_lc [CompactSpace G] (h : LC₃ c) : IsLocallyConstant c := by
  have he : IsLocallyConstant (fun x : G => fun y : G × G => c x y.1 y.2) := curry_lc h
  exact he.comp (fun t g h => t (g,h))

/-- Continuous cochains in degree three are effaced by finite coefficient embeddings. -/
theorem efface [CompactSpace G] [Finite M] {n : ℕ} (hA : IsLocallyConstant A)
    (hm : ∀ x : M, n • x = 0) (hc : LC₃ c) (he : ∀ g h k l, d₃ A c g h k l = 0) :
    ∃ (N : Type u) (_ : AddCommGroup N) (_ : Finite N) (B : Action G N) (i : M →+ N),
      LocalRank.Equivariant A B i ∧ Function.Injective i ∧ IsLocallyConstant B ∧
      (∀ x : N, n • x = 0) ∧ ∃ b : G → G → N, LC₂ b ∧
      ∀ g h k, d₂ B b g h k = i (c g h k) := by
  obtain ⟨r,hr⟩ := partition (hA.prodMk (third_lc hc))
  let i : M →+ (r.T → M) := {
    toFun := fun m x => A (r.rep x) m
    map_add' := fun _ _ => funext fun _ => map_add _ _ _
    map_zero' := funext fun _ => map_zero _ }
  have hi (g : G) (m : M) : i m (r.cl g) = A g m :=
    DFunLike.congr_fun (congrArg Prod.fst (hr _ _ (r.cls _))) m
  have hi' (m : M) : i m (r.cl 1) = m := by rw [hi,map_one,AddMonoid.End.one_apply]
  let b := fun (g h : G) (x : r.T) => c (r.rep x) g h
  have hb (g h k : G) : b g h (r.cl k) = c k g h :=
    congrFun (congrFun (congrArg Prod.snd (hr _ _ (r.cls _))) g) h
  refine ⟨r.T → M,inferInstance,inferInstance,r.act M,i,?_,?_,r.act_lc _,fun _ =>
    funext fun _ => hm _,b,?_,?_⟩
  · intro g m
    funext t
    obtain ⟨k,rfl⟩ := r.sur t
    rw [r.step,hi,hi,act_mul]
  · intro x y h
    exact (hi' x).symm.trans ((congrFun h _).trans (hi' y))
  · exact Vector.lc_pi fun t => hc.comp_continuous
      ((continuous_const (y:=r.rep t)).prodMk continuous_id)
  · intro g h k
    funext t
    obtain ⟨x,rfl⟩ := r.sur t
    rw [d₂,Pi.sub_apply,Pi.add_apply,Pi.sub_apply,r.step,hb,hb,hb,hb,hi]
    have e := he x g h k
    rw [d₃] at e
    rw [← sub_eq_zero]
    exact Eq.trans (by abel) (neg_eq_zero.mpr e)
end BUFM.PositiveBG.Signed
end

end


-- KDTwist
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

variable {c : G → G → G → M}
def Delta (c : G → G → G → M) (t : G) := c 1 1 t + c t 1 1 + c t t t

def VanishesAt (A : Action G M) (c : G → G → G → M) (t : G) : Prop :=
  ∃ m, A t m - m = Delta c t

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma delta_bound (A : Action G M) (t : G) (ht : t*t = 1) (a : G → G → M) :
    A t (a t t - A t (a 1 1)) - (a t t - A t (a 1 1)) = Delta (d₂ A a) t := by
  simp only [Delta,d₂,ht,map_sub,← act_mul,one_mul,mul_one,map_one,AddMonoid.End.one_apply]
  abel

lemma from_local {R : Type u} [Group R] (j : R →* G) (s : R) (hs : s*s = 1)
    (a : R → R → M) (ha : ∀ g h k, d₂ (A.comp j) a g h k = c (j g) (j h) (j k)) :
    VanishesAt A c (j s) := by
  refine ⟨_,(delta_bound (A.comp j) s hs a).trans ?_⟩
  simp only [Delta,ha,map_one]

lemma at_one (A : Action G M) (hc : ∀ g h k l, d₃ A c g h k l = 0) :
    VanishesAt A c 1 := by
  have he := hc 1 1 1 1
  simp only [d₃,map_one,AddMonoid.End.one_apply,one_mul,sub_self,zero_add] at he
  exact ⟨0,by simp [Delta,he]⟩

variable {i : M →+ N} {q : N →+ L} {b : G → G → N}
namespace Sequence
variable (s : Sequence A B C i q)
include s

lemma push_two (hb : LC₂ b) (he : ∀ g h k, d₂ B b g h k = i (c g h k)) :
    ∃ z : ZTwo C, ∀ g h, z.val g h = q (b g h) := by
  refine ⟨⟨fun g h => q (b g h),hb.comp q,?_⟩,fun _ _ => rfl⟩
  intro g h k
  have hx := (congrArg q (he g h k)).trans (s.zero _)
  simpa only [d₂,map_sub,map_add,s.right _ _] using hx

lemma push_lifts (W : Marks G) (z : ZTwo C) (hz : ∀ g h, z.val g h = q (b g h))
    (he : ∀ g h k, d₂ B b g h k = i (c g h k))
    (hc : ∀ y, VanishesAt A c (W.t y)) (y : W.Y) :
    ∃ n : W.plus B y, q n.val = (W.eval y z).val := by
  let t := W.t y
  let x := b t t - B t (b 1 1)
  obtain ⟨m,hm⟩ := hc y
  have hm' : B t (i m) - i m = B t x - x := by
    rw [← s.left,← map_sub,hm]
    unfold x t
    rw [delta_bound B _ (W.sq y)]
    simp only [Delta,he,map_add]
  have hf : x - i m ∈ W.plus B y := by
    rw [Marks.plus_iff,map_sub,← sub_eq_zero]
    change B t x - B t (i m) - (x - i m) = 0
    rw [← sub_eq_zero] at hm'
    exact Eq.trans (by abel) (neg_eq_zero.mpr hm')
  refine ⟨⟨_,hf⟩,?_⟩
  change q (x - i m) = z.val t t - C t (z.val 1 1)
  rw [map_sub,s.zero,sub_zero,hz,hz]
  unfold x
  rw [map_sub,s.right]

end Sequence
end BUFM.PositiveBG.Signed
end

end


-- KDHigh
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
variable {i : M →+ N} {q : N →+ L} {b : G → G → N} {c : G → G → G → M}

lemma Sequence.cancel (s : Sequence A B C i q) (hb : LC₂ b)
    (he : ∀ g h k, d₂ B b g h k = i (c g h k)) (hz : ∀ g h, q (b g h) = 0) :
    ∃ a, LC₂ a ∧ d₂ A a = c := by
  let r := Function.invFun i
  have hr (g h : G) : i (r (b g h)) = b g h :=
    Function.invFun_eq ((s.seq _).mp (hz g h))
  refine ⟨fun g h => r (b g h),hb.comp r,?_⟩
  funext g h k
  apply s.inj
  rw [← he]
  simp only [d₂,map_sub,map_add,s.left _ _,hr]

lemma Sequence.subtract (s : Sequence A B C i q) (hb : LC₂ b)
    (he : ∀ g h k, d₂ B b g h k = i (c g h k)) (z : ZTwo C)
    (hz : ∀ g h, z.val g h = q (b g h)) (hl : ∃ y, down s.right y = qTwo _ z) :
    ∃ a, LC₂ a ∧ d₂ A a = c := by
  obtain ⟨y,hy⟩ := hl
  obtain ⟨w,rfl⟩ := onto _ _ y
  rw [down_apply] at hy
  obtain ⟨a,ha,ea⟩ := (same_iff _ _).mp hy.symm
  choose r hr using s.sur
  let z' := d₁ B (r ∘ a)
  have h' : LC₂ z' := d_one_lc s.lc (ha.comp r)
  apply s.cancel (b:=b-w.val-z') ((hb.sub w.property.1).sub h')
  · intro g h k
    change d₂ B (b - w.val - z') g h k = _
    have e₁ : d₂ B w.val g h k = 0 := w.property.2 _ _ _
    have e₂ : d₂ B z' g h k = 0 := d₂_d₁ B _ _ _ _
    refine Eq.trans ?_ (he g h k)
    rw [← sub_eq_zero]
    have t := (congrArg₂ (· + ·) e₁ e₂).trans (add_zero _)
    simp only [d₂,Pi.sub_apply,map_sub] at t ⊢
    exact Eq.trans (by abel) (neg_eq_zero.mpr t)
  · intro g h
    change q (b g h - w.val g h - z' g h) = 0
    have hx : z.val g h - q (w.val g h) = d₁ C a g h :=
      congrFun (congrFun ea g) h
    rw [map_sub,map_sub,← hz,hx,sub_eq_zero]
    simp only [z',d₁,Function.comp_apply,map_sub,map_add,s.right _ _,hr]

def High (W : Marks G) (A : Action G M) : Prop :=
  ∀ c, LC₃ c → (∀ g h k l, d₃ A c g h k l = 0) →
    (∀ y, VanishesAt A c (W.t y)) → ∃ f, LC₂ f ∧ d₂ A f = c

variable {p a : ℕ} [Fact p.Prime] {Z : Type} [Group Z] [Finite Z]
    {W : Marks G} {s : G →* Z}

theorem Subfields.high (E : Subfields W p a s) [CompactSpace G] [Finite M]
    (hA : IsLocallyConstant A) (hm : ∀ x : M, p^a • x = 0) : High W A := by
  intro c hc he hv
  obtain ⟨N,iN,fN,B,i,hi,inj,hB,hn,b,hb,eb⟩ := efface hA hm hc he
  have t := inducedSequence hi inj hB
  obtain ⟨z,hz⟩ := t.push_two hb eb
  exact t.subtract hb eb z hz (E.lift t hn z (t.push_lifts W z hz eb hv))

#print axioms Subfields.high
end BUFM.PositiveBG.Signed
end

end
