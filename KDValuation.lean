import KDVirtual
import CoreBatch10205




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
open Slice
variable {p : ℕ} {i : M →+ N} {q : N →+ L}

lemma exact_range (e : LocalRank.Equivariant A B i) (hi : Function.Injective i) :
    Exact A B (inducedQuot e) i (QuotientAddGroup.mk' i.range) :=
  ⟨e,fun _ _ => rfl,hi,QuotientAddGroup.mk'_surjective _,fun _ =>
    QuotientAddGroup.eq_zero_iff _⟩

lemma times_equiv (p : ℕ) (A : Action G M) :
    LocalRank.Equivariant A A (times p M) := fun g x => (map_nsmul (A g) p x).symm

lemma times_exact (p : ℕ) (A : Action G M) :
    Exact (tor p A) A (image (times_equiv p A)) (tors p M).subtype
      (times p M).rangeRestrict := by
  refine ⟨fun _ _ => rfl,image_eq _,Subtype.val_injective,
    AddMonoidHom.rangeRestrict_surjective _,fun x => ?_⟩
  exact ⟨fun h => ⟨⟨x,congrArg Subtype.val h⟩,rfl⟩,by
    rintro ⟨m,rfl⟩
    exact Subtype.ext m.property⟩

namespace Mass
variable (F : Mass G p)
lemma norm_killed [Finite M] (h : Killed p M) : F.norm A = 1 := by
  haveI := (finite_parts p M).left
  haveI := (finite_parts p M).right
  apply (div_eq_one_iff_eq (F.pos _ (tors_k p)).ne').mpr
  symm
  let j := (take p M).comp (tors p M).subtype
  have he : LocalRank.Equivariant (tor p A) (rem p A) j := fun _ _ => rfl
  apply F.iso (mod_k p) he
  constructor
  · intro x y hxy
    change take p M x.val = take p M y.val at hxy
    rw [← sub_eq_zero,← map_sub,take_eq] at hxy
    obtain ⟨m,hm⟩ := hxy
    exact Subtype.ext (sub_eq_zero.mp (hm.symm.trans (h _)))
  · intro x
    obtain ⟨m,rfl⟩ := take_surj p x
    exact ⟨⟨m,h _⟩,rfl⟩

lemma norm_finite (A : Action G M) [Finite M] : F.norm A = 1 := by
  suffices h : ∀ n, ∀ (T : Type u) [AddCommGroup T] [Finite T], Nat.card T = n →
      ∀ D : Action G T, F.norm D = 1 from h _ _ rfl A
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T _ _ he D
    subst n
    let r := times p T
    by_cases hi : Function.Injective r
    · haveI : Subsingleton (tors p T) := by
        refine ⟨fun x y => Subtype.ext (hi ?_)⟩
        exact (show r x.val = 0 from x.property).trans (show r y.val = 0 from y.property).symm
      have hs := Finite.surjective_of_injective hi
      haveI : Subsingleton (mod p T) := by
        have h (x : mod p T) : x = 0 := by
          obtain ⟨m,rfl⟩ := take_surj p x
          exact (take_eq p m).mpr (hs m)
        exact ⟨fun x y => (h x).trans (h y).symm⟩
      rw [norm,F.one,F.one,div_one]
    have hlt : Nat.card r.range < Nat.card T := by
      have hk : Nontrivial r.ker := (r.ker.nontrivial_iff_ne_bot).mpr
        (mt (AddMonoidHom.ker_eq_bot_iff r).mp hi)
      rw [card_hom r]
      exact lt_mul_of_one_lt_right Nat.card_pos (Finite.one_lt_card_iff_nontrivial.mpr hk)
    rw [F.norm_exact (times_exact p D) (finite_parts _ _) (finite_parts _ _),
      F.norm_killed (tors_k p),one_mul]
    exact ih _ hlt _ rfl _

lemma norm_embed (e : LocalRank.Equivariant A B i) (hi : Function.Injective i)
    [Finite (N ⧸ i.range)] (h : Parts p M) : F.norm A = F.norm B := by
  rw [F.norm_exact (exact_range e hi) h (finite_parts _ _),F.norm_finite (inducedQuot e),mul_one]

end Mass
end BUFM.PositiveBG.Signed
end
