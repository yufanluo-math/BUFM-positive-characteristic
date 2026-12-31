import BUFM.TateOrders
import Mathlib.Algebra.Field.ULift
import CoreBatch00303
import CoreBatch00340
import CoreBatch00350
import CoreBatch00118


-- Positive.TheNumberOfClassesUnderAdditiveEquivalence
section


/-! # Counting represented classes under an isomorphism of cochains -/
noncomputable section
namespace BUFM.CompactSupport
open Function
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 360000
namespace Chart
variable {G H M : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [AddCommGroup M] (e : H ≃ₜ* G) (A : Action G M)

theorem number {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] (e : X ≃+ Y)
    {S : Set X} {T : Set Y} {B : AddSubgroup X} {C : AddSubgroup Y}
    (h : ∀ x, e x ∈ T ↔ x ∈ S) (hb : ∀ x, e x ∈ C ↔ x ∈ B) :
    Nat.card ((QuotientAddGroup.mk' B) '' S) = Nat.card ((QuotientAddGroup.mk' C) '' T) := by
  have he : B.map e.toAddMonoidHom = C := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [hb]
    exact ⟨fun ⟨z,hz,hzx⟩ ↦ e.injective hzx ▸ hz,fun hx ↦ ⟨x,hx,rfl⟩⟩
  let q := QuotientAddGroup.congr B C e he
  have ht : e '' S = T := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [h]
    exact e.injective.mem_set_image
  rw [← Nat.card_image_of_injective q.injective,← ht,Set.image_image,Set.image_image]
  rfl

theorem fixed_count : h₀ (A.comp e.toMonoidHom) = h₀ A := by
  have hs : invariants (A.comp e.toMonoidHom) = invariants A := by
    ext x
    rw [mem_invariants,mem_invariants]
    constructor
    · intro h g
      obtain ⟨t,rfl⟩ := e.surjective g
      exact h t
    exact fun h g ↦ h (e g)
  rw [h₀,hs]

end Chart
end BUFM.CompactSupport

end
end


-- Positive.TheCocyclesAndCoboundariesOfDegreeOne
section


/-! # Continuous cochains of degree one under a group homeomorphism -/
noncomputable section
namespace BUFM.CompactSupport
open Function
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 360000
namespace Chart
variable {G H M : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [AddCommGroup M] (e : H ≃ₜ* G) (A : Action G M)

def one (M : Type u) [AddCommGroup M] : (G → M) ≃+ (H → M) where
  toFun a := a ∘ e
  invFun b := b ∘ e.symm
  left_inv a := by funext g; exact congrArg a (e.apply_symm_apply g)
  right_inv a := by funext g; exact congrArg a (e.symm_apply_apply g)
  map_add' _ _ := rfl

theorem cocycle_one (z : G → M) :
    one e M z ∈ cocycles (A.comp e.toMonoidHom) ↔ z ∈ cocycles A := by
  change Z₁ _ _ ↔ Z₁ _ _
  constructor
  · intro h
    apply Z₁.of_rule
    · have he : one e M z ∘ e.symm = z := (one e M).left_inv z
      exact he ▸ h.1.comp_continuous (show Continuous e.symm from e.symm.continuous)
    intro g k
    obtain ⟨a,rfl⟩ := e.surjective g
    obtain ⟨b,rfl⟩ := e.surjective k
    rw [← map_mul]
    exact h.rule a b
  intro h
  apply Z₁.of_rule (h.1.comp_continuous e.continuous)
  intro g k
  change z (e (g*k)) = _
  rw [map_mul]
  exact h.rule _ _

theorem boundary_one (z : G → M) :
    one e M z ∈ (dZero (A.comp e.toMonoidHom)).range ↔ z ∈ (dZero A).range := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,(one e M).injective h⟩
  rintro ⟨x,rfl⟩
  exact ⟨x,rfl⟩

end Chart
end BUFM.CompactSupport

end
end


-- Positive.TheCountInDegreeOneUnderAGroupIsomorphism
section


/-! # The first cohomology group as the image of its cocycles -/
noncomputable section
namespace BUFM.CompactSupport
open Function
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 360000
namespace Chart
variable {G H M : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [AddCommGroup M] (e : H ≃ₜ* G) (A : Action G M)

theorem classes_image :
    (classes A (cocycles A) : Set ((G → M) ⧸ (dZero A).range)) =
      (QuotientAddGroup.mk' (dZero A).range) '' (cocycles A : Set (G → M)) := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,z.property,rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨⟨z,hz⟩,rfl⟩

theorem first_count : h₁ (A.comp e.toMonoidHom) = h₁ A := by
  change Nat.card ↥(SetLike.coe (classes (A.comp e.toMonoidHom) (cocycles _))) =
    Nat.card ↥(SetLike.coe (classes A (cocycles A)))
  rw [classes_image,classes_image]
  exact (number (one e M) (cocycle_one e A) (boundary_one e A)).symm

def two (M : Type u) [AddCommGroup M] : (G → G → M) ≃+ (H → H → M) where
  toFun a g h := a (e g) (e h)
  invFun b g h := b (e.symm g) (e.symm h)
  left_inv a := by
    funext g h
    exact congrArg₂ a (e.apply_symm_apply g) (e.apply_symm_apply h)
  right_inv a := by
    funext g h
    exact congrArg₂ a (e.symm_apply_apply g) (e.symm_apply_apply h)
  map_add' _ _ := rfl

end Chart
end BUFM.CompactSupport

end
end


-- Positive.TheTwoDifferentialsUnderAGroupIsomorphism
section


/-! # Local constancy and the two differentials meeting degree two -/
noncomputable section
namespace BUFM.CompactSupport
open Function
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 360000
namespace Chart
variable {G H M : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [AddCommGroup M] (e : H ≃ₜ* G) (A : Action G M)

theorem local_two (a : G → G → M) (ha : LC₂ a) : LC₂ (two e M a) :=
  ha.comp_continuous (show Continuous (Prod.map e e) from e.continuous.prodMap e.continuous)

theorem first_diff (z : G → M) :
    two e M (d₁ A z) = d₁ (A.comp e.toMonoidHom) (one e M z) := by
  funext g h
  change d₁ A z (e g) (e h) = z (e g) + A (e g) (z (e h)) - z (e (g * h))
  rw [d₁,map_mul]

theorem second_diff (z : G → G → M) (g h k : H) :
    d₂ (A.comp e.toMonoidHom) (two e M z) g h k = d₂ A z (e g) (e h) (e k) := by
  change A (e g) (z (e h) (e k)) - z (e (g*h)) (e k) + z (e g) (e (h*k)) -
    z (e g) (e h) = _
  rw [map_mul,map_mul,d₂]

theorem cocycle_two (z : G → G → M) :
    (LC₂ (two e M z) ∧ ∀ g h k, d₂ (A.comp e.toMonoidHom) (two e M z) g h k = 0) ↔
    LC₂ z ∧ ∀ g h k, d₂ A z g h k = 0 := by
  constructor
  · rintro ⟨hl,h⟩
    refine ⟨?_,fun a b c ↦ ?_⟩
    · have ht := local_two e.symm _ hl
      rwa [show two e.symm M (two e M z) = z from (two e M).left_inv z] at ht
    obtain ⟨i,rfl⟩ := e.surjective a
    obtain ⟨j,rfl⟩ := e.surjective b
    obtain ⟨k,rfl⟩ := e.surjective c
    rw [← second_diff,h]
  rintro ⟨hl,h⟩
  exact ⟨local_two e _ hl,fun a b c ↦ (second_diff e A z a b c).trans (h _ _ _)⟩

end Chart
end BUFM.CompactSupport

end
end


-- Positive.TheCountInDegreeTwoUnderAGroupIsomorphism
section


/-! # The induced bijection on continuous second cohomology -/
noncomputable section
namespace BUFM.CompactSupport
open Function
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 360000
namespace Chart
variable {G H M : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [AddCommGroup M] (e : H ≃ₜ* G) (A : Action G M)

theorem boundary_two (z : G → G → M) :
    two e M z ∈ twoBoundaries (A.comp e.toMonoidHom) ↔ z ∈ twoBoundaries A := by
  constructor
  · rintro ⟨b,hb,hz⟩
    refine ⟨one e.symm M b,hb.comp_continuous (show Continuous e.symm from e.symm.continuous),?_⟩
    apply (two e M).injective
    rw [hz,first_diff,show one e M (one e.symm M b) = b from (one e M).right_inv b]
  rintro ⟨b,hb,rfl⟩
  exact ⟨one e M b,hb.comp_continuous e.continuous,first_diff e A b⟩

theorem second_count : h₂ (A.comp e.toMonoidHom) = h₂ A := by
  unfold h₂
  symm
  apply number (two e M)
  · exact cocycle_two e A
  exact boundary_two e A

end Chart
end BUFM.CompactSupport

end
end


-- Positive.AuxiliaryCoefficientPlace
section



/-! # A coefficient comparison away from a given rational prime -/
noncomputable section
namespace BUFM.PositiveBG
open IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace SinglePlace.BaseChange
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [Finite k] [CharP k p]
open WittVector
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 55000


theorem auxiliary (q : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), q ≠ p ∧ ∃ V : Curves.Valuation.{u} p, CharZero V.D := by
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (q+1)
  haveI : Fact p.Prime := ⟨hp'⟩
  exact ⟨p,inferInstance,by omega,witt_ring p (ULift.{u} (ZMod p))⟩
end SinglePlace.BaseChange
end BUFM.PositiveBG

end
end


-- Positive.FiniteTranslatesOfALocallyConstantCochain
section


/-! # Right translates of a locally constant cochain on a compact group -/
noncomputable section
namespace BUFM.CompactSupport
open Function Topology Filter
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000
namespace Descent
variable {G M N : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [AddCommGroup M] [AddCommGroup N] {A : Action G M} {B : Action G N}
    {f : G → N} {c : G → G → M}
open scoped Classical

def translate (f : G → N) (g x : G) : N := f (x*g)

theorem shifts (h : IsLocallyConstant f) : IsLocallyConstant (translate f) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  have h₁ : IsLocallyConstant (fun a : G × G ↦ f (a.1 * a.2)) :=
    h.comp_continuous (continuous_fst.mul continuous_snd)
  have h₂ : IsLocallyConstant (fun a : G × G ↦ f (a.1 * g)) :=
    h.comp_continuous (continuous_fst.mul continuous_const)
  have hp : (Set.univ : Set G) ×ˢ {g} ⊆
      {a : G × G | f (a.1 * a.2) - f (a.1 * g) = 0} := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    change y = g at hy
    subst y
    exact sub_self _
  obtain ⟨U,V,_,hv,hu,hg,H⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton
      ((h₁.sub h₂).isOpen_fiber 0) hp
  refine ⟨V,hv,hg (Set.mem_singleton g),?_⟩
  intro a ha
  funext x
  exact sub_eq_zero.mp (H (show (x,a) ∈ U ×ˢ V from ⟨hu (Set.mem_univ _),ha⟩))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [AddCommGroup N] in
theorem preserve {a : G → N} (h : a ∈ Set.range (translate f)) (g : G) :
    translate a g ∈ Set.range (translate f) := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨g*b,funext fun x ↦ congrArg f (mul_assoc x g b).symm⟩

end Descent
end BUFM.CompactSupport

end
end


-- Positive.SummingOverDistinctTranslatesOfACochain
section


/-! # A finite sum independent of the evaluation point -/
noncomputable section
namespace BUFM.CompactSupport
open Function Topology Filter
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000
namespace Descent
variable {G M N : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [AddCommGroup M] [AddCommGroup N] {A : Action G M} {B : Action G N}
    {f : G → N} {c : G → G → M}
open scoped Classical

section
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

def permute (f : G → N) (g : G) : Equiv.Perm (Set.range (translate f)) where
  toFun a := ⟨translate a.val g,preserve a.property g⟩
  invFun a := ⟨translate a.val g⁻¹,preserve a.property g⁻¹⟩
  left_inv a := Subtype.ext (funext fun x ↦ congrArg a.val (inv_mul_cancel_right x g))
  right_inv a := Subtype.ext (funext fun x ↦ congrArg a.val (mul_inv_cancel_right x g))

theorem sum_at [Fintype (Set.range (translate f))] (g : G) :
    (∑ a : Set.range (translate f), a.val g) =
      ∑ a : Set.range (translate f), a.val 1 := by
  refine Fintype.sum_equiv (permute f g) _ _ (fun a ↦ ?_)
  exact congrArg a.val (one_mul g).symm

theorem sum_in [Fintype (Set.range (translate f))] (U : AddSubgroup N)
    (h : ∀ a b, d₁ B f a b ∈ U) (g : G) :
    Fintype.card (Set.range (translate f)) • f g +
      d₀ B (∑ a : Set.range (translate f), a.val 1) g ∈ U := by
  have t : ∀ a : Set.range (translate f), f g + B g (a.val 1) - a.val g ∈ U := by
    rintro ⟨_,x,rfl⟩
    simpa only [translate,one_mul,d₁] using h g x
  have e := U.sum_mem (t:=Finset.univ) (fun a _ ↦ t a)
  rwa [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    ← map_sum,sum_at g,add_sub_assoc] at e

end

end Descent
end BUFM.CompactSupport

end
end


-- Positive.AChangeOfPrimitiveKeepingTheSameBoundary
section


/-! # Choosing a primitive in a divisible saturated subgroup -/
noncomputable section
namespace BUFM.CompactSupport
open Function Topology Filter
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000
namespace Descent
variable {G M N : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [AddCommGroup M] [AddCommGroup N] {A : Action G M} {B : Action G N}
    {f : G → N} {c : G → G → M}
open scoped Classical

theorem corrected (U : AddSubgroup N)
    (hd : ∀ n : ℕ, 0 < n → ∀ x : N, ∃ y, n • y = x)
    (hs : ∀ n : ℕ, 0 < n → ∀ z : N, n • z ∈ U → z ∈ U)
    (hb : ∀ y, IsLocallyConstant (d₀ B y))
    (hf : IsLocallyConstant f) (hc : ∀ g h, d₁ B f g h ∈ U) :
    ∃ z : G → N, IsLocallyConstant z ∧ (∀ g, z g ∈ U) ∧ d₁ B z = d₁ B f := by
  let T := Set.range (translate f)
  letI : Fintype T := (shifts hf).range_finite.fintype
  haveI : Nonempty T := ⟨⟨_,1,rfl⟩⟩
  let n := Fintype.card T
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨y,hy⟩ := hd n hn (∑ a : T, a.val 1)
  refine ⟨f + d₀ B y,hf.add (hb y),fun g ↦ hs n hn _ ?_,?_⟩
  · rw [Pi.add_apply,nsmul_add,show n • d₀ B y g = d₀ B (n • y) g by
      rw [d₀,d₀,nsmul_sub,map_nsmul],hy]
    exact sum_in U hc g
  funext g h
  calc
    _ = d₁ B f g h + d₁ B (d₀ B y) g h := by
      simp only [d₁,Pi.add_apply,map_add]
      abel
    _ = _ := by rw [d₁_d₀,add_zero]

end Descent
end BUFM.CompactSupport

end
end


-- Positive.ReflectionOfBoundariesByASaturatedEmbedding
section


/-! # Reflection of coboundaries through a saturated inclusion of coefficients -/
noncomputable section
namespace BUFM.CompactSupport
open Function Topology Filter
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000
namespace Descent
variable {G M N : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [AddCommGroup M] [AddCommGroup N] {A : Action G M} {B : Action G N}
    {f : G → N} {c : G → G → M}
open scoped Classical

theorem reflect (j : M →+ N) (hi : Injective j)
    (he : ∀ g x, j (A g x) = B g (j x))
    (hd : ∀ n : ℕ, 0 < n → ∀ x : N, ∃ y, n • y = x)
    (hs : ∀ n : ℕ, 0 < n → ∀ z : N, n • z ∈ j.range → z ∈ j.range)
    (hb : ∀ y, IsLocallyConstant (d₀ B y))
    (hf : IsLocallyConstant f) (hc : ∀ g h, j (c g h) = d₁ B f g h) :
    ∃ a : G → M, IsLocallyConstant a ∧ c = d₁ A a := by
  obtain ⟨z,hz,hr,heq⟩ := corrected j.range hd hs hb hf
    (fun g h ↦ ⟨c g h,hc g h⟩)
  choose a ha using fun g ↦ (show ∃ x, j x = z g from hr g)
  refine ⟨a,?_,?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro g
    obtain ⟨V,hv,hg,h⟩ := hz.exists_open g
    exact ⟨V,hv,hg,fun k hk ↦ hi ((ha k).trans ((h k hk).trans (ha g).symm))⟩
  funext g h
  apply hi
  rw [hc,← heq,d₁,d₁,map_sub,map_add,he,ha,ha,ha]

end Descent
end BUFM.CompactSupport

end
end


-- Positive.ContinuousTwoCocyclesUnderAChangeOfFields
section




/-! # Functoriality in both the group and the coefficients -/
noncomputable section
namespace BUFM.CompactSupport.Descent
open Function Segment
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000
variable {G H M N : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [AddCommGroup M] [AddCommGroup N] {A : Action G M} {B : Action H N}
    {e : H ≃ₜ* G} {j : M →+ N}

def onCycles (he : ∀ g x, j (A (e g) x) = B g (j x)) :
    ZTwo A →+ ZTwo B where
  toFun z := ⟨fun a b ↦ j (z.val (e a) (e b)), by
    refine ⟨(Chart.local_two e _ z.property.1).comp j,?_⟩
    intro a b c
    have h := congrArg j (show d₂ A z.val (e a) (e b) (e c) = 0 from z.property.2 _ _ _)
    simp only [d₂, map_sub, map_add, he, map_zero] at h
    simp only [d₂,map_mul]
    exact h⟩
  map_zero' := Subtype.ext (funext fun _ ↦ funext fun _ ↦ map_zero j)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ map_add j _ _)

theorem zero_cycle (he : ∀ g x, j (A (e g) x) = B g (j x))
    (z : ZTwo A) (h : qTwo A z = 0) : qTwo B (onCycles he z) = 0 := by
  obtain ⟨f,hf,hz⟩ := (zero_iff _).mp h
  apply (zero_iff _).mpr
  refine ⟨fun g ↦ j (f (e g)),(hf.comp_continuous e.continuous).comp j,?_⟩
  funext a b
  change j (z.val (e a) (e b)) = _
  rw [hz,d₁,d₁,map_mul,map_sub,map_add,he]

end BUFM.CompactSupport.Descent

end
end


-- Positive.InjectivityInDegreeTwoForSaturatedCoefficients
section


/-! # Injectivity on second cohomology of compact groups -/
noncomputable section
namespace BUFM.CompactSupport.Descent
open Function Segment
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000
variable {G H M N : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [AddCommGroup M] [AddCommGroup N] {A : Action G M} {B : Action H N}
    {e : H ≃ₜ* G} {j : M →+ N}

def onClasses (he : ∀ g x, j (A (e g) x) = B g (j x)) : HTwo A →+ HTwo B :=
  descent (qTwo A) (onto _ _) ((qTwo B).comp (onCycles he)) (zero_cycle he)

theorem onClasses_apply (he : ∀ g x, j (A (e g) x) = B g (j x)) (z : ZTwo A) :
    onClasses he (qTwo A z) = qTwo B (onCycles he z) :=
  descent_apply _ _ _ _ _

variable [IsTopologicalGroup H] [CompactSpace H]

theorem onClasses_injective (he : ∀ g x, j (A (e g) x) = B g (j x))
    (hi : Injective j)
    (hd : ∀ n : ℕ, 0 < n → ∀ x : N, ∃ y, n • y = x)
    (hs : ∀ n : ℕ, 0 < n → ∀ z : N, n • z ∈ j.range → z ∈ j.range)
    (hb : ∀ y, IsLocallyConstant (d₀ B y)) : Injective (onClasses he) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨z,rfl⟩ := onto _ _ x
  rw [onClasses_apply] at hx
  obtain ⟨f,hf,hz⟩ := (zero_iff _).mp hx
  apply (zero_iff _).mpr
  apply (Chart.boundary_two e A z.val).mp
  exact reflect j hi (A:=A.comp e.toMonoidHom) he hd hs hb hf
    (fun a b ↦ congrFun (congrFun hz a) b)

end BUFM.CompactSupport.Descent

end
end


-- Positive.SaturationOfTheUnitsOfAnAlgebraicallyClosedField
section



/-! # A unit with a positive power in an algebraically closed subfield -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes CompactSupport CompactSupport.Segment Reduction
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 340000
namespace ScalarMap
variable {K L : Type u} [Field K] [Field L]
    (j : AlgebraicClosure K →+* AlgebraicClosure L)

def push : Scalars K →+ Scalars L :=
  MonoidHom.toAdditive (Units.map j.toMonoidHom)

theorem value (x : Scalars K) : valSc (push j x) = j (valSc x) := rfl

theorem injective : Function.Injective (push j) :=
  fun _ _ h ↦ sc_injective (j.injective (congrArg valSc h))

theorem root_in_field {x : AlgebraicClosure L} {n : ℕ} (hn : 0 < n)
    (h : x^n ∈ j.range) : x ∈ j.range := by
  letI := j.toAlgebra
  obtain ⟨t,ht⟩ := h
  have hx : IsIntegral (AlgebraicClosure K) x := by
    apply IsIntegral.of_pow hn
    rw [← ht]
    exact isIntegral_algebraMap
  exact hx.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)

theorem saturated (n : ℕ) (hn : 0 < n) (z : Scalars L)
    (h : n • z ∈ (push j).range) : z ∈ (push j).range := by
  obtain ⟨x,hx⟩ := h
  have hp : valSc z ^ n ∈ j.range := by
    refine ⟨valSc x,?_⟩
    rw [← value,hx,valSc,toMul_nsmul,Units.val_pow_eq_pow_val]
    rfl
  obtain ⟨u,hu⟩ := root_in_field j hn hp
  have hne : u ≠ 0 := fun h ↦ z.toMul.ne_zero (hu.symm.trans (h ▸ map_zero j))
  exact ⟨Additive.ofMul (Units.mk0 u hne),sc_injective hu⟩

end ScalarMap
end BUFM.Primes.NormSymbol

end
end


-- Positive.TheBrauerInjectionAfterChangingTheDecompositionGroup
section


/-! # The map on Brauer groups with the specified action of the local group -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes CompactSupport CompactSupport.Segment Reduction
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 340000
namespace ScalarMap
variable {K L : Type u} [Field K] [Field L]
    (j : AlgebraicClosure K →+* AlgebraicClosure L)
variable {D T : Type u} [Group D] [Group T] [TopologicalSpace D] [TopologicalSpace T]
    {l : D →* GK K} {r : T →* GK L} {e : T ≃ₜ* D}
    (hc : ∀ (g : T) x, actOn (r g) (j x) = j (actOn (l (e g)) x))

include hc

theorem equivariant (g : T) (x : Scalars K) :
    push j (algebraic l (e g) x) = algebraic r g (push j x) :=
  sc_injective (hc g (valSc x)).symm

def extension : HTwo (algebraic l) →+ HTwo (algebraic r) :=
  Descent.onClasses (equivariant j hc)

theorem formula (z : ZTwo (algebraic l)) :
    extension j hc (qTwo _ z) =
      qTwo _ (Descent.onCycles (equivariant j hc) z) :=
  Descent.onClasses_apply _ _

theorem faithful [IsTopologicalGroup T] [CompactSpace T] (hr : Continuous r) :
    Function.Injective (extension j hc) :=
  Descent.onClasses_injective (equivariant j hc) (injective j)
    (fun _ hn x ↦ divide_scalars x hn) (saturated j) (scalar_boundary_lc hr)

end ScalarMap
end BUFM.Primes.NormSymbol

end
end


-- Positive.TheBocksteinClassAfterChangingFields
section



/-! # The integral connecting class and a change of ground field -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes CompactSupport CompactSupport.Segment Reduction
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 340000
namespace ScalarMap
variable {K L : Type u} [Field K] [Field L]
    (j : AlgebraicClosure K →+* AlgebraicClosure L)
variable {D T : Type u} [Group D] [Group T] [TopologicalSpace D] [TopologicalSpace T]
    {l : D →* GK K} {r : T →* GK L} {e : T ≃ₜ* D}
    (hc : ∀ (g : T) x, actOn (r g) (j x) = j (actOn (l (e g)) x))

include hc

theorem cyclic_formula {n : ℕ} [NeZero n]
    (u : (AlgebraicClosure K)ˣ) (hu : ∀ g, actOn (l g) u.val = u.val)
    (a : (AlgebraicClosure L)ˣ) (ha : ∀ g, actOn (r g) a.val = a.val)
    (h : a.val = j u.val) (χ : D → ZMod n) (hχ : IsLocallyConstant χ)
    (hadd : ∀ g h, χ (g*h) = χ g + χ h) :
    extension j hc (qTwo _ (cyclic l u hu χ hχ hadd)) =
      qTwo _ (cyclic r a ha (χ ∘ e) (hχ.comp_continuous e.continuous)
        (fun g t ↦ (congrArg χ (map_mul e g t)).trans (hadd _ _))) := by
  rw [formula]
  congr 1
  apply Subtype.ext
  funext g t
  apply sc_injective
  change j (u ^ carry χ (e g) (e t)).val = (a ^ carry (χ ∘ e) g t).val
  rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,map_pow,h]
  rfl

end ScalarMap
end BUFM.Primes.NormSymbol

end
end


-- Positive.LinearRetractionOfInverse
section


/-! # An inverse over the ground field by a linear retraction -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module
universe u v w t
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 380000
variable {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    {W : Type w} {I : Type t} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

omit [DecidableEq W] [Fintype I] [DecidableEq I] in
theorem left_map (q : E →ₗ[K] K) (A : Matrix I W K) (B : Matrix W I E) :
    (A.map (algebraMap K E) * B).map q = A * B.map q := by
  ext i j
  simp only [map_apply,Matrix.mul_apply,map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

omit [DecidableEq W] [Fintype I] [DecidableEq I] in
theorem right_map (q : E →ₗ[K] K) (A : Matrix I W E) (B : Matrix W I K) :
    (A * B.map (algebraMap K E)).map q = A.map q * B := by
  ext i j
  simp only [map_apply,Matrix.mul_apply,map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem inverse (A : Matrix W I K) (B : Matrix I W E)
    (hu : A.map (algebraMap K E) * B = 1) (hl : B * A.map (algebraMap K E) = 1) :
    ∃ T : Matrix I W K, A * T = 1 ∧ T * A = 1 := by
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K E)
    (LinearMap.ker_eq_bot.mpr (algebraMap K E).injective)
  have ho : q 1 = 1 := by
    have h : q (algebraMap K E 1) = 1 := LinearMap.congr_fun hq 1
    rwa [map_one] at h
  exact ⟨B.map q,by rw [← left_map,hu,Matrix.map_one q (map_zero q) ho],
    by rw [← right_map,hl,Matrix.map_one q (map_zero q) ho]⟩

end BUFM.PositiveBG.RealCohomology.Descent

end
end
