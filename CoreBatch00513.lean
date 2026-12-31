import CoreBatch00494
import CoreBatch00496


-- Positive.SemisimplicityTransportedToAnotherVectorSpace
section


/-! # Transport of invariant complements to another realization -/
noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type u} [Field F] {G : Type u} [Group G]
open PositiveBG.TraceCriterion
variable {A B C : Object G F}
theorem Iso.push_split (i : Iso A B) (h : Split A.act) : Split B.act := by
  intro U hU
  let e := Submodule.orderIsoMapComap i.e
  have hx : Stable A.act (e.symm U) := by
    intro g x hx
    change i.e (A.act g x) ∈ U
    rw [i.comm]
    exact hU _ _ hx
  obtain ⟨W,hW,hc⟩ := h _ hx
  have hh := e.isCompl_iff.mp hc
  rw [e.apply_symm_apply] at hh
  refine ⟨e W,?_,hh⟩
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨A.act g x,hW _ _ hx,i.comm g x⟩

def Object.moved (A B : Object G F) (e : A.space ≃ₗ[F] B.space) : Object G F where
  space := B.space
  act := e.conjRingEquiv.toMonoidHom.comp A.act

def Iso.move (e : A.space ≃ₗ[F] B.space) : Iso A (A.moved B e) where
  e := e
  comm := by
    intro g x
    change e (A.act g x) = e (A.act g (e.symm (e x)))
    rw [e.symm_apply_apply]

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.EqualityOfSemisimplificationsIsEquivalentToEqualityOfWeilTraces
section


/-! # Recovering the successive subquotients from the character in characteristic zero -/
noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type u} [Field F] {G : Type u} [Group G]
open PositiveBG.TraceCriterion
variable {A B C : Object G F}
variable [CharZero F]

theorem split_iso (hA : Split A.act) (hB : Split B.act)
    (ht : ∀ g, A.character g = B.character g) : Nonempty (Iso A B) := by
  have hd := ht 1
  rw [Object.character,Object.character,map_one A.act,map_one B.act,
    LinearMap.trace_one,LinearMap.trace_one] at hd
  let e := LinearEquiv.ofFinrankEq A.space B.space (Nat.cast_injective (R:=F) hd)
  let i := Iso.move (A:=A) (B:=B) e
  obtain ⟨D,hD⟩ := trace_criterion (i.push_split hA) hB
    (fun g ↦ (i.character g).symm.trans (ht g))
  exact ⟨⟨e.trans D,fun g x ↦ by
    change D (e (A.act g x)) = B.act g (D (e x))
    exact (congrArg D (i.comm g x)).trans (hD g (e x))⟩⟩

theorem same_iff_character : Same A B ↔ ∀ g, A.character g = B.character g := by
  refine ⟨Same.character,fun h ↦ ?_⟩
  obtain ⟨X,hX⟩ := A.graded_exists
  obtain ⟨Y,hY⟩ := B.graded_exists
  exact ⟨X,Y,hX,hY,split_iso hX.2 hY.2
    (fun g ↦ (hX.1.character g).symm.trans ((h g).trans (hY.1.character g)))⟩

theorem same_iff_trace {n : ℕ} {r s : G →* Matrix (Fin n) (Fin n) F} :
    Same (ofMatrix r) (ofMatrix s) ↔ ∀ g, (r g).trace = (s g).trace := by
  refine ⟨Same.trace,fun ht ↦ same_iff_character.mpr ?_⟩
  intro g
  have h := ht g
  rw [← endTrace,← endTrace s] at h
  exact h

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.ABilateralTraceRecurrenceFromAPositiveInterval
section


/-! # A bilateral recurrence determined by a consecutive interval of positive indices -/
noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type u} [Field F] {G : Type u} [Group G]
open PositiveBG.TraceCriterion
variable {A B C : Object G F}
theorem finite_window {d : ℕ} {c : ℕ → F} {u : ℤ → F}
    (h₀ : c 0 ≠ 0) (h₁ : c d ≠ 0)
    (hr : ∀ z : ℤ, ∑ j ∈ Finset.range (d+1), c j * u (z+j) = 0)
    (hu : ∀ j : ℕ, 0 < j → j ≤ d → u (j:ℤ) = 0) (z : ℤ) : u z = 0 := by
  let P := fun t : ℤ ↦ ∀ j : ℕ, 0 < j → j ≤ d → u (t+j) = 0
  have first (t : ℤ) (h : P t) : u t = 0 := by
    have hs := hr t
    rw [Finset.sum_range_succ',Finset.sum_eq_zero,zero_add,Nat.cast_zero,add_zero] at hs
    · exact (mul_eq_zero.mp hs).resolve_left h₀
    · intro j hj
      rw [h (j+1) (by omega) (Finset.mem_range.mp hj),mul_zero]
  have last (t : ℤ) (h : P t) : u (t+1+d) = 0 := by
    have hs := hr (t+1)
    rw [Finset.sum_range_succ,Finset.sum_eq_zero,zero_add] at hs
    · exact (mul_eq_zero.mp hs).resolve_left h₁
    · intro j hj
      rw [show t+1+j = t+↑(j+1:ℕ) by omega,h (j+1) (by omega) (Finset.mem_range.mp hj),mul_zero]
  apply first
  induction z using Int.induction_on with
  | hz => intro j hj hk; rw [zero_add,hu j hj hk]
  | hp i h =>
    intro j hj hk
    rcases hk.eq_or_lt with rfl|hl
    · exact last i h
    · rw [show (i:ℤ)+1+j = i+↑(j+1:ℕ) by omega,h (j+1) (by omega) hl]
  | hn i h =>
    intro j hj hk
    by_cases he : j = 1
    · rw [he, Nat.cast_one,sub_add_cancel,first _ h]
    · rw [show -(i:ℤ)-1+j = -(i:ℤ)+↑(j-1:ℕ) by omega,h (j-1) (by omega) (by omega)]

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.TheContinuousThirdTermOfTheShiftedCompactCone
section



/-! # The continuous third term and the cochain trace -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M}

variable {U N : Type u} [AddCommGroup N] {D : Action G N} {Ω : Places G U}
    {ha : IsLocallyConstant A} {hd : IsLocallyConstant (dual A D)}

def thirdTerm (Ω : Places G U) (N : Type u) [AddCommGroup N] : AddSubgroup (Third Ω N) where
  carrier := {f | LC₃ f.1 ∧ ∀ v, LC₂ (f.2 v)}
  zero_mem' := ⟨IsLocallyConstant.const _,fun _ ↦ IsLocallyConstant.const _⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,fun v ↦ (hf.2 v).add (hg.2 v)⟩
  neg_mem' hf := ⟨hf.1.neg,fun v ↦ (hf.2 v).neg⟩

def actual (x : Lim.changed (thirdCycles D Ω)) : thirdTerm Ω N :=
  ⟨x.val,(Lim.third_cycles.mp x.property).1,(Lim.third_cycles.mp x.property).2.1⟩

def Annihilates (D : Action G N) (τ : thirdTerm Ω N →+ primary p) : Prop :=
  ∀ t, t.val ∈ Lim.changed (thirdBounds D Ω) → τ t = 0

def asTrace {τ : thirdTerm Ω N →+ primary p} (hτ : Annihilates D τ) :
    Lim.three D Ω →+ primary p :=
  (Lim.clsThree D Ω).liftOfSurjective (onto _ _)
    ⟨τ.comp (AddMonoidHom.mk' actual fun _ _ ↦ rfl),
      fun t ht ↦ hτ (actual t) ((zero_iff (B := Lim.changed (thirdBounds D Ω)) t).mp ht)⟩

theorem asTrace_apply {τ : thirdTerm Ω N →+ primary p} (hτ : Annihilates D τ)
    (x : Lim.changed (thirdCycles D Ω)) :
    asTrace hτ (Lim.clsThree _ _ x) = τ (actual x) := by
  rw [asTrace]
  simp

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.TheCupOfADualOneCochainWithACompactTwoCycle
section


/-! # The cup with a continuous one-cochain, including the shifted local sign -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M}

variable {U N : Type u} [AddCommGroup N] {D : Action G N} {Ω : Places G U}
    {ha : IsLocallyConstant A} {hd : IsLocallyConstant (dual A D)}

def cup (ha : IsLocallyConstant A) (x : Lim.changed (compactCycles A Ω))
    (z : one G (M →+ N)) : thirdTerm Ω N := by
  have hf := (Lim.second_cycles.mp x.property).1
  have hl := (Lim.second_cycles.mp x.property).2.1
  have hz : IsLocallyConstant z.val := z.property
  refine ⟨(fun g h k ↦ z.val g (A g (x.val.1 h k)),
    fun v g h ↦ -z.val (Ω.i v g) (A (Ω.i v g) (x.val.2 v h))),?_,?_⟩
  · exact (hz.comp_continuous continuous_fst).comp₂
      ((ha.comp_continuous continuous_fst).comp₂ (hf.comp_continuous continuous_snd)
        (fun a m ↦ a m)) (fun f m ↦ f m)
  intro v
  exact ((hz.comp_continuous ((Ω.cont v).comp continuous_fst)).comp₂
    ((ha.comp_continuous ((Ω.cont v).comp continuous_fst)).comp₂
      ((hl v).comp_continuous continuous_snd) (fun a m ↦ a m)) (fun f m ↦ f m)).neg

def constantCup (x : Lim.changed (thirdCycles A Ω)) (z : M →+ N) : thirdTerm Ω N :=
  ⟨pushThree z x.val,((actual x).property.1).comp z,
    fun v ↦ ((actual x).property.2 v).comp z⟩

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.TheTwoCochainProductsAndAdditivityInTheGlobalVariable
section


/-! # Additivity of the signed cup products in the dual cochain -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M}

variable {U N : Type u} [AddCommGroup N] {D : Action G N} {Ω : Places G U}
    {ha : IsLocallyConstant A} {hd : IsLocallyConstant (dual A D)}

theorem cup_expr (ha : IsLocallyConstant A) (x : Lim.changed (compactCycles A Ω))
    (z : one G (M →+ N)) :
    (cup ha x z).val = (fun g h k ↦ z.val g (A g (x.val.1 h k)),
      fun v g h ↦ -z.val (Ω.i v g) (A (Ω.i v g) (x.val.2 v h))) := rfl

def cupMap (ha : IsLocallyConstant A) (x : Lim.changed (compactCycles A Ω)) :
    one G (M →+ N) →+ thirdTerm Ω N :=
  AddMonoidHom.mk' (cup ha x) (by
    intro y z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext v g h
    exact neg_add _ _)

def constantMap (x : Lim.changed (thirdCycles A Ω)) : (M →+ N) →+ thirdTerm Ω N :=
  AddMonoidHom.mk' (constantCup x) fun _ _ ↦ rfl

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.TheSignedCupOfACoboundaryIsAShiftedConeBoundary
section


/-! # A global coboundary paired with a compact cocycle -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M}

variable {U N : Type u} [AddCommGroup N] {D : Action G N} {Ω : Places G U}
    {ha : IsLocallyConstant A} {hd : IsLocallyConstant (dual A D)}

theorem exact_cup (ha : IsLocallyConstant A) (hd : IsLocallyConstant (dual A D))
    (x : Lim.changed (compactCycles A Ω)) (w : M →+ N) :
    (cup ha x (zeroDiff hd w)).val ∈ Lim.changed (thirdBounds D Ω) := by
  obtain ⟨hf,hl,hx⟩ := Lim.second_cycles.mp x.property
  apply Lim.third_boundaries.mpr
  refine ⟨fun g h ↦ w (x.val.1 g h),hf.comp w,fun v g ↦ w (x.val.2 v g),
    fun v ↦ (hl v).comp w,?_⟩
  rw [cup_expr]
  apply Prod.ext
  · funext g h k
    have e := congrArg (fun t : Third Ω M ↦ t.1 g h k) hx
    change d₂ A x.val.1 g h k = 0 at e
    have c := congrArg w e
    change (d₀ (dual A D) w g) (A g (x.val.1 h k)) =
      d₂ D (fun g h ↦ w (x.val.1 g h)) g h k
    simp only [d₀,AddMonoidHom.sub_apply,dual_eval,d₂,map_add,map_sub,map_zero] at c ⊢
    exact sub_eq_zero.mp (by rw [← neg_zero,← c]; abel)
  funext v g h
  have e := congrArg (fun t : Third Ω M ↦ t.2 v g h) hx
  change -x.val.1 (Ω.i v g) (Ω.i v h) - d₁ (A.comp (Ω.i v)) (x.val.2 v) g h = 0 at e
  have c := congrArg w e
  change -(d₀ (dual A D) w (Ω.i v g)) (A (Ω.i v g) (x.val.2 v h)) =
    -w (x.val.1 (Ω.i v g) (Ω.i v h)) -
      d₁ (D.comp (Ω.i v)) (fun s ↦ w (x.val.2 v s)) g h
  simp only [d₀,AddMonoidHom.sub_apply,dual_eval,d₁,MonoidHom.comp_apply,map_add,map_sub,
    map_neg,map_zero] at c ⊢
  exact sub_eq_zero.mp (by rw [← neg_zero,← c]; abel)

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.TheMapsOfCyclesInducedByTheTwoCupProductsAndTheCompactTrace
section


/-! # The two components of the middle map at the level of cocycles -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M}

variable {U N : Type u} [AddCommGroup N] {D : Action G N} {Ω : Places G U}
    {ha : IsLocallyConstant A} {hd : IsLocallyConstant (dual A D)}

variable {τ : thirdTerm Ω N →+ primary p}

def middleTwo (ha : IsLocallyConstant A) (hd : IsLocallyConstant (dual A D))
    (hτ : Annihilates D τ) : Lim.changed (compactCycles A Ω) →+
      cycles (insert (dual A D)) (qOne (dual A D)) p :=
  AddMonoidHom.mk' (fun x ↦ ⟨τ.comp (cupMap ha x),by
    intro z hz
    obtain ⟨w,hw⟩ := (zero_iff (B := (dZero (dual A D)).range) z).mp hz
    have e : insert (dual A D) z = zeroDiff hd w := Subtype.ext hw.symm
    rw [e]
    exact hτ _ (exact_cup ha hd x w)⟩) (by
      intro x y
      refine Subtype.ext (AddMonoidHom.ext fun z ↦ ?_)
      change τ (cup ha (x+y) z) = τ (cup ha x z) + τ (cup ha y z)
      rw [← map_add]
      apply congrArg τ
      apply Subtype.ext
      rw [AddSubgroup.coe_add, cup_expr, cup_expr, cup_expr]
      refine Prod.ext ?_ ?_
      · funext g h k
        simp
      · funext v g h
        simp [add_comm])

def middleThree (A : Action G M) (D : Action G N)
    (τ : thirdTerm Ω N →+ primary p) : Lim.changed (thirdCycles A Ω) →+
      cycles (invariants (dual A D)).subtype (AddMonoidHom.id _) p :=
  AddMonoidHom.mk' (fun x ↦ ⟨τ.comp (constantMap x),by
    intro z hz
    change z = 0 at hz
    rw [hz,map_zero,map_zero]⟩) (by
      intro x y
      refine Subtype.ext (AddMonoidHom.ext fun z ↦ ?_)
      change τ (constantCup (x+y) z) = τ (constantCup x z) + τ (constantCup y z)
      rw [← map_add]
      apply congrArg τ
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · funext g h k
        exact map_add z _ _
      · funext v g h
        exact map_add z _ _)

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.TwoDegreesOfLimsMiddleQuasiIsomorphismOnExplicitCycles
section


/-! # The middle quasi-isomorphism of Lim, Theorem 4.2.6, in degrees two and three -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M}

variable {U N : Type u} [AddCommGroup N] {D : Action G N} {Ω : Places G U}
    {ha : IsLocallyConstant A} {hd : IsLocallyConstant (dual A D)}

variable [IsTopologicalGroup G] {τ : thirdTerm Ω N →+ primary p}

/-- A test for the middle map to induce an isomorphism on the two groups
of cohomology. Both maps are the specified cup products followed by the
same cochain trace. No choices of isomorphisms on cohomology occur. -/
structure Isomorphisms (ha : IsLocallyConstant A) (hd : IsLocallyConstant (dual A D))
    (hτ : Annihilates D τ) : Prop where
  atTwo : Quasi (Lim.changed (boundaries A Ω)) (pull (oneDiff hd) p).range
    (middleTwo ha hd hτ)
  atThree : Quasi (Lim.changed (thirdBounds A Ω)) (pull (zeroDiff hd) p).range
    (middleThree A D τ)

variable {hτ : Annihilates D τ} (h : Isomorphisms ha hd hτ)
    (hm : ∀ x : M, p^b • x = 0)

def Isomorphisms.twoEquiv (h : Isomorphisms ha hd hτ) (hm : ∀ x : M, p^b • x = 0) :
    Lim.two A Ω ≃+ Char p (Segment.HOne (dual A D)) :=
  h.atTwo.iso.trans (secondEquiv hd (dual_killed hm))

def Isomorphisms.threeEquiv (h : Isomorphisms ha hd hτ) (hm : ∀ x : M, p^b • x = 0) :
    Lim.three A Ω ≃+ Char p (invariants (dual A D)) :=
  h.atThree.iso.trans (thirdEquiv hd (dual_killed hm))

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.LocalConstancyOfTheFullTateDualOfAFiniteModule
section


/-! # Continuity of the action on the full dual, via its finite level -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 320000
namespace CompactSecond.Infinite
variable {G K M U : Type u} [Group G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]}

variable [TopologicalSpace G] [AddCommGroup M] {N : Type u} [AddCommGroup N]
    {A : Action G M} {D : Action G N} (Ω : Places G U) (i : invariants (dual A D))
open CharacterComplex
variable {q : Function.Surjective π} {he : ∀ g, e (π g) = cyclotomic K p g}
    {Ω : Places G U} [IsTopologicalGroup G]

theorem dual_continuous (q : Function.Surjective π)
    (he : ∀ g, e (π g) = cyclotomic K p g) (hl : FiniteLevels e)
    (ha : IsLocallyConstant A) (hm : ∀ x : M, p^b • x = 0) :
    IsLocallyConstant (dual A (action q he)) := by
  let t := fullDual K hm
  have hz := dual_lc ha (show IsLocallyConstant (Tate K e b) from scale_lc (hl b))
  let f := fun a : AddMonoid.End (M →+ Mu K p b) ↦
    t.toAddMonoidHom.comp (a.comp t.symm.toAddMonoidHom)
  convert hz.comp f using 1
  funext g
  apply AddMonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := t.surjective x
  change dual A (action q he) g (t x) = t (dual A (Tate K e b) g (t.symm (t x)))
  rw [t.symm_apply_apply]
  exact (dual_action (A := A) hm q he g x).symm

end CompactSecond.Infinite
end BUFM.Primes.Catalogue

end
end


-- Positive.TheAdjunctionFromTheCochainProductsToTheTwoCohomologyPairings
section


/-! # The two cup formulas after passing to the shifted character quotient -/
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1800000

variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M}

variable {U N : Type u} [AddCommGroup N] {D : Action G N} {Ω : Places G U}
    {ha : IsLocallyConstant A} {hd : IsLocallyConstant (dual A D)}

variable [IsTopologicalGroup G] {τ : thirdTerm Ω N →+ primary p}
    {hτ : Annihilates D τ} (h : Isomorphisms ha hd hτ)
    (hm : ∀ x : M, p^b • x = 0)

theorem Isomorphisms.at_one (x : Lim.changed (compactCycles A Ω)) (z : cocycles (dual A D)) :
    h.twoEquiv hm (Lim.clsTwo A Ω x) (qOne _ z) = τ (cup ha x (insert _ z)) := by
  change secondEquiv hd (dual_killed hm) (h.atTwo.iso (cl _ _ x)) (qOne _ z) = _
  rw [Quasi.iso_apply]
  exact second_eval hd (dual_killed hm) (middleTwo ha hd hτ x) z

theorem Isomorphisms.at_zero (x : Lim.changed (thirdCycles A Ω)) (z : invariants (dual A D)) :
    h.threeEquiv hm (Lim.clsThree A Ω x) z = τ (constantCup x z.val) := by
  change thirdEquiv hd (dual_killed hm) (h.atThree.iso (cl _ _ x)) z = _
  rw [Quasi.iso_apply]
  exact third_eval hd (dual_killed hm) (middleThree A D τ x) z

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex

end
end


-- Positive.FullCohomologicalDualityFromTheMiddleQuasiIsomorphism
section



/-! # The full continuous duality pairing from the middle map -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 320000
namespace CompactSecond.Infinite
variable {G K M U : Type u} [Group G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]}

variable [TopologicalSpace G] [AddCommGroup M] {N : Type u} [AddCommGroup N]
    {A : Action G M} {D : Action G N} (Ω : Places G U) (i : invariants (dual A D))
open CharacterComplex
variable {q : Function.Surjective π} {he : ∀ g, e (π g) = cyclotomic K p g}
    {Ω : Places G U} [IsTopologicalGroup G]

variable {τ : thirdTerm Ω (Roots K p) →+ primary p} {hτ : Annihilates (action q he) τ}
    {ha : IsLocallyConstant A} {hd : IsLocallyConstant (dual A (action q he))}

def fromMiddle (hm : ∀ x : M, p^b • x = 0) (h : Isomorphisms ha hd hτ) :
    Duality Ω q he (asTrace hτ) A where
  atTwo := h.twoEquiv hm
  atThree := h.threeEquiv hm
  one x z t ht := by
    rw [h.at_one,asTrace_apply]
    exact congrArg τ (Subtype.ext ht.symm)
  zero x z t ht := by
    rw [h.at_zero,asTrace_apply]
    exact congrArg τ (Subtype.ext ht.symm)

end CompactSecond.Infinite
end BUFM.Primes.Catalogue

end
end


-- Positive.LimsTheoremForTheSpecifiedCochainMapInTwoDegrees
section


/-! # The middle quasi-isomorphism with one common cochain trace -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 320000
namespace CompactSecond.Infinite
variable {G K M U : Type u} [Group G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]}

variable [TopologicalSpace G] [AddCommGroup M] {N : Type u} [AddCommGroup N]
    {A : Action G M} {D : Action G N} (Ω : Places G U) (i : invariants (dual A D))
open CharacterComplex
variable {q : Function.Surjective π} {he : ∀ g, e (π g) = cyclotomic K p g}
    {Ω : Places G U} [IsTopologicalGroup G]

def MiddleMap (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)), (∀ i, Site R (f i) (d i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]), ∀ hl : FiniteLevels e, ∀ hc : ∀ g, e (π g) = cyclotomic K p g,
      let Ω := collection d q.quotient.continuous
      ∃ τ : thirdTerm Ω (Roots K p) →+ primary p,
        ∃ hτ : Annihilates (action q.quotient.surjective hc) τ,
          ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M)
            (ha : IsLocallyConstant A) (b : ℕ) (hm : ∀ x, p^b • x = (0 : M)),
            Isomorphisms ha (dual_continuous q.quotient.surjective hc hl ha hm) hτ

theorem MiddleMap.full (H : MiddleMap K p) : Full K p := by
  intro S hs hp R U _ f hf d hd G _ _ _ _ π q e hl hc
  obtain ⟨τ,hτ,h⟩ := H S hs hp R f hf d hd π q e hl hc
  refine ⟨asTrace hτ,?_⟩
  rintro M _ _ A ha ⟨b,hm⟩
  exact ⟨fromMiddle hm (h M A ha b hm)⟩

end CompactSecond.Infinite
end BUFM.Primes.Catalogue

end
end


-- Extended755.E122
section


/-! # Primary targets and passage from cohomology to representatives. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 160000
variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]
/-- Divisibility is used on the full primary target. No uniform
annihilator on the cochain group is needed. -/
def primaryDivisible (p : ℕ) [Fact p.Prime] : DivisibleBy (primary p) ℤ := by
  have hp : p.Prime := Fact.out
  letI : DivisibleBy CompactSupport.Circle ℕ :=
    AddGroup.divisibleByNatOfDivisibleByInt _
  haveI : DivisibleBy (primary p) ℕ := by
    apply divisibleByOfSMulRightSurj
    intro n hn x
    obtain ⟨a,m,hmp,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    obtain ⟨b,hb⟩ := exists_addOrderOf_eq_prime_pow_iff.mp x.property
    obtain ⟨y,hy⟩ := smul_right_surj_of_divisibleBy
      CompactSupport.Circle ℕ (pow_ne_zero a hp.ne_zero) x.val
    change p ^ a • y = x.val at hy
    have hy' : y ∈ primary p :=
      exists_addOrderOf_eq_prime_pow_iff.mpr ⟨b+a,by rw [pow_add,mul_smul,hy,hb]⟩
    obtain ⟨s,t,hst⟩ := (hp.coprime_pow_of_not_dvd (m:=b) hmp).isCoprime
    refine ⟨s • (⟨y,hy'⟩ : primary p),Subtype.ext ?_⟩
    change (p ^ a * m) • s • y = x.val
    rw [mul_comm,mul_smul,smul_comm (p ^ a) s,hy]
    have hz := congrArg (fun z : ℤ ↦ z • x.val) hst
    simpa only [add_smul,mul_smul,natCast_zsmul,hb,smul_zero,add_zero,one_smul,
      smul_comm s m] using hz
  exact AddGroup.divisibleByIntOfDivisibleByNat _

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 160000
variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

/-- Every character on a cohomology group extends to the full cochain
group killing the boundaries. The extension works simultaneously on
all cycles, even when their orders are unbounded. -/
theorem extendClass {B C : AddSubgroup X} (w : coho B C →+ primary p) :
    ∃ f : X →+ primary p, (∀ x ∈ B, f x = 0) ∧
      ∀ z : C, f z.val = w (cl B C z) := by
  letI := primaryDivisible p
  obtain ⟨a,ha⟩ :=
    (Module.Baer.of_divisible (primary p)).extension_property_addMonoidHom
      (coho B C).subtype Subtype.val_injective w
  exact ⟨a.comp (QuotientAddGroup.mk' B),fun x hx ↦ by
    have he : QuotientAddGroup.mk' B x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
    rw [AddMonoidHom.comp_apply,he,map_zero],
    fun z ↦ DFunLike.congr_fun ha (cl B C z)⟩

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 160000
variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

/-- Test the map on cycles using the given isomorphisms on classes. -/
theorem Quasi.of_classes {B C : AddSubgroup X} {D E : AddSubgroup Y}
    (f : C →+ E) (s : coho B C ≃+ Z) (t : coho D E ≃+ Z)
    (h : ∀ x : C, t (cl D E (f x)) = s (cl B C x)) :
    Quasi B D f where
  exact x := by
    rw [← zero_iff (B:=D) (f x),← zero_iff (B:=B) x,
      ← t.injective.eq_iff, map_zero,h, s.map_eq_zero_iff]
  onto y := by
    obtain ⟨z,hz⟩ := s.surjective (t (cl D E y))
    obtain ⟨x,rfl⟩ := Segment.onto B C z
    refine ⟨x,?_⟩
    change (y - f x).val ∈ D
    rw [← zero_iff (B:=D) (y - f x),map_sub,sub_eq_zero]
    exact t.injective ((h x).trans hz).symm

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
end
end


-- Extended755.E123
section


/-! # The local sign for a cup product with an infinite coefficient module. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 160000
variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable {G M U N : Type u} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup N] {A : Action G M} {D : Action G N}
    {Ω : Places G U}
/-- Lift one cohomological trace to a cochain trace on the continuous
third term, retaining its values on every class. -/
theorem representative (w : Lim.three D Ω →+ primary p) :
    ∃ τ : thirdTerm Ω N →+ primary p, Annihilates D τ ∧
      ∀ x, τ (actual x) = w (Lim.clsThree D Ω x) := by
  obtain ⟨a,ha,h⟩ :=
    extendClass (B:=Lim.changed (thirdBounds D Ω)) (C:=Lim.changed (thirdCycles D Ω)) w
  exact ⟨a.comp (thirdTerm Ω N).subtype,fun t ht ↦ ha _ ht,h⟩

theorem dual_identity (z : cocycles (dual A D)) (g h : G) (x : M) :
    z.val (g*h) (A (g*h) x) = z.val g (A g (A h x)) + D g (z.val h (A h x)) := by
  have he := (show Z₁ (dual A D) z.val from z.property).2 g h
  rw [d₁,sub_eq_zero] at he
  rw [← he,act_mul,AddMonoidHom.add_apply,dual_eval]

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 160000
variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

variable {G M U N : Type u} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup N] {A : Action G M} {D : Action G N}
    {Ω : Places G U}

/-- The coefficient action on the target may have infinite image.
The cocycle equation suffices to check both terms of the differential. -/
theorem cup_closed (ha : IsLocallyConstant A) (x : Lim.changed (compactCycles A Ω))
    (z : cocycles (dual A D)) :
    (cup ha x (insert _ z)).val ∈ Lim.changed (thirdCycles D Ω) := by
  have hx := (Lim.second_cycles.mp x.property).2.2
  apply Lim.third_cycles.mpr
  refine ⟨(cup ha x (insert _ z)).property.1,(cup ha x (insert _ z)).property.2,?_,?_⟩
  · intro g h k l
    have e := congrArg (fun t : Third Ω M ↦ t.1 h k l) hx
    change d₂ A x.val.1 h k l = 0 at e
    change d₃ D (fun a b c ↦ z.val a (A a (x.val.1 b c))) g h k l = 0
    rw [d₃,dual_identity]
    have hz := congrArg (fun t ↦ z.val g (A g t)) e
    simp only [d₂,map_add,map_sub,map_zero] at hz
    rw [← neg_zero,← hz]
    abel
  intro v g h k
  have e := congrArg (fun t : Third Ω M ↦ t.2 v h k) hx
  change -x.val.1 (Ω.i v h) (Ω.i v k) - d₁ (A.comp (Ω.i v)) (x.val.2 v) h k = 0 at e
  change -z.val (Ω.i v g) (A (Ω.i v g) (x.val.1 (Ω.i v h) (Ω.i v k))) -
    d₂ (D.comp (Ω.i v)) (fun a b ↦ -z.val (Ω.i v a) (A (Ω.i v a) (x.val.2 v b))) g h k = 0
  have hz := congrArg (fun t ↦ z.val (Ω.i v g) (A (Ω.i v g) t)) e
  simp only [d₁,MonoidHom.comp_apply,map_neg,map_add,map_sub,map_zero] at hz
  simp only [d₂,MonoidHom.comp_apply,map_neg,map_mul (Ω.i v),dual_identity]
  rw [← hz]
  abel

end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
end
end


-- Extended755.E124
section


/-! # Cohomological duality gives the required map on both groups of cycles. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
namespace CompactSecond.Infinite
variable {G K M U : Type u} [Group G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]}
variable [TopologicalSpace G] [AddCommGroup M] {A : Action G M}
open CharacterComplex
variable {q : Function.Surjective π} {he : ∀ g, e (π g) = cyclotomic K p g}
    {Ω : Places G U} [IsTopologicalGroup G]
variable {τ : thirdTerm Ω (Roots K p) →+ primary p} {hτ : Annihilates (action q he) τ}
    {ha : IsLocallyConstant A} {hd : IsLocallyConstant (dual A (action q he))}
    {tr : Lim.three (action q he) Ω →+ primary p}
theorem Duality.on_cycles (h : Duality Ω q he tr A)
    (ha : IsLocallyConstant A) (hd : IsLocallyConstant (dual A (action q he)))
    (hm : ∀ x : M, p^b • x = 0) (hτ : Annihilates (action q he) τ)
    (ht : ∀ t, τ (actual t) = tr (Lim.clsThree (action q he) Ω t)) :
    Isomorphisms ha hd hτ where
  atTwo := by
    apply Quasi.of_classes _ h.atTwo (secondEquiv hd (dual_killed hm))
    intro x
    apply AddMonoidHom.ext
    intro y
    obtain ⟨z,rfl⟩ := onto _ _ y
    refine (second_eval hd (dual_killed hm) (middleTwo ha hd hτ x) z).trans ?_
    let t : Lim.changed (thirdCycles (action q he) Ω) :=
      ⟨(cup ha x (insert _ z)).val,cup_closed ha x z⟩
    exact (ht t).trans (h.one x z t rfl).symm
  atThree := by
    apply Quasi.of_classes _ h.atThree (thirdEquiv hd (dual_killed hm))
    intro x
    apply AddMonoidHom.ext
    intro z
    refine (third_eval hd (dual_killed hm) (middleThree A (action q he) τ x) z).trans ?_
    let t := Lim.cupZero x z
    have e := Lim.cup_zero_formula x z
    have heq : constantCup x z.val = actual t := Subtype.ext e.symm
    change τ (constantCup x z.val) = _
    rw [heq,ht]
    exact (h.zero x z t e).symm

end CompactSecond.Infinite
end BUFM.Primes.Catalogue
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
namespace CompactSecond.Infinite
variable {G K M U : Type u} [Group G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]}
variable [TopologicalSpace G] [AddCommGroup M] {A : Action G M}
open CharacterComplex
variable {q : Function.Surjective π} {he : ∀ g, e (π g) = cyclotomic K p g}
    {Ω : Places G U} [IsTopologicalGroup G]
variable {τ : thirdTerm Ω (Roots K p) →+ primary p} {hτ : Annihilates (action q he) τ}
    {ha : IsLocallyConstant A} {hd : IsLocallyConstant (dual A (action q he))}
    {tr : Lim.three (action q he) Ω →+ primary p}

/-- The prescribed cochain products require only duality on classes.
Choose a single extension before varying the finite module. -/
theorem Full.middle (h : Full K p) : MiddleMap K p := by
  intro S hs hp R U _ f hf d hd G _ _ _ _ π q e hl hc
  obtain ⟨tr,htr⟩ := h S hs hp R f hf d hd π q e hl hc
  obtain ⟨τ,hτ,ht⟩ := representative tr
  refine ⟨τ,hτ,?_⟩
  intro M _ _ A ha b hm
  obtain ⟨u⟩ := htr M A ha ⟨b,hm⟩
  exact u.on_cycles ha (dual_continuous q.quotient.surjective hc hl ha hm) hm hτ ht

theorem cohomology_iff_middle : Full K p ↔ MiddleMap K p :=
  ⟨Full.middle,MiddleMap.full⟩

end CompactSecond.Infinite
end BUFM.Primes.Catalogue
end
end
