import CoreBatch10752
import CoreBatch00756
import CoreBatch00332
import BUFM.RelativeQuotient
import CoreBatch10374
import BUFM.LocalPrimes


-- JrRecLimEvaluation
section


/-! Identifying both adjunctions with the arithmetic cup products. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

variable {G V K M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field K] [CharZero K] {p b : ℕ} [Fact p.Prime]
    [AddCommGroup M] [Module (ZMod (p^b)) M]
    {A : Action G M} {D : Action G (Mu K p b)} {Ω : Places G V}
    (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)
open CharacterComplex

abbrev theta (K M : Type u) [Field K] [CharZero K] [AddCommGroup M]
    (p b : ℕ) [Fact p.Prime] [Module (ZMod (p^b)) M] :
    TensorDual K M p b ≃+ (M →+ Mu K p b) :=
  Twist.canonical (K := K) (M := M) (p := p) (b := b)

variable {T : Type u} [AddCommGroup T] (e : T ≃+ (M →+ Mu K p b))

omit [CharZero K] [Module (ZMod (p^b)) M] [Fact p.Prime] in
theorem product₁ (x : Lim.changed (compactCycles A Ω)) (y : cocycles (dual A D)) :
    product21 e ha hd (insert₂ Ω A x)
      (j₁ e (dual A D) y) = insert₃ Ω D (first ha hd x y) := by
  apply Subtype.ext
  change _ = (first ha hd x y).val
  rw [first_formula]
  apply Prod.ext
  · funext g h k
    exact congrArg (fun m ↦ dual A D (g*h) m (x.val.1 g h))
      (e.apply_symm_apply (y.val k))
  funext v g h
  exact congrArg (fun m ↦ dual A D (Ω.i v g) m (x.val.2 v g))
    (e.apply_symm_apply (y.val (Ω.i v h)))

omit [CharZero K] [Module (ZMod (p^b)) M] [Fact p.Prime] in
theorem product₀ (x : Lim.changed (thirdCycles A Ω)) (y : invariants (dual A D)) :
    product30 e ha hd (insert₃ Ω A x)
      (j₀ e (dual A D) y) = insert₃ Ω D (Lim.cupZero x y) := by
  apply Subtype.ext
  change _ = (Lim.cupZero x y).val
  rw [first_zero]
  apply Prod.ext
  · funext g h k
    exact congrArg (fun m ↦ dual A D (g*h*k) m (x.val.1 g h k))
      (e.apply_symm_apply y.val)
  funext v g h
  exact congrArg (fun m ↦ dual A D (Ω.i v g * Ω.i v h) m (x.val.2 v g h))
    (e.apply_symm_apply y.val)

variable {hd} (t : H₃ Ω hd →+ ZMod (p^b))

def arithmeticTrace : Lim.three D Ω →+ ZMod (p^b) :=
  t.comp (comparison (three_compact Ω hd)).toAddMonoidHom

omit [CharZero K] in
theorem trace_image (x : Lim.changed (thirdCycles D Ω)) :
    liftTrace t (insert₃ Ω D x) = arithmeticTrace t (Lim.clsThree D Ω x) := by
  change _ = t (comparison (three_compact Ω hd) (Lim.clsThree D Ω x))
  rw [comparison_on]
  exact liftTrace_on t (included (three_compact Ω hd) x)

omit [CharZero K] [Module (ZMod (p^b)) M] in
theorem evaluates₂ (hx : ∀ y : one G T, p^b • y = 0) (hu : ∀ y : two G T, p^b • y = 0) (hv :
    Function.Bijective (middle₂ e ha hd (liftTrace t) (annihilates t))) :
    Evaluates (killed_one (A:=A) (D:=D)) (Lim.clsTwo A Ω) (qOne (dual A D))
      (fun x y ↦ Lim.clsThree D Ω (first ha hd x y)) := by
  letI : Module (ZMod (p^b)) (Segment.HOne (dual A D)) :=
    AddCommGroup.zmodModule (killed_one (A:=A) (D:=D))
  obtain ⟨f,hf⟩ := realize true (two_compact Ω ha)
    (one_classes e (dual_lc ha hd)) (p:=p) (b:=b) hx hu
    (F := adjoint₂ e ha hd (liftTrace t))
    (hf := closed₂ e ha hd (liftTrace t) (annihilates t))
    (hg := boundary₂ e ha hd (liftTrace t) (annihilates t)) hv
  refine ⟨arithmeticTrace t,f,?_⟩
  intro x y
  rw [hf]
  change liftTrace t (product21 e ha hd (insert₂ Ω A x)
    (j₁ e (dual A D) y)) = _
  rw [product₁ ha hd]
  exact trace_image t _

omit [CharZero K] [Module (ZMod (p^b)) M] in
theorem evaluates₃ (hx : ∀ y : T, p^b • y = 0) (hu : ∀ y : one G T, p^b • y = 0) (hv :
    Function.Bijective (middle₃ e ha hd (liftTrace t) (annihilates t))) :
    Evaluates (killed_zero (A:=A) (D:=D)) (Lim.clsThree A Ω)
      (id : invariants (dual A D) → _) (fun x y ↦ Lim.clsThree D Ω (Lim.cupZero x y)) := by
  letI : Module (ZMod (p^b)) (invariants (dual A D)) :=
    AddCommGroup.zmodModule (killed_zero (A:=A) (D:=D))
  obtain ⟨f,hf⟩ := realize false (three_compact Ω ha)
    (zero_classes e (dual_lc ha hd)) (p:=p) (b:=b) hx hu
    (F := adjoint₃ e ha hd (liftTrace t))
    (hf := closed₃ e ha hd (liftTrace t))
    (hg := boundary₃ e ha hd (liftTrace t) (annihilates t)) hv
  refine ⟨arithmeticTrace t,f,?_⟩
  intro x y
  refine (hf x y).trans ?_
  change liftTrace t (product30 e ha hd (insert₃ Ω A x)
    (j₀ e (dual A D) y)) = _
  rw [product₀ ha hd]
  exact trace_image t _

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.evaluates₂
#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.evaluates₃

end


-- JrRecLimQuasi
section


/-! Restrict the compact-first quasi-isomorphism to the two relevant
degrees of the shifted Hom complex. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 660000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

open CharacterComplex
variable {G V K M T : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field K] {p b : ℕ} [Fact p.Prime] [AddCommGroup M] [AddCommGroup T]
    {A : Action G M} {D : Action G (Mu K p b)}
    (Ω : Places G V) (e : T ≃+ (M →+ Mu K p b))
    (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)

def Quasi : Prop :=
  ∃ t : H₃ Ω hd →+ ZMod (p^b),
    Function.Bijective (middle₂ e ha hd (liftTrace t) (annihilates t)) ∧
    Function.Bijective (middle₃ e ha hd (liftTrace t) (annihilates t))

theorem two_tests (hx : ∀ y : T, p^b • y = 0)
    (hu : ∀ y : one G T, p^b • y = 0) (hz : ∀ y : two G T, p^b • y = 0)
    (h : Quasi Ω e ha hd) :
    Evaluates (killed_one (A:=A) (D:=D)) (Lim.clsTwo A Ω) (qOne (dual A D))
        (fun x y ↦ Lim.clsThree D Ω (first ha hd x y)) ∧
    Evaluates (killed_zero (A:=A) (D:=D)) (Lim.clsThree A Ω)
        (id : invariants (dual A D) → _) (fun x y ↦ Lim.clsThree D Ω (Lim.cupZero x y)) := by
  obtain ⟨t,h₂,h₃⟩ := h
  exact ⟨evaluates₂ (Ω:=Ω) (D:=D) (hd:=hd) ha e t hu hz h₂,
    evaluates₃ (Ω:=Ω) (D:=D) (hd:=hd) ha e t hx hu h₃⟩

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.two_tests

end


-- JrRecLimTensor
section


/-! Restrict the compact-first quasi-isomorphism to the two relevant
degrees of the shifted Hom complex. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 275000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

open CharacterComplex
variable {G V K M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field K] [CharZero K] {p b : ℕ} [Fact p.Prime] [AddCommGroup M] [Module (ZMod (p^b)) M]
    {A : Action G M} {D : Action G (Mu K p b)}
    (Ω : Places G V)
    (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)


omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem canonical_exists (A : Action G M) (D : Action G (Mu K p b)) :
    ∃ e : TensorDual K M p b ≃+ (M →+ Mu K p b),
      (∀ (f : Module.Dual (ZMod (p^b)) M) (t : Mu K p b) (x : M),
        e (f ⊗ₜ[ZMod (p^b)] t) x = f x • t) ∧
      (∀ g (x : TensorDual K M p b), transport (T:=TensorDual K M p b) e (dual A D) g x =
        Twist.diagonal A D g x) :=
  ⟨theta K M p b,fun _ _ _ ↦ rfl,diagonal (A:=A) (D:=D)⟩

omit [CharZero K] in
theorem tensor (e : TensorDual K M p b ≃+ (M →+ Mu K p b)) (h : @Quasi G V K M (TensorDual K M p b) inferInstance inferInstance inferInstance inferInstance p b inferInstance inferInstance inferInstance A D Ω e ha hd) :
    Evaluates (killed_one (A:=A) (D:=D)) (Lim.clsTwo A Ω) (qOne (dual A D))
        (fun x y ↦ Lim.clsThree D Ω (first ha hd x y)) ∧
    Evaluates (killed_zero (A:=A) (D:=D)) (Lim.clsThree A Ω)
        (id : invariants (dual A D) → _) (fun x y ↦ Lim.clsThree D Ω (Lim.cupZero x y)) := by
  have hr := @two_tests G V K M (TensorDual K M p b) inferInstance inferInstance inferInstance inferInstance p b inferInstance inferInstance inferInstance A D Ω e ha hd
    (annihilated p b (X:=TensorDual K M p b))
    (killed₁ (G:=G) (K:=K) (M:=M) (p:=p) (b:=b))
    (killed₂ (G:=G) (K:=K) (M:=M) (p:=p) (b:=b))
  exact hr h

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.tensor

end


-- JrRecLimPlaces
section




/-! The sum over finite and real places in the compact support cone. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

open Sites NumberField
variable {K U : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    {R : Infinity K} {f : U → Place K ⊕ R.W}
    (hf : Invariants.Enumeration S R f)

def locate (i : U) : S ⊕ InfinitePlace K :=
  match h : f i with
  | .inl v => .inl ⟨v,(hf.finite v).mpr ⟨i,h⟩⟩
  | .inr w => .inr (archimedean R w)

def forget (S : Set (Place K)) (R : Infinity K) : S ⊕ InfinitePlace K → Place K ⊕ R.W :=
  Sum.map Subtype.val (archimedean R).symm

omit [NumberField K] in
theorem forget_locate (i : U) : forget S R (locate hf i) = f i := by
  unfold locate
  split <;> simp_all [forget]

omit [NumberField K] in
theorem forget_inj : Function.Injective (forget S R) := by
  rintro (v|v) (w|w) h <;> simp [forget] at h ⊢
  · exact Subtype.ext h
  exact h

def list : U ≃ S ⊕ InfinitePlace K :=
  Equiv.ofBijective (locate hf) (by
    constructor
    · intro i j h
      apply hf.inj
      rw [←forget_locate hf i, ←forget_locate hf j,h]
    rintro (v|v)
    · obtain ⟨i,hi⟩ := (hf.finite v.val).mp v.property
      exact ⟨i,forget_inj ((forget_locate hf i).trans hi)⟩
    obtain ⟨i,hi⟩ := hf.real ((archimedean R).symm v)
    exact ⟨i,forget_inj ((forget_locate hf i).trans hi)⟩)

def AtPlace (v : S ⊕ InfinitePlace K) (J : Subgroup (GK K)) : Prop :=
  match v with
  | .inl w => ∃ P : RootIdeal K, Above P w.val ∧ J = decomp P
  | .inr w => ∃ c : GK K, ∃ h : RealLift w.embedding c, J = h.subgroup

omit [NumberField K] in
theorem at_all (d : U → Subgroup (GK K)) (hd : ∀ i, Site R (f i) (d i)) :
    ∀ i, AtPlace (list hf i) (d i) := by
  intro i
  have hi := hd i
  rw [← forget_locate hf i] at hi
  change AtPlace (locate hf i) (d i)
  cases h : locate hf i with
  | inl w =>
    rw [h] at hi
    change Site R (.inl w.val) (d i) at hi
    generalize d i = D at hi ⊢
    cases hi with
    | finite _ P hp => exact ⟨P,hp,rfl⟩
  | inr w =>
    rw [h] at hi
    change Site R (.inr ((archimedean R).symm w)) (d i) at hi
    generalize d i = D at hi ⊢
    cases hi
    have he : R.σ ((archimedean R).symm w) = w.embedding := R.σ.apply_symm_apply _
    exact ⟨_,he ▸ R.lift ((archimedean R).symm w),rfl⟩

omit [NumberField K] in
theorem real_places (R : Infinity K) (v : InfinitePlace K) : v.IsReal :=
  InfinitePlace.isReal_iff.mpr (real_embedding R v.embedding)

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.at_all

end


-- JrRecLimTate
section



/-! The Tate splice in the compact support sequence. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

open CharacterComplex
variable {G M V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] (Ω : Places G V) {A : Action G M}
  (ha : IsLocallyConstant A)

abbrev Splice (Ω : Places G V) := ∀ v, Option (Ω.D v)

def norm (A : Action G M) (s : Splice Ω) (v : V) : M →+ M :=
  match s v with
  | none => 0
  | some g => AddMonoidHom.mk' (fun x ↦ x + A (Ω.i v g) x)
    (by intro x y; simp only [map_add]; abel)

omit [IsTopologicalGroup G] in
theorem norm_fixed {s : Splice Ω} (hs : ∀ v c, s v = some c → Involution c)
    (v : V) (g : Ω.D v) (x : M) :
    A (Ω.i v g) (norm Ω A s v x) = norm Ω A s v x := by
  unfold norm
  cases h : s v with
  | none => exact map_zero _
  | some c =>
    have hc := hs v c h
    change A (Ω.i v g) (x + A (Ω.i v c) x) = x + A (Ω.i v c) x
    rcases hc.split g with rfl|rfl
    · rw [map_one,map_one,AddMonoid.End.one_apply]
    rw [map_add,←CompactSupport.act_mul,←map_mul,hc.square,map_one,map_one,
      AddMonoid.End.one_apply,add_comm]

/-- The negative local term occurs at real places only. -/
abbrev term₀ (s : Splice Ω) (M : Type u) := M × ({v : V // (s v).isSome} → M)

def extendByZero (s : Splice Ω) (v : V) : ({v : V // (s v).isSome} → M) →+ M :=
  if h : (s v).isSome then AddMonoidHom.mk' (fun f ↦ f ⟨v,h⟩) (fun _ _ ↦ rfl) else 0

def δ₀ (s : Splice Ω) : term₀ Ω s M →+ term₁ G V M :=
  AddMonoidHom.mk' (fun x : term₀ Ω s M ↦ (zeroDiff ha x.1,
    fun v ↦ -x.1 - norm Ω A s v (extendByZero Ω s v x.2))) (by
    intro x y
    apply Prod.ext
    · exact map_add (zeroDiff ha) _ _
    funext v
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add]
    abel)

theorem splice_complex {s : Splice Ω} (hs : ∀ v c, s v = some c → Involution c)
    (x : term₀ Ω s M) : δ₁ Ω ha (δ₀ Ω ha s x) = 0 := by
  apply Subtype.ext
  apply Prod.ext
  · funext g h
    exact d₁_d₀ A x.1 g h
  funext v g
  change -d₀ A x.1 (Ω.i v g) - d₀ (A.comp (Ω.i v))
    (-x.1 - norm Ω A s v (extendByZero Ω s v x.2)) g = 0
  simp only [d₀, MonoidHom.comp_apply,map_sub,map_neg,norm_fixed Ω hs]
  abel

section Arithmetic
open NumberField
variable {K : Type u} [Field K] [NumberField K] {S : Set (Place K)}
    (f : V ≃ S ⊕ InfinitePlace K) {d : V → Subgroup (GK K)}
    {π : GK K →* G} (hc : Continuous π)

def Applies (s : Splice (collection d hc)) : Prop :=
  (∀ v c, s v = some c → Involution c) ∧
    (∀ v, s v = none ↔ ∃ w : S, f v = .inl w)

omit [IsTopologicalGroup G] in
theorem exists_splice (h : ∀ v, AtPlace (f v) (d v)) :
    ∃ s : Splice (collection d hc), Applies f hc s := by
  have hx (v : V) : ∃ o : Option (d v), (∀ c, o = some c → Involution c) ∧
      (o = none ↔ ∃ w : S, f v = .inl w) := by
    have hv := h v
    cases he : f v with
    | inl w => exact ⟨none, by simp⟩
    | inr w =>
      rw [he] at hv
      obtain ⟨c,hc',he'⟩ := hv
      rw [he']
      refine ⟨some hc'.generator,?_,by simp⟩
      exact fun c e ↦ (Option.some.inj e) ▸ real_generator hc'
  choose s hs using hx
  exact ⟨s,fun v ↦ (hs v).1,fun v ↦ (hs v).2⟩
end Arithmetic

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.splice_complex
#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.exists_splice

end


-- JrRecLimGroup
section



/-! The quotient Galois group and the local Tate terms. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

open NumberField
variable {K G V M : Type u} [Field K] [NumberField K] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {S : Set (Place K)} {π : GK K →* G}

omit [IsTopologicalGroup G] in
theorem profinite (q : Restricted S π) : CompactSpace G ∧ TotallyDisconnectedSpace G := by
  haveI : CompactSpace (GK K) := inferInstanceAs
    (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  haveI : TotallyDisconnectedSpace (GK K) := inferInstanceAs
    (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have hker : IsClosed (π.ker : Set (GK K)) :=
    isClosed_singleton.preimage q.quotient.continuous
  haveI := Relative.disconnected π.ker hker
  let e := (QuotientGroup.quotientKerEquivOfSurjective π q.quotient.surjective).toEquiv
  have he : Continuous e :=
    (QuotientGroup.isQuotientMap_mk π.ker).continuous_iff.mpr q.quotient.continuous
  let h := Continuous.homeoOfEquivCompactToT2 (f:=e) he
  exact ⟨h.compactSpace,h.totallyDisconnectedSpace⟩

omit [T2Space G] in
theorem splice_at_places (q : Restricted S π) (f : V ≃ S ⊕ InfinitePlace K)
    (d : V → Subgroup (GK K)) (h : ∀ v, AtPlace (f v) (d v)) :
    let Ω := collection d q.quotient.continuous
    ∃ s : Splice Ω, Applies f q.quotient.continuous s ∧
      ∀ (M : Type u) [AddCommGroup M] (A : Action G M) (ha : IsLocallyConstant A),
        ∀ x, δ₁ Ω ha (δ₀ Ω ha s x) = 0 := by
  obtain ⟨s,hs⟩ := exists_splice f q.quotient.continuous h
  exact ⟨s,hs,fun M _ _ ha ↦ splice_complex _ ha hs.1⟩

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.profinite
#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.splice_at_places

end


-- JrRecArch
section


/-! # Tate and ordinary invariants at the two archimedean types -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000


open Sites NumberField

namespace Liu
variable {p b : ℕ} [Fact p.Prime]
variable {K G M : Type u} [Field K] [NumberField K] [Group G] [AddCommGroup M]
    {σ : K →+* ℂ} {c : GK K} (π : GK K →* G) (A : Action G M)

omit [NumberField K] in
theorem on_roots (h : RealLift σ c) (z : Mu K p b) :
    actOn c (valMu z) = valMu (-z) := by
  obtain ⟨ι,_,hι⟩ := h.lift
  apply ι.injective
  change ι ((show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from c) (valMu z)) = _
  rw [hι]
  apply mul_right_cancel₀ (show ι (valMu z) ≠ 0 from (map_ne_zero ι).mpr (Additive.toMul z.val).ne_zero)
  rw [RealLift.circle (NeZero.ne (p^b)) _ (by rw [← map_pow,val_power,map_one]),←map_mul]
  exact (map_one ι).symm.trans (congrArg ι
    (show (1 : AlgebraicClosure K) = valMu (-z) * valMu z from
      (Additive.toMul z.val).inv_val.symm))

omit [NumberField K] in
theorem square (h : RealLift σ c) (x : M) : A (π c) (A (π c) x) = x := by
  change (A (π c) * A (π c)) x = _
  rw [←map_mul,←map_mul,h.square,map_one,map_one]
  rfl

omit [NumberField K] in
theorem norm_value (h : RealLift σ c) (χ : Dual K p b M) (x : M) :
    valMu ((dualNorm K p b (A (π c)) (square π A h) χ).val x) =
      valMu (χ x) * actOn c (valMu (χ (A (π c) x))) := by
  change valMu (χ (minus (A (π c)) x)) = _
  rw [minus_apply,map_sub,sub_eq_add_neg,on_roots h]
  rfl

omit [NumberField K] in
theorem fixed_iff (h : RealLift σ c) (χ : Dual K p b M) :
    χ ∈ fixed K p b (A (π c)) ↔
      ∀ x, valMu (χ (A (π c) x)) = actOn c (valMu (χ x)) := by
  simp only [on_roots h,valMu_injective.eq_iff]
  rfl

/-- First ordinary and then Tate degree-zero cohomology of the dual.
Over a complex completion the local group is trivial. -/
def factors (p b : ℕ) [Fact p.Prime] (v : InfinitePlace K) (D : Subgroup (GK K)) : ℕ × ℕ :=
  if h : ∃ c : GK K, ∃ t : RealLift v.embedding c, D = t.subgroup then
    (Nat.card (fixed K p b (A (π h.choose))),
      Nat.card ((fixed K p b (A (π h.choose))) ⧸
        (dualNorm K p b (A (π h.choose)) (square π A h.choose_spec.choose)).range))
  else (Nat.card (Dual K p b M),1)

omit [NumberField K] in
theorem real_at (h : RealLift σ c) :
    h₀ (A.comp (π.comp h.subgroup.subtype)) = Nat.card (minus (A (π c))).ker := by
  have h₁ : invariants (A.comp (π.comp h.subgroup.subtype)) = (minus (A (π c))).ker := by
    ext x
    rw [mem_invariants,AddMonoidHom.mem_ker,minus_apply,sub_eq_zero]
    constructor
    · exact fun hx ↦ (hx h.generator).symm
    intro hx g
    rcases h.cases g with rfl|rfl
    · rw [map_one]; rfl
    exact hx.symm
  rw [h₀,h₁]

omit [NumberField K] in
theorem complex_at :
    h₀ (A.comp (π.comp (⊥ : Subgroup (GK K)).subtype)) = Nat.card M := by
  let B := A.comp (π.comp (⊥ : Subgroup (GK K)).subtype)
  have hu : ∀ x, x ∈ invariants B := by
    intro x
    apply (mem_invariants _).mpr
    intro g
    rw [Subsingleton.elim g 1,map_one]
    rfl
  exact Nat.card_congr (Equiv.subtypeUnivEquiv hu)

theorem arch_factor [Finite M] (hm : ∀ x : M, p^b • x = 0)
    {v : InfinitePlace K} {D : Subgroup (GK K)} (hD : decomposition v D) :
    0 < (factors π A p b v D).2 ∧
    (factors π A p b v D).1 * h₀ (A.comp (π.comp D.subtype)) =
      (factors π A p b v D).2 * (Nat.card M)^v.mult := by
  unfold factors
  split
  · rename_i h
    let c := h.choose
    let t := h.choose_spec.choose
    have hd : D = t.subgroup := h.choose_spec.choose_spec
    have hm₁ : v.IsReal := by
      obtain ⟨ι,hi,hg⟩ := t.lift
      apply InfinitePlace.isReal_iff.mpr
      apply ComplexEmbedding.isReal_iff.mpr
      refine RingHom.ext fun x ↦ ?_
      change star (v.embedding x) = _
      rw [←hi,←hg,AlgEquiv.commutes]
    haveI : Finite (Dual K p b M) := Nat.finite_of_card_ne_zero
      ((dual_card K hm).trans_ne Nat.card_pos.ne')
    let N := dualNorm K p b (A (π c)) (square π A t)
    refine ⟨Nat.card_pos,?_⟩
    change Nat.card (fixed K p b (A (π c))) * _ = Nat.card (_ ⧸ N.range) * _
    rw [hd,real_at π A t,InfinitePlace.mult,if_pos hm₁,pow_one,
      N.range.card_eq_card_quotient_mul_card_addSubgroup,mul_assoc]
    exact congrArg _ (norm_card K hm (A (π c)) (square π A t))
  · rename_i h
    obtain ⟨hv,rfl⟩ := hD.resolve_left h
    simp only [dual_card K hm,complex_at,InfinitePlace.mult,if_neg
      (InfinitePlace.not_isReal_iff_isComplex.mpr hv),one_mul,pow_two]
    exact ⟨Nat.one_pos,trivial⟩

end Liu
end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.Liu.arch_factor
#print axioms BUFM.PositiveBG.Journal.Liu.norm_value

end


-- JrRecEuler
section


/-! # From Liu's Euler characteristic to the ordinary archimedean factors -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000


open Sites NumberField

namespace Liu

/-- Theorem 7.1 and Remark 7.2(2), *Algebra & Number Theory* 19
(2025), p. 855. Take the identity extension of a number field. Write
the fraction using the orders of the ordinary and Tate groups of its
dual, in this order. -/
def Formula (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p →
    ∀ (d : InfinitePlace K → Subgroup (GK K)), (∀ v, decomposition v (d v)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (π : GK K →* G), Restricted S π →
    ∀ (b : ℕ), 0 < b → ∀ (M : Type u) [AddCommGroup M] [Finite M]
      (A : Action G M), IsLocallyConstant A → (∀ x, p^b • x = (0 : M)) →
      h₂ A * h₀ A * (∏ v : InfinitePlace K, (factors π A p b v (d v)).1) =
        h₁ A * ∏ v : InfinitePlace K, (factors π A p b v (d v)).2

theorem ordinary {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (h : Formula K p) : ArchEuler K p := by
  intro S hs hp d hd G _ _ _ _ π hπ b hb M _ _ A ha hm
  let a := fun v ↦ factors π A p b v (d v)
  let B := fun v ↦ h₀ (A.comp (π.comp (d v).subtype))
  let n := Nat.card M
  have hf (v : InfinitePlace K) : 0 < (a v).2 ∧ (a v).1 * B v = (a v).2 * n^v.mult :=
    arch_factor π A hm (hd v)
  have eq : (∏ v, (a v).1) * (∏ v, B v) = (∏ v, (a v).2) * (∏ v : InfinitePlace K, n^v.mult) := by
    rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun v _ ↦ (hf v).2)
  have ht : 0 < ∏ v, (a v).2 := Finset.prod_pos (fun v _ ↦ (hf v).1)
  have hu : h₂ A * h₀ A * (∏ v, (a v).1) = h₁ A * (∏ v, (a v).2) :=
    h S hs hp d hd π hπ b hb M A ha hm
  change h₀ A * h₂ A * (∏ v : InfinitePlace K, n^v.mult) = h₁ A * ∏ v, B v
  apply Nat.eq_of_mul_eq_mul_right ht
  rw [mul_comm (h₀ A),mul_assoc,mul_comm _ (∏ v, (a v).2),←eq,←mul_assoc,hu]
  ac_rfl

end Liu
end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.Liu.ordinary

end


-- JrRecLimBidual
section


/-! The complex R[0] for R = Z/p^b as a dualizing complex.  We verify
the biduality chain map term by term, including its degree sign. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

variable {p b : ℕ} [Fact p.Prime]
  {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
  [Module (ZMod (p^b)) X] [Module (ZMod (p^b)) Y]

/-- Differential at index -i-1 of the dual of a map at index i. -/
def transpose (i : ℤ) (d : X →ₗ[ZMod (p^b)] Y) :
    Module.Dual (ZMod (p^b)) Y →ₗ[ZMod (p^b)] Module.Dual (ZMod (p^b)) X where
  toFun f := if i % 2 = 0 then f.comp d else -(f.comp d)
  map_add' := by
    intro f g
    split <;> simp [LinearMap.add_comp,add_comm]
  map_smul' := by
    intro c f
    split <;> simp [LinearMap.smul_comp]

def bidualAt (p b : ℕ) (i : ℤ) (X : Type u) [AddCommGroup X] [Module (ZMod (p^b)) X] :
    X →ₗ[ZMod (p^b)] Module.Dual (ZMod (p^b)) (Module.Dual (ZMod (p^b)) X) :=
  if i % 2 = 0 then Module.Dual.eval _ X else -(Module.Dual.eval _ X)

omit [Fact p.Prime] in
theorem bidual_chain (i : ℤ) (d : X →ₗ[ZMod (p^b)] Y) (x : X) :
    transpose (-i-1) (transpose i d) (bidualAt p b i X x) =
      bidualAt p b (i+1) Y (d x) := by
  apply LinearMap.ext
  intro f
  by_cases h : i % 2 = 0
  · have h₁ : (-i-1) % 2 ≠ 0 := by omega
    have h₂ : (i+1) % 2 ≠ 0 := by omega
    simp [transpose,bidualAt,h,h₁,h₂,Module.Dual.eval_apply]
  have h₁ : (-i-1) % 2 = 0 := by omega
  have h₂ : (i+1) % 2 = 0 := by omega
  simp [transpose,bidualAt,h,h₁,h₂,Module.Dual.eval_apply]

theorem bidual_iso [Finite X] (i : ℤ) : Function.Bijective (bidualAt p b i X) := by
  unfold bidualAt
  split
  · exact evaluation p b X
  exact (Equiv.neg _).bijective.comp (evaluation p b X)

structure FiniteDualizing (p b : ℕ) : Prop where
  injective : Module.Injective (ZMod (p^b)) (ZMod (p^b))
  dualFinite : ∀ (X : Type u) [AddCommGroup X] [Module (ZMod (p^b)) X] [Finite X],
    Finite (Module.Dual (ZMod (p^b)) X)
  bidual : ∀ (X : Type u) [AddCommGroup X] [Module (ZMod (p^b)) X] [Finite X] (i : ℤ),
    Function.Bijective (bidualAt p b i X)
  chain : ∀ (X Y : Type u) [AddCommGroup X] [AddCommGroup Y]
      [Module (ZMod (p^b)) X] [Module (ZMod (p^b)) Y]
      (i : ℤ) (d : X →ₗ[ZMod (p^b)] Y) (x : X),
    transpose (-i-1) (transpose i d) (bidualAt p b i X x) = bidualAt p b (i+1) Y (d x)

theorem finiteDualizing (p b : ℕ) [Fact p.Prime] : FiniteDualizing.{u} p b :=
  ⟨selfInjective p b,fun X _ _ _ ↦ dual_finite p b X,fun _ _ _ _ i ↦ bidual_iso i,
    fun _ _ _ _ _ _ ↦ bidual_chain⟩

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.finiteDualizing

end


-- JrRecLimRing
section


/-! The coefficient ring in the finite specialization of the global duality theorem. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

open IsLocalRing NumberField Submodule

variable {p b : ℕ} [Fact p.Prime]

theorem complete_of_nilpotent {R : Type u} [CommRing R] {I : Ideal R}
    (h : IsNilpotent I) : IsAdicComplete I R := by
  obtain ⟨n,hn⟩ := h
  change I ^ n = ⊥ at hn
  refine { haus' := fun x hx ↦ ?_, prec' := fun f hf ↦ ⟨f n,fun m ↦ ?_⟩ }
  · simpa only [hn,bot_smul,SModEq.bot] using hx n
  rcases le_total m n with he|he
  · exact hf he
  have ht := hf he
  rw [hn,bot_smul,SModEq.bot] at ht
  rw [ht]

theorem p_divides (x : ZMod (p^b)) (hx : ¬IsUnit x) :
    (p : ZMod (p^b)) ∣ x := by
  have hp : p.Prime := Fact.out
  have hv : p ∣ x.val := by
    by_contra h
    have ht := (ZMod.isUnit_iff_coprime x.val (p^b)).mpr
      ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right b)
    exact hx (by simpa only [ZMod.natCast_zmod_val] using ht)
  simpa only [ZMod.natCast_zmod_val] using (Nat.cast_dvd_cast hv : (p : ZMod (p^b)) ∣ (x.val : ZMod (p^b)))

theorem ring_hypotheses (hb : 0 < b) :
    IsNoetherianRing (ZMod (p^b)) ∧ ∃ _hl : IsLocalRing (ZMod (p^b)),
      IsAdicComplete (maximalIdeal (ZMod (p^b))) (ZMod (p^b)) ∧
      Finite (ResidueField (ZMod (p^b))) ∧
      CharP (ResidueField (ZMod (p^b))) p := by
  have hp : p.Prime := Fact.out
  haveI : Fact (1 < p^b) := ⟨one_lt_pow₀ hp.one_lt hb.ne'⟩
  have hpn : (p : ZMod (p^b)) ^ b = 0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  letI hr : IsLocalRing (ZMod (p^b)) :=
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
      by_cases h : IsUnit x
      · exact .inl h
      obtain ⟨y,rfl⟩ := p_divides x h
      exact .inr (IsNilpotent.isUnit_one_sub ⟨b,by rw [mul_pow,hpn,zero_mul]⟩)
  refine ⟨inferInstance,hr,?_,?_,?_⟩
  · apply complete_of_nilpotent
    have hi : maximalIdeal (ZMod (p^b)) ≤ Ideal.span {(p : ZMod (p^b))} :=
      fun x hx ↦ Ideal.mem_span_singleton.mpr (p_divides x hx)
    refine ⟨b,bot_unique ((Ideal.pow_right_mono hi b).trans ?_)⟩
    rw [Ideal.span_singleton_pow,hpn]
    simp
  · exact Finite.of_surjective (IsLocalRing.residue _) residue_surjective
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  apply IsNilpotent.eq_zero
  refine ⟨b,?_⟩
  simpa using congrArg (IsLocalRing.residue (ZMod (p^b))) hpn

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.ring_hypotheses

end


-- JrRecLimAt
section




/-! Lim–Sharifi, Documenta Mathematica 18 (2013), §4.5, Theorem 4.5.1.
The first horizontal morphism at the trivial tower, written in degrees
two and three of the explicitly identified complexes. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

open NumberField IsLocalRing

/-- The source theorem asserts that the adjoint of the compact-first
cup and the trace is a quasi-isomorphism. Only two degrees are requested.
The maps, the signs and their well-definedness are constructions. -/
def Theorem451 (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p →
    (∀ v : InfinitePlace K, v.IsReal) →
    ∀ {U : Type u} [Fintype U] (f : U ≃ S ⊕ InfinitePlace K)
      (d : U → Subgroup (GK K)), (∀ i, AtPlace (f i) (d i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G]
      (π : GK K →* G) (q : Restricted S π),
      let Ω := collection d q.quotient.continuous
      ∀ s : Splice Ω, Applies f q.quotient.continuous s →
      ∀ b : ℕ, 0 < b → IsNoetherianRing (ZMod (p^b)) →
      ∀ [_hl : IsLocalRing (ZMod (p^b))],
      IsAdicComplete (maximalIdeal (ZMod (p^b))) (ZMod (p^b)) →
      Finite (ResidueField (ZMod (p^b))) → CharP (ResidueField (ZMod (p^b))) p →
      FiniteDualizing.{u} p b →
      ∀ (D : Action G (Mu K p b)) (hd : IsLocallyConstant D),
      NormSymbol.Compatible (D.comp π) (MonoidHom.id (GK K)) →
      ∀ (M : Type u) [AddCommGroup M] [Finite M] [Module (ZMod (p^b)) M]
        [Module.Finite (ZMod (p^b)) M] (A : Action G M) (ha : IsLocallyConstant A),
        (∀ g (r : ZMod (p^b)) x, A g (r • x) = r • A g x) →
        ∀ u : TensorDual K M p b ≃+ (M →+ Mu K p b),
        (∀ (f : Module.Dual (ZMod (p^b)) M) (t : Mu K p b) (x : M),
          u (f ⊗ₜ[ZMod (p^b)] t) x = f x • t) →
        (∀ g (x : TensorDual K M p b),
          transport (T:=TensorDual K M p b) u (dual A D) g x =
            Twist.diagonal A D g x) →
        Quasi (T:=TensorDual K M p b) Ω u ha hd

theorem toAt {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (H : Theorem451 K p) : At K p := by
  intro S hs hp R U _ f hf d hd G _ _ _ _ π q e _ he Ω b hb M _ _ _ A ha ht
  have hd' := at_all hf d hd
  letI : CompactSpace G := (profinite q).1
  letI : TotallyDisconnectedSpace G := (profinite q).2
  have hx := splice_at_places q (list hf) d hd'
  have hR := ring_hypotheses (p:=p) hb
  letI : IsLocalRing (ZMod (p^b)) := hR.2.choose
  have hz := hR.2.choose_spec
  letI : Module.Finite (ZMod (p^b)) M := Module.Finite.of_finite
  have hh : NormSymbol.Compatible ((Tate K e b).comp π) (MonoidHom.id (GK K)) :=
    on_roots (K:=K) (l:=MonoidHom.id (GK K)) (p:=p) (b:=b) (ε:=e) (i:=π) he
  obtain ⟨u,hu,hu'⟩ := canonical_exists A (Tate K e b)
  have hQ := H S hs hp (real_places R) (list hf) d hd' π q hx.choose hx.choose_spec.1
    b hb hR.1 hz.1 hz.2.1 hz.2.2 (finiteDualizing p b) (Tate K e b) ht hh M A ha
    (fun g ↦ ZMod.map_smul (A g)) u hu hu'
  have hr := tensor (K:=K) (p:=p) (b:=b) (A:=A) (D:=Tate K e b) Ω ha ht u
  exact hr hQ

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.toAt

end


-- JrRecLimPublished
section


/-! Fix the actual tensor evaluation as in the published cochain morphism. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

open NumberField IsLocalRing

section
variable {K M : Type u} [Field K] [CharZero K] [AddCommGroup M] {p b : ℕ}
    [Fact p.Prime] [Module (ZMod (p^b)) M]
theorem unique_evaluation (e : TensorDual K M p b ≃+ (M →+ Mu K p b))
    (he : ∀ (f : Module.Dual (ZMod (p^b)) M) (t : Mu K p b) (x : M),
      e (f ⊗ₜ[ZMod (p^b)] t) x = f x • t) : e = theta K M p b := by
  apply AddEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | tmul f t => exact AddMonoidHom.ext (he f t)
  | add w z hw hz => rw [map_add,map_add,hw,hz]
end

/-- Theorem 4.5.1, compact-first arrow, trivial tower and the two
required degrees of the shifted cochain complexes. -/
def Printed451 (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p →
    (∀ v : InfinitePlace K, v.IsReal) →
    ∀ {U : Type u} [Fintype U] (f : U ≃ S ⊕ InfinitePlace K)
      (d : U → Subgroup (GK K)), (∀ i, AtPlace (f i) (d i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G]
      (π : GK K →* G) (q : Restricted S π),
      let Ω := collection d q.quotient.continuous
      ∀ s : Splice Ω, Applies f q.quotient.continuous s →
      ∀ b : ℕ, 0 < b → IsNoetherianRing (ZMod (p^b)) →
      ∀ [_hl : IsLocalRing (ZMod (p^b))],
      IsAdicComplete (maximalIdeal (ZMod (p^b))) (ZMod (p^b)) →
      Finite (ResidueField (ZMod (p^b))) → CharP (ResidueField (ZMod (p^b))) p →
      FiniteDualizing.{u} p b →
      ∀ (D : Action G (Mu K p b)) (hd : IsLocallyConstant D),
      NormSymbol.Compatible (D.comp π) (MonoidHom.id (GK K)) →
      ∀ (M : Type u) [AddCommGroup M] [Finite M] [Module (ZMod (p^b)) M]
        [Module.Finite (ZMod (p^b)) M] (A : Action G M) (ha : IsLocallyConstant A),
        (∀ g (r : ZMod (p^b)) x, A g (r • x) = r • A g x) →
        Quasi (T:=TensorDual K M p b) Ω (theta K M p b) ha hd

theorem to451 {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (h : Printed451 K p) : Theorem451 K p := by
  intro S hs hp hr U _ f d hd G _ _ _ _ _ _ π q Ω s hS b hb hn _ hc hf hchar hR
    D hD hcomp M _ _ _ _ A ha hlin e he _
  have hu := unique_evaluation (K:=K) (p:=p) (b:=b) (M:=M) e he
  subst e
  exact h S hs hp hr f d hd π q s hS b hb hn hc hf hchar hR D hD hcomp M A ha hlin

theorem published {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (h : Printed451 K p) : At K p := toAt (to451 h)

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.published

end


-- JrRecLocalThree
section




/-! # Local dimension at finite places and the global cyclotomic action -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000


open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite

namespace Poitou
variable {G H M K : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [Field K] [NumberField K] [AddCommGroup M] {p b : ℕ} [Fact p.Prime]
    {S : Set (Place K)} {π : GK K →* G}

def NoThree (A : Action G M) : Prop :=
  ∀ c, LC₃ c → (∀ g h k l, d₃ A c g h k l = 0) → ∃ z, LC₂ z ∧ d₂ A z = c

open CompactSupport.Chart in
theorem no_three_transfer (e : H ≃ₜ* G) (A : Action G M)
    (h : NoThree (A.comp e.toMonoidHom)) : NoThree A := by
  intro c hc h₃
  let d : H → H → H → M := fun g h k ↦ c (e g) (e h) (e k)
  have hd : LC₃ d := hc.comp_continuous
    (show Continuous (Prod.map e (Prod.map e e)) from
      e.continuous.prodMap (e.continuous.prodMap e.continuous))
  have hs (i j k l : H) : d₃ (A.comp e.toMonoidHom) d i j k l = 0 := by
    simpa only [d₃,d,map_mul,MonoidHom.comp_apply]
      using (h₃ (e i) (e j) (e k) (e l))
  obtain ⟨z,hz,he⟩ := h d hd hs
  refine ⟨two e.symm M z,local_two _ _ hz,?_⟩
  funext g h k
  obtain ⟨i,rfl⟩ := e.surjective g
  obtain ⟨j,rfl⟩ := e.surjective h
  obtain ⟨k,rfl⟩ := e.surjective k
  rw [←second_diff e,show two e M (two e.symm M z) = z from (two e M).right_inv z,he]

/-- The degree-three case of the local cohomological dimension assertion
in Lim–Sharifi §4.1. Only the absolute groups of the completions occur. -/
def LocalDimension (K : Type u) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∀ (v : Place K) (b : ℕ), 0 < b → ∀ (M : Type u) [AddCommGroup M] [Finite M]
    (A : Action (AlgebraicUnits.Chart.Loc v) M), IsLocallyConstant A →
    (∀ x, p^b • x = (0 : M)) → NoThree A

omit [Fact p.Prime] in
theorem finite_vanish [Finite M] (l : LocalDimension K p)
    {v : Place K} {w : RootIdeal K} (h : Above w v)
    (hb : 0 < b) (A : Action (decomp w) M) (ha : IsLocallyConstant A)
    (hm : ∀ x, p^b • x = (0 : M)) : NoThree A := by
  let e := (AlgebraicUnits.chart_exists h).some.onto h
  exact no_three_transfer e A (l v b hb M _ (ha.comp_continuous e.continuous) hm)

theorem cyclotomic_lift (hp : ContainsP S p) (q : Restricted S π) :
    ∃ e : G →* ℤ_[p], FiniteLevels e ∧ ∀ g, e (π g) = cyclotomic K p g := by
  let χ := epsilon K p
  have hc : Continuous χ := epsilon_continuous K
  have hk : π.ker ≤ χ.ker := by
    rw [q.kernel]
    apply (rel_le (isClosed_eq hc continuous_const)).mpr
    rintro g ⟨v,hv,w,hw,hg⟩
    exact inertia_law hw (fun h ↦ hv (hp v h)) hg
  let e := MonoidHom.liftOfSurjective π q.quotient.surjective ⟨χ,hk⟩
  have he : e.comp π = χ := congrArg Subtype.val
    ((MonoidHom.liftOfSurjective π q.quotient.surjective).symm_apply_apply ⟨χ,hk⟩)
  have h' : e ∘ π = χ := funext (DFunLike.congr_fun he)
  have hu : Continuous e := q.quotient.continuous_iff.mpr (by rw [h']; exact hc)
  exact ⟨(Units.coeHom ℤ_[p]).comp e,finite_levels (Units.continuous_val.comp hu),
    fun x ↦ congrArg Units.val (DFunLike.congr_fun he x)⟩

omit [NumberField K] in
theorem labels (S : Set (Place K)) (R : Infinity K) :
    Invariants.Enumeration S R (Sum.map (Subtype.val : S → Place K) (id : R.W → R.W)) := by
  constructor
  · rintro (i|j) (k|l) h <;> simp only [Sum.map_inl,Sum.map_inr,Sum.inl.injEq,
      Sum.inr.injEq,reduceCtorEq,id_eq] at h ⊢
    · exact Subtype.ext h
    · exact h
  · intro v
    constructor
    · exact fun h ↦ ⟨.inl ⟨v,h⟩,rfl⟩
    · rintro ⟨i|j,h⟩
      · exact (Sum.inl.inj h : i.val = v) ▸ i.property
      · cases h
  · exact fun i ↦ ⟨.inr i,rfl⟩

end Poitou
end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.Poitou.finite_vanish
#print axioms BUFM.PositiveBG.Journal.Poitou.cyclotomic_lift

end
