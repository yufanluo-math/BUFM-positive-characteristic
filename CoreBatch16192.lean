import CoreBatch16187
import CoreBatch00198


-- JrRecCesCartier
section



/-! Finite Galois modules, their algebraic characters, and the hypotheses
of Česnavičius, Appendix A. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.Poitou
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 490000
open CompactDual.Bar
namespace Ces

open Sites NumberField
variable {K M G : Type u} [Field K] [AddCommGroup M] [Group G]
    {p b : ℕ} [Fact p.Prime] {A : Action G M}
    (hm : ∀ x : M, p^b • x = 0)

def characters (K : Type u) [Field K] :
    (M →+ Mu K p b) ≃+ (M →+ Scalars K) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun f : M →+ Mu K p b ↦ (Mu K p b).subtype.comp f)
      (fun _ _ ↦ rfl))
    (by
      constructor
      · exact fun _ _ h ↦ AddMonoidHom.ext fun x ↦ Subtype.ext (DFunLike.congr_fun h x)
      intro f
      refine ⟨f.codRestrict (Mu K p b) (fun x ↦ ?_),rfl⟩
      change p^b • f x = 0
      rw [←map_nsmul,hm,map_zero])

omit [Fact p.Prime] in
theorem character_on (f : M →+ Mu K p b) (x : M) :
    characters hm K f x = (f x).val := rfl

variable {D : Action G (Mu K p b)}
omit [Fact p.Prime] in
theorem local_character {H : Type u} [Group H] {i : H →* G} {l : H →* GK K}
    (hd : NormSymbol.Compatible (D.comp i) l) (A : Action G M) (g : H) (f : M →+ Mu K p b) :
    characters hm K (dual A D (i g) f) =
      dual (A.comp i) (algebraic l) g (characters hm K f) := by
  apply AddMonoidHom.ext
  intro x
  rw [character_on,dual_apply,dual_apply,MonoidHom.comp_apply,map_inv i,character_on]
  exact hd.acts g _

omit [Fact p.Prime] in
theorem finite_dual [Finite M] [Finite (Mu K p b)] :
    Finite (M →+ Mu K p b) :=
  Finite.of_injective (fun f : M →+ Mu K p b ↦ (f : M → Mu K p b)) DFunLike.coe_injective

variable [NumberField K] {S : Set (Place K)}

omit [NumberField K] in
include hm in
theorem order_unit [Finite M] (hp : ContainsP S p) :
    ∀ v : Place K, v ∉ S → (Nat.card M : OK K) ∉ v.val := by
  obtain ⟨n,hn⟩ := Sites.primary_order hm
  intro v hv
  rw [hn,Nat.cast_pow]
  exact fun h ↦ hv (hp v (v.property.1.mem_of_pow_mem _ h))

theorem has_finite_site (hp : ContainsP S p) : Nonempty S := by
  obtain ⟨v,hv⟩ := RationalSet.exists_place K p
  exact ⟨⟨v,hp v ((not_iff_not.mp Primes.below_ne).mp hv)⟩⟩

end Ces
end BUFM.PositiveBG.Journal.Poitou
end

#print axioms BUFM.PositiveBG.Journal.Poitou.Ces.local_character
#print axioms BUFM.PositiveBG.Journal.Poitou.Ces.order_unit

end


-- JrRecCesInvariant
section


/-! At real places the invariant is determined by injectivity.  A
representative of a conjugate embedding need not be chosen in the input. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.Poitou
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 490000
open CompactDual.Bar
namespace Ces

open NumberField Sites AlgebraicUnits AlgebraicUnits.Chart
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
variable {K U : Type u} [Field K] [NumberField K]
    {S : Set (Place K)} {R : Infinity K} {f : U → Place K ⊕ R.W}
    {I : ∀ v : Place K, LocalInvariant v}

inductive LocalTrace (I : ∀ v : Place K, LocalInvariant v) :
    Place K ⊕ InfinitePlace K → (H : Subgroup (GK K)) → Invariant H.subtype → Prop
  | finite (v : Place K) (w : RootIdeal K) (h : Above w v) (C : AlgebraicUnits.Chart v w) :
    LocalTrace I (.inl v) (decomp w) ((I v).iso.toAddMonoidHom.comp
      (ScalarMap.extension (l:=(decomp w).subtype) (r:=AtCompletion.identity v)
        (e:=C.onto h) C.i (C.compatibility h)))
  | real (v : InfinitePlace K) (H : Subgroup (GK K)) (φ : Invariant H.subtype)
      (hi : Function.Injective φ) : LocalTrace I (.inr v) H φ

theorem raw {a : Place K ⊕ R.W} {H : Subgroup (GK K)}
    {φ : Invariant H.subtype} (h : At I R a H φ) :
    LocalTrace I (Sum.map id (archimedean R) a) H φ := by
  cases h with
  | finite v w h C => exact LocalTrace.finite _ _ h C
  | real i φ ι hc hv =>
    apply LocalTrace.real
    have he : φ = AtReal.brauer (R.lift i) := by
      apply AddMonoidHom.ext
      intro x
      obtain ⟨z,rfl⟩ := onto _ _ x
      exact (hv z).trans (AtReal.Comparison.brauer_value (R.lift i) ι hc z).symm
    rw [he]
    exact AtReal.brauer_injective _

omit [NumberField K] in
theorem index_place (hf : Invariants.Enumeration S R f) (i : U) :
    Sum.map (Subtype.val : S → Place K) id (list hf i) =
      Sum.map id (archimedean R) (f i) := by
  rw [←forget_locate hf i]
  change Sum.map _ _ (locate hf i) = _
  cases locate hf i <;> simp [CompactDual.Bar.forget]

theorem raw_site {a : Place K ⊕ R.W} {H : Subgroup (GK K)}
    {φ : Invariant H.subtype} (h : At I R a H φ) : Site R a H := by
  cases h with
  | finite v w h _ => exact Site.finite v w h
  | real i _ _ _ _ => exact Site.real i

theorem identified (hf : Invariants.Enumeration S R f)
    (d : U → Subgroup (GK K)) (φ : ∀ i, Invariant (d i).subtype)
    (h : ∀ i, At I R (f i) (d i) (φ i)) :
    (∀ i, AtPlace (list hf i) (d i)) ∧
      ∀ i, LocalTrace I (Sum.map Subtype.val id (list hf i)) (d i) (φ i) := by
  refine ⟨at_all hf d (fun i ↦ raw_site (h i)),fun i ↦ ?_⟩
  rw [index_place]
  exact raw (h i)


omit [NumberField K] in
theorem finite_index {G : Type u} [Group G] [TopologicalSpace G]
    (f : U ≃ S ⊕ InfinitePlace K) {d : U → Subgroup (GK K)}
    {π : GK K →* G} (hc : Continuous π) (s : Splice (collection d hc))
    (hs : Applies f hc s) (hv : Nonempty S) : ∃ v, s v = none := by
  obtain ⟨w⟩ := hv
  exact ⟨f.symm (.inl w),(hs.2 _).mpr ⟨w,f.apply_symm_apply _⟩⟩

end Ces
end BUFM.PositiveBG.Journal.Poitou
end

#print axioms BUFM.PositiveBG.Journal.Poitou.Ces.identified

end


-- JrRecCesAdelic
section


/-! At finite support the restricted product is an ordinary finite
product. The paired degree-zero group is finite. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.Poitou
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 490000
open CompactDual.Bar
namespace Ces

variable {K G U M N : Type u} [Field K] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [AddCommGroup N] {A : Action G M} {D : Action G N}
  {p b : ℕ} {π : GK K →* G} (Ω : Places G U) (s : Splice Ω)
  [Fintype U]

theorem finite_zero [Finite M] [Finite N] (A : Action G M) (D : Action G N) :
    Finite (TateZero Ω s A D) := by
  haveI : Finite (M →+ N) :=
    Finite.of_injective (fun f : M →+ N ↦ (f : M → N)) DFunLike.coe_injective
  haveI (v : U) : Finite (LocalZero (localDual Ω A D v) (s v)) := classes_finite _ _
  exact inferInstanceAs (Finite (∀ v, LocalZero (localDual Ω A D v) (s v)))

variable [∀ v, T2Space (Ω.D v)]
    (hs : ∀ v c, s v = some c → Involution c)

theorem local_formula {D : Action G (Mu K p b)} (i : ∀ v, Ω.D v →* GK K)
    (h : ∀ v, NormSymbol.Compatible (D.comp (Ω.i v)) (i v))
    (φ : ∀ v, Invariant (i v)) (x : LZTwo A Ω)
    (y : ∀ v, invariants (localDual Ω A D v)) :
    adelic Ω s hs (localSum (S:=Ω) (i:=i) (T:=D) h φ) A (localTwo A Ω x)
      (fun v ↦ zeroClass _ (s v) (y v)) =
    ∑ v, φ v (qTwo _ (intoBrauer (h v) (evaluate (y v) (x v)))) := by
  have he : products Ω s hs A D (localTwo A Ω x) (fun v ↦ zeroClass _ (s v) (y v)) =
      localTwo D Ω (fun v ↦ evaluate (y v) (x v)) := by
    funext v
    exact (localCup_value (hs v) (qTwo _ (x v)) (y v)).trans (evalClass_on _ _)
  exact (congrArg (localSum (S:=Ω) (i:=i) (T:=D) h φ) he).trans
    (localSum_value h φ _)

omit [Fintype U] in
theorem at_prime {D : Action G (Mu K p b)}
    (h : NormSymbol.Compatible (D.comp π) (MonoidHom.id (GK K)))
    (d : U → Subgroup (GK K)) (hc : Continuous π) (v : U) :
    NormSymbol.Compatible (D.comp ((collection d hc).i v)) (d v).subtype :=
  fun g ↦ h g.val

end Ces
end BUFM.PositiveBG.Journal.Poitou
end

#print axioms BUFM.PositiveBG.Journal.Poitou.Ces.local_formula

end


-- JrRecCesSource
section


/-! Česnavičius, Math. Res. Lett. 22 (2015), §4.9, Proposition 4.10(b,c)
and Appendix A. We use only surjectivity in one direction of the local
duality and one of the two orthogonal-complement identities. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.Poitou
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 490000
open CompactDual.Bar
namespace Ces

open NumberField
variable {K : Type u} [Field K] [NumberField K]
    {I : ∀ v : Place K, LocalInvariant v} {p : ℕ} [Fact p.Prime]

/-- Galois cohomology specialization at finite support. The archimedean
degree-zero quotients are the Tate groups, also at the prime two. -/
def Proposition410 (I : ∀ v : Place K, LocalInvariant v) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → Nonempty S → (∀ v : InfinitePlace K, v.IsReal) →
    ∀ {U : Type u} [Fintype U] (f : U ≃ S ⊕ InfinitePlace K) (d : U → Subgroup (GK K)),
    (∀ i, AtPlace (f i) (d i)) →
    ∀ φ : ∀ i, Invariant (d i).subtype,
    (∀ i, LocalTrace I (Sum.map Subtype.val id (f i)) (d i) (φ i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G]
      (π : GK K →* G) (q : Restricted S π),
      let Ω := collection d q.quotient.continuous
      ∀ [_t : ∀ v, T2Space (Ω.D v)] (s : Splice Ω) (hs : Applies f q.quotient.continuous s)
        (b : ℕ), 0 < b →
      ∀ (D : Action G (Mu K p b)), IsLocallyConstant D →
      ∀ hD : NormSymbol.Compatible (D.comp π) (MonoidHom.id (GK K)),
      ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M), IsLocallyConstant A →
      (∀ v : Place K, v ∉ S → (Nat.card M : OK K) ∉ v.val) →
      ∀ hm : ∀ x, p^b • x = (0 : M),
      (∀ g y, characters hm K (dual A D (π g) y) =
        dual (A.comp π) (algebraic (MonoidHom.id (GK K))) g (characters hm K y)) →
      Finite (TateZero Ω s A D) →
      let t := localSum (S:=Ω) (T:=D) (i:=fun i ↦ (d i).subtype)
        (at_prime hD d q.quotient.continuous) φ
      let B := adelic Ω s hs.1 t A
      Function.Surjective B ∧ ∀ x, x ∈ (locTwo A Ω).range ↔
        ∀ y ∈ (locZero Ω s A D).range, B x y = 0

theorem terminal (H : Proposition410 I p) : Terminal I p := by
  intro S hs hp R U _ f hf d φ hφ G _ _ _ _ π q e hl he b hb M _ _ A ha hm
  let Ω := collection d q.quotient.continuous
  letI : T2Space (GK K) := inferInstanceAs (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  letI : ∀ v, T2Space (Ω.D v) := fun v ↦ inferInstanceAs (T2Space (d v))
  letI : CompactSpace G := (profinite q).1
  letI : TotallyDisconnectedSpace G := (profinite q).2
  letI := finite_mu K p b
  have hn := has_finite_site hp
  obtain ⟨hd,hi⟩ := identified hf d φ hφ
  obtain ⟨s,hs'⟩ := exists_splice (list hf) q.quotient.continuous hd
  have hD : NormSymbol.Compatible ((Tate K e b).comp π) (MonoidHom.id (GK K)) :=
    on_roots (K:=K) (l:=MonoidHom.id (GK K)) (p:=p) (b:=b) (ε:=e) (i:=π) he
  have h := H S hs hn (real_places R) (list hf) d hd φ hi π q s hs' b hb
    (Tate K e b) (scale_lc (hl b)) hD M A ha (order_unit hm hp) hm
    (local_character hm hD A) (finite_zero Ω s A (Tate K e b))
  have hv := finite_index (list hf) q.quotient.continuous s hs' hn
  exact last_arrow Ω s hs'.1 (sum_invariants d φ q.quotient.continuous he b) A hv h.1 h.2

end Ces
end BUFM.PositiveBG.Journal.Poitou
end

#print axioms BUFM.PositiveBG.Journal.Poitou.Ces.terminal

end


-- JrRecCesTransfer
section


/-! Ordinary and Tate cohomology in degree zero for finite decomposition groups. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.Liu
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 490000
open CompactDual.Bar
open Sites NumberField Poitou.Ces
namespace Ordinary

variable {G N : Type u} [Group G] [Finite G] [AddCommGroup N]

def transfer (B : Action G N) : N →+ invariants B := by
  letI := Fintype.ofFinite G
  refine AddMonoidHom.mk' (fun x ↦ ⟨∑ g : G, B g x, ?_⟩) ?_
  · apply (mem_invariants _).mpr
    intro k
    rw [map_sum]
    simp only [← CompactSupport.act_mul]
    exact Equiv.sum_comp (Equiv.mulLeft k) (fun g ↦ B g x)
  · intro x y
    apply Subtype.ext
    change (∑ g : G, B g (x+y)) = (∑ g : G, B g x) + ∑ g : G, B g y
    simp only [map_add,Finset.sum_add_distrib]

theorem transfer_two (B : Action G N) {s : G} (h : Involution s) (x : N) :
    (transfer B x).val = x + B s x := by
  letI := Fintype.ofFinite G
  have hu : (Finset.univ : Finset G) = {1,s} := by
    ext g
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact h.split g
  change (∑ g : G, B g x) = _
  rw [hu,Finset.sum_insert (by simpa using h.ne.symm),Finset.sum_singleton,
    map_one,AddMonoid.End.one_apply]

theorem transfer_one [Subsingleton G] (B : Action G N) (x : N) :
    (transfer B x).val = x := by
  letI := Fintype.ofFinite G
  have hu : (Finset.univ : Finset G) = {1} := by
    ext g
    simp [Subsingleton.elim g 1]
  change (∑ g : G, B g x) = _
  rw [hu,Finset.sum_singleton,map_one,AddMonoid.End.one_apply]

theorem tate_one [Subsingleton G] (B : Action G N) :
    Nat.card ((invariants B) ⧸ (transfer B).range) = 1 := by
  have he : (transfer B).range = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact ⟨x.val,Subtype.ext (transfer_one B _)⟩
  rw [he]
  have hs (x : invariants B ⧸ (⊤ : AddSubgroup (invariants B))) : x = 0 := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (⊤ : AddSubgroup (invariants B)) x
    exact (QuotientAddGroup.eq_zero_iff y).mpr trivial
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y ↦ (hs x).trans (hs y).symm⟩,inferInstance⟩

end Ordinary
end BUFM.PositiveBG.Journal.Liu
end

#print axioms BUFM.PositiveBG.Journal.Liu.Ordinary.tate_one
#print axioms BUFM.PositiveBG.Journal.Liu.Ordinary.transfer_two

end


-- JrRecCesReal
section


/-! Evaluation of the full transfer on the algebraic Cartier dual.
The real norm calculation is integral, including at two. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.Liu
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 155000
set_option synthInstance.maxHeartbeats 490000
open CompactDual.Bar
open Sites NumberField Poitou.Ces
namespace Ordinary

variable {G M K : Type u} [Group G] [AddCommGroup M] [Field K]
    {p b : ℕ} [Fact p.Prime] {σ : K →+* ℂ} {c : GK K}
    (π : GK K →* G) (A : Action G M) (h : RealLift σ c)
    (hm : ∀ x : M, p^b • x = 0)

abbrev coeff (D : Subgroup (GK K)) : Action D (M →+ Scalars K) :=
  dual (A.comp (π.comp D.subtype)) (algebraic D.subtype)

theorem real_action (χ : Dual K p b M) (x : M) :
    valSc (coeff π A h.subgroup h.generator (characters hm K χ) x) =
      actOn c (valMu (χ (A (π c) x))) := by
  unfold coeff
  rw [dual_apply,inv_eq_of_mul_eq_one_right (show h.generator * h.generator = 1 from
    Subtype.ext h.square)]
  rfl

theorem character_fixed (χ : Dual K p b M) :
    χ ∈ fixed K p b (A (π c)) ↔
      characters hm K χ ∈ invariants (coeff π A h.subgroup) := by
  rw [fixed_iff π A h,mem_invariants]
  constructor
  · intro hχ g
    rcases h.cases g with rfl|rfl
    · rw [map_one]
      rfl
    apply AddMonoidHom.ext
    intro x
    apply sc_injective
    rw [real_action π A h hm,←hχ,square π A h]
    rfl
  intro hχ x
  have ha := congrArg valSc (DFunLike.congr_fun (hχ h.generator) (A (π c) x))
  rw [real_action π A h hm,square π A h] at ha
  exact ha.symm

def fixedEquiv : fixed K p b (A (π c)) ≃+ invariants (coeff π A h.subgroup) where
  toFun x := ⟨characters hm K x.val,(character_fixed π A h hm x.val).mp x.property⟩
  invFun y := ⟨(characters hm K).symm y.val,(character_fixed π A h hm _).mpr (by
    rw [AddEquiv.apply_symm_apply]
    exact y.property)⟩
  left_inv x := Subtype.ext ((characters hm K).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((characters hm K).apply_symm_apply y.val)
  map_add' _ _ := rfl

variable [CharZero K]

theorem norm_commute (χ : Dual K p b M) :
    fixedEquiv π A h hm (dualNorm K p b (A (π c)) (square π A h) χ) =
      transfer (coeff π A h.subgroup) (characters hm K χ) := by
  apply Subtype.ext
  change characters hm K (dualNorm K p b (A (π c)) (square π A h) χ).val = _
  rw [transfer_two _ (real_generator h)]
  apply AddMonoidHom.ext
  intro x
  apply sc_injective
  rw [AddMonoidHom.add_apply,valSc_add,real_action π A h hm]
  exact norm_value π A h χ x

include hm in
theorem tate_real :
    Nat.card ((fixed K p b (A (π c))) ⧸
      (dualNorm K p b (A (π c)) (square π A h)).range) =
    Nat.card ((invariants (coeff π A h.subgroup)) ⧸
      (transfer (coeff π A h.subgroup)).range) := by
  let e := fixedEquiv π A h hm
  let f := dualNorm K p b (A (π c)) (square π A h)
  let t := transfer (coeff π A h.subgroup)
  have he : f.range.map e.toAddMonoidHom = t.range := by
    ext y
    constructor
    · rintro ⟨_,⟨χ,rfl⟩,rfl⟩
      exact ⟨_,(norm_commute π A h hm χ).symm⟩
    rintro ⟨y,rfl⟩
    obtain ⟨χ,rfl⟩ := (characters hm K).surjective y
    exact ⟨_,⟨χ,rfl⟩,norm_commute π A h hm χ⟩
  exact Nat.card_congr (QuotientAddGroup.congr _ _ e he).toEquiv

end Ordinary
end BUFM.PositiveBG.Journal.Liu
end

#print axioms BUFM.PositiveBG.Journal.Liu.Ordinary.norm_commute
#print axioms BUFM.PositiveBG.Journal.Liu.Ordinary.tate_real

end


-- JrRecCesLiu
section


/-! Liu, Theorem 7.1, with the identity extension of a number field.
The archimedean degree-zero groups use the full dual over the algebraic
closure and genuine group norms over the finite decomposition groups. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.Liu
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 295000
set_option synthInstance.maxHeartbeats 490000
open CompactDual.Bar
open Sites NumberField Poitou.Ces
namespace Ordinary

variable {G M K : Type u} [Group G] [AddCommGroup M] [Field K]
    {p b : ℕ} [Fact p.Prime] {σ : K →+* ℂ} {c : GK K}
    (π : GK K →* G) (A : Action G M) (h : RealLift σ c)
    (hm : ∀ x : M, p^b • x = 0)

variable [NumberField K]

omit [NumberField K] in
theorem finite_decomposition {v : InfinitePlace K} {D : Subgroup (GK K)}
    (hd : decomposition v D) : Finite D := by
  rcases hd with ⟨_,h,rfl⟩|⟨_,rfl⟩ <;> infer_instance

def arch (D : Subgroup (GK K)) [Finite D] : ℕ × ℕ :=
  (Nat.card (invariants (coeff π A D)),
    Nat.card ((invariants (coeff π A D)) ⧸ (transfer (coeff π A D)).range))

omit [NumberField K] in
theorem arch_congr {D D' : Subgroup (GK K)} [Finite D] [Finite D'] (h : D = D') :
    arch π A D = arch π A D' := by
  subst D'
  rfl

include hm in
theorem compare {v : InfinitePlace K} {D : Subgroup (GK K)}
    [Finite D] (hd : decomposition v D) :
    factors π A p b v D =
      (Nat.card (invariants (coeff π A D)),
        Nat.card ((invariants (coeff π A D)) ⧸ (transfer (coeff π A D)).range)) := by
  unfold factors
  split
  · rename_i t
    let h := t.choose_spec.choose
    have e : D = h.subgroup := t.choose_spec.choose_spec
    refine Eq.trans ?_ (arch_congr π A e).symm
    exact Prod.ext (Nat.card_congr (fixedEquiv π A h hm).toEquiv) (tate_real π A h hm)
  · rename_i t
    obtain ⟨_,rfl⟩ := hd.resolve_left t
    have hfix (x : M →+ Scalars K) : x ∈ invariants (coeff π A ⊥) := by
      apply (mem_invariants _).mpr
      intro g
      rw [Subsingleton.elim g 1,map_one]
      rfl
    exact Prod.ext (Nat.card_congr ((characters hm K).toEquiv.trans
      (Equiv.subtypeUnivEquiv hfix).symm)) (tate_one _).symm

def Theorem71 (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → Nonempty S →
    ∀ (d : InfinitePlace K → Subgroup (GK K)), (∀ v, decomposition v (d v)) →
    ∀ [_df : ∀ v, Finite (d v)] {G : Type u} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G]
      (π : GK K →* G), Restricted S π →
    ∀ (b : ℕ), 0 < b → ∀ (M : Type u) [AddCommGroup M] [Finite M]
      (A : Action G M), IsLocallyConstant A → (∀ x, p^b • x = (0 : M)) →
      (∀ v : Place K, v ∉ S → (Nat.card M : OK K) ∉ v.val) →
      h₂ A * h₀ A * Nat.card (∀ v, invariants (coeff π A (d v))) =
        h₁ A * Nat.card (∀ v, (invariants (coeff π A (d v))) ⧸
          (transfer (coeff π A (d v))).range)

theorem formula (H : Theorem71 K p) : Formula K p := by
  intro S hs hp d hd G _ _ _ _ φ q b hb M _ _ B ha hm
  letI : ∀ v, Finite (d v) := fun v ↦ finite_decomposition (hd v)
  letI : CompactSpace G := (profinite q).1
  letI : TotallyDisconnectedSpace G := (profinite q).2
  have he := H S hs (has_finite_site hp) d hd φ q b hb M B ha hm (order_unit hm hp)
  rw [Nat.card_pi,Nat.card_pi] at he
  simp only [fun v ↦ compare φ B hm (hd v)]
  exact he

end Ordinary
end BUFM.PositiveBG.Journal.Liu
end

#print axioms BUFM.PositiveBG.Journal.Liu.Ordinary.compare
#print axioms BUFM.PositiveBG.Journal.Liu.Ordinary.formula

end


-- JrRecCesChange
section


/-! Changing the coordinates of the second variable in a shifted
adjunction. The induced morphisms use the same trace. -/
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
set_option maxHeartbeats 445000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

variable {W X U C Y W' X' U' C' Y' : Type u}
  [AddCommGroup W] [AddCommGroup X] [AddCommGroup U] [AddCommGroup C] [AddCommGroup Y]
  [AddCommGroup W'] [AddCommGroup X'] [AddCommGroup U'] [AddCommGroup C'] [AddCommGroup Y']
  {a : W →+ X} {d : X →+ U} {j : C →+ X} {q : C →+ Y}
  {a' : W' →+ X'} {d' : X' →+ U'} {j' : C' →+ X'} {q' : C' →+ Y'}
  {p b : ℕ} [Fact p.Prime] (neg : Bool)
  (h : Identifies a d j q) (k : Identifies a' d' j' q')
  (hx : ∀ x : X', p^b • x = 0) (hu : ∀ z : U', p^b • z = 0)
  {F : X →+ (X' →+ ZMod (p^b))}
  {hf : ∀ x, d x = 0 → pre p b a' neg (F x) = 0}
  {hg : ∀ w, F (a w) ∈ (pre p b d' (!neg)).range}

  {V Z L : Type u} [AddCommGroup V] [AddCommGroup Z] [AddCommGroup L]
  {a₁ : V →+ Z} {d₁ : Z →+ L} {j₁ : C' →+ Z}
  (l : Identifies a₁ d₁ j₁ q') (hz : ∀ x : Z, p^b • x = 0) (hl : ∀ z : L, p^b • z = 0)
  {B : X →+ (Z →+ ZMod (p^b))}
  {hb : ∀ x, d x = 0 → pre p b a₁ neg (B x) = 0}
  {hc : ∀ w, B (a w) ∈ (pre p b d₁ (!neg)).range}

include h k l hx hu hz hl in
theorem coordinate_change (eq : ∀ c c', F (j c) (j' c') = B (j c) (j₁ c'))
    (hv : Function.Bijective (induced F hf hg)) :
    Function.Bijective (induced B hb hc) := by
  let u := universal k neg hx hu
  let v := universal l neg hz hl
  have he : (⇑(induced B hb hc)) = v.symm ∘ u ∘ (induced F hf hg) := by
    funext x
    obtain ⟨y,rfl⟩ := (comparison h).surjective x
    obtain ⟨c,rfl⟩ := h.ontoQ y
    apply v.injective
    rw [Function.comp_apply,Function.comp_apply,v.apply_symm_apply]
    apply AddMonoidHom.ext
    intro y
    obtain ⟨c',rfl⟩ := k.ontoQ y
    unfold u v
    rw [comparison_on,induced_on,induced_on,universal_apply,universal_apply]
    exact (eq c c').symm
  rw [he]
  exact v.symm.bijective.comp (u.bijective.comp hv)

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.coordinate_change

end


-- JrRecCesQuasi
section


/-! The two cohomology isomorphisms of the cochain adjunction are
invariant under a coordinate change in the twisted dual. -/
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
set_option maxHeartbeats 445000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

open CharacterComplex

variable {G V K M X Y : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field K] {p b : ℕ} [Fact p.Prime] [AddCommGroup M] [AddCommGroup X] [AddCommGroup Y]
    {A : Action G M} {D : Action G (Mu K p b)}
    (Ω : Places G V) (e : X ≃+ (M →+ Mu K p b)) (f : Y ≃+ (M →+ Mu K p b))
    (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)

omit [Group G] [IsTopologicalGroup G] [Fact p.Prime] in
theorem kill₁ (hx : ∀ x : X, p^b • x = 0) (x : one G X) :
    p^b • x = 0 :=
  Subtype.ext (funext fun g ↦ hx (x.val g))

omit [Group G] [IsTopologicalGroup G] [Fact p.Prime] in
theorem kill₂ (hx : ∀ x : X, p^b • x = 0) (x : two G X) :
    p^b • x = 0 :=
  Subtype.ext (funext fun g ↦ funext fun h ↦ hx (x.val g h))

theorem change_quasi (hx : ∀ x : X, p^b • x = 0) (hy : ∀ y : Y, p^b • y = 0)
    (h : Quasi Ω e ha hd) : Quasi Ω f ha hd := by
  obtain ⟨t,h₂,h₃⟩ := h
  let τ := liftTrace t
  have ht := annihilates t
  refine ⟨t,?_,?_⟩
  · refine coordinate_change true (two_compact Ω ha)
      (one_classes e (dual_lc ha hd)) (kill₁ hx) (kill₂ hx)
      (one_classes f (dual_lc ha hd)) (kill₁ hy) (kill₂ hy)
      (F := adjoint₂ e ha hd τ) (B := adjoint₂ f ha hd τ)
      (hf := closed₂ e ha hd τ ht) (hg := boundary₂ e ha hd τ ht)
      (hb := closed₂ f ha hd τ ht) (hc := boundary₂ f ha hd τ ht) ?_ h₂
    intro x y
    change τ (product21 e ha hd (insert₂ Ω A x) (j₁ e (dual A D) y)) =
      τ (product21 f ha hd (insert₂ Ω A x) (j₁ f (dual A D) y))
    rw [product₁,product₁]
  · refine coordinate_change false (three_compact Ω ha)
      (zero_classes e (dual_lc ha hd)) hx (kill₁ hx)
      (zero_classes f (dual_lc ha hd)) hy (kill₁ hy)
      (F := adjoint₃ e ha hd τ) (B := adjoint₃ f ha hd τ)
      (hf := closed₃ e ha hd τ) (hg := boundary₃ e ha hd τ ht)
      (hb := closed₃ f ha hd τ) (hc := boundary₃ f ha hd τ ht) ?_ h₃
    intro x y
    change τ (product30 e ha hd (insert₃ Ω A x) (j₀ e (dual A D) y)) =
      τ (product30 f ha hd (insert₃ Ω A x) (j₀ f (dual A D) y))
    rw [product₀,product₀]

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.change_quasi

end


-- JrRecCesCharacter
section


/-! Coordinates for the cyclotomic line over the finite coefficient ring. -/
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
set_option maxHeartbeats 445000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

namespace Scalar

variable {G K M : Type u} [Group G] [Field K] {p b : ℕ} [Fact p.Prime]
    {ζ : AlgebraicClosure K} (h : IsPrimitiveRoot ζ (p^b)) (D : Action G (Mu K p b))

def multiplier : G →* ZMod (p^b) where
  toFun g := (NormSymbol.identify h).symm (D g (element h))
  map_one' := by
    apply (NormSymbol.identify h).injective
    rw [AddEquiv.apply_symm_apply,map_one,AddMonoid.End.one_apply]
    exact (one_smul (ZMod (p^b)) (element h)).symm
  map_mul' g k := by
    let i := NormSymbol.identify h
    let r := i.symm (D g (element h))
    let s := i.symm (D k (element h))
    have hg : r • element h = D g (element h) := i.apply_symm_apply _
    have hk : s • element h = D k (element h) := i.apply_symm_apply _
    apply i.injective
    change i (i.symm (D (g*k) (element h))) = (r*s) • element h
    rw [i.apply_symm_apply,CompactSupport.act_mul,←hk,ZMod.map_smul,mul_comm,
      mul_smul,hg]

def character : G →* (ZMod (p^b))ˣ := (multiplier h D).toHomUnits

theorem character_action (g : G) (x : Mu K p b) :
    D g x = (character h D g).val • x := by
  have he : (character h D g).val • element h = D g (element h) :=
    (NormSymbol.identify h).apply_symm_apply _
  obtain ⟨r,rfl⟩ := (NormSymbol.identify h).surjective x
  change D g (r • element h) = (character h D g).val • (r • element h)
  rw [ZMod.map_smul,←he,smul_comm r]

theorem continuous_character [TopologicalSpace G] (hd : IsLocallyConstant D) :
    IsLocallyConstant (character h D) := by
  have hl : IsLocallyConstant fun g ↦ (character h D g).val :=
    hd.comp fun y ↦ (NormSymbol.identify h).symm (y (element h))
  let f : (ZMod (p^b))ˣ → ZMod (p^b) := Units.val
  have hf : Function.Injective f := fun _ _ he ↦ Units.ext he
  have he : (character h D : G → (ZMod (p^b))ˣ) =
      Function.invFun f ∘ (fun g ↦ (character h D g).val) :=
    funext fun g ↦ (Function.leftInverse_invFun hf (character h D g)).symm
  rw [he]
  exact hl.comp _

theorem cyclotomic_value [CharZero K] {π : GK K →* G}
    (hc : NormSymbol.Compatible (D.comp π) (MonoidHom.id (GK K))) (g : GK K) :
    (character h D (π g)).val = PadicInt.toZModPow b (cyclotomic K p g) := by
  apply (NormSymbol.identify h).injective
  change (character h D (π g)).val • element h =
    PadicInt.toZModPow b (cyclotomic K p g) • element h
  rw [← character_action]
  apply valMu_injective
  rw [scalar_valMu,← action_root _ (val_power (element h))]
  exact hc g _

end Scalar
end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.Scalar.continuous_character
#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.Scalar.cyclotomic_value

end


-- JrRecCesTwist
section


/-! The cyclotomic twist of the ordinary linear dual in Lim–Sharifi §3.3.
The chosen generator identifies the line with the coefficient ring. -/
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
set_option maxHeartbeats 445000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

namespace Scalar

variable {G K M : Type u} [Group G] [Field K] {p b : ℕ} [Fact p.Prime]
    {ζ : AlgebraicClosure K} (h : IsPrimitiveRoot ζ (p^b)) (D : Action G (Mu K p b))
variable [AddCommGroup M] [Module (ZMod (p^b)) M] (A : Action G M)

def coordinate (M : Type u) [AddCommGroup M] [Module (ZMod (p^b)) M] :
    Module.Dual (ZMod (p^b)) M ≃+ (M →+ Mu K p b) where
  toFun f := (NormSymbol.identify h).toAddMonoidHom.comp f.toAddMonoidHom
  invFun y := AddMonoidHom.toZModLinearMapEquiv (p^b)
    ((NormSymbol.identify h).symm.toAddMonoidHom.comp y)
  left_inv f := LinearMap.ext fun x ↦ (NormSymbol.identify h).symm_apply_apply (f x)
  right_inv y := AddMonoidHom.ext fun x ↦ (NormSymbol.identify h).apply_symm_apply (y x)
  map_add' f g := AddMonoidHom.ext fun x ↦ map_add (NormSymbol.identify h) (f x) (g x)

theorem coordinate_on (f : Module.Dual (ZMod (p^b)) M) (x : M) :
    coordinate h M f x = NormSymbol.identify h (f x) := rfl

theorem character_dual (g : G) (f : Module.Dual (ZMod (p^b)) M) :
    transport (coordinate h M) (dual A D) g f =
      (character h D g).val • Twist.contragredient A g f := by
  apply (coordinate h M).injective
  rw [transport_apply]
  apply AddMonoidHom.ext
  intro x
  rw [dual_apply,coordinate_on,coordinate_on,character_action h D g]
  change _ = NormSymbol.identify h ((character h D g).val • f (A g⁻¹ x))
  exact (ZMod.map_smul (NormSymbol.identify h).toAddMonoidHom _ _).symm

variable [CharZero K]

def toTensor (M : Type u) [AddCommGroup M] [Module (ZMod (p^b)) M] :
    Module.Dual (ZMod (p^b)) M ≃+ TensorDual K M p b :=
  (coordinate h M).trans (theta K M p b).symm

theorem toTensor_on (f : Module.Dual (ZMod (p^b)) M) :
    toTensor h M f = f ⊗ₜ[ZMod (p^b)] element h := by
  apply (theta K M p b).injective
  rw [toTensor,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  rfl

theorem toTensor_action (g : G) (f : Module.Dual (ZMod (p^b)) M) :
    toTensor h M ((character h D g).val • Twist.contragredient A g f) =
      Twist.diagonal A D g (toTensor h M f) := by
  rw [toTensor_on,toTensor_on,Twist.diagonal,TensorProduct.map_tmul,TensorProduct.smul_tmul]
  rw [←character_action]
  rfl

end Scalar
end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.Scalar.character_dual
#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.Scalar.toTensor_action

end


-- JrRecCesTrace
section


/-! The trace can be any chain representative of the adjunction. -/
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
set_option maxHeartbeats 445000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

open CharacterComplex

variable {G V K M X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field K] {p b : ℕ} [Fact p.Prime] [AddCommGroup M] [AddCommGroup X]
    {A : Action G M} {D : Action G (Mu K p b)}
    (Ω : Places G V) (e : X ≃+ (M →+ Mu K p b))
    (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)


variable (σ : thirdTerm Ω (Mu K p b) →+ ZMod (p^b)) (hs : ∀ x, σ (δ₂ Ω hd x) = 0)

def traceClass : H₃ Ω hd →+ ZMod (p^b) :=
  (class₃ Ω hd).liftOfSurjective (onto _ _) ⟨σ.comp (δ₃ Ω D).ker.subtype,by
    intro x hx
    obtain ⟨z,hz⟩ := (zero_iff _).mp hx
    change σ x.val = 0
    rw [←hz]
    exact hs z⟩

theorem trace_on_cycle (x : (δ₃ Ω D).ker) :
    liftTrace (traceClass Ω hd σ hs) x.val = σ x.val := by
  rw [liftTrace_on]
  simp [traceClass]

def ChainIsomorphisms : Prop :=
  ∃ σ : thirdTerm Ω (Mu K p b) →+ ZMod (p^b), ∃ hs : ∀ x, σ (δ₂ Ω hd x) = 0,
    Function.Bijective (middle₂ e ha hd σ hs) ∧
    Function.Bijective (middle₃ e ha hd σ hs)

theorem quasi_of_chain (hx : ∀ x : X, p^b • x = 0)
    (h : ChainIsomorphisms Ω e ha hd) : Quasi Ω e ha hd := by
  obtain ⟨σ,hs,h₂,h₃⟩ := h
  let t := traceClass Ω hd σ hs
  let τ := liftTrace t
  have ht := annihilates t
  refine ⟨t,?_,?_⟩
  · refine coordinate_change true (two_compact Ω ha)
      (one_classes e (dual_lc ha hd)) (kill₁ hx) (kill₂ hx)
      (one_classes e (dual_lc ha hd)) (kill₁ hx) (kill₂ hx)
      (F := adjoint₂ e ha hd σ) (B := adjoint₂ e ha hd τ)
      (hf := closed₂ e ha hd σ hs) (hg := boundary₂ e ha hd σ hs)
      (hb := closed₂ e ha hd τ ht) (hc := boundary₂ e ha hd τ ht) ?_ h₂
    intro x y
    change σ (product21 e ha hd (insert₂ Ω A x) (j₁ e (dual A D) y)) =
      τ (product21 e ha hd (insert₂ Ω A x) (j₁ e (dual A D) y))
    rw [product₁]
    exact (trace_on_cycle Ω hd σ hs (included (three_compact Ω hd) (first ha hd x y))).symm
  · refine coordinate_change false (three_compact Ω ha)
      (zero_classes e (dual_lc ha hd)) hx (kill₁ hx)
      (zero_classes e (dual_lc ha hd)) hx (kill₁ hx)
      (F := adjoint₃ e ha hd σ) (B := adjoint₃ e ha hd τ)
      (hf := closed₃ e ha hd σ) (hg := boundary₃ e ha hd σ hs)
      (hb := closed₃ e ha hd τ) (hc := boundary₃ e ha hd τ ht) ?_ h₃
    intro x y
    change σ (product30 e ha hd (insert₃ Ω A x) (j₀ e (dual A D) y)) =
      τ (product30 e ha hd (insert₃ Ω A x) (j₀ e (dual A D) y))
    rw [product₀]
    exact (trace_on_cycle Ω hd σ hs (included (three_compact Ω hd) (Lim.cupZero x y))).symm


end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.quasi_of_chain

end


-- JrRecCesTensor
section


/-! Transport the shifted adjunction from a cyclotomic character line
to the tensor presentation of the Tate twist. -/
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
set_option maxHeartbeats 168000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

namespace Scalar

variable {G K M : Type u} [Group G] [Field K] {p b : ℕ} [Fact p.Prime]
    {ζ : AlgebraicClosure K} (h : IsPrimitiveRoot ζ (p^b)) (D : Action G (Mu K p b))
variable [CharZero K] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [Module (ZMod (p^b)) M] {V : Type u}
    (Ω : Places G V) (A : Action G M) (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)

omit [CharZero K] [Module (ZMod (p^b)) M] in
theorem switch {E X : Type u} [AddCommGroup E] [AddCommGroup X]
    [Module (ZMod (p^b)) E] [Module (ZMod (p^b)) X]
    (e : E ≃+ (M →+ Mu K p b)) (f : X ≃+ (M →+ Mu K p b))
    (hq : ChainIsomorphisms Ω e ha hd) : Quasi Ω f ha hd :=
  change_quasi Ω e f ha hd (annihilated p b) (annihilated p b)
    (quasi_of_chain Ω e ha hd (annihilated p b) hq)

theorem tensor (hq : ChainIsomorphisms Ω (coordinate h M) ha hd) :
    Quasi (T:=TensorDual K M p b) Ω (theta K M p b) ha hd :=
  @switch G K M inferInstance inferInstance p b inferInstance D inferInstance inferInstance
    inferInstance V Ω A ha hd (Module.Dual (ZMod (p^b)) M) (TensorDual K M p b)
    inferInstance inferInstance inferInstance inferInstance
    (coordinate h M) (theta K M p b) hq

end Scalar
end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.Scalar.tensor

end


-- JrRecCesLim
section


/-! Lim–Sharifi §4.5 with the scalar cyclotomic twist of §3.3.
No basis of the finite module is chosen. -/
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
set_option maxHeartbeats 230000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

open NumberField IsLocalRing
namespace Scalar

def Theorem451 (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → Nonempty S → ContainsP S p →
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
      ∀ (κ : G →* (ZMod (p^b))ˣ), IsLocallyConstant κ →
      (∀ g, (κ (π g)).val = PadicInt.toZModPow b (cyclotomic K p g)) →
      (∀ g x, D g x = (κ g).val • x) →
      ∀ {ζ : AlgebraicClosure K} (h : IsPrimitiveRoot ζ (p^b)),
      ∀ (M : Type u) [AddCommGroup M] [Finite M] [Module (ZMod (p^b)) M]
        [Module.Finite (ZMod (p^b)) M] (A : Action G M) (ha : IsLocallyConstant A),
        (∀ g (r : ZMod (p^b)) x, A g (r • x) = r • A g x) →
        (∀ g (f : Module.Dual (ZMod (p^b)) M), transport (coordinate h M) (dual A D) g f =
          (κ g).val • Twist.contragredient A g f) →
        (∀ (f : Module.Dual (ZMod (p^b)) M) x,
          coordinate h M f x = NormSymbol.identify h (f x)) →
        ChainIsomorphisms Ω (coordinate h M) ha hd

theorem printed {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (H : Theorem451 K p) : Printed451 K p := by
  intro S hs hp hr U _ f d hd G _ _ _ _ _ _ π q Ω s hS b hb hn _ hc hf hchar hR
    D hD hcomp M _ _ _ _ A ha hlin
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p^b)
  have h := H S hs (Poitou.Ces.has_finite_site hp) hp hr f d hd π q s hS b hb hn hc hf hchar hR
    D hD (character hζ D) (continuous_character hζ D hD) (cyclotomic_value hζ D hcomp)
    (character_action hζ D) hζ M A ha hlin (character_dual hζ D A) (coordinate_on hζ)
  exact tensor hζ D Ω A ha hD h

end Scalar
end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.Scalar.printed

end


-- JrRecCesFinite
section


/-! Continuous third cohomology at a nonarchimedean place and the
finite p-adic coefficient module associated to a bounded abelian group. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 490000
open CompactDual.Bar
open CharacterComplex Sites Module
namespace FiniteLocal

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] {A : Action G M} (ha : IsLocallyConstant A)

def three (G M : Type u) [TopologicalSpace G] [AddCommGroup M] :
    AddSubgroup (G → G → G → M) where
  carrier := {f | LC₃ f}
  zero_mem' := IsLocallyConstant.const _
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg

def dTwo : two G M →+ three G M :=
  AddMonoidHom.mk' (fun x : two G M ↦ (⟨d₂ A x.val,d_two_lc ha x.property⟩ : three G M))
    (by
      intro x y
      apply Subtype.ext
      funext g k l
      simp only [d₂,AddSubgroup.coe_add,Pi.add_apply,map_add]
      abel)

def dThree (A : Action G M) : three G M →+ (G → G → G → G → M) :=
  AddMonoidHom.mk' (fun x : three G M ↦ d₃ A x.val) (by
    intro x y
    funext g h k l
    simp only [d₃,AddSubgroup.coe_add,Pi.add_apply,map_add]
    abel)

theorem complex : (dTwo ha).range ≤ (dThree A).ker := by
  rintro _ ⟨x,rfl⟩
  exact funext fun g ↦ funext fun h ↦ funext fun k ↦ funext fun l ↦ d₃_d₂ A x.val g h k l

abbrev HThree := (dThree A).ker ⧸ (dTwo ha).range.addSubgroupOf (dThree A).ker

theorem vanish (h : Subsingleton (HThree ha)) : Poitou.NoThree A := by
  intro c hc hz
  let a : (dThree A).ker := ⟨⟨c,hc⟩,funext fun g ↦ funext fun k ↦ funext fun j ↦
    funext fun l ↦ hz g k j l⟩
  have he : (QuotientAddGroup.mk a : HThree ha) = 0 := h.elim _ _
  have hx : a.val ∈ (dTwo ha).range := (QuotientAddGroup.eq_zero_iff a).mp he
  obtain ⟨x,hx⟩ := hx
  exact ⟨x.val,x.property,congrArg Subtype.val hx⟩

variable {p b : ℕ} [Fact p.Prime]

theorem finite_scalar : IsLocallyConstant (toZModPow (p:=p) b) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < (p : ℝ)^(-(b : ℤ)) by positivity)]
    with y hy
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  rw [Metric.mem_ball,dist_eq_norm] at hy
  exact hy.le

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem finite_linear (A : Action G M) (hm : ∀ x : M, p^b • x = 0) :
    ∃ _m : Module ℤ_[p] M, (∀ x : M, IsLocallyConstant fun r : ℤ_[p] ↦ r • x) ∧
      ∀ g (r : ℤ_[p]) x, A g (r • x) = r • A g x := by
  letI := AddCommGroup.zmodModule hm
  letI := Module.compHom M (toZModPow (p:=p) b)
  exact ⟨inferInstance,fun x ↦ (finite_scalar (p:=p) (b:=b)).comp (fun r ↦ r • x),
    fun g r x ↦ ZMod.map_smul (A g) (toZModPow b r) x⟩

end FiniteLocal
end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.FiniteLocal.complex
#print axioms BUFM.PositiveBG.Journal.FiniteLocal.vanish
#print axioms BUFM.PositiveBG.Journal.FiniteLocal.finite_linear

end


-- JrRecCesFormula
section


/-! Finite-local inputs. Flach, Bull. London Math. Soc. 32 (2000),
p. 281, proof of Proposition 5.3, and Lim–Sharifi, §4.1, p. 657. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 490000
open CompactDual.Bar
open CharacterComplex Sites Module
namespace FiniteLocal

open AlgebraicUnits AlgebraicUnits.Chart
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading

/-- Only degree three of the cohomological dimension statement is used. -/
def Statements.{a} : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F : Type a) [Field F] [Algebra ℚ_[l] F]
    [FiniteDimensional ℚ_[l] F] (p : ℕ) [Fact p.Prime] (b : ℕ), 0 < b →
    ∀ (M : Type a) [AddCommGroup M] [Finite M] [Module ℤ_[p] M] (A : Action (GK F) M)
      (ha : IsLocallyConstant A),
      (∀ x : M, IsLocallyConstant fun r : ℤ_[p] ↦ r • x) →
      (∀ g (r : ℤ_[p]) x, A g (r • x) = r • A g x) →
      (∀ x, p^b • x = (0 : M)) → (∃ n : ℕ, Nat.card M = p^n) →
      Nat.card (Segment.HOne A) =
        Nat.card (invariants A) * Nat.card (HTwo A) *
          Nat.card M ^ (if l = p then finrank ℚ_[l] F else 0) ∧
      Subsingleton (HThree ha)

theorem euler (H : Statements.{u}) : LocalEuler.{u} := by
  intro l _ F _ _ _ p _ b hb M _ _ A ha hm
  obtain ⟨t,hl,hg⟩ := finite_linear A hm
  exact (H l F p b hb M A ha hl hg hm (primary_order hm)).1

theorem dimension (H : Statements.{u}) (K : Type u) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] : Poitou.LocalDimension K p := by
  intro v b hb M _ _ A ha hm
  let l := Primes.below v
  letI : Fact l.Prime := ⟨RationalSet.prime v⟩
  obtain ⟨w,hw⟩ := Reduction.prime_above v
  let t : PointAt K l := ⟨v,w,rfl,hw⟩
  letI := structureMap t
  haveI := SinglePlace.OrdinaryGrading.finite t
  obtain ⟨s,hl,hg⟩ := finite_linear A hm
  exact vanish ha (H l (localField t) p b hb M A ha hl hg hm (primary_order hm)).2

end FiniteLocal
end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.FiniteLocal.euler
#print axioms BUFM.PositiveBG.Journal.FiniteLocal.dimension

end
