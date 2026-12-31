import CoreBatch00350
import CoreBatch00260
import CoreBatch00383
import CoreBatch00344
import CoreBatch00341


-- Positive.ArithmeticReciprocityAndTheInvertedSymbol
section


/-! # The minus sign with geometric local reciprocity -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes CompactSupport CompactSupport.Segment Reduction
universe u
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 280000
namespace IntegralBoundary
variable {K : Type u} [Field K] {G : Type u} [Group G] [TopologicalSpace G]
    {n : ℕ} [NeZero n] {χ : G → ZMod n} {l : G →* GK K}

theorem evaluation_geometric {R : Kˣ →* TopologicalAbelianization (GK K)}
    (I : ClassPair R⁻¹) (a : Kˣ) (χ : GK K → ZMod n) (hc : IsLocallyConstant χ)
    (h : ∀ g t, χ (g*t) = χ g + χ t)
    (ψ : TopologicalAbelianization (GK K) →* Multiplicative (ZMod n))
    (he : ∀ g, (ψ (projection _ g)).toAdd = χ g) :
    I.inv (qTwo _ (cyclic (MonoidHom.id (GK K)) (scalar a)
      (fun g ↦ (actOn g).commutes a.val) χ hc h)) = -fraction n (ψ (R a)).toAdd := by
  let Ψ : TopologicalAbelianization (GK K) → CompactSupport.Circle :=
    fun g ↦ fraction n (ψ g).toAdd
  have hΨ : ∀ g t, Ψ (g*t) = Ψ g + Ψ t := by
    intro g t
    simp only [Ψ,map_mul,toAdd_mul,map_add]
  have hl : IsLocallyConstant Ψ := by
    apply lc_character
    have e : Ψ ∘ projection (GK K) = (fraction n) ∘ χ :=
      funext fun g ↦ congrArg (fraction n) (he g)
    rw [e]
    exact hc.comp _
  refine (I.evaluation a Ψ hΨ hl (rationalLift χ)
    (hc.comp fun x ↦ (x.val : ℚ) / (n:ℚ)) ?_ _ (cup _ _ hc h)).trans ?_
  · intro g
    rw [show Ψ _ = _ from congrArg (fraction n) (he g),fraction_apply]
    rfl
  change fraction n (ψ ((R a)⁻¹)).toAdd = _
  rw [map_inv,toAdd_inv,map_neg]

end IntegralBoundary
end BUFM.Primes.NormSymbol

end
end


-- Positive.InfinitesimalCharacterOfADiscreteSum
section


/-! # Reading the compact weight from the polynomial of the infinitesimal character -/
noncomputable section
namespace BUFM.Isobaric.Ranks
universe u v
set_option maxHeartbeats 3600000
variable {ι : Type u} [Fintype ι] {T : Type v}
    {d : Ranks ι} {x : T → ∀ i, Fin (d.a i) → ℂ}

/-- The unscaled shifts in a discrete string in descending order. -/
def exponent (b : ℕ) (j : Fin b) : ℂ := ((b:ℂ) - 1)/2 - (j.val:ℂ)

omit [Fintype ι] in
theorem reverse_shift (d : Ranks ι) (i : d.A) (j : Fin (d.b i)) :
    (d.stepAt i j.rev : ℂ) = 2 * exponent (d.b i) j := by
  have h : ((j.rev.val:ℕ) : ℂ) + 1 + (j.val:ℂ) = (d.b i : ℂ) := by
    exact_mod_cast (show j.rev.val + 1 + j.val = d.b i by simp only [Fin.val_rev]; omega)
  simp only [stepAt,exponent]
  push_cast
  linear_combination 2 * h

theorem compact_exponent (n : ℕ) (j : Fin n) :
    (compactEntry n j : ℂ) = 2 * exponent n j := by
  simp only [exponent,compactEntry]
  push_cast
  ring

def AtTrivialWeight (d : Ranks ι) (x : T → ∀ i, Fin (d.a i) → ℂ) : Prop :=
  ∀ s (z : ℂ), (∏ i, ∏ k, ∏ j : Fin (d.b i),
    (z - (x s i k + exponent (d.b i) j))) =
    ∏ k : Fin (Fintype.card ι), (z - exponent _ k)

theorem AtTrivialWeight.covers (h : d.AtTrivialWeight x) : d.Covers x := by
  intro s k
  have hz := h s (exponent _ k)
  have hv := hz.trans (Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _))
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hv
  obtain ⟨l,_,hl⟩ := Finset.prod_eq_zero_iff.mp hi
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hl
  refine ⟨d.index i l j.rev,?_⟩
  rw [value_at_index,reverse_shift,compact_exponent,sub_eq_zero.mp hj,mul_add]

end BUFM.Isobaric.Ranks

end
end


-- Positive.EvaluatingContinuousTwoCocyclesOnFixedDualElements
section


/-! # Evaluation of a continuous local two-cocycle at a restricted global invariant -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {I : Invariants K} {R : Infinity K}

namespace FinalArrow

variable {N : Type u} [AddCommGroup N] {D : Action G N} {Ω : Places G U}

def onCycles (z : invariants (dual A D)) (Ω : Places G U) (v : U) :
    ZTwo (A.comp (Ω.i v)) →+ ZTwo (D.comp (Ω.i v)) where
  toFun x := by
    refine ⟨fun g h ↦ z.val (x.val g h),x.prop.1.comp z.val,?_⟩
    intro g h k
    have t := congrArg z.val (show d₂ (A.comp (Ω.i v)) x.val g h k = 0 from x.prop.2 g h k)
    rw [d₂,map_sub,map_add,map_sub,map_zero,MonoidHom.comp_apply,inv_equivariant] at t
    exact t
  map_zero' := by
    apply Subtype.ext
    funext _ _
    exact map_zero _
  map_add' x y := by
    apply Subtype.ext
    funext g h
    exact map_add z.val (x.val g h) (y.val g h)

theorem maps_boundaries (z : invariants (dual A D)) (v : U)
    (x : ZTwo (A.comp (Ω.i v))) (hx : qTwo _ x = 0) :
    qTwo _ (onCycles z Ω v x) = 0 := by
  obtain ⟨t,ht,he⟩ := (zero_iff x).mp hx
  apply (zero_iff _).mpr
  refine ⟨z.val ∘ t,ht.comp z.val,?_⟩
  funext g h
  change z.val (x.val g h) = _
  rw [he,d₁,map_sub,map_add,MonoidHom.comp_apply,inv_equivariant]
  rfl

end FinalArrow
end BUFM.Primes.Catalogue

end
end


-- Positive.EvaluationOnTheProductOfLocalSecondCohomologyGroups
section


/-! # Evaluation on the product of the local second cohomology groups -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {I : Invariants K} {R : Infinity K}

namespace FinalArrow

variable {N : Type u} [AddCommGroup N] {D : Action G N} {Ω : Places G U}

def onClasses (z : invariants (dual A D)) (Ω : Places G U) (v : U) :
    HTwo (A.comp (Ω.i v)) →+ HTwo (D.comp (Ω.i v)) :=
  descent (Z:=HTwo (D.comp (Ω.i v))) (qTwo _) (onto _ _)
    ((qTwo _).comp (onCycles z Ω v)) (fun x hx ↦ maps_boundaries z v x hx)

theorem onClasses_mk (z : invariants (dual A D)) (v : U) (x : ZTwo (A.comp (Ω.i v))) :
    onClasses z Ω v (qTwo _ x) = qTwo _ (onCycles z Ω v x) := by
  rw [onClasses,descent_apply]
  rfl

def productEval (z : invariants (dual A D)) (Ω : Places G U) :
    LTwo A Ω →+ LTwo D Ω where
  toFun x v := onClasses z Ω v (x v)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

theorem productEval_mk (z : invariants (dual A D)) (x : LZTwo A Ω) :
    productEval z Ω (localTwo _ _ x) =
      localTwo D Ω (fun v ↦ onCycles z Ω v (x v)) :=
  funext fun v ↦ onClasses_mk z v (x v)

end FinalArrow
end BUFM.Primes.Catalogue

end
end


-- Positive.TheFinalPairingWithGlobalDualInvariants
section


/-! # The pairing with global dual invariants at the right end of Poitou–Tate -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {I : Invariants K} {R : Infinity K}

namespace FinalArrow

variable {N : Type u} [AddCommGroup N] {D : Action G N} {Ω : Places G U}

theorem eval_add (z w : invariants (dual A D)) (x : LTwo A Ω) :
    productEval (z+w) Ω x = productEval z Ω x + productEval w Ω x := by
  obtain ⟨y,rfl⟩ := localTwo_onto _ _ x
  rw [productEval_mk,productEval_mk,productEval_mk,← map_add]
  apply congrArg
  funext v
  rfl

theorem eval_zero (x : LTwo A Ω) : productEval (0 : invariants (dual A D)) Ω x = 0 := by
  obtain ⟨y,rfl⟩ := localTwo_onto _ _ x
  rw [productEval_mk]
  exact map_zero (localTwo D Ω)

def pairing (t : LTwo D Ω →+ CompactSupport.Circle) (A : Action G M) :
    LTwo A Ω →+ (invariants (dual A D) →+ CompactSupport.Circle) where
  toFun x :=
    { toFun := fun z ↦ t (productEval z Ω x)
      map_zero' := by rw [eval_zero,map_zero]
      map_add' := fun z w ↦ by rw [eval_add,map_add] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro z
    exact ((t.comp (productEval z Ω)).map_zero)
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    exact (t.comp (productEval z Ω)).map_add x y

theorem pairing_apply (t : LTwo D Ω →+ CompactSupport.Circle) (x : LTwo A Ω)
    (z : invariants (dual A D)) : pairing t A x z = t (productEval z Ω x) := rfl

end FinalArrow
end BUFM.Primes.Catalogue

end
end


-- Positive.TheKernelOfTheFinalArrowForRootsOfUnity
section


/-! # The invariant identity detects the whole final arrow for roots of unity -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {I : Invariants K} {R : Infinity K}

namespace FinalArrow

variable {N : Type u} [AddCommGroup N] {D : Action G N} {Ω : Places G U}

theorem eval_id (x : LTwo A Ω) : productEval (identityAt A) Ω x = x := by
  obtain ⟨y,rfl⟩ := localTwo_onto _ _ x
  rw [productEval_mk]
  rfl

theorem pairing_id (t : LTwo A Ω →+ CompactSupport.Circle) (x : LTwo A Ω) :
    pairing t A x (identityAt A) = t x := by
  rw [pairing_apply,eval_id]

variable {T : Action G (Mu K p b)}

omit [TopologicalSpace G] in
theorem generated_by_identity (z : invariants (dual T T)) :
    ∃ n : ℤ, z = n • identityAt T := by
  obtain ⟨n,hn⟩ := scalar_on_roots z.val
  refine ⟨n,Subtype.ext (AddMonoidHom.ext ?_)⟩
  intro x
  rw [hn,AddSubgroup.coe_zsmul]
  rfl

theorem pairing_kernel (t : LTwo T Ω →+ CompactSupport.Circle) :
    (pairing t T).ker = t.ker := by
  ext x
  rw [AddMonoidHom.mem_ker,AddMonoidHom.mem_ker]
  constructor
  · intro h
    rw [← pairing_id,h]
    rfl
  intro h
  apply AddMonoidHom.ext
  intro z
  obtain ⟨n,rfl⟩ := generated_by_identity z
  rw [map_zsmul,pairing_id,h,smul_zero]
  rfl

end FinalArrow
end BUFM.Primes.Catalogue

end
end


-- Positive.PoitouTateExactnessWithTheFullDegreeZeroDual
section


/-! # Poitou–Tate exactness tested against the entire degree zero dual -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {I : Invariants K} {R : Infinity K}

namespace FinalArrow

/-- Milne, Arithmetic Duality Theorems, I, Theorem 4.10(b), in
degree two with coefficients in the full group of roots of unity. -/
def ExactAtTwo (I : Invariants K) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)) (φ : ∀ i, Invariant (d i).subtype),
      (∀ i, Invariants.At I R (f i) (d i) (φ i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]), FiniteLevels e → ∀ he : ∀ g, e (π g) = cyclotomic K p g,
      ∀ b, 0 < b →
        Function.Exact (locTwo (Tate K e b) (collection d q.quotient.continuous))
          (pairing (sum_invariants d φ q.quotient.continuous he b) (Tate K e b))

theorem ExactAtTwo.right (h : ExactAtTwo I p) : RightEnd I p := by
  intro S hs hp R U _ f hf d φ hφ G _ _ _ _ π q e hl he b hb
  have hx := h S hs hp R f hf d φ hφ π q e hl he b hb
  rw [AddMonoidHom.exact_iff,pairing_kernel] at hx
  exact hx

end FinalArrow
end BUFM.Primes.Catalogue

end
end


-- Positive.GeometricRegularityOfTheLocalizedQuotient
section


/-! # The geometric fibres of a localized quotient -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 3700000

variable {U : Type u} [CommRing U] {φ : T →+* U} {Q : Ideal U} [Q.IsPrime]
namespace Change

theorem geometric_layer (h : RegularAt l I P) : Geometric ((project I P).comp l) := by
  intro E U _ _ k a b hk H Q _
  obtain ⟨T,_,j,i,hT⟩ := exists_pushout l k
  obtain ⟨φ,D⟩ := induced hT H
  obtain ⟨e⟩ := D.compare Q
  exact Series.Variables.transfer e (h.2 k j i hk hT (Q.comap φ)
    (Ideal.map_le_iff_le_comap.mp (D.contains Q)) (D.below Q))

end Change
end Fibres
end BUFM.Geometry

end
end


-- Positive.NormalityAfterAFlatMapWithGeometricallyRegularFibres
section


/-! # Normal ascent applied to the quotient of the local ring -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 3700000

variable {U : Type u} [CommRing U] {φ : T →+* U} {Q : Ideal U} [Q.IsPrime]
namespace Change

def NormalMaps.{a} : Prop :=
  ∀ {B D : Type a} [CommRing B] [CommRing D] [IsNoetherianRing B] [IsNoetherianRing D]
    [IsLocalRing D] (f : B →+* D), NormalLocal B → Flat f → Geometric f → NormalLocal D

theorem ascent (H : NormalMaps.{u}) : NormalAscent.{u} := by
  intro A R _ _ _ _ f I P _ hI h hr
  letI : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  letI : IsNoetherianRing (layer I P) := inferInstance
  letI := nonzero (P:=P) hI
  letI : IsLocalRing (layer I P) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  exact H _ h hr.1 (geometric_layer hr)

end Change
end Fibres
end BUFM.Geometry

end
end


-- Positive.TheFiniteExtensionOfTheResidueFieldAtTheKernel
section



/-! # Testing finiteness over the residue field at the kernel -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 3700000

variable {U : Type u} [CommRing U] {φ : T →+* U} {Q : Ideal U} [Q.IsPrime]
namespace Change

variable {E : Type u} [Field E]

local instance primeKernel (k : A →+* E) : (RingHom.ker k).IsPrime := RingHom.ker_isPrime k

abbrev liftAtKernel (k : A →+* E) : FractionRing (A ⧸ RingHom.ker k) →+* E :=
  IsFractionRing.lift (K := FractionRing (A ⧸ RingHom.ker k)) (RingHom.kerLift_injective k)

def FiniteAtKernel (k : A →+* E) : Prop :=
  letI := (liftAtKernel k).toAlgebra
  Module.Finite (FractionRing (A ⧸ RingHom.ker k)) E

theorem finite_iff (k : A →+* E) : FiniteResidue k ↔ FiniteAtKernel k := by
  let B := A ⧸ RingHom.ker k
  let K := FractionRing B
  letI := (liftAtKernel k).toAlgebra
  let i := (algebraMap B K).comp (Ideal.Quotient.mk (RingHom.ker k))
  have he (a : A) : algebraMap K E (i a) = k a :=
    (IsFractionRing.lift_algebraMap (K := K) (RingHom.kerLift_injective k) _).trans
      (RingHom.kerLift_mk k a)
  constructor
  · rintro ⟨d,v,hv⟩
    let W := Submodule.span K (Set.range v)
    have hw : W = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨a,b,ha,hy⟩ := hv y
      have z : i a • y ∈ W := by
        rw [Algebra.smul_def,he,hy]
        refine W.sum_mem fun j _ ↦ ?_
        rw [← he,← Algebra.smul_def]
        exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
      have hn : i a ≠ 0 := fun h ↦ ha (by rw [← he,h,map_zero])
      exact (inv_smul_smul₀ hn y) ▸ W.smul_mem (i a)⁻¹ z
    exact (show Module.Finite K E from
      ⟨hw ▸ (show W.FG from Submodule.fg_span (Set.finite_range v))⟩)
  · intro h
    letI : Module.Finite K E := h
    apply Incidence.FiniteFibre.denominators B K
    intro r
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨a,(he a).symm⟩

end Change
end Fibres
end BUFM.Geometry

end
end


-- Positive.ComparingTwoPresentationsOfAGeometricFibre
section



/-! # Comparing the two tensor products by their universal properties -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 3700000

variable {U : Type u} [CommRing U] {φ : T →+* U} {Q : Ideal U} [Q.IsPrime]
namespace Change

variable {k : A →+* S} {j : R →+* T} {i : S →+* T} {a : R →+* U} {b : S →+* U}

theorem inverses (H : Pushout l k j i)
    {f : T →+* U} {g : U →+* T}
    (hf : (∀ x, f (j x) = a x) ∧ ∀ y, f (i y) = b y)
    (hg : (∀ x, g (a x) = j x) ∧ ∀ y, g (b y) = i y) :
    g.comp f = RingHom.id T := by
  apply (H.univ j i H.comm).unique
  · exact ⟨fun x ↦ (congrArg g (hf.1 x)).trans (hg.1 x),
      fun y ↦ (congrArg g (hf.2 y)).trans (hg.2 y)⟩
  · exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem pushout_equiv (H : Pushout l k j i) (H' : Pushout l k a b) :
    Nonempty (T ≃+* U) := by
  obtain ⟨f,hf,_⟩ := H.univ a b H'.comm
  obtain ⟨g,hg,_⟩ := H'.univ j i H.comm
  exact ⟨RingEquiv.ofRingHom f g (inverses H' hg hf) (inverses H hf hg)⟩

theorem transfer_fibre (e : T ≃+* U) (Q : Ideal U) [Q.IsPrime] :
    RegularLocal (Localization.AtPrime (Q.comap e.toRingHom)) →
      RegularLocal (Localization.AtPrime Q) := by
  let N := Q.comap e.toRingHom
  have he : Submonoid.map e.toMonoidHom N.primeCompl = Q.primeCompl := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      refine ⟨e.symm x,?_,e.apply_symm_apply x⟩
      change e (e.symm x) ∉ Q
      rwa [e.apply_symm_apply]
  exact Series.Variables.transfer
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime N) (Localization.AtPrime Q) e he)

end Change
end Fibres
end BUFM.Geometry

end
end


-- Positive.GeometricFibreTestOnTheOrdinaryTensorProduct
section


/-! # The usual finite extension test on the geometric fibres -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 3700000

variable {U : Type u} [CommRing U] {φ : T →+* U} {Q : Ideal U} [Q.IsPrime]
namespace Change

open scoped TensorProduct
open TameGeometry.TensorCompletion

def TensorFibres (f : A →+* R) : Prop :=
  letI := f.toAlgebra
  ∀ {E : Type u} [Field E] (k : A →+* E), FiniteAtKernel k →
    letI := k.toAlgebra
    ∀ (N : Ideal (R ⊗[A] E)) [N.IsPrime], RegularLocal (Localization.AtPrime N)

theorem tensor_iff (f : A →+* R) : Geometric f ↔ TensorFibres f := by
  letI := f.toAlgebra
  constructor
  · intro h E _ k hk
    letI := k.toAlgebra
    exact h k _ _ ((finite_iff k).mpr hk) (ordinary (Λ:=A) (R:=R) (K:=E))
  · intro h E T _ _ k j i hk H Q _
    letI := k.toAlgebra
    obtain ⟨e⟩ := pushout_equiv (ordinary (Λ:=A) (R:=R) (K:=E)) H
    exact transfer_fibre e Q (h k ((finite_iff k).mp hk) _)

end Change
end Fibres
end BUFM.Geometry

end
end


-- Positive.RegularHomomorphismsOfNoetherianRings
section



/-! # Classical results on regular morphisms of Noetherian rings -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 3700000

variable {U : Type u} [CommRing U] {φ : T →+* U} {Q : Ideal U} [Q.IsPrime]
namespace Change

/-- The affine statements on geometrically regular fibres used here.
Normal ascent is the absolute case of EGA IV, second part, 6.14.1. -/
structure ClassicalMaps.{a} : Prop where
  smooth : ∀ (B D : Type a) [CommRing B] [CommRing D] [Algebra B D]
    [IsNoetherianRing B] [Algebra.Smooth B D], TensorFibres (algebraMap B D)
  compose : ∀ {B D F : Type a} [CommRing B] [CommRing D] [CommRing F]
    [IsNoetherianRing B] [IsNoetherianRing D] [IsNoetherianRing F]
    (f : B →+* D) (g : D →+* F), Flat f → TensorFibres f → Flat g → TensorFibres g →
      TensorFibres (g.comp f)
  excellent : ∀ (B D : Type a) [CommRing B] [CommRing D] [Algebra B D] [IsLocalRing B]
    [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] [Algebra.FiniteType B D]
    (J : Ideal D), TensorFibres (algebraMap D (AdicCompletion J D))
  normal : ∀ {B D : Type a} [CommRing B] [CommRing D] [IsNoetherianRing B] [IsNoetherianRing D]
    [IsLocalRing D] (f : B →+* D), NormalLocal B → Flat f → TensorFibres f → NormalLocal D

theorem ClassicalMaps.apply (H : ClassicalMaps.{u}) : NormalAscent.{u} ∧ RegularMaps.{u} := by
  refine ⟨ascent ?_,?_,?_,?_⟩
  · intro B D _ _ _ _ _ f h hf hg
    exact H.normal f h hf ((tensor_iff f).mp hg)
  · intro B D _ _ _ _ _
    exact (tensor_iff _).mpr (H.smooth B D)
  · intro B D F _ _ _ _ _ _ f g hf ht hg hs
    exact (tensor_iff _).mpr (H.compose f g hf ((tensor_iff _).mp ht) hg ((tensor_iff _).mp hs))
  · intro B D _ _ _ _ _ _ _ J
    exact (tensor_iff _).mpr (H.excellent B D J)

end Change
end Fibres
end BUFM.Geometry

end
end


-- Positive.AllPrimaryRootsOfUnityWithTheirNaturalAction
section



/-! # All roots of unity of prime power order under the absolute group -/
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

abbrev Roots (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] :=
  AddCommGroup.primaryComponent (Scalars K) p

def inc (K : Type u) [Field K] (p b : ℕ) [Fact p.Prime] : Mu K p b →+ Roots K p :=
  (Mu K p b).subtype.codRestrict (Roots K p) fun x ↦
    exists_addOrderOf_eq_prime_pow_iff.mpr ⟨b,x.property⟩

omit [NumberField K] in
theorem covers (x : Roots K p) : ∃ b, ∃ y : Mu K p b, inc K p b y = x := by
  obtain ⟨b,h⟩ := exists_addOrderOf_eq_prime_pow_iff.mp x.property
  exact ⟨b,⟨x.val,h⟩,rfl⟩

def absolute (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] : Action (GK K) (Roots K p) where
  toFun g := ((algebraic (MonoidHom.id (GK K)) g).comp (Roots K p).subtype).codRestrict
    (Roots K p) (fun x ↦ by
      obtain ⟨b,h⟩ := exists_addOrderOf_eq_prime_pow_iff.mp x.property
      exact exists_addOrderOf_eq_prime_pow_iff.mpr
        ⟨b,by rw [AddMonoidHom.comp_apply,← map_nsmul]; simp [h]⟩)
  map_one' := by
    apply AddMonoidHom.ext
    exact fun x ↦ Subtype.ext (DFunLike.congr_fun (map_one (algebraic (MonoidHom.id (GK K)))) x.val)
  map_mul' g h := by
    apply AddMonoidHom.ext
    exact fun x ↦ Subtype.ext (DFunLike.congr_fun (map_mul (algebraic (MonoidHom.id (GK K))) g h) x.val)

end CompactSecond.Infinite
end BUFM.Primes.Catalogue

end
end


-- Positive.TheActionOnAllRootsOnTheRestrictedGroup
section


/-! # Descent to the arithmetic quotient and equivariance at every finite level -/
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

variable (q : Function.Surjective π) (he : ∀ g, e (π g) = cyclotomic K p g)

include q he in
theorem compatible (g : G) (x : Mu K p b) :
    absolute K p ((q g).choose) (inc K p b x) = inc K p b ((Tate K e b) g x) := by
  have h := (on_roots (l:=MonoidHom.id (GK K)) (i:=π) (ε:=e) (b:=b) he).acts (q g).choose x
  rw [MonoidHom.comp_apply,(q g).choose_spec] at h
  exact Subtype.ext h.symm

def action (q : Function.Surjective π) (he : ∀ g, e (π g) = cyclotomic K p g) :
    Action G (Roots K p) where
  toFun g := absolute K p ((q g).choose)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨b,y,rfl⟩ := covers x
    rw [compatible q he,map_one]
    rfl
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨b,y,rfl⟩ := covers x
    change _ = absolute K p ((q g).choose) (absolute K p ((q h).choose) (inc K p b y))
    rw [compatible q he,compatible q he,compatible q he,map_mul]
    rfl

theorem original (s : GK K) : action q he (π s) = absolute K p s := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨b,y,rfl⟩ := covers x
  refine (compatible q he _ y).trans ?_
  exact Subtype.ext ((on_roots (l:=MonoidHom.id (GK K)) (i:=π) (ε:=e) he).acts s y)

end CompactSecond.Infinite
end BUFM.Primes.Catalogue

end
end


-- Positive.TheEmbeddingOfEveryFiniteTateModuleAndContinuity
section


/-! # The equivariant inclusion and continuity on individual roots -/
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

variable (q : Function.Surjective π) (he : ∀ g, e (π g) = cyclotomic K p g)

theorem include_value (g : G) (x : Mu K p b) :
    (action q he) g (inc K p b x) = inc K p b ((Tate K e b) g x) :=
  compatible q he g x

def inclusion (b : ℕ) : invariants (dual (Tate K e b) (action q he)) := by
  refine ⟨inc K p b,(mem_invariants _).mpr (fun g ↦ ?_)⟩
  apply AddMonoidHom.ext
  intro x
  have h := dual_eval (Tate K e b) (action q he) g (inc K p b) ((Tate K e b) g⁻¹ x)
  rw [include_value] at h
  have eq : (Tate K e b) g ((Tate K e b) g⁻¹ x) = x := by
    change ((Tate K e b) g * (Tate K e b) g⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  rwa [eq] at h

theorem locally [TopologicalSpace G] (h : FiniteLevels e) (x : Roots K p) :
    IsLocallyConstant (fun g ↦ action q he g x) := by
  obtain ⟨b,y,rfl⟩ := covers x
  simp_rw [include_value]
  exact (show IsLocallyConstant (Tate K e b) from scale_lc (h b)).comp
    (fun f ↦ inc K p b (f y))

end CompactSecond.Infinite
end BUFM.Primes.Catalogue

end
end
