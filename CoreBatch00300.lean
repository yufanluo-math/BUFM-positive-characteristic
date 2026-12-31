import CoreBatch00255
import BUFM.IntegralShear
import BUFM.ConjugatedPrime
import BUFM.FrobeniusPlace
import CoreBatch00154
import CoreBatch00269
import BUFM.LocalPrimes
import BUFM.FrobDescent
import CoreBatch00198
import BUFM.RegularSequence
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.Nakayama
import CoreBatch00128


-- Positive.UpperIntegralGroup
section



/-! # Upper unipotent matrices over an integral subring -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

open Control Control.Rectangle Finset
namespace UpperPoints
variable {F ι : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {O : Subring F} {A B : Matrix ι ι F} {i j : ι}

def Upper (O : Subring F) (A : Matrix ι ι F) : Prop :=
  (∀ i j, A i j ∈ O) ∧ (∀ i j, j < i → A i j = 0) ∧ ∀ i, A i i = 1

omit [Fintype ι] in
theorem one_entry (O : Subring F) (i j : ι) : (1 : Matrix ι ι F) i j ∈ O := by
  rw [Matrix.one_apply]
  split
  · exact O.one_mem
  exact O.zero_mem

omit [Fintype ι] in
theorem identity : Upper O (1 : Matrix ι ι F) :=
  ⟨one_entry _,fun _ _ h ↦ Matrix.one_apply_ne h.ne',fun _ ↦ Matrix.one_apply_eq _⟩

theorem Upper.product (a : Upper O A) (b : Upper O B) : Upper O (A * B) := by
  refine ⟨fun i j ↦ ?_,fun i j h ↦ ?_,fun i ↦ ?_⟩
  · exact O.sum_mem fun k _ ↦ O.mul_mem (a.1 i k) (b.1 k j)
  · rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge k i with hk|hk
    · rw [a.2.1 _ _ hk,zero_mul]
    rw [b.2.1 _ _ (h.trans_le hk),mul_zero]
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (mem_univ _),a.2.2,b.2.2,one_mul]
  intro k _ hk
  rcases lt_or_gt_of_ne hk with ht|ht
  · rw [a.2.1 _ _ ht,zero_mul]
  rw [b.2.1 _ _ ht,mul_zero]

theorem Upper.inverse (a : Upper O A) (he : A * B = 1) : Upper O B := by
  suffices ∀ i j, B i j ∈ O ∧ (j ≤ i → B i j = (1 : Matrix ι ι F) i j) from
    ⟨fun i j ↦ (this i j).1,fun i j h ↦
      ((this i j).2 h.le).trans (Matrix.one_apply_ne h.ne'),fun i ↦
      ((this i i).2 le_rfl).trans (Matrix.one_apply_eq _)⟩
  intro i
  apply wellFounded_gt.induction i
  · intro i ih
    intro j
    have hi := congrArg (fun M : Matrix ι ι F ↦ M i j) he
    change (A * B) i j = _ at hi
    rw [Matrix.mul_apply,← add_sum_erase _ _ (mem_univ i),a.2.2,one_mul] at hi
    rw [eq_sub_of_add_eq hi]
    constructor
    · apply O.sub_mem (one_entry _ _ _)
      apply O.sum_mem
      intro k hk
      rcases lt_or_gt_of_ne (mem_erase.mp hk).1 with h|h
      · rw [a.2.1 _ _ h,zero_mul]; exact O.zero_mem
      exact O.mul_mem (a.1 _ _) (ih k h j).1
    intro hj
    rw [sub_eq_self]
    apply Finset.sum_eq_zero
    intro k hk
    rcases lt_or_gt_of_ne (mem_erase.mp hk).1 with h|h
    · rw [a.2.1 _ _ h,zero_mul]
    rw [(ih k h j).2 (hj.trans h.le),Matrix.one_apply_ne (hj.trans_lt h).ne',mul_zero]

end UpperPoints
end BUFM.PositiveBG

end
end


-- Positive.MovingFrobenius
section



/-! # Frobenius at the conjugated prime -/
noncomputable section
namespace BUFM.Primes
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K]

/-- The prolongation must move with the Frobenius element. -/
def Frobenius.moved (z : Frobenius K) (s : GK K) : Frobenius K where
  v := z.v
  w := z.w.comap (ringAt s⁻¹)
  φ := s * z.φ * s⁻¹
  frob := by
    refine ⟨moved_above z.frob.1 s⁻¹,fun x ↦ ?_⟩
    obtain ⟨y,hy,he⟩ := z.frob.2 (ringAt s⁻¹ x)
    let e : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := s
    refine ⟨ringAt s y,?_,?_⟩
    · change ringAt s⁻¹ (ringAt s y) ∈ z.w
      have h : ringAt s⁻¹ (ringAt s y) = y := Subtype.ext (e.symm_apply_apply y)
      rwa [h]
    change e y.val = e ((show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from z.φ)
      (e.symm x.val)) - x.val ^ norm z.v
    rw [he,map_sub,map_pow]
    change _ - e (e.symm x.val) ^ _ = _
    rw [e.apply_symm_apply]
    rfl

theorem Frobenius.moved_geo (z : Frobenius K) (s : GK K) :
    (z.moved s).φ⁻¹ = s * z.φ⁻¹ * s⁻¹ := by
  change (s*z.φ*s⁻¹)⁻¹ = _
  group

end BUFM.Primes

end
end


-- Positive.EqualityOnTheResidueOfTheIntegralGeneratorsDetectsTheFrobeniusImage
section




/-! # Equality on the residue of a finite ring of integers detects the quotient -/
noncomputable section
namespace BUFM.Primes.IntegralLevels
open NumberField IntermediateField Reduction Marked InertialSupport
open scoped Classical
universe u
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w l : RootIdeal K}
    {D : Type u} [Group D] {f : GK K →* D} {g h : GK K}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 240000

omit [NumberField K] in
theorem Detects.coefficients {E : Layer K} (hd : Detects f E v) (hw : Above w v)
    (he : ∀ y : 𝓞 E, applyInt g (embed E y) - applyInt h (embed E y) ∈ w) :
    f g = f h := by
  apply (inv_mul_eq_one.mp _).symm
  rw [← map_inv,← map_mul]
  apply hd _ (moved_above hw h)
  intro y
  change applyInt h (applyInt (h⁻¹ * g) (embed E y) - embed E y) ∈ w
  rw [apply_sub,← apply_mul,mul_inv_cancel_left]
  exact he y

omit [NumberField K] in
theorem Detects.frobenius {E : Layer K} (hd : Detects f E v)
    (hg : IsFrobenius w v g)
    (hh : ∀ y : 𝓞 E, applyInt h (embed E y) - (embed E y) ^ norm v ∈ w) :
    f g = f h := by
  apply hd.coefficients hg.1
  intro y
  obtain ⟨a,ha,he⟩ := hg.2 (embed E y)
  have h₀ : applyInt g (embed E y) - (embed E y) ^ norm v ∈ w :=
    (show a = applyInt g (embed E y) - (embed E y) ^ norm v from Subtype.ext he) ▸ ha
  simpa only [sub_sub_sub_cancel_right] using w.sub_mem h₀ (hh y)

end BUFM.Primes.IntegralLevels

end
end


-- Positive.AProlongationRealizingTheSpecifiedPrimeOfAFiniteLayer
section




/-! # A prolongation with prescribed contraction -/
noncomputable section
namespace BUFM.Primes.IntegralLevels
open NumberField IntermediateField Reduction Marked InertialSupport
open scoped Classical
universe u
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w l : RootIdeal K}
    {D : Type u} [Group D] {f : GK K →* D} {g h : GK K}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 240000

omit [NumberField K] in
theorem prolong (E : Layer K) {P : Ideal (𝓞 E)} [P.IsPrime]
    (h : Ideal.under (𝓞 K) P = v.val) :
    ∃ w : RootIdeal K, Above w v ∧ atFinite E w = P := by
  let b := algebraMap (𝓞 E) (𝓞 (AlgebraicClosure K))
  have h₀ : Ideal.comap b ⊥ ≤ P := by
    intro t ht
    have ht' : b t = 0 := Ideal.mem_bot.mp ht
    have hz : t = 0 := (FaithfulSMul.algebraMap_injective _ _) (ht'.trans (map_zero b).symm)
    rw [hz]
    exact Ideal.zero_mem _
  obtain ⟨w,_,hw,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ h₀
  have he' : atFinite E w = P := he
  refine ⟨w,⟨hw,fun x ↦ ?_⟩,he'⟩
  have hx : x ∈ v.val ↔ embed E (algebraMap (𝓞 K) (𝓞 E) x) ∈ w := by
    rw [← h,← he']
    rfl
  rw [hx]
  refine ⟨fun h₁ ↦ ⟨_,h₁,rfl⟩,?_⟩
  rintro ⟨a,ha,ha'⟩
  exact (show a = embed E (algebraMap (𝓞 K) (𝓞 E) x) from Subtype.ext ha') ▸ ha

end BUFM.Primes.IntegralLevels

end
end


-- Positive.InfinitelyManyArithmeticFrobeniusCongruencesInFiniteGaloisExtensions
section



/-! # The infinitude assertion of Chebotarev in finite Galois extensions -/
noncomputable section
namespace BUFM.Primes.IntegralLevels
open NumberField IntermediateField Reduction Marked InertialSupport
open scoped Classical
universe u
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w l : RootIdeal K}
    {D : Type u} [Group D] {f : GK K →* D} {g h : GK K}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 240000

/-- Places admitting a prime of the given finite extension with the
specified arithmetic Frobenius congruence. -/
def primesFor (E : Layer K) [FiniteDimensional K E] (σ : E ≃ₐ[K] E) : Set (Place K) :=
  {v | ∃ P : Ideal (𝓞 E), P.IsPrime ∧ Ideal.under (𝓞 K) P = v.val ∧
    ∀ x : 𝓞 E, (galRestrict (𝓞 K) K E (𝓞 E) σ) x - x ^ norm v ∈ P}

/-- The external Chebotarev assertion concerns only primes and
automorphisms of number fields. -/
def InfiniteFrobenius (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (E : Layer K) [FiniteDimensional K E] [IsGalois K E] (σ : E ≃ₐ[K] E),
    (primesFor E σ).Infinite

theorem lift_congruence {E : Layer K} [FiniteDimensional K E] [IsGalois K E]
    (hd : Detects f E v) (hp : v ∈ primesFor E (AlgEquiv.restrictNormalHom E h)) :
    ∃ z : Frobenius K, z.v = v ∧ f z.φ = f h := by
  obtain ⟨P,hP,hu,he⟩ := hp
  obtain ⟨w,hw,hw'⟩ := prolong E hu
  obtain ⟨g,hg⟩ := frobenius v w hw
  refine ⟨⟨v,w,g,hg⟩,rfl,hd.frobenius hg ?_⟩
  intro y
  rw [down_apply,← map_pow,← map_sub]
  change down E h y - y ^ norm v ∈ atFinite E w
  rw [hw']
  exact he y

end BUFM.Primes.IntegralLevels

end
end


-- Positive.TheFrobeniusImagesOverOnePrimeAreExactlyOneConjugacyClass
section



/-! # The images over one prime and the conjugacy class of one lift -/
noncomputable section
namespace BUFM.Primes.IntegralLevels
open NumberField IntermediateField Reduction Marked InertialSupport
open scoped Classical
universe u
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w l : RootIdeal K}
    {D : Type u} [Group D] {f : GK K →* D} {g h : GK K}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 240000

theorem Detects.conjugacy {E : Layer K} (hd : Detects f E v)
    (hs : Function.Surjective f) (z : Frobenius K) (hz : z.v = v) :
    {u | ∃ y : Frobenius K, y.v = v ∧ f y.φ = u} = {u | IsConj (f z.φ) u} := by
  ext u
  constructor
  · rintro ⟨y,hy,rfl⟩
    have h₁ : IsFrobenius y.w v y.φ := hy ▸ y.frob
    have h₂ : IsFrobenius z.w v z.φ := hz ▸ z.frob
    obtain ⟨s,hs₀⟩ := transitive v _ _ h₁.1 h₂.1
    have hw : (z.moved s⁻¹).w = y.w := by
      change z.w.comap (ringAt (s⁻¹)⁻¹) = _
      rw [inv_inv]
      exact Ideal.ext fun a ↦ hs₀ a
    have hq : IsFrobenius y.w v (z.moved s⁻¹).φ := by
      rw [← hw,← hz]
      exact (z.moved s⁻¹).frob
    have he : f (z.moved s⁻¹).φ = f y.φ := by
      apply hd.coefficients h₁.1
      intro x
      rw [← Ideal.Quotient.eq]
      exact (frob_red hq _).trans (frob_red h₁ _).symm
    apply isConj_iff.mpr
    refine ⟨f s⁻¹,?_⟩
    rw [← map_inv,← map_mul,← map_mul]
    exact he
  · intro h
    obtain ⟨d,hd⟩ := isConj_iff.mp h
    obtain ⟨s,rfl⟩ := hs d
    refine ⟨z.moved s,hz,?_⟩
    change f (s*z.φ*s⁻¹) = u
    rwa [map_mul,map_mul,map_inv]

end BUFM.Primes.IntegralLevels

end
end


-- Positive.ChebotarevWithExclusionsAndAllProlongationsFromInfinitude
section



/-! # Infinitude implies the form of Chebotarev with all prolongations and both exclusions -/
noncomputable section
namespace BUFM.Primes.IntegralLevels
open NumberField IntermediateField Reduction Marked InertialSupport
open scoped Classical
universe u
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w l : RootIdeal K}
    {D : Type u} [Group D] {f : GK K →* D} {g h : GK K}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 240000

theorem InfiniteFrobenius.quotients (C : InfiniteFrobenius K) : Chebotarev K := by
  intro D _ _ f hs hf d S B hS hB
  obtain ⟨h,rfl⟩ := hs d
  obtain ⟨E,T,hE,hG,hT,hd⟩ := extension_for_quotient hf
  have hinf := C E (AlgEquiv.restrictNormalHom E h)
  have hfin := (hS.union (PositiveBG.RationalSet.finite K hB)).union hT
  obtain ⟨v,hv,ha⟩ := Set.not_subset.mp (show ¬ _ ⊆ _ from fun h₀ ↦ hinf (hfin.subset h₀))
  have he := hd v (fun e ↦ ha (.inr e))
  obtain ⟨z,hz,hf'⟩ := lift_congruence he hv
  refine ⟨v,fun b ↦ ha (.inl (.inl b)),fun b ↦ ha (.inl (.inr b)),he.unramified,?_⟩
  rw [← hf']
  exact he.conjugacy hs z hz

end BUFM.Primes.IntegralLevels

end
end


-- Positive.RelationsOnCoordinates
section



/-! # Flatness and extended ideals in coordinates over a ring homomorphism -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 115000


def Relations (f : A →+* B) :=
  ∀ {n : ℕ} (a : Fin n → A) (y : Fin n → B), (∑ i, f (a i) * y i) = 0 →
    ∃ (m : ℕ) (d : Fin n → Fin m → A) (z : Fin m → B),
      (∀ i, y i = ∑ j, f (d i j) * z j) ∧ ∀ j, ∑ i, a i * d i j = 0

theorem relations : Flat f ↔ Relations f := by
  letI := f.toAlgebra
  change Module.Flat A B ↔ _
  rw [Module.Flat.iff_forall_isTrivialRelation]
  simp only [Relations, Module.IsTrivialRelation,Algebra.smul_def,f.algebraMap_toAlgebra]

theorem expanded (a : Fin n → A) :
    x ∈ Ideal.map f (equations a) ↔ ∃ z : Fin n → B, ∑ i, f (a i) * z i = x := by
  rw [equations,Ideal.map_span,← Set.range_comp]
  rw [show Ideal.span (Set.range (f ∘ a)) = Submodule.span B (Set.range (f ∘ a)) from rfl,
    Submodule.mem_span_range_iff_exists_fun]
  simp only [smul_eq_mul,Function.comp_apply,mul_comm]

theorem generator (a : Fin n → A) (i : Fin n) : a i ∈ equations a :=
  Ideal.subset_span ⟨i,rfl⟩

end BUFM.Geometry.FlatCut

end
end


-- Positive.ColonUnderFlatMap
section



/-! # A principal colon ideal commutes with flat extension -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 115000


def colon (I : Ideal A) (s : A) := Submodule.colon I (Ideal.span {s})
theorem mem_colon {t : A} : t ∈ colon I s ↔ t * s ∈ I := Ideal.mem_colon_singleton

theorem le_colon : I ≤ colon I s := fun _ ht ↦ mem_colon.mpr (I.mul_mem_right s ht)

theorem extend_colon (hf : Flat f) (a : Fin n → A)
    (h : x * f s ∈ Ideal.map f (equations a)) :
    x ∈ Ideal.map f (colon (equations a) s) := by
  obtain ⟨z,hz⟩ := (expanded a).mp h
  let b : Fin (n+1) → A := Fin.cons s a
  let y : Fin (n+1) → B := Fin.cons x (fun i ↦ -z i)
  have he : ∑ i, f (b i) * y i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [b,y,Fin.cons_zero,Fin.cons_succ,mul_neg,Finset.sum_neg_distrib,hz,
      mul_comm (f s) x,add_neg_cancel]
  obtain ⟨m,d,u,hd,hb⟩ := relations.mp hf b y he
  have h0 : x = ∑ j, f (d 0 j) * u j := hd 0
  rw [h0]
  apply Ideal.sum_mem
  intro j _
  apply Ideal.mul_mem_right
  apply Ideal.mem_map_of_mem f
  apply mem_colon.mpr
  have ht := hb j
  rw [Fin.sum_univ_succ] at ht
  simp only [b,Fin.cons_zero,Fin.cons_succ] at ht
  rw [mul_comm,eq_neg_of_add_eq_zero_left ht]
  exact (equations a).neg_mem (Ideal.sum_mem _ (fun i _ ↦
    (equations a).mul_mem_right _ (generator a i)))

theorem extend [IsNoetherianRing A] (hf : Flat f) (h : x * f s ∈ Ideal.map f I) :
    x ∈ Ideal.map f (colon I s) := by
  obtain ⟨n,a,rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  exact extend_colon hf a h

end BUFM.Geometry.FlatCut

end
end


-- Positive.NakayamaFlatCut
section



/-! # Removing a generator in the test for a fibrewise nonzerodivisor -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 20000


def RegularMod (I : Ideal B) (x : B) : Prop := colon I x ≤ I

variable [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]

theorem remove (hf : Flat f) (hs : s ∈ closed f)
    (he : colon I s = I) (h : RegularMod (Ideal.map f (I ⊔ Ideal.span {s})) x) :
    RegularMod (Ideal.map f I) x := by
  unfold RegularMod
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (maximalIdeal_le_jacobson (⊥ : Ideal B))
  intro t ht
  have h₁ := mem_colon.mp ht
  have h₂ : t ∈ Ideal.map f (I ⊔ Ideal.span {s}) :=
    h (mem_colon.mpr ((show Ideal.map f I ≤ Ideal.map f (I ⊔ Ideal.span {s}) from Ideal.map_mono le_sup_left) h₁))
  rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton] at h₂
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h₂
  obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hb
  have he' : (d*x) * f s ∈ Ideal.map f I := by
    rw [add_mul] at h₁
    rw [mul_comm (d*x),← mul_assoc]
    simpa only [add_sub_cancel_left] using
      (Ideal.map f I).sub_mem h₁ ((Ideal.map f I).mul_mem_right x ha)
  have hd := extend hf he'
  rw [he] at hd
  have h₃ : d ∈ colon (Ideal.map f I) x := mem_colon.mpr hd
  exact Submodule.mem_sup.mpr ⟨a,ha,f s * d,Submodule.smul_mem_smul (show f s ∈ maximalIdeal B from hs) h₃,rfl⟩

end BUFM.Geometry.FlatCut

end
end


-- Positive.ColonContraction
section


/-! # Multiplication carries the extended colon ideal into the original extended ideal -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 115000


theorem contract (h : x ∈ Ideal.map f (colon I s)) : f s * x ∈ Ideal.map f I := by
  have ht : Ideal.map f (colon I s) ≤ colon (Ideal.map f I) (f s) := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    apply mem_colon.mpr
    rw [← map_mul]
    exact Ideal.mem_map_of_mem f (mem_colon.mp ht)
  rw [mul_comm]
  exact mem_colon.mp (ht h)

end BUFM.Geometry.FlatCut

end
end


-- Positive.RegularOnQuotients
section


/-! # Injectivity over every base quotient by Noetherian induction -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 25000


variable [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]

theorem all_ideals (hf : Flat f) (h : RegularMod (Ideal.map f (closed f)) x) (I : Ideal A) :
    RegularMod (Ideal.map f I) x := by
  classical
  induction I using (IsNoetherian.wf (inferInstance : IsNoetherian A A)).induction with
  | h I ih =>
    by_cases hi : Ideal.map f I = ⊤
    · rw [hi]
      exact le_top
    have hx : I ≤ closed f := Ideal.map_le_iff_le_comap.mp (le_maximalIdeal hi)
    rcases hx.eq_or_lt with he | hlt
    · rw [he]; exact h
    obtain ⟨s,hs,hs'⟩ := SetLike.exists_of_lt hlt
    have hc : I ⊔ Ideal.span {s} > I :=
      left_lt_sup.mpr (fun h ↦ hs' ((Ideal.span_singleton_le_iff_mem I).mp h))
    rcases (le_colon (I:=I) (s:=s)).eq_or_lt with hq | hq
    · exact remove hf hs hq.symm (ih _ hc)
    have hh := ih _ hq
    intro y hy
    have ht := mem_colon.mp hy
    have ha := ih _ hc (mem_colon.mpr
      ((show Ideal.map f I ≤ Ideal.map f (I ⊔ Ideal.span {s}) from Ideal.map_mono le_sup_left) ht))
    rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton] at ha
    obtain ⟨a,ha₀,b,hb,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hb
    have hz : d * x * f s ∈ Ideal.map f I := by
      rw [mul_comm (d*x),← mul_assoc]
      rw [add_mul] at ht
      simpa only [add_sub_cancel_left] using
        (Ideal.map f I).sub_mem ht ((Ideal.map f I).mul_mem_right x ha₀)
    have hd := hh (mem_colon.mpr (extend hf hz))
    apply (Ideal.map f I).add_mem ha₀
    exact contract hd

end BUFM.Geometry.FlatCut

end
end


-- Positive.CorrectRelation
section


/-! # Subtracting a multiple of the equation to lift a relation exactly -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 115000


variable [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    {q : B →+* D}

theorem lift_relation (hf : Flat f) (hx : RegularMod (Ideal.map f (closed f)) x)
    (hq : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {x})
    (a : Fin n → A) (d : Fin n → D) (hd : ∑ i, q (f (a i)) * d i = 0) :
    ∃ y : Fin n → B, (∀ i, q (y i) = d i) ∧ ∑ i, f (a i) * y i = 0 := by
  choose y hy using fun i ↦ hq (d i)
  have he : ∑ i, f (a i) * y i ∈ RingHom.ker q := by
    rw [RingHom.mem_ker,map_sum]
    simpa only [map_mul,hy] using hd
  rw [hk,Ideal.mem_span_singleton] at he
  obtain ⟨t,ht⟩ := he
  have h₁ : t * x ∈ Ideal.map f (equations a) := by
    rw [mul_comm,← ht]
    exact (expanded a).mpr ⟨y,rfl⟩
  have h₂ := all_ideals hf hx (equations a) (mem_colon.mpr h₁)
  obtain ⟨z,hz⟩ := (expanded a).mp h₂
  refine ⟨fun i ↦ y i - x * z i,?_,?_⟩
  · have h₀ : q x = 0 := by
      rw [← RingHom.mem_ker,hk,Ideal.mem_span_singleton]
    intro i
    rw [map_sub,map_mul,h₀,zero_mul,sub_zero,hy]
  · simp only [mul_sub,Finset.sum_sub_distrib,ht,← hz,Finset.mul_sum,mul_left_comm x]
    exact sub_self _

end BUFM.Geometry.FlatCut

end
end


-- Positive.OneFlatCut
section


/-! # Flatness after quotient by a fibrewise nonzerodivisor -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 115000


variable [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    {q : B →+* D}

theorem single (hf : Flat f) (hx : RegularMod (Ideal.map f (closed f)) x)
    (hq : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {x}) :
    Flat (q.comp f) := by
  rw [relations]
  intro n a d hd
  obtain ⟨y,hy,he⟩ := lift_relation hf hx hq hk a d hd
  obtain ⟨m,b,z,h₁,h₂⟩ := relations.mp hf a y he
  refine ⟨m,b,q ∘ z,fun i ↦ ?_,h₂⟩
  rw [← hy i,h₁,map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_mul q _ _

theorem regular (hf : Flat f) (hx : RegularMod (Ideal.map f (closed f)) x) :
    RegularMod ⊥ x := by
  simpa only [Ideal.map_bot] using all_ideals hf hx ⊥

end BUFM.Geometry.FlatCut

end
end


-- Positive.CutThroughQuotient
section


/-! # Single equations through a quotient and the changed closed fibre -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 115000


variable {q : B →+* D} {U : Ideal B}

theorem regular_quotient (hq : Function.Surjective q) :
    RegularMod (Ideal.map q U) (q x) ↔ RegularMod (U ⊔ RingHom.ker q) x := by
  have he : Ideal.comap q (Ideal.map q U) = U ⊔ RingHom.ker q :=
    Ideal.comap_map_of_surjective q hq U
  rw [← he]
  constructor
  · intro h a ha
    have ha' : q (a*x) ∈ Ideal.map q U := mem_colon.mp ha
    rw [map_mul] at ha'
    exact h (mem_colon.mpr ha')
  · intro h a ha
    obtain ⟨b,rfl⟩ := hq a
    have hb : q (b*x) ∈ Ideal.map q U := by rw [map_mul];exact mem_colon.mp ha
    exact h (mem_colon.mpr hb)

theorem closed_eq [IsLocalRing B] [IsLocalRing D] (f : A →+* B) (hq : Function.Surjective q) :
    closed (q.comp f) = closed f := by
  have he := eq_maximalIdeal
    (Ideal.comap_isMaximal_of_surjective q hq (K:=maximalIdeal D))
  rw [closed,← Ideal.comap_comap,he]

theorem factor_kernel (U : Ideal B) (x : B) {V : Ideal B}
    (h : U ≤ V) (he : V = U ⊔ Ideal.span {x}) :
    RingHom.ker (Ideal.Quotient.factor h) = Ideal.span {Ideal.Quotient.mk U x} := by
  let q := Ideal.Quotient.mk U
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hm : Ideal.span {q x} = Ideal.map q (Ideal.span {x}) := by
    rw [Ideal.map_span,Set.image_singleton]
  rw [hm]
  ext z
  obtain ⟨a,rfl⟩ := hq z
  have e : Ideal.comap q (Ideal.map q (Ideal.span {x})) = Ideal.span {x} ⊔ RingHom.ker q :=
    Ideal.comap_map_of_surjective q hq _
  change Ideal.Quotient.factor h (Ideal.Quotient.mk U a) = 0 ↔
    a ∈ Ideal.comap q (Ideal.map q (Ideal.span {x}))
  rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem,e,show RingHom.ker q = U from Ideal.mk_ker,
    he,sup_comm]

end BUFM.Geometry.FlatCut

end
end


-- Positive.RegularFlatStep
section



/-! # Flatness and regularity in the next intermediate quotient -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 115000


theorem flat_zero (hf : Flat f) : quotFlat f ⊥ := by
  let q := Ideal.Quotient.mk (⊥ : Ideal B)
  unfold quotFlat
  rw [relations]
  intro n a z hz
  choose y hy using fun i ↦ (show Function.Surjective q from Ideal.Quotient.mk_surjective) (z i)
  have he : ∑ i, f (a i) * y i = 0 := by
    change ∑ i, f (a i) * y i ∈ (⊥ : Ideal B)
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sum]
    simp only [map_mul,show Ideal.Quotient.mk (⊥ : Ideal B) = q from rfl,hy]
    exact hz
  obtain ⟨m,b,w,hb,hw⟩ := relations.mp hf a y he
  refine ⟨m,b,q ∘ w,fun i ↦ ?_,hw⟩
  rw [← hy i,hb,map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_mul q _ _

variable [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing B]

theorem step {U V : Ideal B} (hu : U ≠ ⊤) (hv : V = U ⊔ Ideal.span {x})
    (hf : quotFlat f U) (hx : RegularMod (U ⊔ Ideal.map f (closed f)) x) :
    RegularMod U x ∧ quotFlat f V := by
  haveI := Ideal.Quotient.nontrivial hu
  let q := Ideal.Quotient.mk U
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  haveI := IsLocalRing.of_surjective' q hq
  have h : RegularMod (Ideal.map (q.comp f) (closed (q.comp f))) (q x) := by
    rw [closed_eq f hq,← Ideal.map_map,regular_quotient hq,show RingHom.ker q = U from Ideal.mk_ker,
      sup_comm]
    exact hx
  constructor
  · have ht := regular hf h
    rw [← Ideal.map_bot (f:=q),regular_quotient hq,show RingHom.ker q = U from Ideal.mk_ker,
      bot_sup_eq] at ht
    exact ht
  · have hi : U ≤ V := by rw [hv]; exact le_sup_left
    exact single (f:=q.comp f) (q:=Ideal.Quotient.factor hi) hf h (Ideal.Quotient.factor_surjective hi) (factor_kernel U x hi hv)

end BUFM.Geometry.FlatCut

end
end
