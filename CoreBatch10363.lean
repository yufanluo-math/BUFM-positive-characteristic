import CoreBatch10359
import CoreBatch10322
import CoreBatch10344
import CoreBatch00349
import CoreBatch00749
import CoreBatch00352


-- Positive.RealInsideCyclotomic
section



/-! # The subring fixed by complex conjugation -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder
variable {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)
def full (m : ℕ) (ω : K) : Subring K :=
  Subring.closure {ω,(2*(m:K))⁻¹}

include hω in
theorem le_full : coeff m ω ≤ full m ω := by
  apply Subring.closure_le.mpr
  have h : ω ∈ full m ω := Subring.subset_closure (Set.mem_insert _ _)
  rintro x (rfl|hx)
  · rw [← previous_power hω.pow_eq_one]
    exact (full m ω).add_mem h ((full m ω).pow_mem h _)
  exact Subring.subset_closure (Set.mem_insert_of_mem _ hx)

include hω in
theorem conjugate (j : K →+* ℂ) :
    starRingEnd ℂ (j ω) = (j ω)⁻¹ :=
  (Complex.inv_eq_conj ((hω.map_of_injective j.injective).norm'_eq_one (NeZero.ne _))).symm

def real (m : ℕ) (ω : K) (j : K →+* ℂ) : Subring K :=
  full m ω ⊓ ((starRingEnd ℂ).comp j).eqLocus j

include hω in
theorem le_real (j : K →+* ℂ) : coeff m ω ≤ real m ω j := by
  refine le_inf (le_full hω) (Subring.closure_le.mpr ?_)
  rintro x (rfl|hx)
  · change starRingEnd ℂ (j (ω + ω⁻¹)) = j (ω + ω⁻¹)
    rw [map_add,map_add,map_inv₀,map_inv₀,conjugate hω,inv_inv,add_comm]
  rw [Set.mem_singleton_iff] at hx
  subst x
  change starRingEnd ℂ (j (2*(m:K))⁻¹) = j (2*(m:K))⁻¹
  simp only [map_inv₀,map_mul,map_ofNat,map_natCast]
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.GeneratorsOfTheCyclotomicOrder
section


/-! # Endomorphisms after reduction of the localized cyclotomic order -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 375000
variable {m p : ℕ} [NeZero m] {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)

variable [CharZero K]

def rootInOrder (m : ℕ) (ω : K) : full m ω :=
  ⟨ω,Subring.subset_closure (Set.mem_insert _ _)⟩

def denominatorInOrder (m : ℕ) (ω : K) : full m ω :=
  ⟨(2*(m:K))⁻¹,Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

theorem denominator_law :
    denominatorInOrder m ω * (2 * (m : full m ω)) = 1 := by
  apply Subtype.ext
  change (2 * (m:K))⁻¹ * (full m ω).subtype (2 * (m : full m ω)) = _
  rw [map_mul,map_ofNat,map_natCast,inv_mul_cancel₀]
  · rfl
  exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m))

theorem maps_on_order {S : Type u} [CommRing S] (a b : full m ω →+* S)
    (h : a (rootInOrder m ω) = b (rootInOrder m ω)) : a = b := by
  have hd (g : full m ω →+* S) : g (denominatorInOrder m ω) * (2 * (m:S)) = 1 := by
    have e := congrArg g (denominator_law (ω:=ω) (m:=m))
    rwa [map_mul,map_mul,map_ofNat,map_natCast,map_one] at e
  have he : a (denominatorInOrder m ω) = b (denominatorInOrder m ω) :=
    left_inv_eq_right_inv (hd a) ((mul_comm _ _).trans (hd b))
  have hi : full m ω ≤ (a.eqLocus b).map (full m ω).subtype := by
    apply Subring.closure_le.mpr
    rintro x (h₁|hx)
    · exact ⟨rootInOrder m ω,h,h₁.symm⟩
    rw [Set.mem_singleton_iff] at hx
    exact ⟨denominatorInOrder m ω,he,hx.symm⟩
  apply RingHom.ext
  intro x
  obtain ⟨y,hy,ey⟩ := hi x.property
  exact (show y = x from Subtype.ext ey) ▸ (show a y = b y from hy)

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder

end
end


-- Positive.QuadraticOverTheRealOrder
section


/-! # Quadratic expression for an arbitrary element of the cyclotomic order -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder
variable {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)
include hω in
theorem quadratic {x : K} (hx : x ∈ full m ω) :
    ∃ a ∈ coeff m ω, ∃ b ∈ coeff m ω, x = a + b * ω := by
  let R := coeff m ω
  have z : (0 : K) ∈ R := R.zero_mem
  have o : (1 : K) ∈ R := R.one_mem
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl|hx
    · exact ⟨0,z,1,o,by rw [one_mul,zero_add]⟩
    rw [Set.mem_singleton_iff] at hx
    exact ⟨_,denominator_mem,0,z,by rw [zero_mul,add_zero,hx]⟩
  | zero => exact ⟨0,z,0,z,by simp⟩
  | one => exact ⟨1,o,0,z,by simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,ha,b,hb',rfl⟩ := ha
    obtain ⟨c,hc,d,hd,rfl⟩ := hb
    exact ⟨_,R.add_mem ha hc,_,R.add_mem hb' hd,by ring⟩
  | neg _ _ ha =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ha
    exact ⟨_,R.neg_mem ha,_,R.neg_mem hb,by ring⟩
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨a,ha,b,hb,rfl⟩ := h₁
    obtain ⟨c,hc,d,hd,rfl⟩ := h₂
    refine ⟨_,R.sub_mem (R.mul_mem ha hc) (R.mul_mem hb hd),_,
      R.add_mem (R.add_mem (R.mul_mem ha hd) (R.mul_mem hb hc))
        (R.mul_mem (R.mul_mem hb hd) generator),?_⟩
    have hn := hω.ne_zero (NeZero.ne m)
    field_simp
    ring
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.ConjugationFixedOrder
section


/-! # The localized real order in the complex conjugation convention -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder
variable {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)
omit [NeZero m] in
theorem star_eq {j : K →+* ℂ} {x : K} (h : x ∈ real m ω j) :
    starRingEnd ℂ (j x) = j x := h.2

include hω in
theorem twice {j : K →+* ℂ} {x : K} (hx : x ∈ real m ω j) :
    x + x ∈ coeff m ω := by
  obtain ⟨a,ha,b,hb,h⟩ := quadratic hω hx.1
  have hg : x + x = a + a + b * (ω + ω⁻¹) := by
    apply j.injective
    rw [map_add,← star_eq hx]
    conv_lhs => rhs; rw [star_eq hx]
    rw [h]
    simp only [map_add,map_mul,map_inv₀,star_eq (le_real hω j ha),
      star_eq (le_real hω j hb),conjugate hω j]
    ring
  exact hg.symm ▸ (coeff m ω).add_mem ((coeff m ω).add_mem ha ha)
    ((coeff m ω).mul_mem hb generator)

include hω in
theorem fixed [CharZero K] (j : K →+* ℂ) : coeff m ω = real m ω j := by
  refine le_antisymm (le_real hω j) (fun x hx ↦ ?_)
  have h : (x+x) * ((m:K)*(2*(m:K))⁻¹) = x := by
    have hn : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    field_simp
    ring
  rw [← h]
  exact (coeff m ω).mul_mem (twice hω hx) ((coeff m ω).mul_mem (natCast_mem _ m) denominator_mem)
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.PeriodicFrobeniusOnTheOrder
section


/-! # Periodic Frobenius away from the conductor on the full cyclotomic order -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 375000
variable {m p : ℕ} [NeZero m] {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)

variable [CharZero K] [Fact p.Prime]

omit [CharZero K] in
include hω in
theorem fixes_root (hc : ¬ p ∣ m) :
    rootInOrder m ω ^ (p^m.totient) = rootInOrder m ω := by
  have hp : p.Prime := Fact.out
  have hq : 1 < p^m.totient :=
    Nat.one_lt_pow (Nat.totient_pos.mpr (NeZero.pos m)).ne' hp.one_lt
  have hd : m ∣ p^m.totient - 1 :=
    (Nat.modEq_iff_dvd' hq.le).mp (Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hc)).symm
  apply Subtype.ext
  change (full m ω).subtype (rootInOrder m ω ^ (p^m.totient)) = ω
  rw [map_pow,show (full m ω).subtype (rootInOrder m ω) = ω from rfl]
  exact (congrArg (ω ^ ·) (Nat.sub_add_cancel hq.le).symm).trans
    (by rw [pow_succ,(hω.pow_eq_one_iff_dvd _).mpr hd,one_mul])

include hω in
theorem periodic_full (hc : ¬ p ∣ m) (x : full m ω) :
    (p : full m ω) ∣ x^(p^m.totient) - x := by
  by_cases hu : IsUnit (p : full m ω)
  · exact hu.dvd
  let I := Ideal.span {(p : full m ω)}
  let k := (full m ω) ⧸ I
  letI : CommRing k := inferInstanceAs (CommRing ((full m ω) ⧸ I))
  haveI : CharP k p := CharP.quotient _ p hu
  let a : full m ω →+* k := Ideal.Quotient.mk I
  have he : (iterateFrobenius k p m.totient).comp a = a := by
    apply maps_on_order
    rw [RingHom.comp_apply,iterateFrobenius_def,← map_pow,fixes_root hω hc]
  have ht := DFunLike.congr_fun he x
  rw [RingHom.comp_apply,iterateFrobenius_def,← map_pow] at ht
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ht)

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder

end
end


-- Positive.PeriodicFrobeniusOnTheRealOrder
section



/-! # Descent of the Frobenius congruence to the real coefficient ring -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 375000
variable {m p : ℕ} [NeZero m] {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)

variable [CharZero K] [Fact p.Prime] (j : K →+* ℂ)

include hω j in
theorem quotient_is_real {x : K} (hx : x ∈ coeff m ω) {y : K} (hy : y ∈ full m ω)
    (h : x = (p:K) * y) : y ∈ coeff m ω := by
  rw [fixed hω j]
  refine ⟨hy,?_⟩
  change starRingEnd ℂ (j y) = j y
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p:ℂ) ≠ 0)
  have e := star_eq (le_real hω j hx)
  rwa [h,map_mul,map_natCast,map_mul,map_natCast] at e

include hω j in
theorem periodic_real (hc : ¬ p ∣ m) (x : coeff m ω) :
    (p : coeff m ω) ∣ x^(p^m.totient) - x := by
  let i := Subring.inclusion (le_full hω)
  obtain ⟨y,hy⟩ := periodic_full hω hc (i x)
  let a := x^(p^m.totient) - x
  have e : a.val = (p:K) * y.val := by
    change (full m ω).subtype (i (x^(p^m.totient) - x)) = _
    rw [map_sub,map_pow,hy,map_mul,map_natCast]
    rfl
  have hm := quotient_is_real hω j a.property y.property e
  refine ⟨⟨_,hm⟩,Subtype.ext ?_⟩
  change a.val = (coeff m ω).subtype (p * (⟨y.val,hm⟩ : coeff m ω))
  rw [map_mul,map_natCast]
  exact e

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder

end
end


-- Positive.IntegralRankFromBetti
section



/-! # Rank of the integral summand at either prime from Betti multiplicity -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
variable {K : Type u} [Field K] {ω : AlgebraicClosure K} {V : Curves.Valuation.{u} p}
    {u : (world V)ˣ} [CharZero V.D] {n : ℕ} {C : Betti m K}

open Control.Adeles.Pieces Dwork.DualPair.Integral
namespace Betti

variable {ι : Type u} [Fintype ι] [CharZero K]
    {hω : IsPrimitiveRoot ω m} (j : AlgebraicClosure K →+* world V)
    (h : C.multiplicity hω (Fintype.card ι)) (dim : Fintype.card ι + 2 < m)

include dim h in
theorem rank (P : Matrix C.W C.W V.D)
    (eqn : (toWorld V).mapMatrix P =
      (C.stalk (world V)).projector hω (chosenAt j hω) (Fintype.card ι)) :
    finrank V.D (LinearMap.range P.toLin') = Fintype.card ι := by
  let d := finrank V.D (LinearMap.range P.toLin')
  have hi := C.is_idempotent (hu:=primitiveAt j hω) dim P eqn
  obtain ⟨F⟩ := frame_of_rank (ι:=ULift.{u} (Fin d)) hi
    (by rw [Fintype.card_ulift,Fintype.card_fin])
  have hd : P.trace = (d : V.D) := by
    rw [← F.ul,Matrix.trace_mul_comm,F.lu,trace_one,Fintype.card_ulift,Fintype.card_fin]
  have he := traceAt j hω h dim
  rw [← eqn,Bundle.map_trace,hd,map_natCast] at he
  exact Nat.cast_injective he

def imageAt (h : C.multiplicity hω (Fintype.card ι)) (dim : Fintype.card ι + 2 < m)
    (hp : 2 < p) (hc : ¬ p ∣ m) (hr : RootTrace m (ResidueField V.D)) :
    Projected C V hω (primitiveAt j hω) ι :=
  let e := C.integral_projector hω (primitiveAt j hω) hp hc hr (Fintype.card ι)
  ⟨dim,Classical.choose e,Classical.choose_spec e,rank j h dim _ (Classical.choose_spec e)⟩

end Betti
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.RealPencilFromBettiDimension
section



/-! # Real pencil inputs with the character dimension on the Betti fibre -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

inductive SizedSystems (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) (p ℓ m : ℕ) [NeZero m] [Fact p.Prime] [Fact ℓ.Prime]
    (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (hp : 2 < p) (hl : 2 < ℓ) (hc : ¬ p ∣ m) (ha : m ∣ ℓ-1)
    (dim : Fintype.card ι + 2 < m) : Prop
  | sheaves (V : Curves.Valuation.{u} p) (W : Curves.Valuation.{u} ℓ)
    [CharZero V.D] [CharZero W.D] (hV : RootTrace m (ResidueField V.D))
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (π : Γ →* GK K) (hπ : Continuous π)
    (Z : LinePaths π m) (hZ : Z.Classifies)
    (C : Betti m K) (G : Loops C π) (T : Etale C π V) (T' : Etale C π W)
    (c : G.realizes T) (c' : G.realizes T')
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (j : AlgebraicClosure K →+* world V) (j' : AlgebraicClosure K →+* world W)
    (μ : C.multiplicity hω (Fintype.card ι))
    (s : BettiSurjective C.Q
      (both (Betti.imageAt j μ dim hp hc hV).reduced
        (Betti.imageAt j' μ dim hl (split_ne ha) (split_trace _ ha)).reduced) G.r)
    (h₁ : T.specialize Z hω) (h₂ : T'.specialize Z hω)
    (hlocal : ((Betti.imageAt j' μ dim hl (split_ne ha) (split_trace _ ha)).original T' ht).placeLaws Z B A)

def SizedFamilies (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) : Prop :=
  ∀ {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ (hp : 2 < p) (hl : 2 < ℓ), p ≠ ℓ → 2 < m → ∀ (hc : ¬ p ∣ m) (ha : m ∣ ℓ-1),
    0 < Fintype.card ι → Even (Fintype.card ι) → RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m),
      SizedSystems B A p ℓ m K ι ht hp hl hc ha dim

theorem SizedFamilies.integral (e : SizedFamilies B A) : IntegralFamilies B A := by
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hn hq ha hi he hr hz
  have dim : Fintype.card ι + 2 < m := by
    obtain ⟨a,ea⟩ := im.out.odd_of_ne_two (by omega)
    obtain ⟨b,eb⟩ := he
    omega
  cases e hp hl hd hm hq ha hi he hr hz dim with
  | sheaves V W hV π hπ Z hZ C G T T' c c' hω j j' μ s h₁ h₂ hlocal =>
    exact .sheaves V W hV π hπ Z hZ C G T T' c c' hω
      (Betti.primitiveAt j hω) (Betti.primitiveAt j' hω)
      (Betti.imageAt j μ dim hp hq hV) (Betti.imageAt j' μ dim hl (split_ne ha) (split_trace _ ha))
      s h₁ h₂ hlocal

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.MinimalFieldOfARealTrace
section



/-! # Minimal finite field of definition of a cyclotomic trace -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 375000
variable {m p : ℕ} [NeZero m] {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)

def TraceField (m p : ℕ) (k : Type u) [Field k] : Prop :=
  RootTrace m k ∧ ∀ (F : Type u) [Field F] [Finite F] [CharP F p],
    RootTrace m F → Nat.card k ≤ Nat.card F

variable [Fact p.Prime]

omit [NeZero m] [Fact p.Prime] in
theorem trace_at_size (k : Type u) [Field k] [Finite k]
    (he : Nat.card k = p^m.totient) (hq : 1 < p^m.totient)
    (hd : m ∣ p^m.totient-1) : RootTrace m k := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=kˣ)
  rw [Nat.card_units,he] at ha
  obtain ⟨d,hd⟩ := hd
  have hu : IsPrimitiveRoot a (p^m.totient-1) := ha ▸ IsPrimitiveRoot.orderOf a
  have hz : IsPrimitiveRoot (a^d).val m :=
    IsPrimitiveRoot.coe_units_iff.mpr (hu.pow (Nat.sub_pos_of_lt hq) (hd.trans (mul_comm m d)))
  exact ⟨_,hz.map_of_injective
    (algebraMap k (AlgebraicClosure k)).injective,(a^d).val + (a^d).val⁻¹,by rw [map_add,map_inv₀]⟩

theorem trace_candidate (h : ¬ p ∣ m) :
    ∃ (k : Type u) (_ : Field k), Finite k ∧ CharP k p ∧ RootTrace m k := by
  let k := ULift.{u} (GaloisField p m.totient)
  have ht := (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  have hp : p.Prime := Fact.out
  have hq := Nat.one_lt_pow ht hp.one_lt
  have he : Nat.card k = p^m.totient :=
    (Nat.card_ulift _).trans (GaloisField.card p _ ht)
  haveI : Finite k := Nat.finite_of_card_ne_zero (by rw [he]; exact pow_ne_zero _ hp.ne_zero)
  have hd := (Nat.modEq_iff_dvd' hq.le).mp (Nat.ModEq.pow_totient
    (hp.coprime_iff_not_dvd.mpr h)).symm
  exact ⟨k,inferInstance,inferInstance,inferInstance,trace_at_size k he hq hd⟩

theorem minimal_field (h : ¬ p ∣ m) :
    ∃ (k : Type u) (_ : Field k), Finite k ∧ CharP k p ∧ TraceField m p k := by
  let T (n : ℕ) := ∃ (k : Type u) (_ : Field k),
    Finite k ∧ CharP k p ∧ RootTrace m k ∧ Nat.card k = n
  have hT : ∃ n, T n := by
    obtain ⟨k,hk,hf,hc,ht⟩ := trace_candidate.{u} h
    exact ⟨_,k,hk,hf,hc,ht,rfl⟩
  obtain ⟨k,hk,hf,hc,ht,he⟩ := Nat.find_spec hT
  refine ⟨k,hk,hf,hc,ht,?_⟩
  intro F i j r hF
  rw [he]
  exact Nat.find_min' hT ⟨F,i,j,r,hF,rfl⟩

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder

end
end


-- Positive.GenerationByTheReducedTrace
section



/-! # The reduced trace generates the minimal residue field -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 375000
variable {m p : ℕ} [NeZero m] {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] {E : Type u} [Field E] [Algebra R E]

theorem trace_in_subfield {k : Type u} [Field k] (i : k →+* ResidueField R)
    {x : E} {a : R} (hx : IsPrimitiveRoot x m) (ha : algebraMap R E a = x + x⁻¹)
    (hm : (m : ResidueField R) ≠ 0) {b : k} (hb : i b = residue R a) :
    RootTrace m k := by
  let B := integralClosure R E
  letI : IsLocalRing B := PlaceRing.DirectArtin.AlgebraicUnits.integral_local R B
  letI := local_integral R B
  let f := ResidueField.map (algebraMap R B)
  let z : B := ⟨x,IsIntegral.of_pow (NeZero.pos m) (by rw [hx.pow_eq_one];exact isIntegral_one)⟩
  have hz : IsPrimitiveRoot z m :=
    IsPrimitiveRoot.of_map_of_injective (f:=B.val) hx Subtype.val_injective
  have hu := reduce_primitive (residue B) (by
    rw [← map_natCast f];exact (map_ne_zero f).mpr hm) hz
  have h₀ : (m:k) ≠ 0 := by rw [← map_natCast i] at hm; exact (map_ne_zero i).mp hm
  refine descend_trace (f.comp i) (a:=b) hu ?_ (NeZero.pos m) h₀
  have ht : algebraMap R B a = z + z^(m-1) := by
    apply Subtype.ext
    change B.val (algebraMap R B a) = B.val (z + z^(m-1))
    rw [B.val.commutes,map_add,map_pow]
    change algebraMap R E a = x + x^(m-1)
    rwa [previous_power hx.pow_eq_one]
  rw [RingHom.comp_apply,hb,ResidueField.map_residue,ht,map_add,map_pow,previous_power hu.pow_eq_one]

theorem generates [Finite (ResidueField R)] [CharP (ResidueField R) p]
    {S : Type u} [CommRing S] (f : S →+* ResidueField R)
    (h : TraceField m p (ResidueField R)) {x : E} {a : R}
    (hx : IsPrimitiveRoot x m) (ha : algebraMap R E a = x + x⁻¹)
    (hm : (m : ResidueField R) ≠ 0) (hb : residue R a ∈ f.range) :
    Function.Surjective f := by
  letI := Fintype.ofFinite (ResidueField R)
  letI : Field f.range := (Finite.isField_of_domain f.range).toField
  letI := Fintype.ofFinite f.range
  haveI : CharP f.range p := ⟨fun n ↦ by
    rw [← map_eq_zero_iff f.range.subtype Subtype.val_injective,map_natCast,
      CharP.cast_eq_zero_iff _ p]⟩
  have ht := trace_in_subfield f.range.subtype hx ha hm (b:=⟨_,hb⟩) rfl
  have hn := le_antisymm (Nat.card_le_card_of_injective f.range.subtype Subtype.val_injective)
    (h.2 _ ht)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hn
  have he := ((Fintype.bijective_iff_injective_and_card f.range.subtype).mpr
    ⟨Subtype.val_injective,hn⟩).2
  exact he.comp f.rangeRestrict_surjective

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder

end
end


-- Positive.IntegralMapOfTheRealOrder
section




/-! # Factoring the cyclotomic coefficient homomorphism through integral elements -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 375000
variable {m p : ℕ} [NeZero m] {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)

variable {V : Curves.Valuation.{u} p} [CharZero V.D] (j : K →+* world V)

include hω in
theorem integral_at (hp : 2 < p) (hc : ¬ p ∣ m) (h : RootTrace m (ResidueField V.D)) :
    coeff m ω ≤ ((toWorld V).range).comap j := by
  have hn : (m:ResidueField V.D) ≠ 0 := by
    rwa [Ne,CharP.cast_eq_zero_iff _ p]
  apply Subring.closure_le.mpr
  rintro x (hx|hx)
  · subst x
    have ht : (j ω)^m = 1 := by rw [← map_pow,hω.pow_eq_one,map_one]
    obtain ⟨b,hb⟩ := real_integral h hn ht
    exact ⟨b,by rw [map_add,map_inv₀];exact hb⟩
  rw [Set.mem_singleton_iff] at hx
  have h₂ : IsUnit (2 : V.D) := by
    have he : IsUnit ((2:ℕ) : V.D) := by
      rw [← residue_ne_zero_iff_isUnit,map_natCast,Ne,CharP.cast_eq_zero_iff _ p]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hp
    exact_mod_cast he
  have hu : IsUnit (2 * (m:V.D)) :=
    h₂.mul (by rw [← residue_ne_zero_iff_isUnit,map_natCast];exact hn)
  refine ⟨(hu.unit⁻¹).val,?_⟩
  change toWorld V _ = j x
  rw [hx,map_inv₀,map_mul,map_ofNat,map_natCast]
  apply eq_inv_of_mul_eq_one_left
  have ht := congrArg (toWorld V) hu.val_inv_mul
  rwa [map_mul,map_mul,map_ofNat,map_natCast,map_one] at ht

include hω in
theorem to_local (hp : 2 < p) (hc : ¬ p ∣ m) (h : RootTrace m (ResidueField V.D)) :
    ∃ f : coeff m ω →+* V.D, ∀ x, toWorld V (f x) = j x.val := by
  have hi := Etale.faithful V
  choose a ha using fun x : coeff m ω ↦ RingHom.mem_range.mp
    (show j x.val ∈ (toWorld V).range from integral_at hω j hp hc h x.property)
  let g := j.comp (coeff m ω).subtype
  have he (x) : toWorld V (a x) = g x := ha x
  exact ⟨{toFun := a
          map_zero' := hi (by rw [he,map_zero,map_zero])
          map_one' := hi (by rw [he,map_one,map_one])
          map_mul' := fun x y ↦ hi (by rw [he,map_mul,map_mul,he,he])
          map_add' := fun x y ↦ hi (by rw [he,map_add,map_add,he,he])},ha⟩

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder

end
end


-- Positive.WittRingForTheRealProjector
section



/-! # Unramified coefficients of minimal residue degree for the real projector -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 375000
variable {m p : ℕ} [NeZero m] {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)

omit [NeZero m] in
theorem trace_mapped {k F : Type u} [Field k] [Field F] (i : k →+* F)
    (h : RootTrace m k) : RootTrace m F := by
  letI := ((algebraMap F (AlgebraicClosure F)).comp i).toAlgebra
  let a : AlgebraicClosure k →ₐ[k] AlgebraicClosure F := IsAlgClosed.lift
  obtain ⟨z,hz,t,ht⟩ := h
  refine ⟨a z,hz.map_of_injective a.injective,i t,?_⟩
  change algebraMap k (AlgebraicClosure F) t = _
  rw [← a.commutes,ht,map_add,map_inv₀]

variable [Fact p.Prime]
theorem witt_minimal (hc : ¬ p ∣ m) :
    ∃ V : Curves.Valuation.{u} p, CharZero V.D ∧
      maximalIdeal V.D = Ideal.span {(p:V.D)} ∧ TraceField m p (ResidueField V.D) := by
  obtain ⟨k,hk,hf,hi,ht⟩ := minimal_field.{u} hc
  obtain ⟨V,hV,i,⟨e⟩⟩ := CharacterPair.witt_residue p k
  have he := (WittVector.irreducible (k:=k) p).map e.symm
  rw [map_natCast] at he
  refine ⟨V,hV,he.maximalIdeal_eq,trace_mapped i.toRingHom ht.1,?_⟩
  intro F _ _ _ hm
  rw [← Nat.card_congr i.toEquiv]
  exact ht.2 F hm

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder

end
end


-- Positive.RealCyclotomicPlace
section


/-! # The trace condition from a place of the real coefficient ring -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder
variable {K : Type u} [Field K] {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
open Dwork.DualPair.Integral
variable {V : Curves.Valuation.{u} p} {j : AlgebraicClosure K →+* world V}

/-- A completion at a maximal ideal with an extension of its coefficient
embedding to the algebraic closure of the field of definition. -/
structure Place (m : ℕ) (ω : AlgebraicClosure K) {V : Curves.Valuation.{u} p}
    (j : AlgebraicClosure K →+* world V) extends AtIdeal (coeff m ω) V.D where
  commutes : ∀ x : coeff m ω, toWorld V (toAtIdeal.of x) = j x.val

include hω in
theorem Place.trace (Z : Place (V:=V) m ω j) (hc : ¬ p ∣ m) :
    RootTrace m (ResidueField V.D) := by
  let a : coeff m ω := ⟨ω + ω⁻¹,generator⟩
  have he : algebraMap V.D (world V) (Z.of a) = j ω + (j ω)⁻¹ := by
    change toWorld V (Z.of a) = _
    rw [Z.commutes]
    exact (show j (ω + ω⁻¹) = _ from by rw [map_add,map_inv₀])
  exact residue_trace (hω.map_of_injective j.injective) he
    (by rw [Ne,CharP.cast_eq_zero_iff _ p];exact hc)
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.RealProjectorAtACompletion
section




/-! # Specialization of the common real projector in integral Betti coordinates -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder
variable {K : Type u} [Field K] {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
open Dwork.DualPair.Integral
variable {V : Curves.Valuation.{u} p} {j : AlgebraicClosure K →+* world V}
    {ι : Type u} [Fintype ι] [CharZero K] {C : Betti m K}

theorem Place.specialize (Z : Place (V:=V) m ω j)
    (U : Projected C V hω (Betti.primitiveAt j hω) ι) :
    Z.of.mapMatrix (projector hω C (Fintype.card ι)) = U.P := by
  have hi : Function.Injective (toWorld V) :=
    (base V).injective.comp (IsFractionRing.injective V.D (FractionRing V.D))
  have e (M : Matrix C.W C.W (coeff m ω)) :
      (toWorld V).mapMatrix (Z.of.mapMatrix M) =
        j.mapMatrix ((coeff m ω).subtype.mapMatrix M) :=
    Matrix.ext (fun i k ↦ Z.commutes (M i k))
  apply Matrix.map_injective hi
  change (toWorld V).mapMatrix (Z.of.mapMatrix _) = (toWorld V).mapMatrix U.P
  rw [e,forget,Betti.projectorAt,U.eqn]

theorem Place.reduction (Z : Place (V:=V) m ω j)
    (U : Projected C V hω (Betti.primitiveAt j hω) ι) :
    Z.red.mapMatrix (projector hω C (Fintype.card ι)) = U.reduced := by
  change (residue V.D).mapMatrix (Z.of.mapMatrix _) = _
  rw [Z.specialize hω U]
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.AdjointOverTheRealOrder
section


/-! # The real projector is self-adjoint over the localized order -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder
variable {K : Type u} [Field K] {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
open Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal
variable [CharZero K] (C : Betti m K) {n : ℕ}

theorem forget_eq (dim : n+2 < m) :
    (coeff m ω).subtype.mapMatrix (projector hω C n) =
      (C.flipData hω (Betti.chosen_primitive hω) dim).idempotent :=
  (forget hω C n).trans ((C.flipData hω (Betti.chosen_primitive hω) dim).real_sum
    (Mirror.evaluation hω (Betti.chosen_primitive hω)))

theorem idem (dim : n+2 < m) : projector hω C n * projector hω C n = projector hω C n := by
  have hi : Function.Injective (fun M : Matrix C.W C.W (coeff m ω) ↦
      (coeff m ω).subtype.mapMatrix M) := Matrix.map_injective Subtype.val_injective
  apply hi
  dsimp only
  rw [map_mul,forget_eq hω C dim,Reversal.idem]

theorem adjoint (dim : n+2 < m) :
    (projector hω C n)ᵀ * (formAt (coeff m ω) C.Q).val =
      (formAt (coeff m ω) C.Q).val * projector hω C n := by
  let j := (coeff m ω).subtype
  have hi : Function.Injective (fun M : Matrix C.W C.W (coeff m ω) ↦ j.mapMatrix M) :=
    Matrix.map_injective Subtype.val_injective
  have hh : j.mapMatrix (formAt (coeff m ω) C.Q).val =
      (formAt (AlgebraicClosure K) C.Q).val := Matrix.ext (fun i k ↦ map_intCast j (C.Q.val i k))
  have ht (M : Matrix C.W C.W (coeff m ω)) : j.mapMatrix Mᵀ = (j.mapMatrix M)ᵀ := rfl
  apply hi
  dsimp only
  rw [map_mul,map_mul,ht,hh,forget_eq hω C dim]
  let hu := Betti.chosen_primitive hω
  exact (C.flipData hω hu dim).self_adjoint _ (C.diagonal_cup _) (C.reversal_cup _)
    ⟨rev,rev,rev_rev,rev_rev⟩ (C.stalk _).flip (character_rev hω hu)
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.PlaceViaUnramifiedRealization
section



/-! # The completion defined by an unramified integral realization -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 375000
variable {m p : ℕ} [NeZero m] {K : Type u} [Field K] {ω : K} (hω : IsPrimitiveRoot ω m)

theorem unramified_place {R A : Type u} [CommRing R] [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] {q : ℕ}
    (f : R →+* A) (hr : Function.Surjective ((residue A).comp f))
    (hq : 1 < q) (hs : ∀ x : R, (p:R) ∣ x^q - x)
    (hp : (p:A) ≠ 0) (hu : maximalIdeal A = Ideal.span {(p:A)}) :
    ∃ Z : AtIdeal R A, Z.of = f := by
  let I := RingHom.ker ((residue A).comp f)
  have hi (x) : x ∈ I ↔ (p:A) ∣ f x := by
    rw [RingHom.mem_ker,RingHom.comp_apply,residue_eq_zero_iff,hu,Ideal.mem_span_singleton]
  have hd (a : A) : ∃ x : R, (p:A) ∣ f x - a := by
    obtain ⟨x,hx⟩ := hr (residue A a)
    exact ⟨x,by rw [← Ideal.mem_span_singleton,← hu,← residue_eq_zero_iff,map_sub,
      sub_eq_zero]; exact hx⟩
  choose e he using PlaceRing.all_precisions hq hs hp hi hu hd
  obtain ⟨φ,hφ⟩ := PlaceRing.through_quotients he
  exact ⟨⟨I,RingHom.ker_isMaximal_of_surjective _ hr,φ⟩,RingHom.ext hφ⟩

end BUFM.PositiveBG.RealCohomology.IntegralPencil.RealOrder

end
end
