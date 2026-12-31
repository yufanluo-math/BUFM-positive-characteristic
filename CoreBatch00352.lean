import CoreBatch00297
import BUFM.AdicLimit
import BUFM.SingleKernel
import CoreBatch00301
import CoreBatch00250
import CoreBatch00293
import CoreBatch00315
import CoreBatch00313
import Mathlib.RingTheory.HopkinsLevitzki


-- Positive.CompletedInvolution
section


/-! # An ideal-preserving involution on the integral completion -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

variable {σ : R ≃+* R}

def onJet (h : I.map σ.toRingHom = I) (n : ℕ) : Jet I n ≃+* Jet I n :=
  Ideal.quotientEquiv (I^n) (I^n) σ (by rw [Ideal.map_pow]; exact congrArg (· ^ n) h.symm)

def onProduct (h : I.map σ.toRingHom = I) :
    (∀ n, Jet I n) →+* ∀ n, Jet I n :=
  Pi.ringHom fun n ↦ (onJet h n).toRingHom.comp (Pi.evalRingHom _ n)

theorem onProduct_cts (h : I.map σ.toRingHom = I) : Continuous (onProduct h) :=
  continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := onJet h n)).comp (continuous_apply n)

theorem onProduct_jets (h : I.map σ.toRingHom = I) (x : R) :
    onProduct h (jets I x) = jets I (σ x) := rfl

def extend (h : I.map σ.toRingHom = I) : complete I →+* complete I :=
  ((onProduct h).comp (complete I).subtype).codRestrict (complete I) fun x ↦ by
    have h' : Set.MapsTo (onProduct h) (Set.range (jets I)) (Set.range (jets I)) := by
      rintro _ ⟨y,rfl⟩
      exact ⟨σ y,rfl⟩
    exact h'.closure (onProduct_cts h) x.prop

theorem extend_cts (h : I.map σ.toRingHom = I) : Continuous (extend h) :=
  ((onProduct_cts h).comp continuous_subtype_val).subtype_mk _

theorem extend_incl (h : I.map σ.toRingHom = I) (x : R) :
    extend h (incl I x) = incl I (σ x) := rfl

theorem extend_twice (h : I.map σ.toRingHom = I) (s : Function.Involutive σ) :
    Function.Involutive (extend h) := by
  have he := (dense I).equalizer ((extend_cts h).comp (extend_cts h)) continuous_id
    (funext fun x ↦ congrArg (incl I) (s x))
  exact fun x ↦ congrFun he x

def lift (h : I.map σ.toRingHom = I) (s : Function.Involutive σ) :
    complete I ≃+* complete I :=
  { extend h with
    invFun := extend h
    left_inv := extend_twice h s
    right_inv := extend_twice h s }

theorem lift_incl (h : I.map σ.toRingHom = I) (s : Function.Involutive σ) (x : R) :
    lift h s (incl I x) = incl I (σ x) := rfl

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.ReductionOfInvolution
section



/-! # Reduction of the completed involution -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

variable {σ : R ≃+* R}

def reducedAction (h : I.map σ.toRingHom = I) : R ⧸ I ≃+* R ⧸ I :=
  Ideal.quotientEquiv _ _ σ h.symm

theorem first_lift (h : I.map σ.toRingHom = I) (s : Function.Involutive σ)
    (x : complete I) :
    first I (lift h s x) = reducedAction h (first I x) := by
  let e := Ideal.quotEquivOfEq (pow_one I)
  change e (onJet h 1 (eval I 1 x)) = reducedAction h (e (eval I 1 x))
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (I := I^1) (eval I 1 x)
  change reduce I 1 y = _ at hy
  rw [← hy]
  exact (first_incl (I := I) (σ y)).trans (congrArg (reducedAction h) (first_incl y).symm)

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

variable {α : OK K ≃+* OK K}

def localAction (h : v.val.map α.toRingHom = v.val) :
    ResidueField (O v) ≃+* ResidueField (O v) :=
  ((residue_at v).trans (reducedAction h)).trans (residue_at v).symm

theorem action_residue (h : v.val.map α.toRingHom = v.val) (s : Function.Involutive α)
    (x : O v) : residue (O v) (lift h s x) = localAction h (residue (O v) x) := by
  exact (residue_at v).eq_symm_apply.mpr (first_lift h s x)

theorem action_moves (h : v.val.map α.toRingHom = v.val)
    (x : OK K) (hm : α x - x ∉ v.val) :
    localAction h (residue (O v) (incl v.val x)) ≠ residue (O v) (incl v.val x) := by
  intro he
  apply hm
  apply Ideal.Quotient.eq.mp
  have he' : reducedAction h (first v.val (incl v.val x)) = first v.val (incl v.val x) :=
    (residue_at v).symm_apply_eq.mp he
  rwa [first_incl] at he'

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.LimitsThroughResidueEquivalences
section


/-! # A compatible family of residue quotient equivalences determines limits -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open IsLocalRing Topology Filter
open scoped Classical
universe u
set_option maxHeartbeats 1250000
variable {R A : Type u} [CommRing R] [CommRing A] {I : Ideal R} {J : Ideal A} {f : R →+* A}
    {e : ∀ n : ℕ, Jet I n ≃+* A ⧸ J^n}
    (he : ∀ (n : ℕ) (a : R), e n (reduce I n a) = Ideal.Quotient.mk (J^n) (f a))

include he in
theorem from_finer {i k : ℕ} (h : i ≤ k) (x : complete I) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (e k (eval I k x)) = e i (eval I i x) := by
  let g (z : Jet I k) := (e i).symm (Ideal.Quotient.factor
    (Ideal.pow_le_pow_right h) (e k z))
  have hg : Continuous g := continuous_of_discreteTopology
  have hh : (g ∘ eval I k) ∘ incl I = eval I i ∘ incl I := by
    funext a
    simp only [Function.comp_apply,eval_incl,g,he,Ideal.Quotient.factor_mk]
    rw [← he,(e i).symm_apply_apply]
  have ht := congrFun ((dense I).equalizer (hg.comp eval_continuous) eval_continuous hh) x
  exact (e i).symm_apply_eq.mp ht

include he in
theorem limit_in_target [IsPrecomplete J A] (x : complete I) :
    ∃ y : A, ∀ n, Ideal.Quotient.mk (J^n) y = e n (eval I n x) := by
  choose b hb using fun n ↦ Ideal.Quotient.mk_surjective (e n (eval I n x))
  obtain ⟨y,hy⟩ := IsPrecomplete.prec' (I:=J) b (by
    intro i k h
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq,
      hb,← from_finer he h x,← hb,Ideal.Quotient.factor_mk])
  refine ⟨y,fun n ↦ ?_⟩
  have ht := hy n
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq,hb] at ht
  exact ht.symm

end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.IsomorphismOfIntegralCompletions
section



/-! # The completion of an order from isomorphisms at every precision -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open IsLocalRing Topology Filter
open scoped Classical
universe u
set_option maxHeartbeats 1250000
variable {R A : Type u} [CommRing R] [CommRing A] {I : Ideal R} {J : Ideal A} {f : R →+* A}
    {e : ∀ n : ℕ, Jet I n ≃+* A ⧸ J^n}
    (he : ∀ (n : ℕ) (a : R), e n (reduce I n a) = Ideal.Quotient.mk (J^n) (f a))

include he in
theorem jets_of_target (y : A) :
    ∃ x : complete I, ∀ n, e n (eval I n x) = Ideal.Quotient.mk (J^n) y := by
  let a (n : ℕ) := (e n).symm (Ideal.Quotient.mk (J^n) y)
  choose b hb using fun n ↦ Ideal.Quotient.mk_surjective (I:=I^n) (a n)
  have ht : Tendsto (fun n ↦ jets I (b n)) atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply Filter.EventuallyEq.tendsto
    filter_upwards [eventually_ge_atTop i] with k h
    change reduce I i (b k) = a i
    apply (e i).injective
    have hk : e k (reduce I k (b k)) = Ideal.Quotient.mk (J^k) y := by
      rw [show reduce I k (b k) = a k from hb k]
      exact (e k).apply_symm_apply _
    rw [he] at hk
    rw [he,show e i (a i) = _ from (e i).apply_symm_apply (Ideal.Quotient.mk (J^i) y)]
    exact congrArg (Ideal.Quotient.factor (Ideal.pow_le_pow_right h)) hk
  have ha : a ∈ complete I :=
    mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ ⟨b n,rfl⟩)
  exact ⟨⟨a,ha⟩,fun n ↦ (e n).apply_symm_apply _⟩

include he in
theorem through_quotients [IsAdicComplete J A] :
    ∃ φ : complete I ≃+* A, ∀ x, φ (incl I x) = f x := by
  choose b hb using limit_in_target he
  let g : complete I →+* A := {
    toFun := b
    map_zero' := Patch.eq_of_precisions J fun n ↦ by rw [hb,map_zero,map_zero,map_zero]
    map_one' := Patch.eq_of_precisions J fun n ↦ by rw [hb,map_one,map_one,map_one]
    map_add' := fun x y ↦ Patch.eq_of_precisions J fun n ↦ by
      rw [hb,map_add,map_add,map_add,hb,hb]
    map_mul' := fun x y ↦ Patch.eq_of_precisions J fun n ↦ by
      rw [hb,map_mul,map_mul,map_mul,hb,hb] }
  have h : Function.Bijective g := by
    constructor
    · intro x y hxy
      apply PlaceRing.eq
      intro n
      apply (e n).injective
      rw [← hb,← hb,show b x = b y from hxy]
    intro y
    obtain ⟨x,hx⟩ := jets_of_target he y
    exact ⟨x,Patch.eq_of_precisions J (fun n ↦ (hb x n).trans (hx n))⟩
  exact ⟨RingEquiv.ofBijective g h,fun x ↦ Patch.eq_of_precisions J
    (fun n ↦ (hb (incl I x) n).trans (he n x))⟩

end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.PowersOfTheFirstKernel
section


/-! # Powers of a residue kernel when Frobenius is periodic modulo p -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open IsLocalRing Topology Filter
open scoped Classical
universe u
set_option maxHeartbeats 1250000
variable {R A : Type u} [CommRing R] [CommRing A] {I : Ideal R} {J : Ideal A} {f : R →+* A}
variable {p q : ℕ} (hq : 1 < q)
    (hs : ∀ x : R, (p : R) ∣ x^q - x)
    (hp : (p : A) ≠ 0)
    (hI : ∀ x : R, x ∈ I ↔ (p : A) ∣ f x)

include hq hs hp hI in
theorem power_kernel [IsDomain A] (n : ℕ) (x : R) (h : (p:A)^n ∣ f x) : x ∈ I^n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hi : x ∈ I := (hI _).mpr (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) h)
    have hx : x^q ∈ I^(n+1) := by
      obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ q from hq)
      have h' := ih x ((pow_dvd_pow _ (Nat.le_succ n)).trans h)
      rw [show q = l+1+1 by omega,pow_succ,pow_succ]
      exact Ideal.mul_mem_mul (by
        rw [show l+1 = 1+l by omega,pow_add,pow_one]
        exact (I^n).mul_mem_right _ h') hi
    obtain ⟨a,ha⟩ := hs x
    have hd : (p:A)^n ∣ f a := by
      apply (mul_dvd_mul_iff_left hp).mp
      rw [← pow_succ',← map_natCast f p,← map_mul,← ha,map_sub,map_pow,map_natCast]
      exact dvd_sub (h.trans (dvd_pow_self _ (by omega : q ≠ 0))) h
    have hi' : (p:R) ∈ I := (hI _).mpr (by rw [map_natCast])
    have ht : (p:R) * a ∈ I^(n+1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hi' (ih a hd)
    rw [← ha] at ht
    simpa only [sub_sub_cancel] using (I^(n+1)).sub_mem hx ht

end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.AllResidueQuotients
section


/-! # Integral congruences from the first residue field and the uniformizer -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open IsLocalRing Topology Filter
open scoped Classical
universe u
set_option maxHeartbeats 1250000
variable {R A : Type u} [CommRing R] [CommRing A] {I : Ideal R} {J : Ideal A} {f : R →+* A}
variable {p q : ℕ} (hq : 1 < q)
    (hs : ∀ x : R, (p : R) ∣ x^q - x)
    (hp : (p : A) ≠ 0)
    (hI : ∀ x : R, x ∈ I ↔ (p : A) ∣ f x)

theorem digit_approximation (p : ℕ) (h : ∀ a : A, ∃ x : R, (p:A) ∣ f x - a)
    (n : ℕ) (a : A) : ∃ x : R, (p:A)^n ∣ f x - a := by
  induction n generalizing a with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨x,b,hb⟩ := h a
    obtain ⟨y,hy⟩ := ih b
    refine ⟨x - p*y,?_⟩
    rw [map_sub,map_mul,map_natCast,sub_right_comm,hb,← mul_sub,pow_succ']
    exact mul_dvd_mul_left _ (dvd_neg.mp (by rw [neg_sub]; exact hy))

variable (hu : J = Ideal.span {(p:A)})
    (hr : ∀ a : A, ∃ x : R, (p:A) ∣ f x - a)

include hu hr hq hs hp hI in
theorem all_precisions [IsDomain A] (n : ℕ) :
    ∃ e : Jet I n ≃+* A ⧸ J^n, ∀ x, e (reduce I n x) = Ideal.Quotient.mk (J^n) (f x) := by
  let g := (Ideal.Quotient.mk (J^n)).comp f
  have ht : I ≤ J.comap f := by
    intro x hx
    rw [Ideal.mem_comap,hu,Ideal.mem_span_singleton]
    exact (hI x).mp hx
  have hk : I^n = RingHom.ker g := by
    have he : I^n ≤ (J^n).comap f := by
      rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr ht) _
    ext x
    rw [RingHom.mem_ker,show g x = Ideal.Quotient.mk (J^n) (f x) from rfl,Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun h ↦ he h,fun h ↦ power_kernel hq hs hp hI n x ?_⟩
    rwa [hu,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  have ho : Function.Surjective g := by
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨x,hx⟩ := digit_approximation p hr n b
    refine ⟨x,Ideal.Quotient.eq.mpr ?_⟩
    rwa [hu,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  refine ⟨(Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective ho),fun x ↦ ?_⟩
  exact congrArg (RingHom.quotientKerEquivOfSurjective ho) (Ideal.quotEquivOfEq_mk hk x)

end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.SingleBlockUnderComparison
section


/-! # Nilpotence orders after scalar extension and conjugation -/
noncomputable section
namespace BUFM.Dwork
open Matrix Module SingleBlock
universe u v w
set_option maxHeartbeats 1200000

variable {E N ι : Type u} [Field E] [Field N] [Fintype ι] [DecidableEq ι]
    {A : GL ι N} (j : N →+* E)
set_option maxHeartbeats 2600000

theorem order_matrix (M : Matrix ι ι N) (m i : ℕ) :
    ((Matrix.toLin' M)^m - 1)^i = 0 ↔ (M^m - 1)^i = 0 := by
  let e := (Matrix.toLinAlgEquiv' : Matrix ι ι N ≃ₐ[N] Module.End N (ι → N))
  change (e M ^ m - 1)^i = 0 ↔ _
  rw [← map_pow,← map_one e,← map_sub,← map_pow,map_eq_zero_iff e e.injective]

theorem order_conjugate (C : GL ι E) (M : Matrix ι ι E) (i : ℕ) :
    (C.val * M * (C⁻¹).val)^i = 0 ↔ M^i = 0 := by
  rw [Units.conj_pow]
  constructor
  · intro h
    have he := congrArg (fun x ↦ (C⁻¹).val * x * C.val) h
    simpa only [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,
      Matrix.zero_mul,Matrix.mul_assoc (M ^ i)] using he
  · intro h
    rw [h,Matrix.mul_zero,Matrix.zero_mul]

theorem order_extension (C : GL ι E) (m i : ℕ) :
    ((Matrix.toLin' (C * GeneralLinearGroup.map j A * C⁻¹).val)^m - 1)^i = 0 ↔
      ((Matrix.toLin' A.val)^m - 1)^i = 0 := by
  rw [order_matrix,order_matrix,Units.val_mul,Units.val_mul,Units.conj_pow]
  have e : C.val * (j.mapMatrix A.val)^m * (C⁻¹).val - 1 =
      C.val * j.mapMatrix (A.val^m - 1) * (C⁻¹).val := by
    rw [map_sub,map_one,map_pow,mul_sub,sub_mul,Matrix.mul_one,Units.mul_inv]
  have hi : Function.Injective (j.mapMatrix : Matrix ι ι N →+* Matrix ι ι E) :=
    Matrix.map_injective j.injective
  change (C.val * (j.mapMatrix A.val)^m * (C⁻¹).val - 1)^i = 0 ↔ _
  rw [e,order_conjugate,← map_pow,map_eq_zero_iff _ hi]

theorem extend_single_block (C : GL ι E) {m : ℕ}
    (h : Long ((Matrix.toLin' A.val)^m - 1)) :
    Long ((Matrix.toLin' (C * GeneralLinearGroup.map j A * C⁻¹).val)^m - 1) := by
  constructor
  · rw [order_extension,finrank_pi,← finrank_pi N]
    exact h.zero
  · intro i hi
    rw [finrank_pi,← finrank_pi N] at hi
    exact fun he ↦ h.lower i hi ((order_extension j C m i).mp he)

end BUFM.Dwork

end
end


-- Positive.OneFactorReps
section




/-! # Restriction of a global representative set to its one active place -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace AtFactor
variable {V : Type u} [DecidableEq V] {M : V → Type u} [∀ i, Group (M i)]
    {N : ∀ i, Subgroup (M i)} {k : V} {s : ∀ i, M i} {J : Type u}
    {A X : Type u} [MulAction (∀ i, M i) A] {T : CompactPoints A}
    {P : Level A X} {U : Translates A}
    (e : T.Part (∀ i, M i))

theorem enter (x : N k) : Pi.mulSingle k x.val ∈ allFactors N := by
  intro i _
  by_cases h : i = k
  · subst i
    rw [Pi.mulSingle_eq_same]
    exact x.prop
  rw [Pi.mulSingle_eq_of_ne h]
  exact (N i).one_mem

def representatives (R : OrdinaryReps (allFactors N) s J)
    (hs : ∀ i, i ≠ k → s i = 1) : OrdinaryReps (N k) (s k) J where
  c i := component (R.c i) k
  cover u := by
    obtain ⟨i,v,hv⟩ := R.cover ⟨_,enter (N:=N) u⟩
    refine ⟨i,component v k,?_⟩
    exact (congrArg (fun z : M k ↦ z * s k) (Pi.mulSingle_eq_same k u.val)).symm.trans
      (congrFun hv k)
  unique i j v hv := by
    let z := ((R.c j).val * s)⁻¹ * ((R.c i).val * s)
    have hz : z ∈ allFactors N := by
      intro t _
      change ((R.c j).val t * s t)⁻¹ * ((R.c i).val t * s t) ∈ N t
      by_cases he : t = k
      · subst t
        change (R.c i).val k * s k = (R.c j).val k * s k * v.val at hv
        rw [hv,inv_mul_cancel_left]
        exact v.prop
      rw [hs t he,mul_one,mul_one]
      exact (N t).mul_mem ((N t).inv_mem (component (R.c j) t).prop) (component (R.c i) t).prop
    exact R.unique i j ⟨_,hz⟩ (mul_inv_cancel_left _ _).symm

theorem residual (R : OrdinaryReps (allFactors N) s J)
    (hs : ∀ i, i ≠ k → s i = 1) (i : J) :
    ∃ n : allFactors N,
      R.line i = Pi.mulSingle k ((representatives R hs).line i) * n.val := by
  let x := Pi.mulSingle k ((representatives R hs).line i)
  refine ⟨⟨x⁻¹ * R.line i,?_⟩,(mul_inv_cancel_left _ _).symm⟩
  intro t _
  change (Pi.mulSingle k ((representatives R hs).line i) t)⁻¹ * ((R.c i).val t * s t) ∈ N t
  by_cases he : t = k
  · subst t
    rw [Pi.mulSingle_eq_same]
    change ((R.c i).val k * s k)⁻¹ * ((R.c i).val k * s k) ∈ N k
    rw [inv_mul_cancel]
    exact (N k).one_mem
  rw [Pi.mulSingle_eq_of_ne he,hs t he,inv_one,one_mul,mul_one]
  exact (component (R.c i) t).prop

end AtFactor
end BUFM.Control.Adeles

end
end


-- Positive.ColumnRestriction
section


/-! # The column list on the quotient by the integral unipotent subgroup -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

namespace AtFactor
variable {V : Type u} [DecidableEq V] {M : V → Type u} [∀ i, Group (M i)]
    {N : ∀ i, Subgroup (M i)} {k : V} {s : ∀ i, M i} {J : Type u}
    {A X : Type u} [MulAction (∀ i, M i) A] {T : CompactPoints A}
    {P : Level A X} {U : Translates A}
    (e : T.Part (∀ i, M i))

abbrev localMap (k : V) := e.incl.comp (MonoidHom.mulSingle M k)

theorem columns (h : Lists (allFactors N) s U) (hs : ∀ i, i ≠ k → s i = 1)
    (hp : P.Fixed (allFactors N)) :
    ColumnList P (T.rightAt (localMap e k)) (N k) (s k) U := by
  obtain ⟨J,f,R,rfl⟩ := h
  refine ⟨representatives R hs,?_⟩
  intro i x
  obtain ⟨n,hn⟩ := residual R hs i
  let w := Pi.mulSingle k ((representatives R hs).line i)
  change P.π (T.translate (e.incl w)⁻¹ x) = P.π ((R.line i)⁻¹ • x)
  rw [hn,mul_inv_rev,mul_smul,hp _ n,e.acts,map_inv]

theorem fixed_at (k : V) (hp : P.Fixed (allFactors N)) (g : N k) (a : A) :
    P.π (T.rightAt (localMap e k) g.val a) = P.π a := by
  have h := hp a ⟨_,enter (N:=N) g⟩
  rw [e.acts,map_inv] at h
  exact h

end AtFactor
end BUFM.Control.Adeles

end
end


-- Positive.OrdinaryColumnLists
section



/-! # Simultaneous Hecke representatives for every ordinary column -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

open Control Control.Adeles CompactPoints
namespace UpperPoints
variable {ι A X V : Type u} [Fintype ι] [LinearOrder ι]
    {L : V → Panel.Place.{u}} {n : ℕ} (B : ∀ v, Panel.Frame (L v) ι n)
    [DecidableEq V] [MulAction (grid B).GroupAt A] {T : CompactPoints A}
    {c : T.Part (grid B).GroupAt} {P : Adeles.Level A X} {U : Subgroup T.H}
    {W : (grid B).Shape}

abbrev columnAt (a : V × Fin n) := single B a.1 (a.2.val + 1)

def ColumnLists (Y : V × Fin n → Translates A) :=
  ∀ a, Lists (allFactors (grid B).N) (columnAt B a) (Y a)

theorem columns_exist (h : c.factorMap.Isolates U (allFactors W.K)) (a : T.At P U) :
    ∃ Y : V × Fin n → Translates A, ColumnLists B Y := by
  have t (x : V × Fin n) (v : V) : Column ((grid B).π v) (columnAt B x v) :=
    (single_column B x.1 (x.2.val+1) v).some
  have hf := fundamental_at_p W.atPlace (grid B).regular (grid B).positive t
  choose Y hY using fun x ↦ at_projection h a (hf.each x).2
  exact ⟨Y,hY⟩

omit [DecidableEq V] in
theorem positive_exists (h : c.factorMap.Isolates U (allFactors W.K)) (a : T.At P U) :
    ∃ D : Translates A, Lists (allFactors (grid B).N) (grid B).s D :=
  at_projection h a W.step.2

variable {B} {Y : V × Fin n → Translates A}

theorem ColumnLists.global (h : ColumnLists B Y) : (grid B).Columns Y :=
  ⟨columnAt B,fun i ↦ single_column B i.1 (i.2.val+1),h⟩

theorem ColumnLists.local_column (h : ColumnLists B Y) (hp : P.Fixed (allFactors (grid B).N))
    (k : V) (i : Fin n) :
    ColumnList P (T.rightAt (AtFactor.localMap c k)) (B k).N ((B k).t (i.val+1)) (Y (k,i)) := by
  have he (v : V) (hv : v ≠ k) : columnAt B (k,i) v = 1 := by
    change (B v).t (if v = k then i.val+1 else 0) = 1
    rw [if_neg hv,(B v).zero]
  have ht : columnAt B (k,i) k = (B k).t (i.val+1) := by
    change (B k).t (if k = k then i.val+1 else 0) = _
    rw [if_pos rfl]
  rw [← ht]
  exact AtFactor.columns c (h _) he hp

end UpperPoints
end BUFM.PositiveBG

end
end


-- Positive.ArtinianAtAnIsolatedClosedPoint
section



/-! # The quotient at an isolated closed point is Artinian -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}

theorem artinian [IsLocalRing R] [IsNoetherianRing R]
    (hm : maximalIdeal R ∈ I.minimalPrimes) : IsArtinianRing (R ⧸ I) := by
  refine isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr
    ⟨inferInstance,Ring.krullDimLE_zero_iff.mpr ?_⟩
  intro J hJ
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hp : (J.comap f).IsPrime := Ideal.comap_isPrime _ _
  have hi : I ≤ J.comap f := by
    intro y hy
    rw [Ideal.mem_comap,show f y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hy]
    exact J.zero_mem
  have hl := hm.2 ⟨hp,hi⟩ (le_maximalIdeal hp.ne_top)
  refine Ideal.isMaximal_iff.mpr ⟨fun h ↦ hJ.ne_top ((Ideal.eq_top_iff_one J).mpr h),?_⟩
  intro K y _ hy hy'
  apply Classical.byContradiction
  intro hu
  have hk : K.comap f ≠ ⊤ := by
    intro h
    exact hu (by simpa using (Ideal.mem_comap.mp (show (1:R) ∈ K.comap f by rw [h];trivial)))
  exact hy (((Ideal.comap_le_comap_iff_of_surjective f hf K J).mp
    ((le_maximalIdeal hk).trans hl)) hy')

theorem adjacent [IsLocalRing R] [IsNoetherianRing R]
    (hm : maximalIdeal R ∈ I.minimalPrimes) (c : ℕ → Ideal R) (hc : Antitone c) :
    ∃ n : ℕ, c n ≤ c (n+1) ⊔ I := by
  haveI := artinian hm
  let f := Ideal.Quotient.mk I
  let b : ℕ →o (Ideal (R ⧸ I))ᵒᵈ :=
    ⟨fun i ↦ Ideal.map f (c i),fun _ _ h ↦ Ideal.map_mono (hc h)⟩
  obtain ⟨n,hn⟩ := IsArtinian.monotone_stabilizes b
  have he : (c n).map f = (c (n+1)).map f := hn (n+1) (Nat.le_succ _)
  refine ⟨n,?_⟩
  have h : c n ≤ ((c (n+1)).map f).comap f := Ideal.map_le_iff_le_comap.mp he.le
  rwa [Ideal.comap_map_of_surjective' f Ideal.Quotient.mk_surjective,Ideal.mk_ker] at h
end BUFM.Geometry.Parameters.HeightBound

end
end


-- Positive.AStableStepForSaturatedIdeals
section


/-! # A stable step for a descending family of saturated ideals -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}

theorem remove_parameter [IsNoetherianRing R] [IsLocalRing R]
    (hx : x ∈ maximalIdeal R) (hd : D ≤ B)
    (hs : ∀ z : R, x*z ∈ B → z ∈ B)
    (h : B ≤ D ⊔ Ideal.span {x}) : B ≤ D := by
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian B)
    (maximalIdeal_le_jacobson (⊥ : Ideal R))
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (h hz)
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hb
  have ht := hs t ((B.add_mem_iff_right (hd ha)).mp hz)
  exact Submodule.mem_sup.mpr ⟨_,ha,_,Ideal.mul_mem_mul hx ht,rfl⟩

theorem stable [IsNoetherianRing R] [IsLocalRing R]
    (hm : maximalIdeal R ∈ (I ⊔ Ideal.span {x}).minimalPrimes)
    (c : ℕ → Ideal R) (hc : Antitone c) (hi : ∀ n, I ≤ c n)
    (hs : ∀ n (z : R), x*z ∈ c n → z ∈ c n) :
    ∃ n, c n ≤ c (n+1) := by
  obtain ⟨n,h⟩ := adjacent hm c hc
  have hx := hm.1.2 (show x ∈ I ⊔ Ideal.span {x} from
    (le_sup_right : Ideal.span {x} ≤ I ⊔ _) (Ideal.subset_span rfl))
  refine ⟨n,remove_parameter hx (hc (Nat.le_succ _)) (hs n) ?_⟩
  rwa [← sup_assoc,sup_eq_left.mpr (hi _)] at h

theorem last_step [IsLocalRing R] [IsNoetherianRing R] {n : ℕ}
    (h : I ⊔ maximalIdeal R ^ n ≤ I ⊔ maximalIdeal R ^ (n+1)) :
    maximalIdeal R ^ n ≤ I := by
  rw [pow_succ'] at h
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (maximalIdeal_le_jacobson (⊥ : Ideal R))
  exact le_sup_right.trans h
end BUFM.Geometry.Parameters.HeightBound

end
end


-- Positive.ContractionsOfRelativeSymbolicPowers
section


/-! # Contractions of powers of the prime modulo a fixed ideal -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}

abbrev atP (P : Ideal R) [P.IsPrime] := algebraMap R (Localization.AtPrime P)

def terms (P : Ideal R) [P.IsPrime] (I : Ideal R) (n : ℕ) :=
  I.map (atP P) ⊔ maximalIdeal (Localization.AtPrime P) ^ n

variable [P.IsPrime]

theorem saturation (hx : x ∉ P) (D : Ideal (Localization.AtPrime P))
    (z : R) (hz : x*z ∈ D.comap (atP P)) : z ∈ D.comap (atP P) := by
  have h : IsUnit (atP P x) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff _ P x).mpr hx
  rw [Ideal.mem_comap,map_mul] at hz
  obtain ⟨a,ha⟩ := h.exists_left_inv
  have hk := D.mul_mem_left a hz
  rwa [← mul_assoc,ha,one_mul] at hk

theorem antitone (P : Ideal R) [P.IsPrime] (I : Ideal R) :
    Antitone fun n ↦ (terms P I n).comap (atP P) :=
  fun _ _ h ↦ Ideal.comap_mono (sup_le_sup_left (Ideal.pow_le_pow_right h) _)

theorem relative_power [IsLocalRing R] [IsNoetherianRing R]
    (hm : maximalIdeal R ∈ (I ⊔ Ideal.span {x}).minimalPrimes)
    (hx : x ∉ P) :
    ∃ n : ℕ, maximalIdeal (Localization.AtPrime P) ^ n ≤ I.map (atP P) := by
  haveI := IsLocalization.isNoetherianRing P.primeCompl (Localization.AtPrime P) inferInstance
  obtain ⟨n,h⟩ := stable hm _ (antitone P I)
    (fun _ ↦ Ideal.map_le_iff_le_comap.mp le_sup_left) (fun _ ↦ saturation hx _)
  have he := Ideal.map_mono (f:=atP P) h
  dsimp only [atP] at he
  rw [IsLocalization.map_comap P.primeCompl,IsLocalization.map_comap P.primeCompl] at he
  exact ⟨n,last_step he⟩
end BUFM.Geometry.Parameters.HeightBound

end
end


-- Positive.ThePrincipalIdealTheoremAtTheClosedPoint
section


/-! # The principal ideal theorem at the closed point -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}

variable [P.IsPrime] [Q.IsPrime]

omit [P.IsPrime] in
theorem avoids_complement (h : P ≤ Q) :
    Disjoint (Q.primeCompl : Set R) (P : Set R) :=
  Set.disjoint_left.mpr fun _ hx hp ↦ hx (h hp)

theorem contract (h : P ≤ Q) : (P.map (atP Q)).comap (atP Q) = P :=
  IsLocalization.comap_map_of_isPrime_disjoint Q.primeCompl _ P inferInstance
    (avoids_complement h)

theorem remains_prime (h : P ≤ Q) : (P.map (atP Q)).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl _ P inferInstance
    (avoids_complement h)

theorem principal_local [IsLocalRing R] [IsNoetherianRing R]
    (hm : maximalIdeal R ∈ (I ⊔ Ideal.span {x}).minimalPrimes)
    (hi : I ≤ P) (hp : P < maximalIdeal R) : P ∈ I.minimalPrimes := by
  have hx : x ∉ P := by
    intro he
    have hle : I ⊔ Ideal.span {x} ≤ P :=
      sup_le hi ((Ideal.span_singleton_le_iff_mem P).mpr he)
    exact (not_le_of_gt hp) (hm.2 ⟨inferInstance,hle⟩ hp.le)
  obtain ⟨n,hn⟩ := relative_power hm hx
  refine ⟨⟨inferInstance,hi⟩,?_⟩
  intro D hd hdp
  haveI := hd.1
  have hp' := remains_prime hdp
  have ht : maximalIdeal (Localization.AtPrime P) ≤ D.map (atP P) := by
    intro a ha
    exact hp'.mem_of_pow_mem n (Ideal.map_mono hd.2 (hn (Ideal.pow_mem_pow ha n)))
  have he := Ideal.comap_mono (f:=atP P) ht
  rw [contract hdp,atP,IsLocalization.AtPrime.comap_maximalIdeal (Localization.AtPrime P) P] at he
  exact he
end BUFM.Geometry.Parameters.HeightBound

end
end


-- Positive.ParametersAtTheLastProperPrime
section


/-! # Changing parameters at a maximal proper subprime -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}

variable [IsLocalRing R]

theorem preceding [P.IsPrime] [IsNoetherianRing R] (h : P < maximalIdeal R) :
    ∃ Q : Ideal R, Q.IsPrime ∧ P ≤ Q ∧ Q < maximalIdeal R ∧
      ∀ J : Ideal R, J.IsPrime → Q < J → maximalIdeal R ≤ J := by
  let S : Set (Ideal R) := {J | J.IsPrime ∧ P ≤ J ∧ J < maximalIdeal R}
  have wf : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) :=
    IsNoetherian.wf (R:=R) (M:=R) inferInstance
  obtain ⟨Q,⟨hQ,hp,hq⟩,hn⟩ := wf.has_min S ⟨P,inferInstance,le_rfl,h⟩
  refine ⟨Q,hQ,hp,hq,?_⟩
  intro J hJ hlt
  apply Classical.byContradiction
  intro hh
  exact hn J ⟨hJ,hp.trans hlt.le,⟨le_maximalIdeal hJ.ne_top,hh⟩⟩ hlt

theorem adjust (hc : ∀ J : Ideal R, J.IsPrime → Q < J → maximalIdeal R ≤ J)
    (hx : x ∉ Q) (y : R) (hy : y ∈ maximalIdeal R) :
    ∃ z ∈ Q, ∀ J : Ideal R, J.IsPrime → x ∈ J → z ∈ J → y ∈ J := by
  have hh : y ∈ (Q ⊔ Ideal.span {x}).radical := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    intro J hJ
    have hx' : x ∈ J := hJ.1 (le_sup_right (a:=Q) (b:=Ideal.span {x}) (Ideal.subset_span rfl))
    have hlt : Q < J := ⟨show Q ≤ J from le_sup_left.trans hJ.1, fun h ↦ hx (h hx')⟩
    exact hc J hJ.2 hlt hy
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hh
  obtain ⟨z,hz,a,ha,he⟩ := Submodule.mem_sup.mp hn
  refine ⟨z,hz,?_⟩
  intro J hJ h₁ h₂
  apply hJ.mem_of_pow_mem n
  rw [← he]
  exact J.add_mem h₂ ((Ideal.span_singleton_le_iff_mem J).mpr h₁ ha)
end BUFM.Geometry.Parameters.HeightBound

end
end


-- Positive.OneFewerEquationAtThePredecessor
section


/-! # Removing one equation at a prime immediately below the closed point -/
noncomputable section
namespace BUFM.Geometry.Parameters.HeightBound
universe u v
open Conormal IsLocalRing
open scoped Classical
set_option maxHeartbeats 2600000
variable {R : Type u} [CommRing R] {I P Q B D : Ideal R} {x : R}

variable [IsLocalRing R] {d : ℕ}

theorem misses [Q.IsPrime] (hq : Q < maximalIdeal R) {y : Fin d → R}
    (hm : maximalIdeal R ∈ (equations y).minimalPrimes) :
    ∃ i, y i ∉ Q := by
  apply Classical.byContradiction
  intro h
  have he : equations y ≤ Q := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Classical.byContradiction fun hi ↦ h ⟨i,hi⟩
  exact not_le_of_gt hq (hm.2 ⟨inferInstance,he⟩ hq.le)

theorem one_fewer [Q.IsPrime] [IsNoetherianRing R] (hq : Q < maximalIdeal R)
    (hc : ∀ J : Ideal R, J.IsPrime → Q < J → maximalIdeal R ≤ J)
    {y : Fin (d+1) → R} (hm : maximalIdeal R ∈ (equations y).minimalPrimes) :
    ∃ z : Fin d → R, Q ∈ (equations z).minimalPrimes := by
  obtain ⟨i,hi⟩ := misses hq hm
  have hy (k) : y k ∈ maximalIdeal R :=
    hm.1.2 (Ideal.subset_span (Set.mem_range_self k))
  choose z hz hk using fun j : Fin d ↦ adjust hc hi _ (hy (i.succAbove j))
  have hz' : equations z ≤ Q := Ideal.span_le.mpr (Set.range_subset_iff.mpr hz)
  refine ⟨z,principal_local (x:=y i) ?_ hz' hq⟩
  refine ⟨⟨inferInstance,sup_le (hz'.trans hq.le)
    ((Ideal.span_singleton_le_iff_mem _).mpr (hy i))⟩,?_⟩
  intro J hJ hle
  refine hm.2 ⟨hJ.1,Ideal.span_le.mpr (Set.range_subset_iff.mpr ?_)⟩ hle
  have h₁ : y i ∈ J := (Ideal.span_singleton_le_iff_mem J).mp (le_sup_right.trans hJ.2)
  refine Fin.succAboveCases i h₁ fun j ↦ ?_
  have h₂ : equations z ≤ J := le_sup_left.trans hJ.2
  exact hk j J hJ.1 h₁ (h₂ (Ideal.subset_span (Set.mem_range_self j)))
end BUFM.Geometry.Parameters.HeightBound

end
end
