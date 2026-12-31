import CoreBatch00519
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import CoreBatch00513
import CoreBatch00338
import Mathlib.Order.Filter.Ultrafilter.Basic
import BUFM.CompactDecomposition


-- Positive.TheRankOneExpressionForATransvection
section



/-! # Factoring the difference of a transvection and the identity -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000


theorem expression (hg : Transvection g) :
    ∃ w t : ι → k, g.val-1 = replicateCol Unit w * replicateRow Unit t := by
  obtain ⟨_,_,w,h⟩ := hg
  choose t ht using fun j : ι ↦ h (Pi.single j 1)
  refine ⟨w,t,?_⟩
  ext i j
  have h' : (g.val - 1) *ᵥ Pi.single j 1 = t j • w := by
    rw [sub_mulVec,one_mulVec]
    exact ht j
  rw [mulVec_single_one] at h'
  have e := congrFun h' i
  rw [transpose_apply,Pi.smul_apply,smul_eq_mul,mul_comm] at e
  rw [e]
  simp [Matrix.mul_apply]

end BUFM.Dwork.Transvections

end
end


-- Positive.TheSquareZeroConditionFromRankOneAndDeterminantOne
section


/-! # The square-zero condition via the matrix determinant lemma -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000


theorem square_zero (hg : Transvection g) : (g.val-1)^2 = 0 := by
  obtain ⟨w,t,he⟩ := expression hg
  have hd := det_one_add_replicateCol_mul_replicateRow (ι:=Unit) w t
  rw [← he,add_sub_cancel, hg.2.1] at hd
  have h : t ⬝ᵥ w = 0 := by
    exact add_left_cancel (hd.symm.trans (add_zero _).symm)
  have eq : replicateRow Unit t * replicateCol Unit w = 0 := by
    ext i j
    rw [replicateRow_mul_replicateCol_apply,h,zero_apply]
  rw [he,sq,Matrix.mul_assoc,← Matrix.mul_assoc (replicateRow Unit t),eq,
    Matrix.zero_mul,Matrix.mul_zero]

end BUFM.Dwork.Transvections

end
end


-- Positive.TheUnitaryAlternativeFromTheStandardHermitianForm
section


/-! # Isometries of the standard form over a quadratic finite field -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

namespace Alternatives

def hermitian (b : ℕ) (x y : ι → k) := x ⬝ᵥ (fun i ↦ y i ^ b)

def unitary (H : Subgroup (GL ι k)) : Prop :=
  ∃ b : ℕ, b ≠ 0 ∧ Nat.card k = b^2 ∧ ∃ B : GL ι k,
    ∀ g ∈ H, ∀ x y : ι → k,
      hermitian b ((B*g*B⁻¹).val *ᵥ x) ((B*g*B⁻¹).val *ᵥ y) = hermitian b x y

theorem isometry (hu : unitary H) : HermitianCase H := by
  obtain ⟨b,hb,hq,B,hB⟩ := hu
  refine ⟨b,hq,B,fun g hg ↦ ?_⟩
  ext i j
  have h := hB g hg (Pi.single i 1) (Pi.single j 1)
  rw [hermitian,hermitian,mulVec_single_one,mulVec_single_one,single_dotProduct,
    one_mul,Pi.single_apply] at h
  rw [Matrix.one_apply]
  change ((B*g*B⁻¹).valᵀ i) ⬝ᵥ (fun a ↦ (((B*g*B⁻¹).valᵀ j) a)^b) = _
  rw [h]
  split <;> simp [hb]

end Alternatives
end BUFM.Dwork.Transvections

end
end


-- Positive.TheConjugateSpecialLinearGroupAndTheSetOfTransvections
section


/-! # Conjugates of the special linear group and generation by transvections -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

namespace Alternatives

def linear (H : Subgroup (GL ι k)) : Prop :=
  ∃ B : GL ι k, ∀ g : GL ι k, g ∈ H ↔ (B*g*B⁻¹).val.det = 1

theorem full (h : linear H) : H = special ι k := by
  obtain ⟨B,hB⟩ := h
  ext g
  rw [hB,special_iff]
  rw [Units.val_mul,Units.val_mul,Matrix.det_mul,Matrix.det_mul,mul_right_comm,
    ← Matrix.det_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,det_one,one_mul]

def elementary (g : GL ι k) : Prop := RankOne g ∧ (g.val - 1)^2 = 0

theorem generation (hs : H ≤ special ι k)
    (hg : H = Subgroup.closure {g | g ∈ H ∧ RankOne g}) :
    H = Subgroup.closure {g | g ∈ H ∧ elementary g} := by
  have e : {g | g ∈ H ∧ RankOne g} = {g | g ∈ H ∧ elementary g} := by
    ext g
    exact ⟨fun p ↦ ⟨p.1,p.2,square_zero (to_line (hs p.1) p.2)⟩,
      fun p ↦ ⟨p.1,p.2.1⟩⟩
  rwa [← e]

end Alternatives
end BUFM.Dwork.Transvections

end
end


-- Positive.ThePublishedAlternativesForGroupsGeneratedByTransvections
section


/-! # Transvection groups in the representations of Eberhard, Theorem 1.4 -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

namespace Alternatives

/-- Eberhard, J. Algebra 653, Theorem 1.4, using the realization
in Section 6.3 for case (5). Cases (3), (4), (6) require only parity.
In (7), (8), (9) keep the dimension and the size of the field. -/
def Published : Prop :=
  ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k],
    2 ≤ Fintype.card ι → ∀ H : Subgroup (GL ι k), H ≤ special ι k →
    Simple H → H = Subgroup.closure {g | g ∈ H ∧ elementary g} →
    ¬ SubfieldCase H →
    linear H ∨ unitary H ∨ Even (Fintype.card ι) ∨ Monomial.realization H ∨
      (Fintype.card ι = 2 ∧ Nat.card k = 9) ∨ (Fintype.card ι = 3 ∧ Nat.card k = 4) ∨
      (Fintype.card ι = 6 ∧ Nat.card k = 4)

theorem Published.derived (P : Published.{u}) : Classification.{u} := by
  intro ι k _ _ _ _ hn H hs hi hg h
  rcases P hn H hs hi (generation hs hg) h with t|t|t|t|t|t|t
  · exact .inl (full t)
  · exact .inr (.inl (isometry t))
  · exact .inr (.inr (.inl t))
  · exact .inr (.inr (.inr (.inl (Monomial.permutation t))))
  · exact .inr (.inr (.inr (.inr (.inl t.1))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl t.1)))))
  exact .inr (.inr (.inr (.inr (.inr (.inr t.1)))))

end Alternatives
end BUFM.Dwork.Transvections

end
end


-- Extended755.E127
section




/-! # Extending the stable values of a sequence of primary characters. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 160000
variable {X Y Z H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup H] {p b : ℕ} [Fact p.Prime]

open Filter
namespace CommonTrace
/-- An ultrafilter extending the cofinal filter on the exponents. -/
def along : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)

theorem large (k : ℕ) : ∀ᶠ n in along, k ≤ n :=
  (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)

theorem finite_choice {α : Type u} [Finite α] {P : α → ℕ → Prop}
    (h : ∀ᶠ n in along, ∃ a : α, P a n) : ∃ a : α, ∀ᶠ n in along, P a n :=
  (Ultrafilter.eventually_exists_iff (f:=along) (P:=P)).mp h

/-- A single element of finite order has only finitely many possible
values under arbitrary characters into the primary target. -/
theorem bounded_values (F : ℕ → X →+ primary p) {x : X} (hx : IsOfFinAddOrder x) :
    ∃ y, ∀ᶠ n in along, F n x = y := by
  let Z := AddSubgroup.zmultiples x
  haveI : Finite Z := hx.finite_zmultiples.to_subtype
  haveI : Finite (Z →+ CompactSupport.Circle) :=
    Nat.finite_of_card_ne_zero (by rw [dual_order];exact Nat.card_pos.ne')
  let v : Z := ⟨x,AddSubgroup.mem_zmultiples x⟩
  let r (n : ℕ) := (primary p).subtype.comp ((F n).comp Z.subtype)
  obtain ⟨a,ha⟩ := finite_choice (P:=fun a n ↦ r n = a)
    (Eventually.of_forall fun n ↦ ⟨r n,rfl⟩)
  obtain ⟨i,hi⟩ := ha.exists
  refine ⟨F i x,ha.mono fun j hj ↦ Subtype.ext ?_⟩
  exact DFunLike.congr_fun (hj.trans hi.symm) v

end CommonTrace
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

open Filter
namespace CommonTrace

variable (F : ℕ → X →+ primary p)

/-- The subgroup on which an eventual value exists. -/
def stable : AddSubgroup X where
  carrier := {x | ∃ y, ∀ᶠ n in along, F n x = y}
  zero_mem' := ⟨0,Eventually.of_forall fun n ↦ map_zero (F n)⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,(ha.and hb).mono fun n hn ↦ by rw [map_add,hn.1,hn.2]⟩
  neg_mem' := by
    rintro x ⟨a,ha⟩
    exact ⟨-a,ha.mono fun n hn ↦ by rw [map_neg,hn]⟩

def value (x : stable F) : primary p :=
  Classical.choose (show ∃ y, ∀ᶠ n in along, F n x.val = y from x.property)

theorem value_spec (x : stable F) : ∀ᶠ n in along, F n x.val = value F x :=
  Classical.choose_spec (show ∃ y, ∀ᶠ n in along, F n x.val = y from x.property)

def stableCharacter : stable F →+ primary p :=
  AddMonoidHom.mk' (value F) fun x y ↦ by
    obtain ⟨i,h,hx,hy⟩ :=
      ((value_spec F (x+y)).and ((value_spec F x).and (value_spec F y))).exists
    rw [← h,← hx,← hy,AddSubgroup.coe_add,map_add]

theorem limit : ∃ f : X →+ primary p,
    ∀ x y, (∀ᶠ n in along, F n x = y) → f x = y := by
  letI := primaryDivisible p
  obtain ⟨f,hf⟩ :=
    (Module.Baer.of_divisible (primary p)).extension_property_addMonoidHom
      (stable F).subtype Subtype.val_injective (stableCharacter F)
  refine ⟨f,fun x y h ↦ ?_⟩
  let t : stable F := ⟨x,y,h⟩
  obtain ⟨i,hi,hj⟩ := ((value_spec F t).and h).exists
  exact (DFunLike.congr_fun hf t).trans (hi.symm.trans hj)

end CommonTrace
end BUFM.Primes.Catalogue.CompactSecond.CharacterComplex
end
end


-- Extended755.E128
section



/-! # The two adjoints for any one finite module survive the same limit. -/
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

open Filter CharacterComplex.CommonTrace
/-- At an intermediate step the functional is defined on all pairs
of cochains. No assertion about all boundaries is made yet. -/
abbrev TestTwo (Ω : Places G U) (q : Function.Surjective π)
    (he : ∀ g, e (π g) = cyclotomic K p g) (A : Action G M) :=
  Lim.two A Ω ≃+ (Segment.HOne (dual A (action q he)) →+ primary p)

abbrev TestThree (Ω : Places G U) (q : Function.Surjective π)
    (he : ∀ g, e (π g) = cyclotomic K p g) (A : Action G M) :=
  Lim.three A Ω ≃+ (invariants (dual A (action q he)) →+ primary p)

def tested (f : Third Ω (Roots K p) →+ primary p)
    (r : TestTwo Ω q he A × TestThree Ω q he A) : Prop :=
  (∀ (x : Lim.changed (compactCycles A Ω)) (z : cocycles (dual A (action q he))),
    r.1 (Lim.clsTwo A Ω x) (qOne _ z) =
      f (fun g h k ↦ z.val g (A g (x.val.1 h k)),
        fun v g h ↦ -z.val (Ω.i v g) (A (Ω.i v g) (x.val.2 v h)))) ∧
  (∀ (x : Lim.changed (thirdCycles A Ω)) (z : invariants (dual A (action q he))),
    r.2 (Lim.clsThree A Ω x) z = f (pushThree z.val x.val))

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

open Filter CharacterComplex.CommonTrace

omit [IsTopologicalGroup G] in
theorem tested_limit [Finite (Lim.two A Ω)] [Finite (Lim.three A Ω)]
    {F : ℕ → Third Ω (Roots K p) →+ primary p} {f : Third Ω (Roots K p) →+ primary p}
    (h : ∀ x y, (∀ᶠ n in along, F n x = y) → f x = y)
    (ht : ∀ᶠ n in along, ∃ r : TestTwo Ω q he A × TestThree Ω q he A, tested (F n) r) :
    ∃ r : TestTwo Ω q he A × TestThree Ω q he A, tested f r := by
  obtain ⟨r,hr⟩ := finite_choice (P:=fun r n ↦ tested (F n) r) ht
  exact ⟨r,fun x z ↦ (h _ _ (hr.mono fun _ hn ↦ (hn.1 x z).symm)).symm,
    fun x z ↦ (h _ _ (hr.mono fun _ hn ↦ (hn.2 x z).symm)).symm⟩

def realize {f : Third Ω (Roots K p) →+ primary p}
    {r : TestTwo Ω q he A × TestThree Ω q he A}
    (ht : ∀ x, f x.val = tr (Lim.clsThree (action q he) Ω x))
    (hr : tested f r) : Duality Ω q he tr A where
  atTwo := r.1
  atThree := r.2
  one x z t heq := (hr.1 x z).trans (by rw [← heq,ht])
  zero x z t heq := (hr.2 x z).trans (by rw [← heq,ht])

end CompactSecond.Infinite
end BUFM.Primes.Catalogue
end
end


-- Extended755.E129
section


/-! # Tests on all roots induced by one finite Tate pairing. -/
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

open Filter CharacterComplex.CommonTrace

variable {w : Lim.three (Tate K e b) Ω →+ primary p}
    {f : Third Ω (Roots K p) →+ primary p}

/-- The raw third cochain over finite roots is included coordinatewise. -/
def embed (K : Type u) [Field K] (Ω : Places G U) (p b : ℕ) [Fact p.Prime] :
    Third Ω (Mu K p b) →+ Third Ω (Roots K p) :=
  AddMonoidHom.mk' (pushThree (inc K p b)) fun x y ↦ by
    apply Prod.ext
    · funext g h k
      exact map_add (inc K p b) _ _
    funext v g h
    exact map_add (inc K p b) _ _

omit [NumberField K] [IsTopologicalGroup G] in
theorem embed_injective : Function.Injective (embed K Ω p b) := by
  intro x y h
  refine Prod.ext ?_ ?_
  · funext a b c
    exact inc_inj K (congrArg (fun z : Third Ω (Roots K p) ↦ z.1 a b c) h)
  funext i a b
  exact inc_inj K (congrArg (fun z : Third Ω (Roots K p) ↦ z.2 i a b) h)

def Covers (w : Lim.three (Tate K e b) Ω →+ primary p)
    (f : Third Ω (Roots K p) →+ primary p) : Prop :=
  (∀ x ∈ Lim.changed (thirdBounds (Tate K e b) Ω), f (embed K Ω p b x) = 0) ∧
    ∀ x, f (embed K Ω p b x.val) = w (Lim.clsThree (Tate K e b) Ω x)

omit [NumberField K] [IsTopologicalGroup G] in
theorem covers_trace (w : Lim.three (Tate K e b) Ω →+ primary p) :
    ∃ f, Covers w f := by
  letI := primaryDivisible p
  obtain ⟨a,ha,h⟩ := extendClass (B:=Lim.changed (thirdBounds (Tate K e b) Ω))
    (C:=Lim.changed (thirdCycles (Tate K e b) Ω)) w
  obtain ⟨f,hf⟩ :=
    (Module.Baer.of_divisible (primary p)).extension_property_addMonoidHom
      (embed K Ω p b) embed_injective a
  exact ⟨f,fun x hx ↦ (DFunLike.congr_fun hf x).trans (ha _ hx),
    fun x ↦ (DFunLike.congr_fun hf x.val).trans (h x)⟩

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

open Filter CharacterComplex.CommonTrace

variable {w : Lim.three (Tate K e b) Ω →+ primary p}
    {f : Third Ω (Roots K p) →+ primary p}

/-- Evaluate a finite perfect pairing with the full Tate dual by
postcomposing its values with the inclusion of the finite roots. -/
theorem Covers.tested_at (h : Covers w f)
    (ha : IsLocallyConstant A) (ht : IsLocallyConstant (Tate K e b))
    (hm : ∀ x : M, p^b • x = 0)
    (Y : Middle Ω ha ht) (hy : Y.trace = w)
    (q : Function.Surjective π) (he : ∀ g, e (π g) = cyclotomic K p g) :
    ∃ r : TestTwo Ω q he A × TestThree Ω q he A, tested f r := by
  let d := dual_action (A:=A) hm q he
  refine ⟨⟨Y.atTwo.trans ((Transport.one d).addMonoidHomCongr (AddEquiv.refl _)),
    Y.atThree.trans ((Transport.zero d).addMonoidHomCongr (AddEquiv.refl _))⟩,?_,?_⟩
  · intro x z
    let y := Transport.cochain (Transport.inverse d) z
    change Y.atTwo (Lim.clsTwo _ _ x) (Transport.first (Transport.inverse d) (qOne _ z)) = _
    rw [Transport.first_apply,Y.one,hy,← h.2]
    change f (pushThree (inc K p b) (Lim.cupOne ha ht x y).val) = _
    rw [Lim.cup_one_formula]
    apply congrArg f
    refine Prod.ext ?_ ?_
    · funext g i j
      exact DFunLike.congr_fun ((fullDual K hm).apply_symm_apply (z.val g)) _
    funext v g i
    change inc K p b (-y.val (Ω.i v g) _) = _
    rw [map_neg]
    exact congrArg Neg.neg
      (DFunLike.congr_fun ((fullDual K hm).apply_symm_apply (z.val (Ω.i v g))) _)
  intro x z
  let y := (Transport.zero d).symm z
  change Y.atThree (Lim.clsThree _ _ x) y = _
  rw [Y.zero,hy,← h.2]
  change f (pushThree (inc K p b) (Lim.cupZero x y).val) = _
  rw [Lim.cup_zero_formula]
  apply congrArg f
  have ee := (fullDual K hm).apply_symm_apply z.val
  exact Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ DFunLike.congr_fun ee _)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ DFunLike.congr_fun ee _)

end CompactSecond.Infinite
end BUFM.Primes.Catalogue
end
end


-- Extended755.E130
section


/-! # One character recovers all pairings from independent finite traces. -/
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

open Filter CharacterComplex.CommonTrace
/-- A single trace for a fixed coefficient ring. No condition relates
the choices at two different exponents. -/
def AtExponent (Ω : Places G U) (K : Type u) [Field K]
    (e : G →* ℤ_[p]) (b : ℕ) : Prop :=
  ∃ w : Lim.three (Tate K e b) Ω →+ primary p,
    ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M),
      ∀ ha : IsLocallyConstant A, (∀ x, p^b • x = (0 : M)) →
      ∀ ht : IsLocallyConstant (Tate K e b),
        Finite (Lim.two A Ω) ∧ Finite (Lim.three A Ω) ∧ ∃ Y : Middle Ω ha ht, Y.trace = w

def CochainsAt (Ω : Places G U) (K : Type u) [Field K]
    (e : G →* ℤ_[p]) (b : ℕ) (f : Third Ω (Roots K p) →+ primary p) : Prop :=
  ∃ w : Lim.three (Tate K e b) Ω →+ primary p, Covers w f ∧
    ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M),
      ∀ ha : IsLocallyConstant A, (∀ x, p^b • x = (0 : M)) →
      ∀ ht : IsLocallyConstant (Tate K e b),
        Finite (Lim.two A Ω) ∧ Finite (Lim.three A Ω) ∧ ∃ Y : Middle Ω ha ht, Y.trace = w

omit [NumberField K] in
theorem AtExponent.sequence (h : ∀ b : ℕ, 0 < b → AtExponent Ω K e b) :
    ∃ F : ℕ → Third Ω (Roots K p) →+ primary p, ∀ n, CochainsAt Ω K e (n+1) (F n) := by
  have goal (n : ℕ) : ∃ f, CochainsAt Ω K e (n+1) f := by
    obtain ⟨w,hw⟩ := h (n+1) (Nat.succ_pos n)
    obtain ⟨f,hf⟩ := covers_trace w
    exact ⟨f,w,hf,hw⟩
  exact Classical.axiomOfChoice goal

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

open Filter CharacterComplex.CommonTrace

theorem one_pair [Finite M] (hl : FiniteLevels e) (ha : IsLocallyConstant A)
    (q : Function.Surjective π) (he : ∀ g, e (π g) = cyclotomic K p g)
    (hm : ∀ x : M, p^b • x = 0)
    {F : ℕ → Third Ω (Roots K p) →+ primary p} {f : Third Ω (Roots K p) →+ primary p}
    (h : ∀ x y, (∀ᶠ n in along, F n x = y) → f x = y)
    (hF : ∀ n, CochainsAt Ω K e (n+1) (F n)) :
    ∃ r : TestTwo Ω q he A × TestThree Ω q he A, tested f r := by
  have more (n : ℕ) (hn : b ≤ n) (x : M) : p^(n+1) • x = 0 := by
    obtain ⟨c,hc⟩ := pow_dvd_pow p (Nat.le_succ_of_le hn)
    rw [hc,mul_comm,mul_smul,hm,smul_zero]
  obtain ⟨_,_,hb⟩ := hF b
  obtain ⟨hf,hg,_⟩ := hb M A ha (more b le_rfl) (scale_lc (hl (b+1)))
  refine tested_limit h ((large b).mono fun n hn ↦ ?_)
  obtain ⟨w,hw,hall⟩ := hF n
  let ht : IsLocallyConstant (Tate K e (n+1)) := scale_lc (hl (n+1))
  obtain ⟨_,_,Y,hY⟩ := hall M A ha (more n hn) ht
  exact hw.tested_at ha ht (more n hn) Y hY q he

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

open Filter CharacterComplex.CommonTrace

theorem same_trace (hl : FiniteLevels e)
    (q : Function.Surjective π) (he : ∀ g, e (π g) = cyclotomic K p g)
    {F : ℕ → Third Ω (Roots K p) →+ primary p}
    (hF : ∀ n, CochainsAt Ω K e (n+1) (F n))
    (hB : ∀ x ∈ Lim.changed (thirdBounds (action q he) Ω),
      ∀ᶠ n in along, F n x = 0) :
    ∃ tr : Lim.three (action q he) Ω →+ primary p,
      ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M),
        IsLocallyConstant A → (∃ b : ℕ, ∀ x, p^b • x = (0 : M)) →
          Nonempty (Duality Ω q he tr A) := by
  obtain ⟨f,hf⟩ := CommonTrace.limit F
  let τ := f.comp (thirdTerm Ω (Roots K p)).subtype
  have hτ : Annihilates (action q he) τ := fun x hx ↦ hf x.val 0 (hB x.val hx)
  refine ⟨asTrace hτ,?_⟩
  rintro M _ _ A ha ⟨b,hb⟩
  obtain ⟨r,hr⟩ := one_pair hl ha q he hb hf hF
  exact ⟨realize (f:=f) (fun x ↦ (asTrace_apply hτ x).symm) hr⟩

end CompactSecond.Infinite
end BUFM.Primes.Catalogue
end
end


-- Extended755.E131
section


/-! # Compactness places each continuous boundary in a finite level. -/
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

open Filter CharacterComplex.CommonTrace
omit [NumberField K] in
theorem eventually_in_level {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {a : X → Roots K p} (ha : IsLocallyConstant a) :
    ∀ᶠ n in along, ∃ c : X → Mu K p (n+1), IsLocallyConstant c ∧
      ∀ x, inc K p (n+1) (c x) = a x := by
  have h : ∀ᶠ n in along, ∀ y ∈ Set.range a, p^(n+1) • y.val = 0 := by
    apply (eventually_all_finite ha.range_finite).mpr
    intro y _
    obtain ⟨b,hb⟩ := exists_addOrderOf_eq_prime_pow_iff.mp y.property
    refine (large b).mono fun n hn ↦ ?_
    obtain ⟨c,hc⟩ := pow_dvd_pow p (Nat.le_succ_of_le hn)
    rw [hc,mul_comm,mul_smul,hb,smul_zero]
  refine h.mono fun n hn ↦ ?_
  let c : X → Mu K p (n+1) := fun x ↦ ⟨(a x).val,hn _ ⟨x,rfl⟩⟩
  refine ⟨c,?_,fun _ ↦ rfl⟩
  have e : Function.invFun (inc K p (n+1)) ∘ a = c :=
    funext fun x ↦ Function.leftInverse_invFun (inc_inj K) (c x)
  rw [← e]
  exact ha.comp _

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

open Filter CharacterComplex.CommonTrace

omit [IsTopologicalGroup G] in
theorem delta_in_level (q : Function.Surjective π) (he : ∀ g, e (π g) = cyclotomic K p g)
    (a : G → G → Mu K p b) (z : LocalOne Ω (Mu K p b)) :
    embed K Ω p b (Lim.deltaTwo (Tate K e b) Ω a z) =
      Lim.deltaTwo (action q he) Ω
        (fun g h ↦ inc K p b (a g h)) (fun v g ↦ inc K p b (z v g)) := by
  have h (g : G) (m : Mu K p b) :
      inc K p b (Tate K e b g m) = action q he g (inc K p b m) :=
    inv_equivariant (inclusion q he b) g m
  change pushThree (inc K p b) _ = _
  refine Prod.ext ?_ ?_
  · funext g i k
    simp only [pushThree,Lim.deltaTwo,d₂,map_add,map_sub,h]
  funext v g i
  simp only [pushThree,Lim.deltaTwo,d₁,MonoidHom.comp_apply,map_neg,map_sub,map_add,h]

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

open Filter CharacterComplex.CommonTrace

theorem eventually_boundary [CompactSpace G] [Finite U] [∀ v, CompactSpace (Ω.D v)]
    (q : Function.Surjective π) (he : ∀ g, e (π g) = cyclotomic K p g)
    {F : ℕ → Third Ω (Roots K p) →+ primary p}
    (hF : ∀ n, CochainsAt Ω K e (n+1) (F n))
    (x : Third Ω (Roots K p)) (hx : x ∈ Lim.changed (thirdBounds (action q he) Ω)) :
    ∀ᶠ n in along, F n x = 0 := by
  obtain ⟨a,ha,z,hz,rfl⟩ := Lim.third_boundaries.mp hx
  have hA := eventually_in_level (show IsLocallyConstant (Function.uncurry a) from ha)
  have hZ : ∀ᶠ n in along, ∀ v, ∃ c : Ω.D v → Mu K p (n+1), IsLocallyConstant c ∧
      ∀ g, inc K p (n+1) (c g) = z v g :=
    eventually_all.mpr fun v ↦ eventually_in_level (hz v)
  refine (hA.and hZ).mono ?_
  rintro n ⟨⟨c,hc,ec⟩,hloc⟩
  choose z' hz' ez using hloc
  have eq := delta_in_level (Ω:=Ω) q he (fun g h ↦ c (g,h)) z'
  have eg : (fun g h ↦ inc K p (n+1) (c (g,h))) = a :=
    funext fun g ↦ funext fun h ↦ ec (g,h)
  have el : (fun v g ↦ inc K p (n+1) (z' v g)) = z :=
    funext fun v ↦ funext (ez v)
  rw [eg,el] at eq
  rw [← eq]
  obtain ⟨w,hw,_⟩ := hF n
  exact hw.1 _ (Lim.third_boundaries.mpr ⟨fun g h ↦ c (g,h),hc,z',hz',rfl⟩)

end CompactSecond.Infinite
end BUFM.Primes.Catalogue
end
end


-- Extended755.E132
section



/-! # Finite traces need no compatibility as the exponent varies. -/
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

open Filter CharacterComplex.CommonTrace

open Reduction

theorem site_compact {R : Infinity K} {a : Place K ⊕ R.W} {J : Subgroup (GK K)}
    (h : Site R a J) : CompactSpace J := by
  cases h with
  | finite v w _ => exact compact_decomp w
  | real i => exact Finite.compactSpace

omit [IsTopologicalGroup G] in
theorem group_compact (q : Restricted S π) : CompactSpace G := by
  haveI := Reduction.compact_galois (K:=K)
  rw [← isCompact_univ_iff,← Set.range_eq_univ.mpr q.quotient.surjective]
  exact isCompact_range q.quotient.continuous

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

open Filter CharacterComplex.CommonTrace

open Reduction

/-- At every positive exponent use finite Tate coefficients. The trace
is allowed to vary arbitrarily as the exponent changes. -/
def Separate (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)), (∀ i, Site R (f i) (d i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]), FiniteLevels e → ∀ _hc : ∀ g, e (π g) = cyclotomic K p g,
      let Ω := collection d q.quotient.continuous
      ∀ b : ℕ, 0 < b → AtExponent Ω K e b

theorem Separate.full (H : Separate K p) : Full K p := by
  intro S hs hp R U _ f hf d hd G _ _ _ _ π q e hl hc
  let Ω := collection d q.quotient.continuous
  haveI : CompactSpace G := group_compact q
  haveI : ∀ v, CompactSpace (Ω.D v) := fun i ↦ site_compact (hd i)
  obtain ⟨F,hF⟩ := AtExponent.sequence (H S hs hp R f hf d hd π q e hl hc)
  exact same_trace hl q.quotient.surjective hc hF
    (eventually_boundary (Ω:=Ω) q.quotient.surjective hc hF)

theorem Separate.middle (H : Separate K p) : MiddleMap K p :=
  H.full.middle

end CompactSecond.Infinite
end BUFM.Primes.Catalogue
end
end
