import CoreBatch00474
import CoreBatch00303
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CoreBatch00299


-- Positive.ChangeOfCoefficientsOnCompactThirdCohomology
section


/-! # Changing the coefficients of a compact class of degree three -/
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

def cycles : thirdCycles A Ω →+ thirdCycles D Ω where
  toFun x := ⟨pushThree i.val x.val,pushThree_cycle i x.property⟩
  map_zero' := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · funext g h k
      exact map_zero i.val
    funext v g h
    exact map_zero i.val
  map_add' x y := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · funext g h k
      exact map_add i.val _ _
    funext v g h
    exact map_add i.val _ _

theorem on_zero (x : thirdCycles A Ω) (h : qThree A Ω x = 0) :
    qThree D Ω (cycles Ω i x) = 0 := by
  apply (Segment.zero_iff _).mpr
  obtain ⟨f,hf,z,hz,hx⟩ := (Segment.zero_iff x).mp h
  refine ⟨fun g h ↦ i.val (f g h),hf.comp i.val,fun v g ↦ i.val (z v g),fun v ↦ (hz v).comp i.val,?_⟩
  change pushThree i.val x.val = _
  rw [hx]
  exact pushThree_boundary i f z

def classes : HCThree A Ω →+ HCThree D Ω :=
  descent _ (onto _ _) ((qThree D Ω).comp (cycles Ω i)) (on_zero Ω i)

theorem classes_apply (x : thirdCycles A Ω) :
    classes Ω i (qThree A Ω x) = qThree D Ω (cycles Ω i x) := by
  unfold classes
  rw [descent_apply]
  rfl

end CompactSecond.Infinite
end BUFM.Primes.Catalogue

end
end


-- Positive.TheSameMapOnTheShiftedConeClasses
section


/-! # The coefficient map in the shifted coordinates of the trace pairing -/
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

def changed : Lim.three A Ω →+ Lim.three D Ω :=
  (Lim.identify _ _).symm.toAddMonoidHom.comp
    ((classes Ω i).comp (Lim.identify _ _).toAddMonoidHom)

def lift (x : Lim.changed (thirdCycles A Ω)) :=
  Lim.reverse _ (cycles Ω i (Lim.forward _ x))

theorem lift_formula (x : Lim.changed (thirdCycles A Ω)) :
    (lift Ω i x).val = pushThree i.val x.val := by
  refine Prod.ext rfl ?_
  funext v g h
  change -i.val (-x.val.2 v g h) = _
  rw [map_neg,neg_neg]
  rfl

theorem apply_changed (x : Lim.changed (thirdCycles A Ω)) :
    changed Ω i (Lim.clsThree A Ω x) = Lim.clsThree D Ω (lift Ω i x) := by
  change (Lim.identify _ _).symm (classes Ω i ((Lim.identify _ _) (cl _ _ x))) = cl _ _ _
  rw [Lim.identify_apply,classes_apply,Lim.inverse_apply]
  rfl

end CompactSecond.Infinite
end BUFM.Primes.Catalogue

end
end


-- Positive.TheDualWithValuesInAllRootsOnABoundedModule
section


/-! # The full Tate dual of a module killed by a power of the prime -/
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

variable (K) (hm : ∀ x : M, p^b • x = 0)

omit [NumberField K] in
theorem inc_inj : Function.Injective (inc K p b) := by
  intro x y hx
  exact Subtype.ext (congrArg (fun z : Roots K p ↦ z.val) hx)

def fullDual (hm : ∀ x : M, p^b • x = 0) :
    (M →+ Mu K p b) ≃+ (M →+ Roots K p) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun f : M →+ Mu K p b ↦ (inc K p b).comp f)
    (fun _ _ ↦ AddMonoidHom.ext fun _ ↦ map_add (inc K p b) _ _)) (by
      constructor
      · exact fun _ _ h ↦ AddMonoidHom.ext fun x ↦ inc_inj K (DFunLike.congr_fun h x)
      intro f
      refine ⟨((Roots K p).subtype.comp f).codRestrict (Mu K p b) ?_,?_⟩
      · intro x
        change p^b • (f x).val = 0
        rw [← AddSubgroup.coe_nsmul,← map_nsmul,hm,map_zero]
        rfl
      exact AddMonoidHom.ext fun _ ↦ rfl)

variable {K} (q : Function.Surjective π) (he : ∀ g, e (π g) = cyclotomic K p g)

omit [TopologicalSpace G] in
theorem dual_action : Equivariant (dual A (Tate K e b)) (dual A (action q he))
    (fullDual K hm).toAddMonoidHom := by
  intro g f
  exact AddMonoidHom.ext fun x ↦ (include_value q he g (f (A g⁻¹ x))).symm

end CompactSecond.Infinite
end BUFM.Primes.Catalogue

end
end


-- Positive.TransportOfInvariantsAndContinuousOneCocycles
section


/-! # Transport of invariants and continuous one-cocycles -/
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
namespace Transport
variable {j : M ≃+ N} (hj : Equivariant A D j.toAddMonoidHom)

omit [TopologicalSpace G] in
theorem inverse (hj : Equivariant A D j.toAddMonoidHom) :
    Equivariant D A j.symm.toAddMonoidHom := by
  intro g y
  change j.symm (D g y) = A g (j.symm y)
  apply j.injective
  rw [j.apply_symm_apply]
  exact ((hj g (j.symm y)).trans (by change D g (j (j.symm y)) = _; rw [j.apply_symm_apply])).symm

def fixed (hj : Equivariant A D j.toAddMonoidHom) : invariants A →+ invariants D :=
  (j.toAddMonoidHom.comp (invariants A).subtype).codRestrict _ fun x ↦
    (mem_invariants _).mpr fun g ↦ (hj g x.val).symm.trans
      (congrArg j ((mem_invariants _).mp x.property g))

def zero (hj : Equivariant A D j.toAddMonoidHom) : invariants A ≃+ invariants D :=
  { fixed hj with
    invFun := fixed (inverse hj)
    left_inv := fun x ↦ Subtype.ext (j.symm_apply_apply x.val)
    right_inv := fun x ↦ Subtype.ext (j.apply_symm_apply x.val) }

def cochain (hj : Equivariant A D j.toAddMonoidHom) : cocycles A →+ cocycles D where
  toFun x := ⟨fun g ↦ j (x.val g),x.property.1.comp j,fun g h ↦ by
    have H := congrArg j.toAddMonoidHom (x.property.2 g h)
    simpa only [d₁,map_zero,map_add,map_sub,hj g] using H⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero j)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add j _ _)

end Transport
end CompactSecond.Infinite
end BUFM.Primes.Catalogue

end
end


-- Positive.TransportOfClassesOfContinuousOneCocycles
section


/-! # Cohomology of the transported dual in degree one -/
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
namespace Transport
variable {j : M ≃+ N} (hj : Equivariant A D j.toAddMonoidHom)

def first (hj : Equivariant A D j.toAddMonoidHom) : Segment.HOne A →+ Segment.HOne D :=
  descent (qOne A) (onto _ _) ((qOne D).comp (cochain hj)) (by
    intro x h
    apply (Segment.zero_iff _).mpr
    obtain ⟨m,hm⟩ := (Segment.zero_iff x).mp h
    refine ⟨j m,?_⟩
    funext g
    change D g (j m) - j m = j.toAddMonoidHom (x.val g)
    rw [← hm]
    change _ = j.toAddMonoidHom (A g m - m)
    rw [map_sub,hj]
    rfl)

theorem first_apply (hj : Equivariant A D j.toAddMonoidHom) (x : cocycles A) :
    first hj (qOne A x) = qOne D (cochain hj x) := by
  unfold first
  rw [descent_apply]
  rfl

theorem left (hj : Equivariant A D j.toAddMonoidHom) (x : Segment.HOne A) :
    first (inverse hj) (first hj x) = x := by
  obtain ⟨y,rfl⟩ := onto (dZero A).range (cocycles A) x
  rw [first_apply,first_apply]
  exact congrArg (qOne A) (Subtype.ext (funext fun g ↦ j.symm_apply_apply (y.val g)))

def one (hj : Equivariant A D j.toAddMonoidHom) : Segment.HOne A ≃+ Segment.HOne D :=
  { first hj with
    invFun := first (inverse hj)
    left_inv := left hj
    right_inv := left (inverse hj) }

end Transport
end CompactSecond.Infinite
end BUFM.Primes.Catalogue

end
end


-- Positive.DualityWithTheDivisibleTraceAndFullTateDual
section


/-! # The compact support pairing with the divisible trace module -/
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
variable (q : Function.Surjective π) (he : ∀ g, e (π g) = cyclotomic K p g)
    (tr : Lim.three (action q he) Ω →+ primary p)

/-- The middle isomorphism in Lim's Theorem 4.2.6 at degrees two and three,
in the cochain convention of Section 4.2, using a common trace. -/
structure Duality (tr : Lim.three (action q he) Ω →+ primary p) (A : Action G M) where
  atTwo : Lim.two A Ω ≃+ (Segment.HOne (dual A (action q he)) →+ primary p)
  atThree : Lim.three A Ω ≃+ (invariants (dual A (action q he)) →+ primary p)
  one : ∀ (x : Lim.changed (compactCycles A Ω)) (z : cocycles (dual A (action q he)))
    (t : Lim.changed (thirdCycles (action q he) Ω)),
    t.val = (fun g h k ↦ z.val g (A g (x.val.1 h k)),
      fun v g h ↦ -z.val (Ω.i v g) (A (Ω.i v g) (x.val.2 v h))) →
      atTwo (Lim.clsTwo A Ω x) (qOne _ z) = tr (Lim.clsThree _ Ω t)
  zero : ∀ (x : Lim.changed (thirdCycles A Ω)) (z : invariants (dual A (action q he)))
    (t : Lim.changed (thirdCycles (action q he) Ω)),
    t.val = pushThree z.val x.val →
      atThree (Lim.clsThree A Ω x) z = tr (Lim.clsThree _ Ω t)

end CompactSecond.Infinite
end BUFM.Primes.Catalogue

end
end


-- Positive.TheFiniteCupProductsFromTheSingleDivisibleTrace
section


/-! # The two cup products restricted along the inclusion of finite roots -/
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
variable (q : Function.Surjective π) (he : ∀ g, e (π g) = cyclotomic K p g)
    (tr : Lim.three (action q he) Ω →+ primary p)

variable {q he tr Ω} [IsTopologicalGroup G]

def Duality.restrict (H : Duality Ω q he tr A) (hm : ∀ x : M, p^b • x = 0)
    (ha : IsLocallyConstant A) (hd : IsLocallyConstant (Tate K e b)) :
    Middle Ω ha hd where
  trace := tr.comp (changed Ω (inclusion q he b))
  atTwo := H.atTwo.trans
    ((Transport.one (dual_action hm q he)).symm.addMonoidHomCongr (AddEquiv.refl _))
  atThree := H.atThree.trans
    ((Transport.zero (dual_action hm q he)).symm.addMonoidHomCongr (AddEquiv.refl _))
  one x y := by
    change H.atTwo (Lim.clsTwo _ _ x)
      (Transport.first (dual_action hm q he) (qOne _ y)) =
      tr (changed Ω (inclusion q he b) (Lim.clsThree _ _ _))
    rw [Transport.first_apply,apply_changed]
    apply H.one
    rw [lift_formula,Lim.cup_one_formula]
    refine Prod.ext rfl ?_
    funext v g h
    exact map_neg (inc K p b) _
  zero x y := by
    change H.atThree (Lim.clsThree _ _ x)
      (Transport.fixed (dual_action hm q he) y) =
      tr (changed Ω (inclusion q he b) (Lim.clsThree _ _ _))
    rw [apply_changed]
    apply H.zero
    rw [lift_formula,Lim.cup_zero_formula]
    rfl

end CompactSecond.Infinite
end BUFM.Primes.Catalogue

end
end


-- Positive.PoitouTateDualityWithTheFullTraceModule
section


/-! # Poitou--Tate duality for all finite modules with a single trace map -/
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

/-- Lim 4.2.6 with finite modules and full Tate dual. For this collection
of local restriction maps, use the same trace in both degrees, at every
exponent and for every finite primary module. -/
def Full (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)), (∀ i, Site R (f i) (d i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]), FiniteLevels e → ∀ hc : ∀ g, e (π g) = cyclotomic K p g,
      let Ω := collection d q.quotient.continuous
      ∃ tr : Lim.three (action q.quotient.surjective hc) Ω →+ primary p,
        ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M),
          IsLocallyConstant A → (∃ b : ℕ, ∀ x, p^b • x = (0 : M)) →
          Nonempty (Duality Ω q.quotient.surjective hc tr A)

theorem Full.finite (H : Full K p) : Shifted K p := by
  intro S hs hp R U _ f hf d hd G _ _ _ _ π q e hl hc b _ M _ _ A ha hm
  obtain ⟨tr,h⟩ := H S hs hp R f hf d hd π q e hl hc
  obtain ⟨X⟩ := h M A ha ⟨b,hm⟩
  exact ⟨X.restrict hm ha (scale_lc (hl b))⟩

end CompactSecond.Infinite
end BUFM.Primes.Catalogue

end
end


-- Positive.ExtendingTheClosedUnitBallToAnAlgebraicExtension
section




/-! # The extension of a valuation ring with unchanged intersection -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open IsLocalRing Coefficient.RationalOrder
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

namespace NormExtension
variable {F C : Type u} [NormedField F] [Field C] [Algebra F C]

theorem extension (R : ValuationSubring F) :
    ∃ A : ValuationSubring C, ∀ x : F, algebraMap F C x ∈ A ↔ x ∈ R := by
  let f : R →+* C := (algebraMap F C).comp R.toSubring.subtype
  obtain ⟨A,h,hf⟩ := exists_factor_valuationRing f
  refine ⟨A,fun x ↦ ⟨fun hx ↦ ?_,fun hx ↦ h ⟨x,hx⟩⟩⟩
  rcases R.mem_or_inv_mem x with hr|hr
  · exact hr
  by_cases hz : x = 0
  · rw [hz]
    exact R.zero_mem
  let y : R := ⟨x⁻¹,hr⟩
  have hu : IsUnit y := by
    apply isUnit_of_map_unit (f.codRestrict A.toSubring h)
    apply isUnit_of_mul_eq_one _ (⟨algebraMap F C x,hx⟩ : A)
    apply Subtype.ext
    change algebraMap F C x⁻¹ * algebraMap F C x = 1
    rw [← map_mul,inv_mul_cancel₀ hz,map_one]
  obtain ⟨z,hz'⟩ := isUnit_iff_exists_inv.mp hu
  have eq : x⁻¹ * (z:F) = 1 := congrArg R.toSubring.subtype hz'
  exact (mul_left_cancel₀ (inv_ne_zero hz) (eq.trans (inv_mul_cancel₀ hz).symm)) ▸ z.prop

end NormExtension
end BUFM.PositiveBG.Specialization

end
end


-- Positive.ComparisonOnTheGroundFieldFromTheClosedBall
section


/-! # Comparison of values on the original field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open IsLocalRing Coefficient.RationalOrder
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

namespace NormExtension
variable {F C : Type u} [NormedField F] [Field C] [Algebra F C]

structure Compatible (F C : Type u) [NormedField F] [Field C] [Algebra F C] where
  ring : ValuationSubring C
  ball : ∀ x : F, ring.valuation (algebraMap F C x) ≤ 1 ↔ ‖x‖ ≤ 1

namespace Compatible
variable (D : Compatible F C)

theorem exists_ring [IsUltrametricDist F] : Nonempty (Compatible F C) := by
  obtain ⟨A,h⟩ := extension (C:=C) (NormedField.valuation (K:=F)).valuationSubring
  refine ⟨A,fun x ↦ ?_⟩
  rw [A.valuation_le_one_iff,h,Valuation.mem_valuationSubring_iff]
  exact NNReal.coe_le_coe.symm

theorem base (x y : F) :
    D.ring.valuation (algebraMap F C x) ≤ D.ring.valuation (algebraMap F C y) ↔
    ‖x‖ ≤ ‖y‖ := by
  by_cases hy : y = 0
  · simp [hy]
  have hp := D.ball (x/y)
  rw [map_div₀,map_div₀,div_le_iff₀ (D.ring.valuation.pos_iff.mpr (by simpa using hy)),one_mul,
    norm_div,div_le_iff₀ (norm_pos_iff.mpr hy),one_mul] at hp
  exact hp

end Compatible

end NormExtension
end BUFM.PositiveBG.Specialization

end
end


-- Positive.AnAbsoluteValueDeterminedByOnePositivePower
section



/-! # Representing an absolute value by a positive power -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open IsLocalRing Coefficient.RationalOrder
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

namespace NormExtension
variable {F C : Type u} [NormedField F] [Field C] [Algebra F C]
namespace Compatible
variable (D : Compatible F C) {x y : C} {r s : ℝ}

def Represents (x : C) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ n : ℕ, n ≠ 0 ∧ ∃ a : F,
    D.ring.valuation x ^ n = D.ring.valuation (algebraMap F C a) ∧ r ^ n = ‖a‖

theorem represents_base (a : F) : D.Represents (algebraMap F C a) ‖a‖ :=
  ⟨norm_nonneg _,1,one_ne_zero,a,pow_one _,pow_one _⟩

theorem has_value [Algebra.IsAlgebraic F C] (x : C) : ∃ r, D.Represents x r := by
  by_cases hx : x = 0
  · exact ⟨‖(0:F)‖,by rw [hx,← map_zero (algebraMap F C)]; exact D.represents_base 0⟩
  let v := D.ring.valuation
  obtain ⟨a,b,_,hb,i,j,hij,h⟩ := coefficients v (algebraMap F C).injective hx
    (Algebra.IsAlgebraic.isAlgebraic x)
  have hn := (Nat.sub_pos_of_lt hij).ne'
  refine ⟨_,Real.rpow_nonneg (norm_nonneg (a/b)) _,j-i,hn,a/b,?_,
    Real.rpow_inv_natCast_pow (norm_nonneg (a/b)) hn⟩
  have hb' : v (algebraMap F C b) ≠ 0 := by simp [hb]
  apply mul_left_cancel₀ (pow_ne_zero i (mt v.zero_iff.mp hx))
  apply mul_left_cancel₀ hb'
  rw [← pow_add,Nat.add_sub_of_le hij.le,← h,mul_left_comm (v _),
    map_div₀,map_div₀,mul_div_cancel₀ _ hb',mul_comm]

end Compatible
end NormExtension
end BUFM.PositiveBG.Specialization

end
end


-- Positive.TheOrderAndProductRulesForTheExtendedValue
section


/-! # Order and multiplication after passage to a common exponent -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open IsLocalRing Coefficient.RationalOrder
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

namespace NormExtension
variable {F C : Type u} [NormedField F] [Field C] [Algebra F C]
namespace Compatible
variable (D : Compatible F C) {x y : C} {r s : ℝ}

variable {D}

theorem Represents.compare (h : D.Represents x r) (g : D.Represents y s) :
    r ≤ s ↔ D.ring.valuation x ≤ D.ring.valuation y := by
  obtain ⟨hr,n,hn,a,hx,ha⟩ := h
  obtain ⟨hs,m,hm,b,hy,hb⟩ := g
  have ht := mul_ne_zero hn hm
  have H := D.base (a^m) (b^n)
  rw [map_pow,map_pow,map_pow,map_pow,← hx,← hy,norm_pow,norm_pow,← ha,← hb,
    ← pow_mul,← pow_mul,← pow_mul,← pow_mul,mul_comm m n,
    pow_le_pow_iff_left₀ bot_le bot_le ht,pow_le_pow_iff_left₀ hr hs ht] at H
  exact H.symm

theorem Represents.mul (h : D.Represents x r) (g : D.Represents y s) :
    D.Represents (x*y) (r*s) := by
  obtain ⟨hr,n,hn,a,hx,ha⟩ := h
  obtain ⟨hs,m,hm,b,hy,hb⟩ := g
  refine ⟨mul_nonneg hr hs,n*m,mul_ne_zero hn hm,a^m*b^n,?_,?_⟩
  · rw [map_mul,mul_pow,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,← hx,← hy,
      ← pow_mul,← pow_mul,mul_comm m n]
  rw [mul_pow,norm_mul,norm_pow,norm_pow,← ha,← hb,← pow_mul,← pow_mul,mul_comm m n]

end Compatible
end NormExtension
end BUFM.PositiveBG.Specialization

end
end


-- Positive.TheExtendedRealAbsoluteValueOnAnAlgebraicField
section


/-! # The multiplicative nonarchimedean absolute value -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open IsLocalRing Coefficient.RationalOrder
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

namespace NormExtension
variable {F C : Type u} [NormedField F] [Field C] [Algebra F C]
namespace Compatible
variable (D : Compatible F C) {x y : C} {r s : ℝ}

variable [Algebra.IsAlgebraic F C]

def magnitude (x : C) : ℝ := (D.has_value x).choose

theorem valid (x : C) : D.Represents x (D.magnitude x) := (D.has_value x).choose_spec

theorem magnitude_eq (h : D.Represents x r) : D.magnitude x = r :=
  le_antisymm (((D.valid x).compare h).mpr le_rfl) ((h.compare (D.valid x)).mpr le_rfl)

theorem magnitude_zero : D.magnitude 0 = 0 := by
  simpa only [map_zero,norm_zero] using D.magnitude_eq (D.represents_base 0)

theorem triangle (x y : C) : D.magnitude (x+y) ≤ max (D.magnitude x) (D.magnitude y) := by
  have h := D.ring.valuation.map_add x y
  rcases le_total (D.ring.valuation x) (D.ring.valuation y) with hxy|hyx
  · exact le_max_of_le_right (((D.valid _).compare (D.valid _)).mpr
      (h.trans (max_le hxy le_rfl)))
  exact le_max_of_le_left (((D.valid _).compare (D.valid _)).mpr
    (h.trans (max_le le_rfl hyx)))

def absolute : AbsoluteValue C ℝ where
  toFun := D.magnitude
  nonneg' x := (D.valid x).1
  map_mul' x y := D.magnitude_eq ((D.valid x).mul (D.valid y))
  eq_zero' x := by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ D.magnitude_zero⟩
    have ht : D.ring.valuation x ≤ D.ring.valuation 0 := by
      rw [← (D.valid x).compare (D.valid 0),h,D.magnitude_zero]
    rw [map_zero] at ht
    exact D.ring.valuation.zero_iff.mp (le_antisymm ht bot_le)
  add_le' x y := (D.triangle x y).trans
    (max_le (le_add_of_nonneg_right (D.valid y).1) (le_add_of_nonneg_left (D.valid x).1))

end Compatible
end NormExtension
end BUFM.PositiveBG.Specialization

end
end


-- Positive.TheIsometricAlgebraStructureOnTheAlgebraicExtension
section


/-! # The field extension as a normed algebra -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open IsLocalRing Coefficient.RationalOrder
universe u
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

namespace NormExtension
variable {F C : Type u} [NormedField F] [Field C] [Algebra F C]
namespace Compatible
variable (D : Compatible F C) {x y : C} {r s : ℝ}

variable [Algebra.IsAlgebraic F C]

theorem isometry (a : F) : D.absolute (algebraMap F C a) = ‖a‖ :=
  D.magnitude_eq (D.represents_base a)

def algebra : letI := D.absolute.toNormedField
    NormedAlgebra F C :=
  letI := D.absolute.toNormedField
  ⟨fun a x ↦ by
    rw [Algebra.smul_def,norm_mul]
    exact (congrArg (fun r ↦ r * ‖x‖) (D.isometry a)).le⟩

end Compatible
end NormExtension
end BUFM.PositiveBG.Specialization

end
end


-- Positive.TheDirectSumOfSplitWeilActionsIsSplit
section


/-! # The direct sum of semisimple representations -/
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
theorem Object.sum_split (hA : Split A.act) (hB : Split B.act) : Split (A.sum B).act := by
  intro U hU
  let i := LinearMap.inl F A.space B.space
  let q := LinearMap.snd F A.space B.space
  have hs : Stable A.act (Submodule.comap i U) := by
    intro g x hx
    change i (A.act g x) ∈ U
    have he : i (A.act g x) = (A.sum B).act g (i x) :=
      Prod.ext rfl (map_zero (B.act g)).symm
    rw [he]
    exact hU g _ hx
  have ht : Stable B.act (Submodule.map q U) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,hU g x hx,rfl⟩
  obtain ⟨S,hS,hX⟩ := hA _ hs
  obtain ⟨T,hT,hY⟩ := hB _ ht
  refine ⟨S.prod T,?_,rectangular_complement U S T hX hY⟩
  intro g x hx
  have hm := Submodule.mem_prod.mp hx
  exact Submodule.mem_prod.mpr ⟨hS g _ hm.1,hT g _ hm.2⟩

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.SemisimplificationByInductionOnTheDimension
section



/-! # Existence of a split graded Weil representation -/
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
theorem Object.graded_exists (A : Object G F) : ∃ B, Semisimplifies A B := by
  by_cases hs : Split A.act
  · exact ⟨A,Graded.iso ⟨LinearEquiv.refl _ _,fun _ _ ↦ rfl⟩,hs⟩
  have hx : ∃ U : Submodule F A.space, Stable A.act U ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra! bad
    apply hs
    intro U hU
    by_cases hb : U = ⊥
    · subst U
      exact ⟨⊤,fun _ _ _ ↦ trivial,isCompl_bot_top⟩
    · have ht := bad U hU hb
      subst U
      refine ⟨⊥,?_,isCompl_top_bot⟩
      intro g x hx
      change x = 0 at hx
      rw [hx,map_zero]
      exact Submodule.zero_mem _
  obtain ⟨U,hU,hb,ht⟩ := hx
  have h₁ : finrank F U < finrank F A.space := Submodule.finrank_lt ht
  have h₂ : finrank F (A.space ⧸ U) < finrank F A.space := by
    have hu := U.finrank_quotient_add_finrank
    have hp := Submodule.one_le_finrank_iff.mpr hb
    omega
  obtain ⟨X,hX,hS⟩ := (A.sub U hU).graded_exists
  obtain ⟨Y,hY,hT⟩ := (A.quotient U hU).graded_exists
  exact ⟨X.sum Y,Graded.step (A.sequence U hU) (X.sum_sequence Y) (X.sum_sequence_splits Y) hX hY,
    Object.sum_split hS hT⟩
termination_by finrank F A.space
decreasing_by
  · exact h₁
  · exact h₂

end BUFM.Isobaric.WeilFactors

end
end
