import CoreBatch10446
import CoreBatch10344
import CoreBatch10447
import CoreBatch00297
import CoreBatch10401
import CoreBatch10419
import CoreBatch10397
import CoreBatch10393
import CoreBatch10428
import CoreBatch10402
import CoreBatch10413
import CoreBatch10269
import CoreBatch00741


-- Positive.TheReversedTwistOnTheGeometricFibreOfTheRealPencil
section



/-! # Diagonal and reversal before Frobenius in even rank -/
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
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

attribute [local instance] Sheaf.atPrimeField Sheaf.residueField

namespace PrimeAction
variable (T : PrimeAction G p) (Z : LinePaths π m)

def geometricGood (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      AtGood fun z : Frobenius L ↦
        (∀ w, Above w z.v → ∀ g, InertiaAt w g → T.s (Z.path Y x hx g) = 1) ∧
        ∀ h : ReductionAt z.v x m,
          Nonempty (Hypersurface.Geometric.Formula false m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) (T.rational (Z.path Y x hx z.φ⁻¹))
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))

theorem geometricGood.rational {hω : IsPrimitiveRoot ω m}
    (h : T.geometricGood Z hω) : T.at_good Z hω := by
  intro L _ _ _ Y hr x hx
  obtain ⟨S,hS,hs⟩ := h Y hr x hx
  refine ⟨S,hS,fun z hz ↦ ⟨(hs z hz).1,?_⟩⟩
  intro h
  obtain ⟨D⟩ := (hs z hz).2 h
  exact ⟨D.rational (Hypersurface.cast_zero (v:=z.v)
    (down z))⟩
end PrimeAction
end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.ExtendingFilteredRingHomomorphismsToCompletions
section


/-! # Adic extension of a filtered homomorphism over different rings -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
open AdicCompletion BUFM.TameGeometry BUFM.Incidence.Completion
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {I : Ideal R} {J : Ideal S}
    {L : Ideal T} {f : R →+* S} {g : S →+* T} {m n : ℕ}
def prolong (h : Ideal.map f I ≤ J) : AdicCompletion I R →+* AdicCompletion J S where
  toFun x := (lifts_element h x).choose
  map_zero' := by
    apply same_values
    intro n
    rw [_root_.map_zero]
    exact ((lifts_element h _).choose_spec n 0 (by rw [_root_.map_zero,_root_.map_zero])).trans
      (by rw [_root_.map_zero,_root_.map_zero])
  map_one' := by
    apply same_values
    intro n
    rw [map_one]
    exact ((lifts_element h _).choose_spec n 1 (by rw [map_one,map_one])).trans
      (by rw [map_one,map_one])
  map_add' x y := by
    apply same_values
    intro n
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (evalₐ I n y)
    rw [map_add,(lifts_element h x).choose_spec n a ha.symm,
      (lifts_element h y).choose_spec n b hb.symm]
    exact ((lifts_element h _).choose_spec n (a+b) (by rw [map_add,map_add,ha,hb])).trans
      (by rw [map_add,map_add])
  map_mul' x y := by
    apply same_values
    intro n
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (evalₐ I n y)
    rw [map_mul,(lifts_element h x).choose_spec n a ha.symm,
      (lifts_element h y).choose_spec n b hb.symm]
    exact ((lifts_element h _).choose_spec n (a*b) (by rw [map_mul,map_mul,ha,hb])).trans
      (by rw [map_mul,map_mul])


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.ProlongationOnDenseElementsAndInvariantSubrings
section


/-! # Prolongation on the original ring and on fixed subrings -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
open AdicCompletion hiding map_zero
open BUFM.TameGeometry BUFM.Incidence.Completion
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {I : Ideal R} {J : Ideal S}
    {L : Ideal T} {f : R →+* S} {g : S →+* T} {m n : ℕ}
theorem prolong_jet (h : Ideal.map f I ≤ J) (x : AdicCompletion I R) (n : ℕ) (a : R)
    (ha : evalₐ I n x = Ideal.Quotient.mk (I ^ n) a) :
    evalₐ J n (prolong h x) = Ideal.Quotient.mk (J ^ n) (f a) :=
  (lifts_element h x).choose_spec n a ha

theorem prolong_base (h : Ideal.map f I ≤ J) (a : R) :
    prolong h (toCompletion I a) = toCompletion J (f a) := by
  apply same_values
  intro n
  exact prolong_jet h _ n a rfl

theorem prolong_fixed {s : S →+* S} (h : Ideal.map f I ≤ J)
    (u : Ideal.map s J ≤ J) (e : ∀ a, s (f a) = f a) (x : AdicCompletion I R) :
    prolong u (prolong h x) = prolong h x := by
  apply same_values
  intro n
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
  have v := prolong_jet h x n a ha.symm
  rw [prolong_jet u _ _ _ v,e,v]

theorem prolong_left_inverse {s : S →+* R} (h : Ideal.map f I ≤ J)
    (u : Ideal.map s J ≤ I) (e : ∀ a, s (f a) = a) :
    Function.LeftInverse (prolong u) (prolong h) := by
  intro x
  apply same_values
  intro n
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
  rw [prolong_jet u _ _ _ (prolong_jet h x n a ha.symm),e,ha]


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.ReadingSmallerJetsFromARepresentativeAndDetectingZero
section


/-! # Detection of nonzero elements of the adic completion -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
open AdicCompletion hiding map_zero
open BUFM.TameGeometry BUFM.Incidence.Completion
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {I : Ideal R} {J : Ideal S}
    {L : Ideal T} {f : R →+* S} {g : S →+* T} {m n : ℕ}
theorem read_lower (x : AdicCompletion I R) {a : R} (h : m ≤ n)
    (e : evalₐ I n x = Ideal.Quotient.mk (I ^ n) a) :
    evalₐ I m x = Ideal.Quotient.mk (I ^ m) a := by
  obtain ⟨u,rfl⟩ := mk_surjective I R x
  rw [evalₐ_mk] at e ⊢
  have h₀ := u.prop h
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq] at h₀
  exact h₀.trans (congrArg (Ideal.Quotient.factor (Ideal.pow_le_pow_right h)) e)

theorem read_nonzero {x : AdicCompletion I R} (hx : x ≠ 0) :
    ∃ m, evalₐ I m x ≠ 0 := by
  by_contra! h
  exact hx (same_values fun n ↦ (h n).trans (map_zero _).symm)

theorem faithful_completion {π : R} (hI : I = Ideal.span {π})
    (h : ∀ x : R, (∀ n : ℕ, π^n ∣ x) → x = 0) : Function.Injective (toCompletion I) := by
  intro a b e
  apply sub_eq_zero.mp
  apply h
  intro n
  have he : Ideal.Quotient.mk (I^n) a = Ideal.Quotient.mk (I^n) b :=
    congrArg (evalₐ I n) e
  rw [Ideal.Quotient.eq,hI,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at he
  exact he


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.ProductsAtTheSumOfTwoPrecisionBounds
section


/-! # Nonvanishing of products in a valuation ring at finite precision -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
open AdicCompletion hiding map_zero
open BUFM.TameGeometry BUFM.Incidence.Completion
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {I : Ideal R} {J : Ideal S}
    {L : Ideal T} {f : R →+* S} {g : S →+* T} {m n : ℕ}
theorem splits_product [IsDomain R] (ht : ∀ a b : R, a ∣ b ∨ b ∣ a)
    {a b π : R} (h : π ^ (m+n) ∣ a*b) : π^m ∣ a ∨ π^n ∣ b := by
  by_cases ha : π^m ∣ a
  · exact Or.inl ha
  have hn : a ≠ 0 := fun e ↦ ha (e.symm ▸ dvd_zero _)
  obtain ⟨c,hc⟩ := (ht (π^m) a).resolve_left ha
  obtain ⟨d,hd⟩ := h
  rw [pow_add,hc,mul_assoc,mul_assoc] at hd
  exact Or.inr ⟨c*d,(mul_left_cancel₀ hn hd).trans (by ac_rfl)⟩

theorem jet_zero_iff {π a : R} (hI : I = Ideal.span {π}) :
    Ideal.Quotient.mk (I^n) a = 0 ↔ π^n ∣ a := by
  rw [Ideal.Quotient.eq_zero_iff_mem,hI,Ideal.span_singleton_pow,Ideal.mem_span_singleton]


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.TheCompletionOfASeparatedValuationDomainIsADomain
section


/-! # No zero divisors in the completion along a principal ideal -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
open AdicCompletion hiding map_zero
open BUFM.TameGeometry BUFM.Incidence.Completion
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {I : Ideal R} {J : Ideal S}
    {L : Ideal T} {f : R →+* S} {g : S →+* T} {m n : ℕ}
theorem complete_domain [IsDomain R] (ht : ∀ a b : R, a ∣ b ∨ b ∣ a)
    {π : R} (hI : I = Ideal.span {π})
    (hinj : Function.Injective (toCompletion I)) :
    IsDomain (AdicCompletion I R) := by
  letI := hinj.nontrivial
  suffices NoZeroDivisors (AdicCompletion I R) from NoZeroDivisors.to_isDomain _
  constructor
  intro x y hxy
  by_contra! h
  obtain ⟨m,hm⟩ := read_nonzero h.1
  obtain ⟨n,hn⟩ := read_nonzero h.2
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I (m+n) x)
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (evalₐ I (m+n) y)
  have hz := congrArg (evalₐ I (m+n)) hxy
  rw [map_mul,map_zero,← ha,← hb,← map_mul,jet_zero_iff hI] at hz
  rcases splits_product ht hz with h₁|h₂
  · exact hm ((read_lower x (Nat.le_add_right m n) ha.symm).trans ((jet_zero_iff hI).mpr h₁))
  · exact hn ((read_lower y (Nat.le_add_left n m) hb.symm).trans ((jet_zero_iff hI).mpr h₂))


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.MaximalIdealAndResidueFieldOfANoetherianLocalCompletion
section


/-! # The maximal ideal of a local completion and its contraction -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
open AdicCompletion hiding map_zero
open BUFM.TameGeometry BUFM.Incidence.Completion
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
abbrev Hat (R : Type u) [CommRing R] [IsLocalRing R] := AdicCompletion (maximalIdeal R) R

theorem local_hat (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    IsLocalRing (Hat R) := by
  letI := BUFM.Incidence.Completion.complete (maximalIdeal R)
  letI := maximal (maximalIdeal.isMaximal R)
  exact isLocalRing_of_isAdicComplete_maximal (extension (maximalIdeal R))

attribute [local instance] local_hat

theorem ideal_hat : maximalIdeal (Hat R) = extension (maximalIdeal R) :=
  (eq_maximalIdeal (maximal (maximalIdeal.isMaximal R))).symm

theorem complete_hat (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    IsAdicComplete (maximalIdeal (Hat R)) (Hat R) := by
  rw [ideal_hat]
  exact BUFM.Incidence.Completion.complete _

theorem kernel_first : RingHom.ker (evalₐ (maximalIdeal R) 1).toRingHom =
    maximalIdeal (Hat R) := by
  rw [kernel_eval,pow_one,ideal_hat]

theorem center_hat (x : R) :
    toCompletion (maximalIdeal R) x ∈ maximalIdeal (Hat R) ↔ x ∈ maximalIdeal R := by
  rw [← kernel_first,RingHom.mem_ker]
  change Ideal.Quotient.mk (maximalIdeal R ^ 1) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,pow_one]


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.AlgebraicClosednessSurvivesCompletionOfALocalRing
section


/-! # Residue isomorphism and separatedness of the local ring -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
open AdicCompletion hiding map_zero
open BUFM.TameGeometry BUFM.Incidence.Completion
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
attribute [local instance] local_hat

def residue_hat : ResidueField (Hat R) ≃+* ResidueField R :=
  (Ideal.quotEquivOfEq kernel_first.symm).trans
    ((RingHom.quotientKerEquivOfSurjective
      (f:=(evalₐ (maximalIdeal R) 1).toRingHom) (by
        intro x
        obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
        exact ⟨toCompletion _ a,rfl⟩)).trans (Ideal.quotEquivOfEq (pow_one _)))

theorem closed_hat (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAlgClosed (ResidueField R)] : IsAlgClosed (ResidueField (Hat R)) :=
  IsAlgClosed.of_ringEquiv _ _ residue_hat.symm

theorem injective_hat : Function.Injective (toCompletion (maximalIdeal R)) := by
  intro a b he
  apply sub_eq_zero.mp
  apply IsHausdorff.haus' (I:=maximalIdeal R)
  intro n
  rw [SModEq.sub_mem,sub_zero,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq]
  exact congrArg (evalₐ (maximalIdeal R) n) he


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.TheCompletionOfADiscreteValuationRingIsAgainDiscrete
section



/-! # The discrete valuation on the completion -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
open AdicCompletion hiding map_zero
open BUFM.TameGeometry BUFM.Incidence.Completion
attribute [local instance] local_hat complete_hat
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
theorem parameter_hat {π : R} (hπ : Irreducible π) :
    Ideal.span {toCompletion (maximalIdeal R) π} = maximalIdeal (Hat R) := by
  have e := congrArg (Ideal.map (toCompletion (maximalIdeal R)))
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ)
  rw [Ideal.map_span, Set.image_singleton] at e
  exact e.symm.trans ideal_hat.symm

theorem domain_hat (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    IsDomain (Hat R) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  apply PlaceRing.domain (parameter_hat hπ)
  intro n hn
  apply pow_ne_zero n hπ.ne_zero
  apply injective_hat
  rw [map_pow,map_zero,hn]

attribute [local instance] domain_hat

theorem dvr_hat (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    IsDiscreteValuationRing (Hat R) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have e := parameter_hat hπ
  letI := PlaceRing.principal_ring e
  refine ⟨?_⟩
  rw [← e,Ne,Ideal.span_singleton_eq_bot]
  intro h
  exact hπ.ne_zero (injective_hat (h.trans (map_zero _).symm))


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.TheOrdinaryFormulaOnAnOpenSubgroupForTheRealPencil
section



/-! # Weight zero with the open subgroup of BLGHT, p. 44 -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
open Dwork.Correction Coefficient

namespace Untwisted
open SinglePlace.Middle Polynomial
variable {S : Untwisted π ι V m} {Y : FieldView K L}
    {x : L} {hx : x ^ m ≠ 1}

open scoped TensorProduct
open Induction AtCoefficient.Origin Periods Periods.Weil
variable [CharZero V.D]


open DirectArtin

def onAnOpenSubgroup (S : Untwisted π ι V m) (P : DirectArtin.Family.{u}) (T : GK L →* GL ι V.D)
    (v : PointAt L p) : Prop :=
  let i := (base V).comp ((inc V).comp S.κ)
  let R := scalarExtension (base V) T
  letI := structureMap v
  letI := (coeff i).toAlgebra
  letI := (placeTopology v.v).top
  haveI : FiniteDimensional ℚ_[p] (localField v) := finite v
  ∃ (F : LinesAt R v) (U : OpenSubgroup (panel v.v).Fˣ) (ψ : Fin (Fintype.card ι) → ab v.w →* (Closure V.D)ˣ),
    (∀ j g, ψ j (proj v.w g) = F.χ j g) ∧
    ∀ j, ∀ x ∈ U,
      (ψ j ((P.atPlace v.v v.w v.above).recMap x)).val =
        ∏ τ : localField v →ₐ[ℚ_[p]] Closure V.D,
          τ x.val ^ ((j.val : ℤ) + 1 - Fintype.card ι)

omit [NumberField K] [Algebra K L] in
theorem onAnOpenSubgroup.ordinary {P : DirectArtin.Family.{u}}
    {T : GK L →* GL ι V.D} {v : PointAt L p} (h : S.onAnOpenSubgroup P T v) :
    S.ordinaryAt P.inertiaSystem T v := by
  letI := (placeTopology v.v).top
  obtain ⟨F,U,ψ,hψ,hu⟩ := h
  let i := (base V).comp ((inc V).comp S.κ)
  let F' : OrdinaryGrading.Filtered (scalarExtension (base V) T) v :=
    ⟨F.Fil,F.start,F.stop,F.decreasing,F.stable,F.dim,F.χ,F.graded,unitPower,unitPower_strict,
      fun j ↦ by simpa only [Fin.rev_rev,neg_neg] using congrArg Neg.neg (unitPower_rev j.rev)⟩
  refine ⟨F',OpenSubgroup.comap (toField v.v) (openUnits v.v).continuous U,?_⟩
  intro j x hx g hg
  let Z := P.atPlace v.v v.w v.above
  have he : proj v.w (AtCoefficient.incl v.w g) = Z.recMap (toField v.v x) :=
    (Z.allRepresentatives v.above x _).mpr ⟨g,hg,rfl⟩
  change (F.χ j (AtCoefficient.incl v.w g)).val = labels v i x (unitPower j)
  rw [← hψ,he]
  exact hu j (toField v.v x) hx

end Untwisted
end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.RestrictingTheSemistableFrameToTheInducedFilteredSpace
section



/-! # Recovering the intrinsic frame on the filtered subspace -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Monodromy
open Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R]
    {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable {δ : R →ₗ[k] R} {A : V →ₗ[K] V}
    {N : (R ⊗[K] V) → (R ⊗[K] V)}
    (hA : preserved A C) (hN : ∀ x y, N (x+y) = N x + N y)
    (hm : ∀ a x, N (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x)

variable [Algebra k D] {j : R →ₐ[k] D} {l : L →ₐ[K] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {Y : Type u} [AddCommGroup Y] [Module k Y]
    (h : preserved ψ C) (hT : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x)

theorem reverse_frame [FiniteDimensional K V] (hf : Antitone f)
    (lo : ∃ a, f a = ⊤) (hi : ∃ b, f b = ⊥)
    (H : framed δ φ j i Λ T (periodStep l Λ f) N C) :
    framed δ φ j i Λ (onPeriods C h hT he) (periodStep l Λ (steps C f)) (induced C hA hN hm) ⊤ := by
  obtain ⟨Y,_,_,_,u,w,B,hB⟩ := H
  refine ⟨Y,inferInstance,inferInstance,inferInstance,pull C u B.image,pull C w B.imageD,
    ⟨pull_injective C B.image B.inject,pull_injective C B.imageD B.injectD,
    pull_full C B.image,pull_full C B.imageD,?_,?_,?_⟩,?_⟩
  · intro x
    apply Integral.inject D C
    rw [← push_base,pull_value,pull_value,B.extend]
  · intro x
    apply Integral.inject R C
    rw [onPeriods_val,pull_value,pull_value,B.frobenius]
  · intro a x
    rw [← strict C l Λ hf lo hi,pull_value,B.filtered]
  · intro x
    apply Integral.inject R C
    rw [include_action,pull_value,pull_value,hB]

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheTwoOperatorFrameExtendsAlongTheInducedInclusion
section



/-! # Transporting a semistable frame into the ambient module -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Monodromy
open Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R]
    {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable {δ : R →ₗ[k] R} {A : V →ₗ[K] V}
    {N : (R ⊗[K] V) → (R ⊗[K] V)}
    (hA : preserved A C) (hN : ∀ x y, N (x+y) = N x + N y)
    (hm : ∀ a x, N (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x)

variable [Algebra k D] {j : R →ₐ[k] D} {l : L →ₐ[K] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {Y : Type u} [AddCommGroup Y] [Module k Y]
    (h : preserved ψ C) (hT : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x)

theorem forward_frame [FiniteDimensional K V] (hf : Antitone f)
    (lo : ∃ a, f a = ⊤) (hi : ∃ b, f b = ⊥)
    (H : framed δ φ j i Λ (onPeriods C h hT he) (periodStep l Λ (steps C f)) (induced C hA hN hm) ⊤) :
    framed δ φ j i Λ T (periodStep l Λ f) N C := by
  obtain ⟨Y,_,_,_,u,w,B,hB⟩ := H
  refine ⟨Y,inferInstance,inferInstance,inferInstance,(C.subtype.baseChange R).comp u,(C.subtype.baseChange D).comp w,
    ⟨(Integral.inject R C).comp B.inject,(Integral.inject D C).comp B.injectD,
    range_top C B.image,range_top C B.imageD,?_,?_,?_⟩,?_⟩
  · intro x
    rw [LinearMap.comp_apply,push_base,B.extend,LinearMap.comp_apply]
  · intro x
    rw [LinearMap.comp_apply,← onPeriods_val C h hT he,B.frobenius,LinearMap.comp_apply]
  · intro a x
    rw [LinearMap.comp_apply,strict C l Λ hf lo hi,B.filtered]
  · intro x
    rw [LinearMap.comp_apply,← include_action C hA hN hm,hB,LinearMap.comp_apply]

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheSemistableSubspaceCriterionFromTheWholeModuleTheorem
section





/-! # From the whole semistable module theorem to the criterion on every subspace -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]


namespace Monodromy
def whole (p : ℕ) (δ : R →ₗ[k] R) (φ : R →ₐ[k] R) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (σ : K ≃ₐ[k] K) (v : K → ℚ) : Prop :=
  letI := scalarRing i k
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ψ : V → V) (A : V →ₗ[K] V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Injective ψ → (∀ x y, ψ (x+y) = ψ x + ψ y) →
    (∀ a x, ψ (a • x) = σ a • ψ x) →
    (∀ x, A (ψ x) = (p:K) • ψ (A x)) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    ∀ T : (R ⊗[K] V) → (R ⊗[K] V),
      (∀ x y, T (x+y) = T x + T y) →
      (∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x) →
      ∀ N : (R ⊗[K] V) → (R ⊗[K] V),
      (∀ x y, N (x+y) = N x + N y) →
      (∀ a x, N (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x) →
      (weak v ψ A f ⊤ ↔
        framed δ φ (overGround i k) i Λ T (periodStep l Λ f) N ⊤)

open Induced

theorem tests_of_whole [Nontrivial R] {p : ℕ} {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {i : R →ₐ[K] D} {l : L →ₐ[K] D} {Λ : ℤ → Set D} {σ : K ≃ₐ[k] K} {v : K → ℚ}
    (hd : δ 1 = 0) (hv : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (hi : ∀ a, v (σ a) = v a)
    (H : whole p δ φ i l Λ σ v) : tests p δ φ i l Λ σ v := by
  letI := scalarRing i k
  intro V _ _ _ ψ A f hj hp hs rel hf lo up T hT he N hN hm C
  have both (h : preserved ψ C) (hA : preserved A C) : weak v ψ A f C ↔
      framed δ φ (overGround i k) i Λ T (periodStep l Λ f) N C := by
    obtain ⟨ha,hb,hc⟩ := bounds C hf lo up
    rw [← weak_image C hv hi hp hs h hA hf]
    refine (H C (subOp C h) (restriction C hA) (steps C f) ?_ ?_ ?_ ?_ ha hb hc
      (onPeriods C h hT he) (onPeriods_add C h hT he) (onPeriods_pure C h hT he)
      (induced C hA hN hm) (induced_add C hA hN hm) (induced_pure C hA hN hm)).trans
      ⟨forward_frame C hA hN hm h hT he hf lo up,reverse_frame C hA hN hm h hT he hf lo up⟩
    · exact fun _ _ hxy ↦ Subtype.ext (hj (congrArg Subtype.val hxy))
    · exact fun x y ↦ Subtype.ext (hp x y)
    · exact fun a x ↦ Subtype.ext (hs a x)
    · exact fun x ↦ Subtype.ext (rel x)
  constructor
  · rintro we
    exact (both we.choose we.choose_spec.1).mp we
  · intro B
    obtain ⟨h,hA⟩ := stable_pair C hm he hd B
    exact (both h hA).mpr B

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheLeibnizRuleForTotalMonodromyOnAllTensors
section


/-! # The total monodromy has the prescribed product rule on every tensor -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy

variable {δ : R →ₗ[k] R} {N : (R ⊗[K] V) → (R ⊗[K] V)}
    {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

open Canonical
attribute [local instance] Canonical.restricted Canonical.tower

theorem total_rule {A : V →ₗ[K] V}
    (hδ : ∀ a b, δ (a*b) = δ a * b + a * δ b)
    (hm : ∀ x y, N (x+y) = N x + N y)
    (hn : ∀ a x, N (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x)
    (a : R) (x : R ⊗[K] V) : N (a • x) = δ a • x + a • N x := by
  induction x using TensorProduct.induction_on with
  | zero =>
    have hz : N 0 = 0 := by simpa using hm 0 0
    simp [hz]
  | tmul b x =>
    rw [TensorProduct.smul_tmul',smul_eq_mul,hn,hδ,add_tmul,hn,smul_add,
      TensorProduct.smul_tmul',TensorProduct.smul_tmul',TensorProduct.smul_tmul',
      smul_eq_mul,smul_eq_mul,smul_eq_mul,add_assoc]
  | add x y hx hy =>
    rw [smul_add,hm,hx,hy,hm,smul_add,smul_add,add_add_add_comm]

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheTwoCriteriaOnTheCanonicalSemistableSolutionSpace
section




/-! # The two directions with the canonical period maps suffice -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]


namespace Monodromy
def equivalence (direction : Prop → Prop → Prop) (p : ℕ) (δ : R →ₗ[k] R) (φ : R →ₐ[k] R) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (σ : K ≃ₐ[k] K) (v : K → ℚ) : Prop :=
  letI := scalarRing i k
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ψ : V → V) (A : V →ₗ[K] V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Injective ψ → (∀ x y, ψ (x+y) = ψ x + ψ y) →
    (∀ a x, ψ (a • x) = σ a • ψ x) →
    (∀ x, A (ψ x) = (p:K) • ψ (A x)) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    ∀ T : (R ⊗[K] V) → (R ⊗[K] V),
      (∀ x y, T (x+y) = T x + T y) →
      (∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x) →
      ∀ N : (R ⊗[K] V) → (R ⊗[K] V),
      (∀ x y, N (x+y) = N x + N y) →
      (∀ a x, N (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x) →
      direction (weak v ψ A f ⊤)
        (canonical T N i (overGround i k) (fun _ ↦ rfl) Λ (periodStep l Λ f))

theorem by_canonical [Nontrivial R] {p : ℕ} {δ : R →ₗ[k] R}
    {φ : R →ₐ[k] R} {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {Λ : ℤ → Set D} {σ : K ≃ₐ[k] K} {v : K → ℚ}
    (hd : ∀ a b, δ (a*b) = δ a * b + a * δ b)
    (hc : letI := scalarRing i k; constants δ φ (overGround i k) Λ)
    (CF : equivalence (fun weak adm ↦ weak → adm) p δ φ i l Λ σ v)
    (F : equivalence (fun weak adm ↦ adm → weak) p δ φ i l Λ σ v) :
    whole p δ φ i l Λ σ v := by
  letI := scalarRing i k
  intro V _ _ _ ψ A f hj hp hs rel hf lo up T hT he N hN hm
  rw [framed_iff (i:=i) (j:=overGround i k) (fun _ ↦ rfl) hc hT
    (Induced.semilinear hT he) hN (total_rule hd hN hm)]
  exact ⟨CF V ψ A f hj hp hs rel hf lo up T hT he N hN hm,
    F V ψ A f hj hp hs rel hf lo up T hT he N hN hm⟩

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheInertiaBlocksTransferredToTheGivenLatticeAtEveryPlace
section



/-! # One global identification preserves the blocks at all prolongations of one rational prime -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes
namespace SinglePlace
variable {G : Type u} [Group G] {k : Type u} [Field k] [CharZero k]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {r : G →* GL ι k}
    {D : Subgroup G} {χ : G →* kˣ} {c : kˣ} {A B : Matrix ι ι k}

open AtCoefficient Reduction.Avoidance
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {s : GK K →* GL ι R} {θ : GK K →* Rˣ}

open CutAt
variable [NumberField K] {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D}
    {r₁ : GK K →* GL ι V.D} {τ : GK K →* V.Dˣ}

variable {L E : Type u} [Field L] [NumberField L] [Algebra L K] [Field E]
    {j : FractionRing V.D →+* E} {Q : FieldView L K} {ρ : GK K →* GL ι E}

open Ordinary OrderedFlag

open Completions
variable {T : GK L →* GL ι E} {W : GK L →* GL ι V.D}
    {v : GK K →* GL ι V.D} {P : GL ι V.D} {σ : GK K →* GK K}

variable (A₀ : Spectra.{u})

variable {A₀} [CharZero V.D]

variable [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]


open Specialization

omit [CharZero E] [CharZero V.D] in
theorem GoodTraces.every_block [Nonempty ι] {q : ℕ}
    (h : GoodTraces j r₁ ρ) (A : Arithmetic.{u}) (hs : Semisimple ρ.range)
    (Z : Parameter ρ (epsilon K p).ker) (hq : BlocksOver q ρ) :
    BlocksOver q (scalarExtension j r₁) := by
  obtain ⟨S,hS,ht⟩ := h.match_at_good
  have he := dense_equality (A.fields.split K) h.integral h.associated hS ht
  obtain ⟨_,B,hB⟩ := Z.realize A.fields.endDensity hs (s := scalarExtension j r₁) he
  intro v hv w hw
  obtain ⟨g,hg,h₀⟩ := hq v hv w hw
  exact ⟨g,hg,block_transfer h₀ (hB g)⟩
end SinglePlace
end BUFM.PositiveBG

end
end
