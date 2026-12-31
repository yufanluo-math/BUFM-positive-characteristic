import CoreBatch10060
import CoreBatch10281
import CoreBatch10025
import CoreBatch10049
import CoreBatch10418
import CoreBatch10278
import BUFM.UnramifiedLayers
import CoreBatch10429
import CoreBatch00303
import CoreBatch10436
import CoreBatch00332


-- Positive.AutomorphismsOverTheIntegralLineActThroughTheCMSubgroup
section




/-! # The action belongs to the quadratic subgroup specified by the CM point -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}

variable {σ : (chosen L m).Ω ≃+* (chosen L m).Ω}

theorem fixes.belongs (h : fixes (chosen L m) Q p σ) (P : PointedLine L m)
    (d : Module.finrank L N = 2) :
    P.identify.symm (fibreAuto h.over) ∈ ((quadraticSign Q d).comp P.pr).ker := by
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,← MonoidHom.mem_ker,quadraticSign_ker,Q.range_eq]
  change projection _ (P.identify (P.identify.symm (fibreAuto h.over))) ∈
    Q.subfield.fieldRange.fixingSubgroup
  rw [P.identify.apply_symm_apply,IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  obtain ⟨a,rfl⟩ := AlgHom.mem_fieldRange.mp hx
  exact h.proj a

theorem fixes.lift (h : fixes (chosen L m) Q p σ) (P : PointedLine L m)
    (d : Module.finrank L N = 2) :
    ∃ g : ((quadraticSign Q d).comp P.pr).ker, P.identify g.val = fibreAuto h.over :=
  ⟨⟨_,h.belongs P d⟩,P.identify.apply_symm_apply _⟩

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.EquivarianceOfAGenericLabellingOverTheQuadraticSubgroup
section




/-! # One equivariant labelling on the generic point forces field equivariance -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}
variable {G V : Type u} [Group G] [CommRing V] [Algebra (OpenLine.Base (OK N) m p) V]
    [Module.Finite (OpenLine.Base (OK N) m p) V] [Module.Flat (OpenLine.Base (OK N) m p) V]
    [Algebra.Etale (OpenLine.Base (OK N) m p) V] {P : PointedLine L m}
    {d : Module.finrank L N = 2} {ρ : ((quadraticSign Q d).comp P.pr).ker →* G}
open Pullback.Geometric
local notation "U₀" => chosen L m
local notation "B₀" => OpenLine.Base (OK N) m p
local notation "D₀" => constant (chosen L m) N

def labelled (P : PointedLine L m) (Q : FieldView L N)
    (d : Module.finrank L N = 2) (ρ : ((quadraticSign Q d).comp P.pr).ker →* G) :
    letI := (atBase (chosen L m) Q p).toAlgebra
    (G ≃ (V →ₐ[OpenLine.Base (OK N) m p] (chosen L m).Ω)) → Prop := by
  letI := (scalarMap (chosen L m) N p).toAlgebra
  letI := (atBase (chosen L m) Q p).toAlgebra
  exact fun e ↦ ∀ (g : ((quadraticSign Q d).comp P.pr).ker) (i : G), P.identify g.val • pairPoint (common (chosen L m) Q.subfield)
    (R:=OpenLine.Base (OK N) m p) (fun _ ↦ rfl) (e i) =
    pairPoint (common (chosen L m) Q.subfield) (fun _ ↦ rfl) (e (ρ g*i))

theorem labelled.left :
    letI := (atBase U₀ Q p).toAlgebra
    ∀ {e : G ≃ (V →ₐ[B₀] (chosen L m).Ω)}, labelled (p:=p) P Q d ρ e → leftAction e := by
  letI := (scalarMap U₀ N p).toAlgebra
  letI := (atBase U₀ Q p).toAlgebra
  intro e he σ
  have hs : fixes U₀ Q p σ.toRingEquiv := σ.commutes
  obtain ⟨g,hg⟩ := hs.lift P d
  refine ⟨ρ g,fun i b ↦ ?_⟩
  have hl := he g i
  rw [hg] at hl
  let φ := common U₀ Q.subfield
  have hφ : ∀ a : B₀, φ (algebraMap B₀ (D₀).A a) = algebraMap B₀ (chosen L m).Ω a :=
    fun _ ↦ rfl
  have hv := congrArg (fun z : ULift.{u+1} ((onLine B₀ V D₀).A →ₐ[(chosen L m).R]
    (chosen L m).Ω) ↦ z.down (along B₀ V D₀ b)) hl
  change σ ((ULift.down (pairPoint φ hφ (e i))) (along B₀ V D₀ b)) =
    (ULift.down (pairPoint φ hφ (e (ρ g*i)))) (along B₀ V D₀ b) at hv
  rwa [pair_along,pair_along] at hv

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheGenericLabellingSuppliesTheIntegralTorsorAndItsMark
section




/-! # The identity label supplies the mark and the required monodromy -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
namespace IntegralLine
open Polynomial 
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] [NeZero p] {U : Base L m} {Q : FieldView L N}
variable {G V : Type u} [Group G] [CommRing V] [Algebra (OpenLine.Base (OK N) m p) V]
    [Module.Finite (OpenLine.Base (OK N) m p) V] [Module.Flat (OpenLine.Base (OK N) m p) V]
    [Algebra.Etale (OpenLine.Base (OK N) m p) V] {P : PointedLine L m}
    {d : Module.finrank L N = 2} {ρ : ((quadraticSign Q d).comp P.pr).ker →* G}
open Pullback.Geometric
local notation "U₁" => chosen L m
local notation "B₁" => OpenLine.Base (OK N) m p
local notation "D₁" => constant (chosen L m) N

theorem labelled.torsor [Finite G] :
    letI := (atBase U₁ Q p).toAlgebra
    ∀ {e : G ≃ (V →ₐ[B₁] (chosen L m).Ω)}, labelled (p:=p) P Q d ρ e →
      ∃ (T : OpenLine.Torsor (OK N) m p G) (x : Mark Q (realize U₁ T)), x.monodromy P ρ := by
  letI := (scalarMap U₁ N p).toAlgebra
  letI := (atBase U₁ Q p).toAlgebra
  intro e he
  obtain ⟨r,hr,hact⟩ := descend U₁ Q p e (labelled.left he)
  let T : OpenLine.Torsor (OK N) m p G := { V := V, r := r, regular := hr }
  let φ := common U₁ Q.subfield
  have hφ : ∀ a : B₁, φ (algebraMap B₁ (D₁).A a) = algebraMap B₁ (chosen L m).Ω a :=
    fun _ ↦ rfl
  let x : Mark Q (realize U₁ T) :=
    ⟨pairPoint φ hφ (e 1),pair_constant φ hφ (e 1)⟩
  refine ⟨T,x,?_⟩
  intro g
  change P.identify g.val • pairPoint φ hφ (e 1) =
    (fibre U₁).map (deck B₁ V D₁ (r (ρ g))) (pairPoint φ hφ (e 1))
  rw [pair_deck,hact,one_mul]
  have h := he g 1
  rw [mul_one] at h
  exact h

end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.ABaireArgumentOnTheSingleGlobalGaloisRepresentation
section




/-! # A finite field for the coefficients of the whole Galois representation -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
open Matrix Module Primes Reduction
open BUFM.Periods.Weil.RationalDescent.HodgeProjection
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000


variable {K E Ω ι : Type u} [Field K] [NumberField K] [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {κ : ℤ_[p] →+* E} {r : GK K →* GL ι E} {b : ι → ℤ}
    (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)


open Coefficient Crystalline Primes.Scaling
variable {V : Curves.Valuation.{u} p} [CharZero V.D]
    {t : GK K →* GL ι (Closure V.D)} {γ : Coefficient.Comparison V.D}


omit [Fact p.Prime] in
theorem fraction_field
    (hc : letI := Valued.mk' γ.A.valuation; Continuous fun g ↦ (t g).val) :
    ∃ M : IntermediateField (FractionRing V.D) (Closure V.D),
      FiniteDimensional (FractionRing V.D) M ∧ ∀ g i j, (t g).val i j ∈ M := by
  letI := Valued.mk' γ.A.valuation
  letI := TopologicalSpace.induced (algebraMap V.D (Closure V.D)) inferInstance
  obtain ⟨hC,_,_,ha⟩ := γ.topology
  haveI := closure_algebraic V.D
  haveI := Reduction.top_group (K:=K)
  haveI := Reduction.compact_galois (K:=K)
  haveI : T2Space (GK K) :=
    inferInstanceAs (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  let r' := (Units.coeHom _).comp t
  have hr (i j) : Continuous fun g ↦ r' g i j :=
    (continuous_apply j).comp ((continuous_apply i).comp hc)
  obtain ⟨T,U,ht,hu,hne,he⟩ :=
    finite_piece (closure_injective V.D) ha (FractionRing V.D) hr
  obtain ⟨S,hs,hm⟩ := translates r' (FractionRing V.D) ht hu hne he
  haveI := hs.to_subtype
  exact ⟨IntermediateField.adjoin (FractionRing V.D) S,
    IntermediateField.finiteDimensional_adjoin
      (fun x _ ↦ Algebra.IsIntegral.isIntegral x),hm⟩

theorem common (b : ℤ_[p] →+* V.D)
    (hc : letI := Valued.mk' γ.A.valuation; Continuous fun g ↦ (t g).val)
    (B : CompletionData ((base V).comp ((algebraMap V.D (FractionRing V.D)).comp b))) :
    fixed B t := by
  letI := (rationalScalar b).toAlgebra
  haveI := finite_extension b
  obtain ⟨M,hM,hm⟩ := fraction_field (γ:=γ) (t:=t) hc
  let L := M.restrictScalars ℚ_[p]
  haveI : FiniteDimensional ℚ_[p] L :=
    FiniteDimensional.trans ℚ_[p] (FractionRing V.D) M
  refine fix_basis B (fun z ↦ ?_) L hm
  exact congrArg (base V)
    (IsFractionRing.lift_algebraMap (g:=(algebraMap V.D (FractionRing V.D)).comp b)
      ((IsFractionRing.injective V.D (FractionRing V.D)).comp (Coefficient.injective b)) z)
end BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel

end
end


-- Positive.TheKernelOfGeometricReductionForTheChosenValuation
section



/-! # The kernel of the geometric residue map at the comparison valuation -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open IsLocalRing PlaceRing.DirectArtin.AlgebraicUnits
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 270000
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
  (D : Comparison R)

open IntegralModels

theorem Comparison.reduction_zero
    {f : Integers R (Closure R) →+* AlgebraicClosure (ResidueField R)}
    (h : Extends f) (x : Integers R (Closure R)) :
    f x = 0 ↔ D.A.valuation x.val < 1 := by
  let C : ValuationSubring (Closure R) :=
    ⟨(integralClosure R (Closure R)).toSubring,closure_total R⟩
  haveI : IsLocalRing (Integers R (Closure R)) := inferInstanceAs (IsLocalRing C)
  haveI := IsLocalHom.of_surjective f h.onto
  haveI := D.inclusion_local
  change f x = 0 ↔ D.A.valuation (D.includeIntegers x).val < 1
  rw [← D.A.valuation_lt_one_iff]
  change f x = 0 ↔ ¬ IsUnit (D.includeIntegers x)
  rw [isUnit_map_iff,← isUnit_map_iff f,isUnit_iff_ne_zero,not_not]

end BUFM.PositiveBG.Coefficient

end
end


-- Positive.TheUniformizerInTheCyclotomicSubalgebraOfAnIntegralExtension
section


/-! # The uniformizer is unchanged in the cyclotomic tower -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
variable {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {p : ℕ} [Fact p.Prime]

theorem integral_cyclotomic (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (p : ℕ) :
    Algebra.IsIntegral R (cyclotomic R S p) :=
  Algebra.IsIntegral.of_injective (cyclotomic R S p).val Subtype.val_injective

attribute [local instance] integral_cyclotomic

theorem local_cyclotomic (R S : Type u) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] (p : ℕ) :
    IsLocalRing (cyclotomic R S p) :=
  integral_local R (cyclotomic R S p)

attribute [local instance] local_cyclotomic

theorem uniformizer [Finite (ResidueField R)] [CharP (ResidueField R) p]
    {π : R} (hπ : Irreducible π) :
    Ideal.span {algebraMap R (cyclotomic R S p) π} = maximalIdeal (cyclotomic R S p) := by
  have le : (maximalIdeal R).map (algebraMap R (cyclotomic R S p)) ≤
      maximalIdeal (cyclotomic R S p) := by
    rw [Ideal.map_le_iff_le_comap,
      eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)]
  have he := generated_maximal le
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,Ideal.map_span,
    Set.image_singleton] at he
  exact he


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.PowersOfAUniformizerSeparateEveryIntegralDomainAboveTheBase
section


/-! # Separation for the uniformizer in any integral extension domain -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
variable {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] [IsDiscreteValuationRing R] {π : R}


theorem contains_power (hπ : Irreducible π) {y : S} (hy : y ≠ 0) :
    ∃ n : ℕ, y ∣ (algebraMap R S π) ^ n := by
  let I : Ideal S := Ideal.span {y}
  have hn : I.comap (algebraMap R S) ≠ ⊥ := fun h ↦
    hy (Ideal.span_singleton_eq_bot.mp (Ideal.eq_bot_of_comap_eq_bot h))
  obtain ⟨a,ha,ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨n,h⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha₀ hπ
  refine ⟨n,?_⟩
  rw [← map_pow,← Ideal.mem_span_singleton]
  exact Ideal.mem_of_dvd _ (map_dvd (algebraMap R S) h.dvd) ha

theorem separated (hπ : Irreducible π) (hz : algebraMap R S π ≠ 0)
    (hu : ¬IsUnit (algebraMap R S π)) {x : S}
    (h : ∀ n : ℕ, (algebraMap R S π)^n ∣ x) : x = 0 := by
  by_contra hx
  obtain ⟨n,hn⟩ := contains_power hπ hx
  obtain ⟨y,hy⟩ := (h (n+1)).trans hn
  have e : (algebraMap R S π) ^ n * 1 =
      (algebraMap R S π) ^ n * (algebraMap R S π * y) := by
    rw [mul_one,← mul_assoc,← pow_succ]
    exact hy
  exact hu (isUnit_of_dvd_one ⟨y,mul_left_cancel₀ (pow_ne_zero n hz) e⟩)


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.ASeparatedIntegralTowerWithTheSameMaximalIdealIsDiscrete
section


/-! # Principality in the integral tower without prior Noetherianity -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
variable {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] [IsDiscreteValuationRing R] {π : R}


theorem pure_power {A : Type u} [CommRing A] [IsLocalRing A]
    {q x : A} (h : Ideal.span {q} = maximalIdeal A) (n : ℕ) (hn : ¬q^n ∣ x) :
    ∃ (m : ℕ) (u : Aˣ), x = q^m * u.val := by
  induction n with
  | zero => simp at hn
  | succ n ih =>
    by_cases ha : q^n ∣ x
    · obtain ⟨a,rfl⟩ := ha
      have hu : IsUnit a := by
        by_contra hu
        have hm : a ∈ maximalIdeal A := hu
        rw [← h,Ideal.mem_span_singleton] at hm
        exact hn (by rw [pow_succ]; exact mul_dvd_mul_left _ hm)
      exact ⟨n,hu.unit,rfl⟩
    exact ih ha

theorem dvr [IsLocalRing S] (hπ : Irreducible π) (hz : algebraMap R S π ≠ 0)
    (h : Ideal.span {algebraMap R S π} = maximalIdeal S) : IsDiscreteValuationRing S := by
  let q := algebraMap R S π
  have hu : ¬ IsUnit q := show q ∈ maximalIdeal S from h ▸ Ideal.subset_span rfl
  haveI : IsPrincipalIdealRing S := by
    constructor
    intro J
    by_cases hj : J = ⊥
    · subst J; infer_instance
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj
    obtain ⟨n,hn⟩ := contains_power hπ hne
    have ex : ∃ m : ℕ, q^m ∈ J := ⟨n,Ideal.mem_of_dvd J hn hx⟩
    refine ⟨q^Nat.find ex,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem J).mpr (Nat.find_spec ex))⟩
    intro y hy
    by_cases hy' : y = 0
    · rw [hy']; exact Ideal.zero_mem _
    have hny : ∃ i : ℕ, ¬q^i ∣ y := not_forall.mp fun e ↦ hy' (separated hπ hz hu e)
    obtain ⟨j,hj⟩ := hny
    obtain ⟨i,u,rfl⟩ := pure_power h j hj
    exact Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _
      (Nat.find_min' ex ((J.mul_unit_mem_iff_mem u.isUnit).mp hy))) _)
  exact ⟨by rw [← h,Ne,Ideal.span_singleton_eq_bot]; exact hz⟩


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.DiscretenessOfTheFullUnramifiedCyclotomicUnion
section


/-! # Discreteness of the cyclotomic integral algebra -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
variable {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {p : ℕ} [Fact p.Prime]

attribute [local instance] integral_cyclotomic local_cyclotomic

theorem tower_dvr [Finite (ResidueField R)] [CharP (ResidueField R) p]
    (hi : Function.Injective (algebraMap R S)) :
    IsDiscreteValuationRing (cyclotomic R S p) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have he : algebraMap R (cyclotomic R S p) π ≠ 0 := by
    intro he
    apply hπ.ne_zero
    apply hi
    rw [map_zero]
    exact congrArg Subtype.val he
  exact dvr hπ he (uniformizer hπ)


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.LiftingAChosenResidualRootTogetherWithItsPolynomialEquation
section



/-! # A chosen residual root lifts to a root in the integral closure -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
open Polynomial IntegralModels
variable {R E k : Type u} [CommRing R] [Field E] [Algebra R E] [IsAlgClosed E] [Field k]
    {p : ℕ} [Fact p.Prime]

theorem lift_monic (f : Integers R E →+* k) (x : k) (q : (Integers R E)[X])
    (h : q.Monic) (hx : (q.map f).IsRoot x) :
    ∃ y, f y = x ∧ q.IsRoot y := by
  by_cases hd : q.natDegree = 0
  · rw [one_if_constant h hd,Polynomial.map_one,IsRoot,eval_one] at hx
    exact False.elim (one_ne_zero hx)
  obtain ⟨a,ha⟩ := integral_root h hd
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr ha
  have hm := (monic_X_sub_C a).of_mul_monic_left (hr ▸ h : ((X - C a)*r).Monic)
  rw [hr,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    IsRoot,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero] at hx
  rcases hx with h₁ | h₂
  · exact ⟨a,(sub_eq_zero.mp h₁).symm,ha⟩
  obtain ⟨b,hb,hb'⟩ := lift_monic f x r hm h₂
  refine ⟨b,hb,?_⟩
  rw [hr,IsRoot,eval_mul,show eval b r = 0 from hb',mul_zero]
termination_by q.natDegree
decreasing_by
  rw [hr,natDegree_mul (monic_X_sub_C _).ne_zero hm.ne_zero,natDegree_X_sub_C]
  omega


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.NonzeroElementsOfTheAlgebraicResidueFieldHaveOrderPrimeToP
section


/-! # The exponent of an individual element in an algebraic residue field -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
open Polynomial IntegralModels
variable {R E k : Type u} [CommRing R] [Field E] [Algebra R E] [IsAlgClosed E] [Field k]
    {p : ℕ} [Fact p.Prime]

open IntermediateField
variable [Finite k] [CharP k p]

theorem root_over_finite {x : AlgebraicClosure k} (hx : x ≠ 0) :
    x ∈ primeRoots (AlgebraicClosure k) p := by
  let F := IntermediateField.adjoin k ({x} : Set (AlgebraicClosure k))
  letI : FiniteDimensional k F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  letI : Finite F := Module.finite_of_finite k
  letI := Fintype.ofFinite F
  let y : F := ⟨x,IntermediateField.subset_adjoin k _ (Set.mem_singleton x)⟩
  have hy : y ≠ 0 := fun e ↦ hx (congrArg Subtype.val e)
  refine ⟨Fintype.card F - 1,?_,?_⟩
  · letI : CharP F p := ⟨fun n ↦ by
      rw [← map_natCast (algebraMap k F),_root_.map_eq_zero,CharP.cast_eq_zero_iff k p]⟩
    obtain ⟨n,_,h⟩ := FiniteField.card F p
    rw [h]
    intro hd
    have h₁ : 1 ≤ p^n.val := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    have h₂ := Nat.dvd_sub (dvd_pow_self p n.prop.ne') hd
    change p ∣ p^n.val - (p^n.val - 1) at h₂
    rw [Nat.sub_sub_self h₁] at h₂
    exact (Fact.out : p.Prime).not_dvd_one h₂
  · have e := congrArg F.val (FiniteField.pow_card_sub_one_eq_one y hy)
    rw [map_pow,map_one] at e
    exact e


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.TheCyclotomicUnionMapsOntoTheEntireAlgebraicResidueField
section


/-! # All residue classes have cyclotomic representatives -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
open Polynomial IntegralModels
variable {R E k : Type u} [CommRing R] [Field E] [Algebra R E] [IsAlgClosed E] [Field k]
    {p : ℕ} [Fact p.Prime]

variable [Finite k] [CharP k p]
theorem all_residues (f : Integers R E →+* AlgebraicClosure k) :
    Function.Surjective (f.comp (cyclotomic R (Integers R E) p).val.toRingHom) := by
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by rw [map_zero,hx]⟩
  obtain ⟨d,hd,he⟩ := root_over_finite (p:=p) hx
  have h : d ≠ 0 := fun e ↦ hd (e.symm ▸ dvd_zero _)
  let q : (Integers R E)[X] := X ^ d - C 1
  have hq : (q.map f).IsRoot x := by
    simp only [q, Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,Polynomial.map_one,eval_one,IsRoot,
      eval_sub,eval_pow,eval_X,eval_C,map_one,he,sub_self]
  obtain ⟨y,hy,hy'⟩ := lift_monic f x q (monic_X_pow_sub_C 1 h) hq
  simp only [q, IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at hy'
  exact ⟨⟨y,Algebra.subset_adjoin (show y ∈ primeRoots _ p from ⟨d,hd,hy'⟩)⟩,hy⟩


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.AlgebraicClosednessOfTheResidueOfTheCyclotomicTower
section



/-! # Algebraic closedness before completion -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
open IntegralModels
attribute [local instance] integral_cyclotomic local_cyclotomic
variable {R E : Type u} [CommRing R] [Field E] [Algebra R E] [IsAlgClosed E]
    [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    {p : ℕ} [Fact p.Prime] [Finite (ResidueField R)] [CharP (ResidueField R) p]
def residue_equiv {A L : Type u} [CommRing A] [IsLocalRing A] [Field L]
    (f : A →+* L) (h : Function.Surjective f) : ResidueField A ≃+* L :=
  (Ideal.quotEquivOfEq (eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective f h)).symm).trans
    (RingHom.quotientKerEquivOfSurjective h)

theorem closed_residue (hi : Function.Injective (algebraMap R E)) :
    IsAlgClosed (ResidueField (cyclotomic R (Integers R E) p)) := by
  obtain ⟨f,_⟩ := residue_extension R E hi
  exact IsAlgClosed.of_ringEquiv _ _ (residue_equiv _ (all_residues (p:=p) f)).symm


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.RigidityOfTameRootsInAnIntegralDomain
section


/-! # Uniqueness of prime-to-p roots in a given residue class -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
variable {S k : Type u} [CommRing S] [IsDomain S] [Field k]
    {p : ℕ} [CharP k p]
theorem equal_roots (f : S →+* k) {d : ℕ} (hd : ¬ p ∣ d) {x y : S}
    (hx : x ^ d = 1) (hy : y ^ d = 1) (he : f x = f y) : x = y := by
  have hd₀ : d ≠ 0 := fun e ↦ hd (e.symm ▸ dvd_zero _)
  have hn : f y ≠ 0 := by
    intro h
    have h' := congrArg f hy
    rw [map_pow,h,zero_pow hd₀,map_one] at h'
    exact zero_ne_one h'
  have h := geom_sum₂_mul x y d
  rw [hx,hy,sub_self] at h
  refine sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ?_)
  intro ez
  have e := congrArg f ez
  simp only [map_sum,map_mul,map_pow,he,geom_sum₂_self,map_zero] at e
  exact mul_ne_zero (fun h₁ ↦ hd ((CharP.cast_eq_zero_iff k p d).mp h₁))
    (pow_ne_zero _ hn) e


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.TheCyclotomicUnionIsFixedByInertia
section


/-! # Inertia fixes the cyclotomic subalgebra elementwise -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
variable {R S k : Type u} [CommRing R] [CommRing S] [Algebra R S] [IsDomain S]
    [Field k] {p : ℕ} [CharP k p]
theorem fixed_tower (f : S →+* k) (σ : S →+* S)
    (h : ∀ y : R, σ (algebraMap R S y) = algebraMap R S y)
    (hs : ∀ x, f (σ x) = f x) (b : cyclotomic R S p) :
    σ b.val = b.val := by
  refine Algebra.adjoin_induction (R:=R) (s:=primeRoots S p)
    (p:=fun x _ ↦ σ x = x) ?_ h ?_ ?_ b.property
  · intro x hx
    obtain ⟨d,hd,he⟩ := hx
    exact equal_roots f hd (by rw [← map_pow,he,map_one]) he (hs x)
  · intro x y _ _ hx hy
    rw [map_add,hx,hy]
  · intro x y _ _ hx hy
    rw [map_mul,hx,hy]


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.EvaluationOfLimitsAlongFilteredRingMaps
section



/-! # Finite precision under maps of filtered rings -/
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
theorem congruent_image (h : Ideal.map f I ≤ J) {x y : R}
    (e : Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk (I ^ n) y) :
    Ideal.Quotient.mk (J ^ n) (f x) = Ideal.Quotient.mk (J ^ n) (f y) := by
  rw [Ideal.Quotient.eq,← map_sub]
  have hf := Ideal.mem_map_of_mem f (Ideal.Quotient.eq.mp e)
  rw [Ideal.map_pow] at hf
  exact pow_le_pow_left' h n hf

theorem lifts_element (h : Ideal.map f I ≤ J) (x : AdicCompletion I R) :
    ∃ y : AdicCompletion J S, ∀ n a, evalₐ I n x = Ideal.Quotient.mk (I ^ n) a →
      evalₐ J n y = Ideal.Quotient.mk (J ^ n) (f a) := by
  obtain ⟨u,rfl⟩ := mk_surjective I R x
  have hb : (fun n ↦ f (u.val n)) ∈ AdicCauchySequence.submodule J S := by
    intro i j hij
    have hu := u.prop hij
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq] at hu ⊢
    exact congruent_image h hu
  refine ⟨mk J S ⟨_,hb⟩,?_⟩
  intro n a e
  rw [evalₐ_mk] at e ⊢
  exact congruent_image h e


end UnramifiedTower
end BUFM.PositiveBG

end
end
