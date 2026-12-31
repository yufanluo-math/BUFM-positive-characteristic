import CHNormalized
import CoreBatch16185
import CoreBatch19341

/- Source CICompact.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Filter Topology Set Matrix PositiveBG
namespace Scalar
variable {k G : Type u} [Field k] [TopologicalSpace k] [Group G]
  {X : Type v} {Y : Type w} [TopologicalSpace Y] {i : X → Y} {a : X → k}

open Primes Reduction SinglePlace SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
  {S : Set (Place K)} {b : Place K → k}

section
variable [T2Space k] [IsTopologicalRing k]

theorem by_density (C : Chebotarev K) {t : GK K → k} (ht : Continuous t)
    (h : ∀ x g, t (x*g*x⁻¹) = t g) {U : Set k} (hU : IsClosed U)
    (he : ∀ᶠ v : Place K in cofinite, t (reference v).φ⁻¹ ∈ U) :
    ∀ g, t g ∈ U := by
  let S := {v : Place K | ¬ t (reference v).φ⁻¹ ∈ U}
  have hs : S.Finite := eventually_cofinite.mp he
  intro g
  refine (points_dense C hs).induction_on (p:=fun x ↦ t x ∈ U) g (hU.preimage ht) ?_
  rintro ⟨⟨v,hv⟩,s⟩
  rw [point,h]
  exact not_not.mp hv

/-- A single choice of parameter works at every place. The exceptional
places need not be uniform in the precision, nor need the initial
approximations have a common parameter. -/
theorem select (C : Chebotarev K) [TopologicalSpace X] [CompactSpace X]
    (t : X → GK K → k) (ht : ∀ x, Continuous (t x))
    (hl : ∀ x y g, t x (y*g*y⁻¹) = t x g) (hc : ∀ g, Continuous (fun x ↦ t x g))
    (he : ∀ U ∈ 𝓝 (0:k), ∃ x, ∀ᶠ v : Place K in cofinite, t x (reference v).φ⁻¹ ∈ U) :
    ∃ x, ∀ g, t x g = 0 := by
  let N := {U : Set k // U ∈ 𝓝 (0:k) ∧ IsClosed U}
  let S (U : N) := {x : X | ∀ g, t x g ∈ U.val}
  haveI : Nonempty N := ⟨⟨Set.univ,univ_mem,isClosed_univ⟩⟩
  have hd : Directed (· ⊇ ·) S := by
    intro U V
    exact ⟨⟨U.val ∩ V.val,inter_mem U.2.1 V.2.1,U.2.2.inter V.2.2⟩,
      fun _ h g ↦ (h g).1,fun _ h g ↦ (h g).2⟩
  have hn (U : N) : (S U).Nonempty := by
    obtain ⟨x,hx⟩ := he _ U.2.1
    exact ⟨x,by_density C (ht x) (hl x) U.2.2 hx⟩
  have hs (U : N) : IsClosed (S U) := by
    unfold S
    rw [setOf_forall]
    exact isClosed_iInter fun g ↦ U.2.2.preimage (hc g)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hd hn
    (fun U ↦ (hs U).isCompact) hs
  refine ⟨x,fun g ↦ ?_⟩
  by_contra! h
  have hw : ({t x g} : Set k)ᶜ ∈ 𝓝 (0:k) :=
    isClosed_singleton.isOpen_compl.mem_nhds h.symm
  obtain ⟨U,hu,hU,hw'⟩ := exists_mem_nhds_isClosed_subset hw
  exact hw' ((mem_iInter.mp hx ⟨U,hu,hU⟩) g) rfl

theorem finite_select (C : Chebotarev K) [Finite X]
    (t : X → GK K → k) (ht : ∀ x, Continuous (t x))
    (hl : ∀ x y g, t x (y*g*y⁻¹) = t x g)
    (he : ∀ U ∈ 𝓝 (0:k), ∃ x, ∀ᶠ v : Place K in cofinite, t x (reference v).φ⁻¹ ∈ U) :
    ∃ x, ∀ g, t x g = 0 := by
  letI : TopologicalSpace X := ⊥
  letI : DiscreteTopology X := ⟨rfl⟩
  exact select C t ht hl (fun _ ↦ continuous_of_discreteTopology) he

end

end Scalar
end Attach
end BUFM.LLC
end


/- Source CIChoose.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Filter Matrix PositiveBG Primes Reduction
open Coefficient SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
open LocalWD LocalWD.Polar LocalWD.Polar.FinitePairs Potential
namespace Precision
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
   {p : ℕ} {V : Curves.Valuation.{u} p} [CharZero V.D]
   {Y : Published.CuspidalData.{u}} {D : Coefficient.Comparison V.D}
   {x : (Y.factors.all K (Fintype.card ι)).Rep}
   {σ : GK K →* GL ι (Closure V.D)}

open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open DefiniteCatalogue.Intrinsic.Spherical
open PositiveBG.DeligneSL.Chains SinglePlace.BaseChange.LocalComparison
open LocalTrace

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
variable [Fact p.Prime]

open Published.CuspidalModel Reduction.Avoidance Crystalline
open Topology
variable {A : Published.CuspidalModel.Family Y.factors} {Φ : Rational.PeriodRings}
  {r : GK K →* GL ι V.D} {C : AlgebraicField K}

def near (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (σ : GK K →* GL ι (Closure V.D))
    (γ : D.A.ValueGroupˣ) : Prop :=
  ∀ᶠ v : Place K in cofinite, D.A.valuation
    ((σ (reference v).φ⁻¹).val.trace - values (ι:=ι) Y D x v) < γ.val

omit [Fact p.Prime] in
theorem choose_from_list {X : Type v} [Finite X]
    (dense : Chebotarev K)
    (π : X → (Y.factors.all K (Fintype.card ι)).Rep)
    (h : ∀ i, SeenFrobenius (ι:=ι) Y D (π i) (fun _ ↦ True))
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (σ g).val)
    (he : ∀ γ, ∃ i, near Y D (π i) σ γ) :
    ∃ i, frobeniusTrace Y D (π i) σ := by
  letI := Valued.mk' D.A.valuation
  choose s hs using h
  let t : X → GK K → Closure V.D :=
    fun i g ↦ (σ g).val.trace - (s i g).val.trace
  have ht (i : X) : Continuous (t i) := hc.matrix_trace.sub (hs i).2.1.matrix_trace
  have hl (i : X) (a b : GK K) : t i (a*b*a⁻¹) = t i b := by
    unfold t
    rw [trace_class,trace_class]
  have h' : ∀ U ∈ 𝓝 (0:Closure V.D), ∃ i, ∀ᶠ v : Place K in cofinite,
      t i (reference v).φ⁻¹ ∈ U := by
    intro U hU
    obtain ⟨γ,hγ⟩ := Valued.mem_nhds_zero.mp hU
    obtain ⟨i,hi⟩ := he γ
    refine ⟨i,?_⟩
    filter_upwards [hi,(hs i).2.2.1] with v hv hv'
    apply hγ
    change D.A.valuation ((σ (reference v).φ⁻¹).val.trace -
      (s i (reference v).φ⁻¹).val.trace) < γ.val
    rw [hv']
    exact hv
  obtain ⟨i,hi⟩ := Scalar.finite_select dense t ht hl h'
  refine ⟨i,?_⟩
  filter_upwards [(hs i).2.2.1] with v hv
  exact (sub_eq_zero.mp (hi _)).trans hv

theorem cm_heights (hr : CMAttachment Φ Y A)
    (D : Coefficient.Comparison V.D) (x : (Y.factors.all K (Fintype.card ι)).Rep)
    (a : Highest.Weight K (Fintype.card ι)) (hp : CMFunctions A x)
    (hw : Highest.OfWeight (Y.packets.spectrum.systems K _).classes x a) :
    SeenFrobenius (ι:=ι) Y D x (fun _ ↦ True) := by
  have hp' := hp
  obtain ⟨L,i,n,m,s,H,_⟩ := hp'
  let Q := FieldView.choose L K
  obtain ⟨t,ht⟩ := (hr (ι:=ι) Q x a ⟨H.real,H.imaginary,H.degree⟩ hp hw V D).1
  exact ⟨t,ht.semi,ht.continuous,ht.trace,trivial⟩

end Precision
end Attach
end BUFM.LLC
end


/- Source CIExact.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Filter Matrix PositiveBG Primes Reduction
open Coefficient SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
open LocalWD LocalWD.Polar LocalWD.Polar.FinitePairs Potential
namespace Precision
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
   {p : ℕ} {V : Curves.Valuation.{u} p} [CharZero V.D]
   {Y : Published.CuspidalData.{u}} {D : Coefficient.Comparison V.D}
   {x : (Y.factors.all K (Fintype.card ι)).Rep}
   {σ : GK K →* GL ι (Closure V.D)}

open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open DefiniteCatalogue.Intrinsic.Spherical
open PositiveBG.DeligneSL.Chains SinglePlace.BaseChange.LocalComparison
open LocalTrace

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
variable [Fact p.Prime]

open Published.CuspidalModel Reduction.Avoidance Crystalline
open Topology
variable {A : Published.CuspidalModel.Family Y.factors} {Φ : Rational.PeriodRings}
  {r : GK K →* GL ι V.D} {C : AlgebraicField K}

/-- Finite-level potential automorphy without a compatible choice of
automorphic point and without a uniform exceptional set. -/
inductive Approx (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (r : GK K →* GL ι V.D) (D : Coefficient.Comparison V.D) (C : AlgebraicField K) : Prop
  | over (N : AlgebraicField K) [NumberField N] [IsGalois K N] (hz : N.LinearDisjoint C)
      (X : Type u) [Finite X]
      (π : X → (Y.packets.spectrum.systems N (Fintype.card ι)).Rep)
      (a : X → Highest.Weight N (Fintype.card ι))
      (hp : ∀ i, CMFunctions A (π i))
      (hw : ∀ i, Highest.OfWeight (Y.packets.spectrum.systems N _).classes (π i) (a i))
      (he : ∀ γ, ∃ i, near Y D (π i)
        (scalarExtension (base V) (r.comp (FieldView.fromSubfield N).emb)) γ)

theorem Approx.exact (H : Approx Y A r D C)
    (dense : ∀ N : Type u, [Field N] → [NumberField N] → Chebotarev N)
    (hr : CMAttachment Φ Y A)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val) :
    FrobeniusCMFirst Y A r D C := by
  cases H with
  | over N hz X π a hp hw he =>
    have ht := fun i ↦ cm_heights (ι:=ι) hr D (π i) (a i) (hp i) (hw i)
    have hn : letI := Valued.mk' D.A.valuation
              Continuous fun g ↦
                (scalarExtension (base V) (r.comp (FieldView.fromSubfield N).emb) g).val := by
      letI := Valued.mk' D.A.valuation
      exact hc.comp (FieldView.fromSubfield N).continuous
    obtain ⟨i,hi⟩ := choose_from_list (dense N) π ht hn he
    exact .over N hz (π i) (a i) (hp i) (hw i) hi

#print axioms Approx.exact

end Precision
end Attach
end BUFM.LLC
end


/- Source CIPotential.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open PositiveBG SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Attach.Precision
open Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 465000
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E₀ : ArtinInputs.{u}} {W : LocalWD.Polar.Spectra.{u}}
    {Z : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity Z}
    {Φ : RationalTheory.{u}}
    {r : GK K →* GL ι V.D} {C : AlgebraicField K}
    {c : Closure V.D ≃+* Cplx.{u}} {π : (W.systems K (Fintype.card ι)).Rep}
    {a : Highest.Weight K (Fintype.card ι)}
    {t : GK K →* GL ι (Closure V.D)}
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {P₁ : DirectArtin.Family.{u}} {U : LocalWD.Polar.Operations W P₁.weilSystem}
    {D₀ : RawSystems P₁}

variable {E L : Type u} [Field E] [Field L] [CharZero E] [IsAlgClosed E]
    {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
open BUFM.Periods.Weil.Splitting
variable {G : Type u} [Group G]

open LargeResidual LargeResidual.CompactSylow

open Hodge.TensorLabel.Weights
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData

open LocalWD.Polar Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Dwork.Correction Filter
variable {D : Coefficient.Comparison V.D} {x : (Y.factors.all K (Fintype.card ι)).Rep}
    {s : GK K →* GL ι (Closure V.D)}


open PlaceRing.DirectArtin
def ApproximatePotential (M : Rational.Models) (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K H : Type u} [Field K] [NumberField K]
    [Field H] [NumberField H] [Algebra H K]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K}
    {r : GK K →* GL ι V.D},
    let κ := (Coefficient.canonical p V.D).exists.choose
    RealBase H → Nonreal K → finrank H K = 2 →
    0 < Fintype.card ι → 2 < p →
    ∀ m : ℕ, 0 < m → IsGreatest (sectionSizes
      ((sylowPart (GK K) p).map (geometric (LargeResidual.reduction r)))) m → 2*(m+1) ≤ p →
    FiniteRamification r →
    LocalCoefficients κ (base V) →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ p) →
    (∀ F : FieldView K (cyclotomicField K p),
      let H' := ((geometric (LargeResidual.reduction r)).comp F.emb).range
      Finite H' ∧ Simple H' ∧ Simple ((scalarExtension (base V) r).comp F.emb).range) →
    Simple (scalarExtension (base V) r).range →
    Rational.Completion.isCrystalline M κ r →
    Hodge.TensorLabel.LocalGround.regular ((base V).comp ((inc V).comp κ)) (scalarExtension (base V) r) → Rational.Completion.hasLines (base V) r →
    ∀ C : AlgebraicField K, FiniteDimensional K C → IsGalois K C →
    ∀ D : Coefficient.Comparison V.D, Crystalline.AtComparison κ D →
    (∃ (d : ℤ) (χ : GK H →* V.Dˣ),
      (∀ g, χ g = (Units.map κ.toMonoidHom (epsilon H p g)) ^ (-d)) ∧
      Polarization.TotallyOdd D Q.emb (scalarExtension (base V) r) (Polarization.extended χ)) →
      Approx Y A r D C


theorem ApproximatePotential.exact {M : Rational.Models} (H : ApproximatePotential M Y A)
    (dense : ∀ N : Type u, [Field N] → [NumberField N] → Chebotarev N)
    (hr : FinitePairs.CMAttachment Φ₀ Y A) : FrobeniusPotential M Y A := by
  intro p hp K H₀ _ _ _ _ _ V _ ι _ _ Q r κ hK hi hd hn hp' t hm hm' hb
    hf hκ ho hres hsimple hx hR ht C he hg D hc hD
  have a := H (Q:=Q) (r:=r) hK hi hd hn hp' t hm hm' hb hf hκ ho hres hsimple
    hx hR ht C he hg D hc hD
  obtain ⟨_,_,_,h⟩ := hD
  exact a.exact dense hr h.2.1

#print axioms ApproximatePotential.exact
end Attach.Precision
end BUFM.LLC
end

