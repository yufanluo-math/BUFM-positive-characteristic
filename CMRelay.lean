import CMBundle



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 470000
set_option maxRecDepth 7600
noncomputable section
open scoped Classical
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary OrderedFlag AtCoefficient
open SingleBlock SinglePlace CutAt Dwork.Matching Dwork.Correction Avoidance Completions
open AuxiliaryPrime Specialization 
universe u
namespace PotentialCM
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {K L H F N : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field H] [NumberField H] [Field F] [NumberField F] [Field N] [NumberField N]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {r : GK H →* GL ι V.D} {J : GL ι V.D}
open Crystalline Hodge Hodge.TateFixed Induction Coefficient
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open scoped TensorProduct
variable {Φ : Rational.Models} {hΦ : Rational.Valid Φ}
open Filter Topology Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open Periods.Weil.Splitting Periods.Weil.Splitting.Spectral
open Periods.Weil.Splitting.Spectral.Unprojected
variable {n : ℕ} {E : Type u} [Field E] {D : Type u} [Group D] [TopologicalSpace D]
    {T : D →* Matrix (Fin n) (Fin n) E} {P : Completed.{u,0} D E}
open RealCohomology OrdinaryGrading PlaceRing

abbrev CArithmetic := BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}

def Pending (Λ : CoefficientTheory.{u}) (U : Parameters.{u}) : Prop :=
  CArithmetic.{u} → Families Λ U

theorem supply {A₀ : Spectra.{u}} {Λ : CoefficientTheory.{u}} {U : Parameters.{u}}
    (M : CArithmetic.{u}) (C : Correspondence A₀) (M₀ : Approximation.{u})
    (h : ParameterLaws U Λ A₀) (hp : PotentialTheorem Λ)
    (I : Induction.ReciprocityLaws.{u}) (g : Pending Λ U) :
    OddFibres A₀.polarized.models :=
  odd C (construct M M₀ h hp (BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.inertia M)
    (Induction.specializations_from_ideles I CompletionPrime.embedded) (g M))

def RingStage (Φ : Crystalline.Rings.{u}) : Prop :=
  ∀ (A : Crystalline.Automorphy.{u}) (U : Parameters.{u}) (_ : RealParameters.{u}),
    Pending (Crystalline.theory Φ A) (Hodge.parameters (adicParameters U))

def UniformStage (Φ : RationalTheory.{u}) : Prop :=
  ∀ (_ : CArithmetic.{u}) (A : Crystalline.Automorphy.{u}) (U : Parameters.{u})
    {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    {ι : Type u} [Fintype ι] [LinearOrder ι] (κ : ℤ_[p] →+* V.D) (s : GK K →* GL ι V.D),
    (∀ n, IsLocallyConstant (modLevel s n)) →
    rationalComparison Φ κ (fun g ↦ (s g).val) →
    OrdinaryExponents ((Coefficient.base V).comp ((inc V).comp κ))
      (scalarExtension (Coefficient.base V) s) →
    UniformLocal (Crystalline.theory Φ.rings A) (Hodge.parameters (adicParameters U))
      κ (Coefficient.base V) (RingHom.id (Coefficient.Closure V.D)) s

def TateStage (Φ : RationalTheory.{u}) : Prop :=
  Inertial.Tate.{u} → UniformStage Φ

theorem ring_stage {Φ : RationalTheory.{u}}
    {Z₀ : ReciprocitySystem.{u}} (hA : CyclotomicNorm Z₀)
    (hB : CrystallineOrdinary Φ Z₀) (h : CrystallineFamilies Φ Z₀)
    (hL : UniformStage Φ) : RingStage Φ.rings := by
  intro A U R M
  let R' : RealParameters.{u} := { R with ordinary := fun i j T ↦ AlgebraicAt i ∧ Function.Bijective j ∧ OrdinaryAtZero i T }
  intro p ℓ m _ _ im K ι _ _ _ _ hp hl hd hm hn hq ha hi he hr hz
  cases h hp hl hd hm (by omega) hq ha hi he hr hz with
  | sheaves V W hV π hπ Z hZ S S' full hω hu hv X N h₁ h₂ H =>
    have hs : S'.Specializations Z := H.all_units hA hB ha
    have hlocal : S'.Local Z R' := by
      intro F _ _ _ Y hF x hx
      obtain ⟨hb,ho⟩ := hs Y hF x hx
      exact ⟨hb,fun h ↦ ⟨closed_point S'.κ,Function.bijective_id,ordinary_order.mpr (ho h)⟩⟩
    have hproj := Sheaf.project hn hω hu hv (X.lefschetz Z hu h₁) (N.lefschetz Z hv h₂) hlocal
    obtain ⟨line⟩ := hproj.onLine im.out.pos U
    refine .systems V W hV π hπ Z hZ _ (locus line full ?_)
    intro L _ _ _ Q hL' x hx hl
    have hg : ∀ v : atPrime L ℓ, Nonempty (GoodPencil.ReductionAt v.val x m) := by
      intro v
      obtain ⟨t,_⟩ := GoodPencil.at_zero (hl v.val (GoodPencil.at_coefficient v))
        (GoodPencil.degree_unit ha v)
      exact ⟨t⟩
    have hc := (H Q hL' x hx).2.1 hg
    intro J _ _ _ T
    exact hL M A U S'.κ _ (S'.levels Z Q x hx) hc ((hs Q hL' x hx).2 hl) T



end PotentialCM
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 470000
set_option maxRecDepth 7600
noncomputable section
open scoped Classical
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary OrderedFlag AtCoefficient
open SingleBlock SinglePlace CutAt Dwork.Matching Dwork.Correction Avoidance Completions
open AuxiliaryPrime Specialization 
universe u
namespace PotentialCM
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {K L H F N : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field H] [NumberField H] [Field F] [NumberField F] [Field N] [NumberField N]
    {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {r : GK H →* GL ι V.D} {J : GL ι V.D}
open Crystalline Hodge Hodge.TateFixed Induction Coefficient
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open scoped TensorProduct
variable {Φ : Rational.Models} {hΦ : Rational.Valid Φ}
open Filter Topology Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open Periods.Weil.Splitting Periods.Weil.Splitting.Spectral
open Periods.Weil.Splitting.Spectral.Unprojected
variable {n : ℕ} {E : Type u} [Field E] {D : Type u} [Group D] [TopologicalSpace D]
    {T : D →* Matrix (Fin n) (Fin n) E} {P : Completed.{u,0} D E}
open RealCohomology OrdinaryGrading PlaceRing

open Periods.Weil.RationalDescent.HodgeProjection
theorem graded_basis {Ψ : Rational.PeriodRings} (hΨ : Rational.StableLaws Ψ)
    (P₁ : PlaceRing.DirectArtin.Family.{u}) (γ : Coefficient.Comparison V.D)
    (z : Frobenius K) (e₀ : Primes.below z.v = p)
    (hg : GradedQuotientsAt hΨ P₁ γ z e₀)
    (s : decomp z.w →* Matrix (Fin n) (Fin n) (Closure V.D))
    (hs : letI := Valued.mk' γ.A.valuation; letI := fieldStructure V; finiteSpace ℚ_[p] s)
    (he : potentiallyStable Ψ z e₀ s)
    (a : Closure V.D ≃+* Hodge.TateFixed.A p)
    (ha : ∀ x, a (integralBase V x) = Hodge.TateFixed.base p x) :
    ∃ (B : Cp.{0} p) (w : ℤ → ℕ),
      (completed (Rational.position (placePoint z e₀)).lift a B).onSpace s w := by
  letI := Valued.mk' γ.A.valuation
  letI := fieldStructure V

  obtain ⟨X⟩ := hg s hs he (selectedWeil_finite hΨ P₁ γ he hs)
  let Z := X.full
  letI := Z.scalar
  letI := Z.normal
  obtain ⟨σ,rfl⟩ := WithCriterion.AllGraded.alg_over Z.Y a ha
  obtain ⟨B,⟨T⟩⟩ := Z.graded
  letI := cpBase B
  let f := read (Total.mapE Z.Y B σ) (Equiv.ulift.{u,0} (α:=Fin n)).symm
  refine ⟨B,period_basis ?_⟩
  let P := completed (Rational.position (placePoint z e₀)).lift σ.toRingEquiv B
  let S : Set (Fin n → B.C) := columns P s
  let W := Submodule.span (M:=Fin n → B.C) B.C S
  have hw : Submodule.span B.C (⋃ j, T.form j '' (Z.steps.step j : Set _)) ≤ W.comap f := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨j,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    change f (T.form j y) ∈ W
    apply Submodule.subset_span
    exact ⟨j,T.weight_at (Rational.position (placePoint z e₀)).fixes_near_one
      Z.realizes σ j y hy⟩
  rw [T.spans] at hw
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := read_onto (Total.mapE Z.Y B σ) Equiv.ulift.{u}.symm x
  exact hw (Submodule.mem_top (x:=y))

open Rational.AtLabel
theorem from_grades {Ψ : Rational.PeriodRings} (M : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u})
    (hΨ : Rational.StableLaws Ψ) (P₁ : PlaceRing.DirectArtin.Family.{u})
    (h : GradedAndGenerators Ψ hΨ P₁) :
    ComparisonLaw.{u} Ψ.cris hΨ.fixed.valid := by
  intro p hp K hK hF V hV ι hi hj κ s hs hc τ
  obtain ⟨γ⟩ := comparison_exists V.D
  obtain ⟨v,a,ha,ht⟩ := global_labels M γ τ
  obtain ⟨g,hg⟩ := (BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.fields M).frobenius _ _ _ v.above
  let z : Frobenius K := ⟨_,_,g,hg⟩
  have e₀ : Primes.below z.v = p := v.char
  obtain ⟨B,c,hc'⟩ := graded_basis hΨ P₁ γ z e₀ (h.graded γ z e₀)
    (indexed z.w s) (coeff_space γ hs z.w) (crystalline_stable hΨ z e₀ hc) a ha
  let s' := scalarExtension (Coefficient.base V) s
  obtain ⟨w,X,hX⟩ := unindex a B (s:=s') z e₀ c hc'
  obtain ⟨Y,hY⟩ := relevel (Rational.position v) a B (s:=s') (w:=w) X hX
  obtain ⟨S,hS⟩ := finite_entries κ a ha
  have ha' : ∀ x, a (((Coefficient.base V).comp ((inc V).comp κ)) x) = Hodge.TateFixed.base p x := by
    rw [Coefficient.unique κ (Coefficient.canonical p V.D).exists.choose]
    exact ha
  have eτ : τ = closureMap a (Rational.position v) :=
    RingHom.ext fun x ↦ (a.eq_symm_apply.mpr (ht x))
  rw [eτ]
  exact ⟨_,w,near_basis (Rational.position v) a (s:=s') (w:=w)
    (Inertial.liftCompletion B) ha' (closed_point κ)
      ⟨S,fun t h' g i j ↦ hS t h' ((s g).val i j)⟩ Y hY⟩


theorem tate_stage {Ψ : Rational.PeriodRings} {hΨ : Rational.StableLaws Ψ}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} (h : GradedAndGenerators Ψ hΨ P₁) :
    TateStage.{u} (Rational.theory Ψ.cris hΨ.fixed.valid) := by
  intro ht M A U p hp K hK hF V hV ι hi hj κ s hs hc ho
  have hw := from_grades M hΨ P₁ h κ s hs hc
  intro J _ _ _ T
  exact uniform M A U ht hc hw ho T




end PotentialCM
end BUFM.PositiveBG
end
