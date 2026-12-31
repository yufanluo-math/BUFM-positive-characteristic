import Lean
import Verify
import CoreBatch16112


-- TheCMSign
section





/-! # The finite polarization is determined by one archimedean sign -/

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}
open NormClasses ConjugateArtin
open FiniteUnits
variable {s : L ≃ₐ[ℚ] L} {n : ℕ} {ψ : GK K →* ℂˣ}
set_option maxHeartbeats 6200000

theorem move_refl (x : Ideles L) : move (1 : L ≃ₐ[ℚ] L) x = x := by
  apply ConjugateArtin.components
  intro v
  have h : Over (1 : L ≃ₐ[ℚ] L) v v := fun _ ↦ Iff.rfl
  have he : ⇑h.field = id := by
    apply (SplitPlace.dense v).equalizer h.field_continuous continuous_id
    funext a
    exact h.field_global a
  rw [move_on_components h]
  exact congrFun he _

def cmAuto (h : RealPart K s) : L ≃ₐ[K] L :=
  { s.toRingEquiv with commutes' := h.fixed }

theorem auto_ne_one (h : RealPart K s) : cmAuto h ≠ 1 := by
  let τ := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨x,hx⟩ := h.imaginary τ
  intro he
  have e : s x = x := DFunLike.congr_fun he x
  exact hx ((h.conjugate τ x).symm.trans (congrArg τ e))

theorem both_autos [IsGalois K L] (h : RealPart K s) (a : L ≃ₐ[K] L) :
    a = 1 ∨ a = cmAuto h := by
  by_cases ha : a = 1
  · exact Or.inl ha
  right
  exact Dwork.Hecke.same_other (by
    rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,h.degree]) ha (auto_ne_one h)

theorem product_of_two [IsGalois K L] (h : RealPart K s) {G : Type*} [CommMonoid G]
    (f : (L ≃ₐ[K] L) → G) :
    ∏ σ, f σ = f (cmAuto h) * f 1 := by
  have he : (Finset.univ : Finset (L ≃ₐ[K] L)) = {cmAuto h,1} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact (both_autos h a).symm
  rw [he,Finset.prod_insert (by simpa using auto_ne_one h),Finset.prod_singleton]

theorem finite_norm [IsGalois K L] {x : fullGroup K} {y : fullGroup L} (h : RealPart K s)
    (hn : NormOf x y) : x.1 = relNorm h y.1 := by
  apply IdeleBase.injective K L
  rw [hn.1,CMNorm.relative,product_of_two h]
  change move s y.1 * move (1 : L ≃ₐ[ℚ] L) y.1 = _
  rw [move_refl]

theorem infinite_norm [IsGalois K L] {x : fullGroup K} {y : fullGroup L} (h : RealPart K s)
    (hn : NormOf x y) : x.2 ∈ positives K := by
  intro t
  obtain ⟨e,he⟩ := h.extensions
  let τ := e (.inl (complexify t))
  have hf : τ.comp (IsScalarTower.toAlgHom ℚ K L) = complexify t :=
    AlgHom.ext fun a ↦ ((he (complexify t)).2 a).1
  have hc : τ.comp ((cmAuto h).restrictScalars ℚ).toAlgHom = mate τ :=
    AlgHom.ext fun a ↦ h.conjugate τ.toRingHom a
  have eq := hn.2 τ
  rw [hf,product_of_two h,hc] at eq
  change x.2.val (complexify t) = y.2.val (mate τ) * y.2.val τ at eq
  change 0 < (x.2.val (complexify t)).val.re
  rw [eq,Units.val_mul,y.2.property τ,mul_comm,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_pos.mpr (y.2.val τ).ne_zero

theorem trivial_on_norm [IsGalois K L] (h : RealPart K s)
    (hc : FinitePolarization P.family.weilSystem h n C ψ)
    {x : fullGroup K} (hx : PrincipalNorm L x) : C.full x = 1 := by
  obtain ⟨b,y,hb⟩ := hx
  have he : C.full (x / principal K b) = 1 := by
    change C.fin (x / principal K b).1 * C.inf (x / principal K b).2 = 1
    rw [finite_norm h hb,hc.norm,hc.positive _ (infinite_norm h hb),one_mul]
  rw [map_div,div_eq_one] at he
  exact he.trans (C.full_principal b)

theorem small_galois [IsGalois K L] (h : RealPart K s) : commutative K L := by
  intro a b
  rcases both_autos h a with rfl|rfl <;> rcases both_autos h b with rfl|rfl <;> simp

theorem determined_by_sign (H : ClassFieldTheorems P K) (Z : FieldView K L)
    (h : RealPart K s) {D : ClassChar K} {ξ : GK K →* ℂˣ}
    (hc : FinitePolarization P.family.weilSystem h n C ψ)
    (hd : FinitePolarization P.family.weilSystem h 1 D ξ) (x : fullGroup K) :
    C.full x = D.full x ^ n := by
  letI : Algebra.IsQuadraticExtension K L := ⟨h.degree⟩
  obtain ⟨r,_,hk⟩ := H.artin Z (small_galois h)
  let φ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  have hr : NumberField.ComplexEmbedding.IsReal φ := by ext a; exact h.real φ a
  let t := hr.embedding
  let a : fullGroup K := (1,oneNegative t)
  have ea : D.full a = -1 := by
    change D.fin 1 * D.inf (oneNegative t) = _
    rw [map_one,one_mul,hd.algebraic.signs,pow_one]
  have ha : r (project K a) ≠ 1 := by
    intro he
    have q := trivial_on_norm h hd ((hk a).mp he)
    rw [ea] at q
    have q' := congrArg Units.val q
    change (-1:ℂ) = 1 at q'
    norm_num at q'
  by_cases hx : r (project K x) = 1
  · rw [trivial_on_norm h hc ((hk x).mp hx),trivial_on_norm h hd ((hk x).mp hx),one_pow]
  have ex : r (project K x) = r (project K a) :=
    Dwork.Hecke.same_other (by
      rw [Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,h.degree]) hx ha
  have eq : PrincipalNorm L (x/a) := (hk _).mp (by rw [map_div,map_div,div_eq_one,ex])
  have ec := trivial_on_norm h hc eq
  have ed := trivial_on_norm h hd eq
  rw [map_div,div_eq_one] at ec ed
  rw [ec,ed,ea]
  change C.fin 1 * C.inf (oneNegative t) = _
  rw [map_one,one_mul,hc.algebraic.signs]

theorem determined_on_galois (H : ClassFieldTheorems P K) (Z : FieldView K L)
    (h : RealPart K s) {D : ClassChar K} {ξ : GK K →* ℂˣ}
    (hc : FinitePolarization P.family.weilSystem h n C ψ)
    (hd : FinitePolarization P.family.weilSystem h 1 D ξ)
    (E : Chebotarev K) : ψ = ξ ^ n := by
  have he (x : Ideles K) : C.fin x = D.fin x ^ n := by
    have hh := determined_by_sign H Z h hc hd (x,1)
    change C.fin x * C.inf 1 = (D.fin x * D.inf 1)^n at hh
    simpa only [map_one,mul_one] using hh
  apply MonoidHom.ext
  have hv : (fun g ↦ ψ g) = (fun g ↦ ξ g ^ n) := by
    apply Continuous.ext_on (E.dense_outside Set.finite_empty) hc.locally.continuous
      (hd.locally.continuous.pow n)
    rintro _ ⟨z,_,rfl⟩
    exact (hc.local_map z (LocalWeil.frob z)⁻¹).symm.trans
      ((he _).trans (congrArg (fun t ↦ t^n) (hd.local_map z (LocalWeil.frob z)⁻¹)))
  exact congrFun hv

theorem sign_character (hP : P.SingleField)
    (B : ∀ (F : Type u) [Field F] [NumberField F], ClassFieldTheorems P F)
    (E : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F)
    (Z : FieldView K L) (h : RealPart K s)
    (hc : WithSeparateMaps fun R ↦ FinitePolarization R.family.weilSystem h n C ψ) :
    ψ = ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp (Z.quadratic h.degree))^n := by
  have H : ∀ (F : Type u) [Field F] [NumberField F], NormTheorem P F :=
    fun F _ _ ↦ ((B F).normGroups hP).fixed hP.norm
  let G := DirectArtin.Global P.family (LocalSymbols.assembled (finite (forget H)) E)
  obtain ⟨D,hd⟩ := finite_pair G E Z h 1
  rw [pow_one] at hd
  exact determined_on_galois (B K) Z h ((WithSeparateMaps.iff hP.norm).mp hc) hd (E K)

end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}

open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil

open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000

open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin

open Induction
namespace FinitePairs
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra L N] {Q : FieldView L N} {n : ℕ}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

open Infinity.Global.NormClasses AtCoefficient
variable {P₀ : LocalSymbols.{u}}

def symmetricForm (Q : FieldView L N) (t : GK N →* GL ι (Closure V.D)) : Prop :=
  let κ := (Coefficient.canonical p V.D).exists.choose
  ∃ (τ : L →+* ℂ) (g : GK L), RealLift τ g ∧
    ∃ b : LinearMap.BilinForm (Closure V.D) (Fin (Fintype.card ι) → Closure V.D),
      b.Nondegenerate ∧ (∀ x y, b x y = b y x) ∧
      ∀ u v : GK N, Q.emb v = g * Q.emb u * g → ∀ x y,
        b (indexed t u *ᵥ x) (indexed t v *ᵥ y) =
          Isobaric.power (Tate.pass (Closure V.D) (Tate.cyc N κ))
            ((1:ℤ)-Fintype.card ι) u * b x y

omit [CharZero V.D] in
theorem symmetricForm.normalized {t : GK N →* GL ι (Closure V.D)}
    (d : finrank L N = 2) (hi : Nonreal N) (ht : symmetricForm Q t) :
    let κ := (Coefficient.canonical p V.D).exists.choose
    ∃ (τ : L →+* ℂ) (g : GK L), RealLift τ g ∧
      Nonempty (CMSign.Pairing Q g (CMSign.multiplier Q d
        (Tate.pass (Closure V.D) (Tate.cyc L κ)) (Fintype.card ι)) (indexed t)) := by
  intro κ
  obtain ⟨τ,g,hg,b,hb,hs,he⟩ := ht
  refine ⟨τ,g,hg,⟨b,hb,?_,?_⟩⟩
  · intro x y
    rw [CMSign.negative _ hi (CMSign.tate_odd κ) hg,Units.val_neg,Units.val_one,neg_neg,one_mul]
    exact hs x y
  · intro u v h x y
    rw [CMSign.restricted,he u v h]
    unfold Isobaric.power
    simp only [Tate.pass,Tate.cyc,MonoidHom.comp_apply,Q.cyclotomic]
    rfl

omit [CharZero V.D] in
theorem symmetricForm.polarized (hP : P₀.SingleField)
    (B : ∀ (F : Type u) [Field F] [NumberField F], ClassFieldTheorems P₀ F)
    (D : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F)
    {t : GK N →* GL ι (Closure V.D)}
    {π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep}
    (ht : symmetricForm Q t) : HasFunctionalPolarizations Y A Q π c t := by
  intro _ s h _ C ψ hc
  rw [Infinity.Global.sign_character hP B D Q h hc]
  dsimp only
  rw [multiplier_eq]
  exact ht.normalized h.degree h.imaginary

structure SignAttachment (Φ : Rational.PeriodRings) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors)
    : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep),
    RealBase N → (A.cusps.π π).byDual (A.cusps.π π) →
    ∀ a : Highest.Weight N (Fintype.card ι), Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D),
        (WithSeparateMaps fun Q' ↦ AtReference Q'.family.weilSystem Y.packets.spectrum π c t)) ∧
      Observed Y A c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t
          (Highest.numbers a)) ∧
        (a = 0 → Observed Y A c π fun t ↦ WithSeparateMaps fun Q' ↦ OrdinaryComparison Y.packets.spectrum Q'.family π c t)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ _ : CM Q, CMFunctions A π →
       Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D),
        (WithSeparateMaps fun Q' ↦ AtReference Q'.family.weilSystem Y.packets.spectrum π c t)) ∧
      Observed Y A c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a)) ∧
        Observed Y A c π (fun t ↦ WithSeparateMaps fun Q' ↦ ReferencePeriods Φ Q'.family.weilSystem Y.packets.spectrum π c t) ∧
        (1 < Fintype.card ι →
          (∃ s : N ≃ₐ[ℚ] N, RealPart L s ∧ ConjugateDual A π s) →
          Observed Y A c π (symmetricForm Q))

theorem SignAttachment.all (H : SignAttachment Φ Y A) (hP : P₀.SingleField)
    (B : ∀ (F : Type u) [Field F] [NumberField F], ClassFieldTheorems P₀ F)
    (D : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) :
    IndependentAttachment Φ Y A := by
  refine ⟨H.real,?_⟩
  intro L N ι _ _ _ _ _ _ _ Q π a hq hc ha p _ V _ c
  obtain ⟨r,u,v,w⟩ := H.cm Q π a hq hc ha V c
  refine ⟨r,u,v,?_⟩
  by_cases he : 1 < Fintype.card ι ∧ ∃ s : N ≃ₐ[ℚ] N, RealPart L s ∧ ConjugateDual A π s
  · obtain ⟨t,hs,ht,hg,hb⟩ := w he.1 he.2
    exact ⟨t,hs,ht,hg,hb.polarized hP B D⟩
  obtain ⟨t,hs,ht,hg,_⟩ := u
  exact ⟨t,hs,ht,hg,fun hn s h hs ↦ (he ⟨hn,s,h,hs⟩).elim⟩

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.CuspidalClasses.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.forms.realizations Z.forms.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.forms.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : Tilt.InertialTensors.injection P ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromCounts (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (e : RealCohomology.IntegralPencil.EvenFromCounts.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_the_cm_sign : Boston.Inertial.{u,u} :=
  torsion_from_fermat_counts d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.all d.theorems.fields.test B (fun K _ _ ↦ (E₁.split K).quotients))
    A S T₀ g c' a₀ r e M

theorem away_from_the_cm_sign : Boston.FiniteImage.{u,u} :=
  away_from_fermat_counts d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.all d.theorems.fields.test B (fun K _ _ ↦ (E₁.split K).quotients))
    A S T₀ g c' a₀ r e M

theorem statements_from_the_cm_sign : Boston.FullResults.{u} :=
  statements_from_fermat_counts d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.all d.theorems.fields.test B (fun K _ _ ↦ (E₁.split K).quotients))
    A S T₀ g c' a₀ r e M

theorem witt_from_the_cm_sign : Deformation.FullWittCorollary.{u} :=
  witt_from_fermat_counts d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.all d.theorems.fields.test B (fun K _ _ ↦ (E₁.split K).quotients))
    A S T₀ g c' a₀ r e M
end BUFM.PositiveBG

end



end


-- OriginalGrading
section





/-! # The Fermat comparison with the roots of the number field -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered.Origin
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 420000

variable {R H G I W : Type u} [Field R] [CommGroup H] [CommGroup G]
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Rˣ} {w : I → ℤ} {a : H →* Matrix W W R}
    {b' : I → G →* Rˣ}


theorem diagonal_range (τ : I ≃ I) (v : I → R) :
    Submodule.map (LinearEquiv.funCongrLeft R R τ).toLinearMap
      (LinearMap.range (diagonal v).mulVecLin) =
        LinearMap.range (diagonal fun i ↦ v (τ i)).mulVecLin := by
  ext x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    refine ⟨y ∘ τ,?_⟩
    ext i
    change (diagonal (fun i ↦ v (τ i)) *ᵥ (y ∘ τ)) i = (diagonal v *ᵥ y) (τ i)
    rw [mulVec_diagonal,mulVec_diagonal]
    rfl
  rintro ⟨y,rfl⟩
  refine ⟨_,⟨y ∘ τ.symm,rfl⟩,?_⟩
  ext i
  change (diagonal v *ᵥ (y ∘ τ.symm)) (τ i) = (diagonal (fun i ↦ v (τ i)) *ᵥ y) i
  rw [mulVec_diagonal,mulVec_diagonal,Function.comp_apply,τ.symm_apply_apply]

def rearrange (τ : I ≃ I) (f : G →* H) (hb : ∀ i g, (b' i g).val = (b (τ i) (f g)).val)
    (C : Comparison a (action b w) (RingHom.id R)) :
    Comparison (a.comp f) (action b' (w ∘ τ)) (RingHom.id R) where
  fil := C.fil
  decreasing := C.decreasing
  stable j g := C.stable j (f g)
  graded j := (C.graded j).trans ((LinearEquiv.funCongrLeft R R τ).ofSubmodules _ _
    (diagonal_range τ (fun i ↦ if w i = j then (1:R) else 0)))
  natural := by
    intro j g x hx
    funext i
    have h := congrFun (C.natural j (f g) x hx) (τ i)
    change _ = (diagonal (fun i ↦ (b i (f g)).val) *ᵥ _) (τ i) at h
    change _ = (diagonal (fun i ↦ (b' i g).val) *ᵥ _) i
    rw [mulVec_diagonal] at h ⊢
    rw [hb]
    exact h

end BUFM.Dwork.DualPair.Integral.Bundle.Filtered.Origin
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000


open Origin.PrimeFiltration


namespace PrimitiveDescent

namespace Native
open Ground

variable {N R : Type u} [Field N] [Field R] {ζ : N} (hz : IsPrimitiveRoot ζ m)
    (j : N →+* E) {f : R →+* E} (hs : ∃ x, IsPrimitiveRoot (f x) m)
    {ξ : Eˣ} (hl : IsPrimitiveRoot ξ.val m)


def atBase (hz : IsPrimitiveRoot ζ m) (j : N →+* E) (hs : ∃ x, IsPrimitiveRoot (f x) m)
    (t : Characters (Slots s) m) :
    (Slots s → rootsOfUnity m N) →* Rˣ :=
  (characters (s:=s) f hs.choose_spec t).comp
    (Diagonal.relabel s hz (anchor_primitive (hz.map_of_injective j.injective))).toMonoidHom

omit [DecidableEq ι] in
theorem atBase_value (t : Characters (Slots s) m) (z : Slots s → rootsOfUnity m N) :
    f (atBase hz j hs t z).val = j (tupleChar (eigenvalue (RingHom.id N)) t.val z) :=
  (character_value f hs.choose_spec t _).trans
    (match_tuple hz (anchor_primitive (hz.map_of_injective j.injective))
      (f:=RingHom.id E) (j:=j) rfl z t.val)

omit [DecidableEq ι] in
theorem relabel_character {w : (ZMod m)ˣ} {x : R} (hx : IsPrimitiveRoot (f x) m)
    (hl : IsPrimitiveRoot ξ.val m) (h : j ζ = ξ.val ^ w.val.val)
    (t : Characters (Slots s) m) (z : Slots s → rootsOfUnity m E) :
    (characters f hx t z).val =
      (atBase hz j hs (permute w t)
        ((Diagonal.relabel s hz (IsPrimitiveRoot.coe_units_iff.mp hl)).symm z)).val := by
  let e := Diagonal.relabel s hz (IsPrimitiveRoot.coe_units_iff.mp hl)
  obtain ⟨u,rfl⟩ := e.surjective z
  change _ = (atBase hz j hs (permute w t) (e.symm (e u))).val
  rw [e.symm_apply_apply]
  apply f.injective
  rw [character_value,atBase_value]
  unfold tupleChar Dwork.Fermat.weight
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact root_value hz (IsPrimitiveRoot.coe_units_iff.mp hl) (f:=RingHom.id E) (j:=j) hl h
    (u i) (t.val i)

omit [DecidableEq ι] in
theorem inverse_group (hl : IsPrimitiveRoot ξ.val m) (z : symmetry s E) :
    matchGroup s hl (anchor_primitive hz) z =
      (matchGroup s hz (IsPrimitiveRoot.coe_units_iff.mp hl)).symm z := by
  apply (matchGroup s hz (IsPrimitiveRoot.coe_units_iff.mp hl)).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  funext i
  apply Subtype.ext
  apply Units.ext
  have h := through_anchor hl hz (IsPrimitiveRoot.coe_units_iff.mp hl) (z.val i)
  exact (congrArg (fun r : rootsOfUnity m E ↦ r.val.val) h).trans (Orientation.eval hl _)

end Native
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000


open Origin.PrimeFiltration


namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

variable {B : PlaceData p E K₀} {x : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x) D.m}

open Ground
variable {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} (hz : IsPrimitiveRoot ζ D.m) (hξ : IsPrimitiveRoot ξ₀ D.m)
    {t : K} (ht : t ^ D.m ≠ 1) (Y : Ground.Family (labels D e) N)
    (b : K →+* B.L)

namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E]
open Filtered.Conjugate
set_option maxHeartbeats 14800000
set_option synthInstance.maxHeartbeats 930000
variable {hz hξ ht Y b} {hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m}


abbrev baseRoots (B : PlaceData p E K₀) (e : ι ≃ Dwork.Index D.r)
    (hz : IsPrimitiveRoot ζ D.m) (b : K →+* B.L) :=
  Diagonal.relabel (labels D e) hz (anchor_primitive
    (hz.map_of_injective ((B.base.toRingHom.comp b).comp (algebraMap N K)).injective))

structure BaseFibre (B : PlaceData p E K₀) (hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m)
    (hz : IsPrimitiveRoot ζ D.m) (ht : t ^ D.m ≠ 1) (Y : Ground.Family (labels D e) N)
    (b : K →+* B.L) where
  origin : ZeroFibre (labels D e) B.embed hs.choose_spec Ground.index
  deRham : Filtered.Comparison
    (origin.action.comp ((baseRoots B e hz b).toMonoidHom.comp
      (symmetry (labels D e) N).subtype)) Y.B
    ((B.base.toRingHom.comp b).comp (atSection (algebraMap N K) ht))

def BaseFibre.relabelled (hx : IsPrimitiveRoot (via B.embed x) D.m)
    (hξ : IsPrimitiveRoot ξ₀ D.m) (C : BaseFibre B hs hz ht Y b) :
    ZeroFibre (labels D e) B.embed hx (atLabel hz hξ ht Y b B.base).origin := by
  let j := (B.base.toRingHom.comp b).comp (algebraMap N K)
  have hl := IsPrimitiveRoot.coe_units_iff.mpr hξ
  have hw := primitive_scaling (hz.map_of_injective j.injective) hl
  let f := ((Diagonal.relabel (labels D e) hz hξ).symm.trans (baseRoots B e hz b)).toMonoidHom
  refine {
    W := C.origin.W
    a := C.origin.a.comp f
    φ := C.origin.φ
    invertible := C.origin.invertible
    commute := fun z ↦ C.origin.commute _
    comparison := Filtered.Origin.rearrange (permute hw.choose) f
      (b':=characters (s:=labels D e) (via B.embed) hx)
      (fun t z ↦ Native.relabel_character hz j hs hx hl hw.choose_spec t z)
      C.origin.comparison
    bottom := C.origin.bottom
    top := C.origin.top
    weak := C.origin.weak }

def BaseFibre.one (hx : IsPrimitiveRoot (via B.embed x) D.m) (hξ : IsPrimitiveRoot ξ₀ D.m)
    (C : BaseFibre B hs hz ht Y b) : One B hx hz hξ ht Y b where
  origin := C.relabelled hx hξ
  deRham := {
    fil := C.deRham.fil
    decreasing := C.deRham.decreasing
    stable := fun j h ↦ C.deRham.stable j ((matchGroup (labels D e) hz hξ).symm h)
    graded := C.deRham.graded
    natural := fun j h ↦ C.deRham.natural j ((matchGroup (labels D e) hz hξ).symm h) }
end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end



end


-- BaseRoots
section





/-! # The odd crystalline comparison in the original coordinates of the ground field -/

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open CommonFibre Weil.Splitting.CrystalInput Projected
open RationalDescent Trivialization
variable {W : Type u} [Fintype W] [DecidableEq W]
    (Z : Crystalline.RationalPeriods ℚ_[p] G)
    {B : PlaceData p E Z.F} {x₀ : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x₀) D.m}

    (u : symmetry (labels D e) E →* Matrix W W E)
    (V₁ : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
set_option maxHeartbeats 11000000

open Crystalline
set_option maxHeartbeats 16000000

variable {φ : Z.R →ₐ[ℚ_[p]] Z.R} {z : Z.Rˣ}
    (P : AtPlace Z B.L B.t B.σ φ z)
    (hφ : ∀ y, φ (Z.j y) = Z.j (B.σ y))
    (U : symmetry (labels D e) E →* Matrix W W ℚ_[p])

open Ground
namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E] {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} {hz : IsPrimitiveRoot ζ D.m} {hξ : IsPrimitiveRoot ξ₀ D.m}
    {t : K} {ht : t ^ D.m ≠ 1} {Y : Ground.Family (labels D e) N}
    {b : K →+* B.L} {hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m}
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) (X : BaseFibre B hs hz ht Y b)

def nativeFirst : Prop :=
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := B.t.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  let F := P.full Z hφ
  ∃ C : CoefficientFields.PrimeComparison Z
      (F.wholeTest.comparison (degree_mul p) (degree_fixed B.σ))
      ((down p).toRingHom.mapMatrix X.origin.φ) V₁
      (fun _ : PUnit.{u+1} ↦ B.base.toRingHom)
      (fun _ ↦ X.deRham.fil),
    ∀ a x, value C.e ((algebraMap ℚ_[p] Z.F).mapMatrix (((down p).toRingHom.mapMatrix) (X.origin.a (baseRoots B e hz b a.val))) *ᵥ x) =
      (U₀ a).mulVecLin.baseChange Z.R (value C.e x)

omit [IsAlgClosure ℚ_[p] E] in
theorem nativeFirst.all_labels (h : nativeFirst Z V₁ P hφ U₀ X)
    (hx : IsPrimitiveRoot (via B.embed x₀) D.m) (hl : IsPrimitiveRoot ξ₀.val D.m) :
    first Z V₁ P hφ (U₀.comp (matchGroup (labels D e) hl (anchor_primitive hz)).toMonoidHom)
      (X.one hx (IsPrimitiveRoot.coe_units_iff.mp hl)) := by
  have e₀ : U₀.comp (matchGroup (labels D e) hl (anchor_primitive hz)).toMonoidHom =
      U₀.comp (matchGroup (labels D e) hz (IsPrimitiveRoot.coe_units_iff.mp hl)).symm.toMonoidHom :=
    DFunLike.ext _ _ (fun a ↦ congrArg U₀ (Native.inverse_group (s:=labels D e) hz (ξ:=ξ₀) hl a))
  rw [e₀]
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun a x ↦ hC ((matchGroup (labels D e) hz (IsPrimitiveRoot.coe_units_iff.mp hl)).symm a) x⟩
end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

open PlaceRing RealCohomology.LocalParameter

open PrimitiveDescent
set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)

open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)

variable (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open scoped TensorProduct
open Ground.Projective TateFixed.Inertial
variable (O₁ : Operators e hz) (ρ : GK K →* Matrix O₁.W O₁.W ℤ_[p])

def originalAction (p : ℕ) [Fact p.Prime] (X₀ : Operators e hz) :
    symmetry (labels D e) N →* Matrix X₀.W X₀.W ℚ_[p] :=
  ((Int.castRingHom ℚ_[p]).mapMatrix.toMonoidHom.comp X₀.a).comp (symmetry (labels D e) N).subtype

def pointOriginal (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Y : Ground.Family (labels D e) N)
    {x : K} (ht : x ^ D.m ≠ 1) : Prop :=
  ∀ (E : Type u) [Field E] [Algebra ℚ_[p] E] [IsAlgClosure ℚ_[p] E],
  ∀ (v : atPrime K p) (a : O v.val), atField v.val x = into (O v.val) a →
    a ∈ maximalIdeal (O v.val) → IsUnit (1-a^D.m) →
    ∀ (w : RootIdeal K) (hw : Above w v.val),
      let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
      let d₀ := position w₀
      let Z := localPeriods (h₀ p) d₀
      let B := withEmbedding d₀ R₀ H₀ h₀ E
      let b := originalSection d₀ (h₀ p) (H₀.all.stable p) E
      ∀ hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m,
      ∃ C : ReferenceLabel.BaseFibre B hs hz ht Y b,
        ReferenceLabel.nativeFirst Z (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix).toMonoidHom.comp (ρ.comp (decomp w).subtype))
          (deRhamPlace.realize d₀ R₀ H₀ h₀ E (P₀ w₀))
          (constant_compatibility d₀ R₀ H₀ h₀ E) (originalAction p O₁) C

variable {R₀ H₀ h₀ P₀ Y ht}
omit [NumberField N] in
theorem pointOriginal.all (h : pointOriginal O₁ ρ R₀ H₀ h₀ P₀ Y ht)
    (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) :
    pointLabel O₁ ρ R₀ H₀ h₀ P₀ κ hx Y ht := by
  letI : Algebra ℚ_[p] (Closure V.D) := (intoClosure (V:=V) κ.toRingHom).toAlgebra
  letI : IsAlgClosure ℚ_[p] (Closure V.D) := field_at_prime κ
  intro v a ea ha hu w hw
  let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
  let B := withEmbedding (position w₀) R₀ H₀ h₀ (Closure V.D)
  have h₁ := primitive κ hx B.embed
  have l : IsPrimitiveRoot (Units.map (localMap V).toMonoidHom ξ).val D.m :=
    fraction_root (localMap V) (inject_local V) hx
  obtain ⟨C,hC⟩ := h (Closure V.D) v a ea ha hu w hw ⟨_,h₁⟩
  exact ⟨C.one h₁ (IsPrimitiveRoot.coe_units_iff.mp l),
    ReferenceLabel.nativeFirst.all_labels _ _ _ _ _ _ hC h₁ l⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 17000000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

open Levels.Transport

def OddOriginalFibre (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Y : Ground.Projective.Relative (labels D e) N) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1), ∃ η : Between w t ht,
      letI := matrixOrder ι
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      ∀ ρ : GK K →* Matrix O.W O.W ℤ_[p], (∀ g, T.entries η (Q'.emb g) (ρ g)) →
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        IntegralStalk.pointHodge O ρ Y ht' (liftCompletion (standardCp p)) s) ∧
      IntegralStalk.pointSmooth O ρ R₀.cris (algebraMap H K t) ∧
        IntegralStalk.pointOriginal O ρ R₀ H₀ h₀ P₀ Y.coordinates ht'

variable {T : Levels β X p} {R₀ H₀ h₀ P₀}

omit [NumberField N] in
theorem OddOriginalFibre.all {Y : Ground.Projective.Relative (labels D e) N}
    (h : OddOriginalFibre O Q T R₀ H₀ h₀ P₀ Y) : OddPeriodFibre O Q T R₀ H₀ h₀ P₀ Y := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  obtain ⟨η,hη⟩ := h w Q' hH hK hs z hx
  refine ⟨η,fun ρ hρ ↦ ?_⟩
  obtain ⟨a,b,c⟩ := hη ρ hρ
  exact ⟨a,b,fun κ _ he ↦ c.all _ _ κ he⟩

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

inductive OddBasePaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (s : ComplexPoints.Compass.AnalyticAt (ComplexPoints.Compass.geometric
      (hz.map_of_injective Q.subfield.injective)) D.m) (Y : OnProjective e N)
    (X : ComplexPoints.Compass.Integral D.m (Y.ops hz).W)
    (hd : X.Rotates (Y.ops hz).B.val)
    (hc : ∀ v, X.turn 0 v = (Y.ops hz).C.val *ᵥ v)
    (hb : (Y.ops hz).AtInfinity X)
    (hp : (Y.ops hz).LocalVariation)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X 2),
        T.fermatComparisons Q.subfield.toRingHom (Y.ops hz).a (Y.ops hz).J.val ∧
        OddArithmeticZero (Y.ops hz) Q T ∧
        OddTraceFibre (Y.ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X ℓ),
        T.fermatComparisons Q.subfield.toRingHom (Y.ops hz).a (Y.ops hz).J.val ∧
        OddArithmeticZero (Y.ops hz) Q T ∧
        OddTraceFibre (Y.ops hz) Q T ∧
        OddOriginalFibre (Y.ops hz) Q T R₀ H₀ h₀ P₀ D₀)

theorem OddBasePaths.counts (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddBasePaths R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddCountPaths R₀ H₀ h₀ P₀ Q hr hn d hz e := by
  rintro ⟨s,Y,X,hd,hc,hb,hp,h₂,⟨G,hG,f,k⟩⟩
  refine .sheaves s Y X hd hc hb hp h₂ ⟨G,hG,f,?_⟩
  dsimp only
  intro ℓ hl g i j
  obtain ⟨T',a',b',c',p'⟩ := k ℓ g i j
  exact ⟨T',a',b',c',p'.all⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromBase (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddBasePaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromBase.counts {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromBase T H) : OddFromCounts T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddBasePaths.counts _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.CuspidalClasses.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.forms.realizations Z.forms.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.forms.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : Tilt.InertialTensors.injection P ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromBase (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (e : RealCohomology.IntegralPencil.EvenFromCounts.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_the_base_roots : Boston.Inertial.{u,u} :=
  torsion_from_the_cm_sign d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.counts⟩ c' a₀ r e M

theorem away_from_the_base_roots : Boston.FiniteImage.{u,u} :=
  away_from_the_cm_sign d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.counts⟩ c' a₀ r e M

theorem statements_from_the_base_roots : Boston.FullResults.{u} :=
  statements_from_the_cm_sign d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.counts⟩ c' a₀ r e M

theorem witt_from_the_base_roots : Deformation.FullWittCorollary.{u} :=
  witt_from_the_cm_sign d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.counts⟩ c' a₀ r e M
end BUFM.PositiveBG

end



end


-- FiniteTraces
section





/-! # Trace comparison at individual precisions and a single test at zero over the CM field -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset
open scoped Classical
universe u v w t b
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 500000

variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n m q : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {R R' : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}

namespace Pullbacks

section Word
variable {S S' : Type*} [CommRing S] [CommRing S']
    (X : Matrix V V S) (b : G → Matrix V V S)

def word : List (Option G) → Matrix V V S
  | [] => 1
  | none :: l => word l * X
  | some g :: l => word l * b g

theorem word_append (u v : List (Option G)) :
    word X b (u ++ v) = word X b v * word X b u := by
  induction u with
  | nil => rw [List.nil_append,word,mul_one]
  | cons t u ih =>
    cases t <;> rw [List.cons_append,word,ih,word,mul_assoc]

theorem word_map (f : S →+* S') (l : List (Option G)) :
    f.mapMatrix (word X b l) = word (f.mapMatrix X) (fun g ↦ f.mapMatrix (b g)) l := by
  induction l with
  | nil => rw [word,map_one,word]
  | cons t l ih =>
    cases t <;> rw [word,map_mul,ih,word]

def lengthOfFrobenius : List (Option G) → ℕ
  | [] => 0
  | none :: l => lengthOfFrobenius l + 1
  | some _ :: l => lengthOfFrobenius l

def number (n q : ℕ) (l : List (Option G)) : S :=
  (∑ j ∈ range (n+1), ((q:S) ^ lengthOfFrobenius l)^j) - Matrix.trace (word X b l)

theorem number_map (f : S →+* S') (l : List (Option G)) :
    f (number X b n q l) =
      number (f.mapMatrix X) (fun g ↦ f.mapMatrix (b g)) n q l := by
  have ht : f (word X b l).trace = (f.mapMatrix (word X b l)).trace := AddMonoidHom.map_trace f _
  rw [number,map_sub,map_sum,ht,word_map,number]
  simp only [map_pow,map_natCast]

end Word

variable (C : Pullbacks n q R a)

theorem middle_apply (l : List (Option G)) (y : V → E) :
    C.pull n l (C.beta y) = C.beta (word R a l *ᵥ y) := by
  induction l generalizing y with
  | nil => rw [C.identity,word,one_mulVec]; rfl
  | cons b l ih =>
    rw [← List.singleton_append,C.comp,List.singleton_append,Module.End.mul_apply]
    cases b
    · rw [C.frobenius,ih,word,Matrix.mulVec_mulVec]
    rw [C.symmetry,ih,word,Matrix.mulVec_mulVec]

theorem middle (l : List (Option G)) :
    LinearMap.trace E (C.H n) (C.pull n l) = (word R a l).trace := by
  have h : C.pull n l = C.beta.conj (word R a l).mulVecLin := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := C.beta.surjective x
    rw [middle_apply,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    rfl
  rw [h,LinearMap.trace_conj',LinearMap.trace_eq_matrix_trace E (Pi.basisFun E V)]
  change (LinearMap.toMatrix' (Matrix.toLin' _)).trace = _
  rw [LinearMap.toMatrix'_toLin']

omit [DecidableEq V] in
theorem line_apply (l : List (Option G)) (j : ℕ) (hj : j ≤ n) :
    C.pull (2*j) l (C.power j) = ((q:E)^lengthOfFrobenius l)^j • C.power j := by
  induction l with
  | nil => rw [C.identity,lengthOfFrobenius,pow_zero,one_pow,one_smul]; rfl
  | cons b l ih =>
    rw [← List.singleton_append,C.comp,List.singleton_append,Module.End.mul_apply,C.on_power j hj,map_smul,ih,smul_smul]
    cases b
    · simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,lengthOfFrobenius,
        pow_succ',mul_pow]
    simp only [Option.isSome_some,↓reduceIte,one_pow,one_mul,lengthOfFrobenius]

omit [DecidableEq V] in
theorem line (l : List (Option G)) (j : ℕ) (hj : j ≤ n) :
    LinearMap.trace E (C.H (2*j)) (C.pull (2*j) l) = ((q:E)^lengthOfFrobenius l)^j := by
  have he : finrank E (C.H (2*j)) = 1 :=
    finrank_eq_one_iff'.mpr ⟨_,C.spans j hj⟩
  have h : C.pull (2*j) l = ((q:E)^lengthOfFrobenius l)^j • LinearMap.id := by
    ext x
    obtain ⟨c,rfl⟩ := (C.spans j hj).2 x
    rw [map_smul,C.line_apply l j hj,smul_comm]
    rfl
  rw [h,map_smul,LinearMap.trace_id,he,Nat.cast_one,smul_eq_mul,mul_one]

end Pullbacks
end BUFM.PositiveBG.Hypersurface.Geometric
end

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset
open scoped Classical
universe u v w t b
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 500000

variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n m q : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {R R' : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}

namespace Pullbacks

theorem formula (C : Pullbacks n q R a) (hn : Odd n) (l : List (Option G)) :
    C.alternating l = number R a n q l := by
  rw [alternating,number,← ambient_sum]
  have hmem : n ∈ range (2*n+1) := mem_range.mpr (by omega)
  have ht : (word R a l).trace =
      ∑ i ∈ range (2*n+1), if n = i then (word R a l).trace else 0 := by
    rw [Finset.sum_ite_eq,if_pos hmem]
  rw [ht,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  by_cases he : n = i
  · subst i
    rw [if_neg (Nat.not_even_iff_odd.mpr hn),if_pos rfl,zero_sub,hn.neg_one_pow,neg_one_mul,
      C.middle]
  rw [if_neg he,sub_zero]
  rcases Nat.even_or_odd i with h|h
  · rw [if_pos h,h.neg_one_pow,one_mul]
    obtain ⟨k,hk⟩ := h
    rw [show i = 2*k by omega,show 2*k/2 = k by omega]
    exact C.line l k (by omega)
  haveI := C.odd i hi' h (Ne.symm he)
  have hz : C.pull i l = 0 := Subsingleton.elim _ _
  rw [if_neg (Nat.not_even_iff_odd.mpr h),hz,map_zero,mul_zero]

def newPull (C : Pullbacks n q R a) (X : Matrix V V E) (i : ℕ) (l : List (Option G)) :
    Module.End E (C.H i) :=
  if h : n = i then h ▸ C.beta.conj (word X a l).mulVecLin else C.pull i l

theorem newPull_middle (C : Pullbacks n q R a) (X : Matrix V V E) (l : List (Option G)) :
    C.newPull X n l = C.beta.conj (word X a l).mulVecLin := by
  rw [newPull,dif_pos rfl]

omit [DecidableEq V] in
theorem even_ne (hn : Odd n) (k : ℕ) : n ≠ 2*k :=
  fun h ↦ (Nat.not_even_iff_odd.mpr hn) (h.symm ▸ even_two_mul k)

theorem newPull_even (C : Pullbacks n q R a) (X : Matrix V V E) (hn : Odd n)
    (j : ℕ) (l : List (Option G)) : C.newPull X (2*j) l = C.pull (2*j) l :=
  dif_neg (even_ne hn j)

def replaceMiddle (C : Pullbacks n q R a) (hn : Odd n) (X : Matrix V V E) :
    Pullbacks n q X a where
  H := C.H
  pull := C.newPull X
  identity i := by
    by_cases hi : n = i
    · subst i
      rw [newPull_middle,word,Matrix.mulVecLin_one]
      ext y
      rw [LinearEquiv.conj_apply_apply,LinearMap.id_apply,LinearEquiv.apply_symm_apply]
      rfl
    rw [newPull,dif_neg hi,C.identity]
  comp i u v := by
    by_cases hi : n = i
    · subst i
      rw [newPull_middle,newPull_middle,newPull_middle,word_append,mulVecLin_mul]
      ext y
      rw [Module.End.mul_apply,LinearEquiv.conj_apply_apply,LinearEquiv.conj_apply_apply,
        LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
      rfl
    simp only [newPull,dif_neg hi,C.comp]
  beta := C.beta
  frobenius := by
    intro y
    rw [newPull_middle,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,word,word,one_mul]
    rfl
  symmetry := by
    intro g y
    rw [newPull_middle,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,word,word,one_mul]
    rfl
  power := C.power
  spans := C.spans
  odd := C.odd
  hyperplane := C.hyperplane
  step := C.step
  unit := by
    intro y
    have he : C.newPull X 0 y = C.pull 0 y := C.newPull_even X hn 0 y
    rw [he,C.unit]
  degree := by
    intro j hj g y
    rw [C.newPull_even X hn,C.newPull_even X hn,C.degree j hj]

end Pullbacks
end BUFM.PositiveBG.Hypersurface.Geometric
end

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset
open scoped Classical
universe u v w t b
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 500000

variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n m q : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {R R' : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}

open Pullbacks PadicInt

variable {p : ℕ} [Fact p.Prime] {A : Matrix V V ℤ_[p]} {b : G → Matrix V V ℤ}

def integralNumber (A : Matrix V V ℤ_[p]) (b : G → Matrix V V ℤ) (n q : ℕ)
    (l : List (Option G)) :=
  number A (fun g ↦ (Int.castRingHom ℤ_[p]).mapMatrix (b g)) n q l

theorem map_integralNumber {S : Type*} [CommRing S] (f : ℤ_[p] →+* S) (l : List (Option G)) :
    f (integralNumber A b n q l) =
    number (f.mapMatrix A) (fun g ↦ (Int.castRingHom S).mapMatrix (b g)) n q l := by
  rw [integralNumber,number_map]
  have he (g : G) : f.mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix (b g)) =
      (Int.castRingHom S).mapMatrix (b g) := by
    ext i j
    exact map_intCast f _
  simp only [he]

theorem EtaleTrace.limit (hn : Odd (m-2))
    (h : ∀ a : ℕ, 0 < a → ∃ X : Matrix V V ℤ_[p],
      (∀ i j, toZModPow a (X i j) = toZModPow a (A i j)) ∧
      Nonempty (EtaleTrace m q x w ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix X)
        (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (b g)))) :
    Nonempty (EtaleTrace m q x w ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix A)
      (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (b g))) := by
  obtain ⟨X,_,⟨T⟩⟩ := h 1 Nat.one_pos
  refine ⟨⟨T.spaces.replaceMiddle hn _,?_⟩⟩
  intro hc hi hs l D r hr hm he hp ew ht hf
  have result : (Nat.card (Twist.FixedChart.Points D m x r) : ℤ_[p]) =
      integralNumber A b (m-2) q l := by
    apply ext_of_toZModPow.mp
    intro a
    by_cases ha : 0 < a
    · obtain ⟨Y,hY,⟨U⟩⟩ := h a ha
      have hc' : (Nat.card (Twist.FixedChart.Points D m x r) : ℤ_[p]) =
          integralNumber Y b (m-2) q l := by
        apply IsFractionRing.injective ℤ_[p] ℚ_[p]
        rw [map_natCast,map_integralNumber,← U.spaces.formula hn]
        exact U.fixed hc hi hs l D r hr hm he hp ew ht hf
      rw [hc',map_integralNumber,map_integralNumber,
        show (toZModPow a).mapMatrix Y = (toZModPow a).mapMatrix A from Matrix.ext hY]
    have : a = 0 := by omega
    subst a
    haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  rw [Pullbacks.formula _ hn,← map_integralNumber,← result,map_natCast]

end BUFM.PositiveBG.Hypersurface.Geometric
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

open Hypersurface RealCohomology.IntegralPencil.PrimeAction
open Geometric PadicInt
attribute [local instance] Middle.movingResidue Middle.fullResidue
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 720000

theorem fixedAbove (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N)
    (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m) (z : Frobenius L)
    (hf : fixesRoots D.m z.φ⁻¹) :
    ∃ f : Frobenius N, Reduction.below L f.v = z.v ∧
      Primes.norm f.v = Primes.norm z.v ∧ Q.emb f.φ⁻¹ = z.φ⁻¹ := by
  have he : z.φ⁻¹ ∈ Q.emb.range := by
    rw [← quadraticSign_ker Q d]
    by_contra h
    let t : rootsOfUnity D.m N :=
      ⟨Units.mk0 ζ (hz.ne_zero (NeZero.ne _)),Units.ext hz.pow_eq_one⟩
    have hy := invert_root Q hr hn d (g:=z.φ⁻¹) h t
    change actOn z.φ⁻¹ (Q.subfield ζ) = Q.subfield (t.val⁻¹).val at hy
    rw [hf (Q.subfield ζ) (hz.map_of_injective Q.subfield.injective).pow_eq_one] at hy
    have hi : ζ = ζ⁻¹ := (Q.subfield.injective hy).trans (Units.val_inv_eq_inv_val t.val)
    have h₂ : ζ^2 = 1 := by
      rw [sq]
      exact (congrArg (ζ * ·) hi).trans (mul_inv_cancel₀ (hz.ne_zero (NeZero.ne _)))
    have hd := Nat.le_of_dvd (show 0 < 2 by decide) (hz.dvd_of_pow_eq_one 2 h₂)
    exact (not_le_of_gt (Hypersurface.slot_dimension D)) hd
  obtain ⟨a,ha⟩ := he
  obtain ⟨f,_,hv,hq,hf⟩ := RelativeFrobenius.lift Q z ha
  exact ⟨f,hv,hq,by rw [hf,ha]⟩

theorem awayAbove {v : Place N} {u : Place L} {m : ℕ} (hv : Reduction.below L v = u)
    (h : u ∉ atPrime L m) : v ∉ atPrime N m := by
  intro e
  apply h
  rw [← hv]
  exact (FieldView.residue_below (F:=L) v m).mpr e

theorem zeroAt_value (O : Operators e hz) (p : ℕ) [Fact p.Prime] {v : Place N}
    (hv : v ∉ atPrime N D.m) (t : Slots (labels D e) → rootsOfUnity D.m N) :
    ∃ b : ℤ, ∀ X : Matrix O.W O.W ℤ_[p], O.zeroAt (p:=p) X hv →
      (X * (Int.castRingHom ℤ_[p]).mapMatrix (O.a t)).trace = (b : ℤ_[p]) := by
  haveI := res_max v
  letI := res_finite v
  letI := Ideal.Quotient.field v.val
  let f := algebraMap (residueAt v) (AlgebraicClosure (residueAt v))
  let a := matchRoots (PositiveBG.Orientation.tag_primitive hz hv) (anchor_primitive hz)
  let g := a.symm ∘ t
  let A : Twist (Slots (labels D e)) (AlgebraicClosure (residueAt v)) :=
    Hypersurface.diagonal g
  refine ⟨fermatNumber D.m (Primes.norm v) A,fun X h ↦ ?_⟩
  have hm := slot_count (admissible D e).injective
  have h₀ := EtaleTrace.intersection hm h
  obtain ⟨U⟩ := Intersection.trace (outer:=true) h₀ (fun _ _ ↦ rfl)
  have hP := Twist.diagonal_projective (m:=D.m) f (0 : residueAt v)
    (show 0 < 1 by decide) g (.inl (map_zero _))
  rw [map_zero] at hP
  have hx : (0:AlgebraicClosure (residueAt v))^D.m ≠ 1 := by
    rw [zero_pow (NeZero.ne D.m)]; exact zero_ne_one
  have hn := jacobian hm (degree_nonzero f hv) hx
  have hf : Finite (A.geometric D.m 0 (Primes.norm v ^ 1)) := by
    letI := Twist.FixedChart.finite (x:=(0:AlgebraicClosure (residueAt v))) (m:=D.m) hP.transverse
    exact Finite.of_surjective (Twist.FixedChart.compare hm) (Twist.FixedChart.compare hm).surjective
  have eq := U.fixed hn 1 (by decide) g hf hP
  have hl := Hypersurface.slot_dimension D
  have ho := D.odd
  have hodd : Odd (D.m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  rw [Groups.alternating,Cohomology.alternating_eq _ hodd,Matrix.trace_mul_comm] at eq
  simp only [pow_one] at eq
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  rw [trace_cast,map_intCast]
  unfold fermatNumber
  rw [Int.cast_sub,Int.cast_sum]
  simp only [Int.cast_natCast,Int.cast_pow]
  have ht : a ∘ g = t := funext fun i ↦ a.apply_symm_apply (t i)
  rw [← ht]
  rw [eq,sub_sub_cancel]

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

open Hypersurface RealCohomology.IntegralPencil.PrimeAction
open Geometric PadicInt
attribute [local instance] Middle.movingResidue Middle.fullResidue
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 720000

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {X : Compass.Integral D.m O.W}
    {T : Levels β X p}

def oddCentral (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∃ B, ∀ a ha, (T a ha).integralAtInfinity B ∧
    (T a ha).hasAddition ∧ (T a ha).cupFunction O.J.val ∧
    (T a ha).restrictedOperators (labelledRoot Q.subfield.toRingHom) O.a ∧
    ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m,
      ∃ Y : Matrix O.W O.W ℤ_[p], (∀ i j, toZModPow a (Y i j) =
        (T a ha).origin (Q.emb z.φ⁻¹) (Pi.single j 1) i) ∧ O.zeroAt Y hv

theorem oddCentral.cm (h : oddCentral O Q T) : OddArithmeticZero O Q T := by
  obtain ⟨_,h⟩ := h
  intro z hp hv A hA
  have hl := Hypersurface.slot_dimension D
  have ho := D.odd
  have hn : Odd (D.m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  haveI := res_max z.v
  refine EtaleTrace.limit hn ?_
  intro a ha
  obtain ⟨Y,hY,ht⟩ := (h a ha).2.2.2.2 z hp hv
  exact ⟨Y,fun i j ↦ (hY i j).trans (hA a ha i j).symm,ht⟩

theorem oddCentral.real (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (h : oddCentral O Q T) : T.atFermat Q.subfield.toRingHom O.a O.J.val := by
  obtain ⟨B,h⟩ := h
  refine ⟨⟨B,fun a ha ↦ (h a ha).1⟩,fun a ha ↦
    ⟨(h a ha).2.1,(h a ha).2.2.1,(h a ha).2.2.2.1⟩,?_⟩
  intro z hp hv hf t
  obtain ⟨f,he,_,hg⟩ := fixedAbove Q hr hn d hz z hf
  have hw := awayAbove he hv
  obtain ⟨b,hb⟩ := zeroAt_value O p hw t
  refine ⟨b,fun a ha ↦ ?_⟩
  obtain ⟨Y,hY,hT⟩ := (h a ha).2.2.2.2 f (awayAbove he hp) hw
  rw [hg] at hY
  have hc : (toZModPow a).mapMatrix Y = (T a ha).columns z.φ⁻¹ := Matrix.ext hY
  have hu := congrArg (toZModPow a) (hb Y hT)
  rw [trace_cast,map_intCast,hc] at hu
  refine Eq.trans ?_ hu
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun ((h a ha).2.1.linear _ z.φ⁻¹ (fun j ↦ (O.a t j i : ZMod (p^a)))) i

def OddPrecision (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1), ∃ η : Between w t ht,
      letI := matrixOrder ι
      let ht' := hz.map_of_injective (algebraMap N K).injective
      ∀ z : Frobenius K, z.v ∉ atPrime K p →
        ∀ r : ReductionAt z.v (algebraMap H K t) D.m,
          ∀ a ha, ∃ A : Matrix O.W O.W ℤ_[p], (∀ i j, toZModPow a (A i j) =
            (T a ha).action η (Q'.emb z.φ⁻¹) (Pi.single j 1) i) ∧
            O.movingAt ht' r A

omit [NumberField N] in
theorem OddPrecision.all (h : OddPrecision O Q T) : OddTraceFibre O Q T := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  obtain ⟨η,hη⟩ := h w Q' hH hK hs z hx
  refine ⟨η,?_⟩
  dsimp only
  intro v hp r A hA
  have hl := Hypersurface.slot_dimension D
  have ho := D.odd
  have hn : Odd (D.m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  haveI := res_max v.v
  refine EtaleTrace.limit hn ?_
  intro a ha
  obtain ⟨Y,hY,ht⟩ := hη v hp r a ha
  exact ⟨Y,fun i j ↦ (hY i j).trans (hA a ha i j).symm,ht⟩

end CharacterPair
end BUFM.PositiveBG
end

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

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PadicInt
open ComplexPoints
open Levels.Transport
variable [NumberField K] {β : AlgebraicClosure K →+* ℂ} {X : Compass.Integral m C.W} {T : Levels β X p}

def EvenPrecision {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
    (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1), ∃ η : Between Y x hx,
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          ∀ a ha, ∃ D : Matrix C.W C.W ℤ_[p], (∀ i j, toZModPow a (D i j) =
            (T a ha).action η z.φ⁻¹ (Pi.single j 1) i) ∧
          Nonempty (Hypersurface.Geometric.EtaleTrace m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix D)
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))

theorem EvenPrecision.all (hm : 2 < m) (ho : Odd m) {hω : IsPrimitiveRoot ω m}
    (h : EvenPrecision (C:=C) T hω) : EvenTraceFibre (C:=C) T hω := by
  intro L _ _ _ Y hr x hx
  obtain ⟨η,hη⟩ := h Y hr x hx
  refine ⟨η,?_⟩
  intro z hp r A hA
  have hn : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
  refine Hypersurface.Geometric.EtaleTrace.limit hn ?_
  intro a ha
  obtain ⟨D,hD,ht⟩ := hη z hp r a ha
  exact ⟨D,fun i j ↦ (hD i j).trans (hA a ha i j).symm,ht⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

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

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

inductive EvenPrecisionPaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (X : ComplexPoints.Compass.Integral m Y.betti.W)
    (s₁ : ComplexPoints.Compass.AnalyticAt Y.L.j m) (b : ZMod m → GL Y.betti.W ℤ)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hv : X.Acts (fun i ↦ (b i).val))
    (hr : ∃ z : rootsOfUnity m (AlgebraicClosure K), Y.L.j z.val.val = ComplexPoints.Compass.unit m ∧
      X.Rotates ((Y.ranked hω).a (Circles.middle z)))
    (hn : Circles.NodalAtOne (Y.ranked hω) (b 0))
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) X)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j X p),
        T.fermatComparisons (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        EvenPrecision (C:=Y.betti) T hω ∧
        EvenPeriodFibre (C:=Y.betti) T P M hω (Fintype.card ι))

def EvenFromPrecision (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenPrecisionPaths Q.family.inertiaSystem M m K ι ht dim ho he

theorem EvenFromPrecision.origins {M : Rational.Models} (e : EvenFromPrecision.{u} M) :
    EvenFromOrigins.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,X,s₁,b,hω,hv,hrot,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  refine ⟨Q,hQ,.sheaves Y X s₁ b hω hv hrot hnod s ?_⟩
  intro p hpr h₂ hpm
  obtain ⟨T,h,hJ,d,r⟩ := t p h₂ hpm
  exact ⟨T,h.residues (by simp) hm ho,hJ,d.all hm ho,r⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

inductive OddPrecisionPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (s : ComplexPoints.Compass.AnalyticAt (ComplexPoints.Compass.geometric
      (hz.map_of_injective Q.subfield.injective)) D.m) (Y : OnProjective e N)
    (X : ComplexPoints.Compass.Integral D.m (Y.ops hz).W)
    (hd : X.Rotates (Y.ops hz).B.val)
    (hc : ∀ v, X.turn 0 v = (Y.ops hz).C.val *ᵥ v)
    (hb : (Y.ops hz).AtInfinity X)
    (hp : (Y.ops hz).LocalVariation)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X 2),
        oddCentral (Y.ops hz) Q T ∧
        OddPrecision (Y.ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X ℓ),
        oddCentral (Y.ops hz) Q T ∧
        OddPrecision (Y.ops hz) Q T ∧
        OddOriginalFibre (Y.ops hz) Q T R₀ H₀ h₀ P₀ D₀)

theorem OddPrecisionPaths.origins (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddPrecisionPaths R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddOriginPaths R₀ H₀ h₀ P₀ Q hr hn d hz e := by
  rintro ⟨s,Y,X,hd,hc,hb,hp,⟨T,a,b⟩,⟨G,hG,f,k⟩⟩
  refine .sheaves s Y X hd hc hb hp ⟨T,a.real hr hn d,a.cm,b.all⟩ ⟨G,hG,f,?_⟩
  dsimp only
  intro ℓ hl g i j
  obtain ⟨T',a',b',p'⟩ := k ℓ g i j
  exact ⟨T',a'.real hr hn d,a'.cm,b'.all,p'.all⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromPrecision (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddPrecisionPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromPrecision.origins {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromPrecision T H) : OddFromOrigins T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddPrecisionPaths.origins _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.CuspidalClasses.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.forms.realizations Z.forms.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.forms.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : Tilt.InertialTensors.injection P ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromPrecision (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (e : RealCohomology.IntegralPencil.EvenFromPrecision.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_finite_traces : Boston.Inertial.{u,u} :=
  torsion_from_geometric_origins d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.all d.theorems.fields.test B (fun K _ _ ↦ (E₁.split K).quotients))
    A S T₀ ⟨g.1,g.2.origins⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromPrecision.origins e) M

theorem away_from_finite_traces : Boston.FiniteImage.{u,u} :=
  away_from_geometric_origins d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.all d.theorems.fields.test B (fun K _ _ ↦ (E₁.split K).quotients))
    A S T₀ ⟨g.1,g.2.origins⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromPrecision.origins e) M

theorem statements_from_finite_traces : Boston.FullResults.{u} :=
  statements_from_geometric_origins d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.all d.theorems.fields.test B (fun K _ _ ↦ (E₁.split K).quotients))
    A S T₀ ⟨g.1,g.2.origins⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromPrecision.origins e) M

theorem witt_from_finite_traces : Deformation.FullWittCorollary.{u} :=
  witt_from_geometric_origins d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.all d.theorems.fields.test B (fun K _ _ ↦ (E₁.split K).quotients))
    A S T₀ ⟨g.1,g.2.origins⟩ c' a₀ r (RealCohomology.IntegralPencil.EvenFromPrecision.origins e) M
end BUFM.PositiveBG

end



end
