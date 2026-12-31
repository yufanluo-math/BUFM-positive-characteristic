import CoreBatch16182
import CoreBatch10929
import CoreBatch10838


-- PotentialScalars
section



/-! # Potential automorphy through the first spherical operator -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
universe u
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
inductive ScalarCMFirst (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (r : GK K →* GL ι V.D) (D : Coefficient.Comparison V.D) (C : AlgebraicField K) : Prop
  | over (N : AlgebraicField K) [NumberField N] [IsGalois K N] (hz : N.LinearDisjoint C)
      (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι))
      (hp : CMFunctions A π)
      (hw : Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a)
      (agree : scalarTrace Y A D π (scalarExtension (base V) (r.comp (FieldView.fromSubfield N).emb)))


def ScalarPotential (M : Rational.Models) (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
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
      ScalarCMFirst Y A r D C


theorem ScalarPotential.one {M : Rational.Models} (H : ScalarPotential M Y A)
    (l : LocalClassification Y) : CMOneLift M Y A := by
  intro p hp K H₀ _ _ _ _ _ V _ ι _ _ Q r κ hK hi hd hn hp' t hm hm' hb
    hr hκ ho hres hsimple hx hR ht C he hg D hc hD
  have a := H (Q:=Q) (r:=r) hK hi hd hn hp' t hm hm' hb hr hκ ho hres hsimple
    hx hR ht C he hg D hc hD
  cases a with
  | over N hz π a hp hw agree =>
    exact .over N hz π a hp hw (agree.first l)


end Potential
end BUFM.PositiveBG.SinglePlace
end

end


-- FrobeniusPotential
section



/-! # Potential automorphy from normalized Frobenius traces -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
universe u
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
inductive FrobeniusCMFirst (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (r : GK K →* GL ι V.D) (D : Coefficient.Comparison V.D) (C : AlgebraicField K) : Prop
  | over (N : AlgebraicField K) [NumberField N] [IsGalois K N] (hz : N.LinearDisjoint C)
      (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι))
      (hp : CMFunctions A π)
      (hw : Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a)
      (agree : frobeniusTrace Y D π (scalarExtension (base V) (r.comp (FieldView.fromSubfield N).emb)))


def FrobeniusPotential (M : Rational.Models) (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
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
      FrobeniusCMFirst Y A r D C


theorem FrobeniusPotential.scalars {M : Rational.Models} (H : FrobeniusPotential M Y A)
    (l : LocalClassification Y) : ScalarPotential M Y A := by
  intro p hp K H₀ _ _ _ _ _ V _ ι _ _ Q r κ hK hi hd hn hp' t hm hm' hb
    hr hκ ho hres hsimple hx hR ht C he hg D hc hD
  have a := H (Q:=Q) (r:=r) hK hi hd hn hp' t hm hm' hb hr hκ ho hres hsimple
    hx hR ht C he hg D hc hD
  cases a with
  | over N hz π a hp hw agree =>
    exact .over N hz π a hp hw (agree.scalar A l)


end Potential
end BUFM.PositiveBG.SinglePlace
end

end


-- LocalGeometricTrace
section



/-! # The trace of geometric Frobenius from the two local matrix tests -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
universe u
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



open Primes.Marking.Ambient.Projection
open LocalIndices.Roster.CMFactors LocalComparison LocalComparison.Common
open WD.SingleLift WD.SingleLift.OpenMonodromy WD.SingleLift.OpenMonodromy.LocalFormula
open ScalarTransport PlaceRing.LocalWeil
open DefiniteCatalogue.Intrinsic.Spherical
open scoped Classical

theorem part_trace {n : ℕ} {T S : Matrix (Fin n) (Fin n) ℂ}
    (h : Isobaric.FrobeniusPart.Part (toLin' T) (toLin' S)) :
    T.trace = S.trace := by
  have e := isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent h.nil)
  rw [map_sub,standard_trace,standard_trace] at e
  exact sub_eq_zero.mp e

theorem local_trace {n : ℕ} {z : Frobenius K} {e : ℤ_[p] →+* ℂ}
    {ρ : group z →* GL (Fin n) ℂ} {F : LocalWD.Family K n}
    (h : at_lift e ρ R F) :
    (ρ (frob z)⁻¹).val.trace = (F.representation R z (frob z)⁻¹).val.trace := by
  obtain ⟨χ,B,S,_,_,hp,hS⟩ := h
  rw [part_trace hp,← hS]
  exact (Matrix.trace_units_conj B S).symm

theorem good_matrix {n : ℕ} (F : LocalWD.Family K n) (R : LocalWeil.Reciprocity Z)
    (v : Place K) (hv : (F.localAt v).unramified) :
    (F.representation R (reference v) (frob (reference v))⁻¹).val =
       (LocalWD.factor v n).val • (F.raw v).val := by
  let f := reference v
  change (weight R f n (geometricLift f f.frob)).val •
    ((F.localAt f.v).r ((change f.frob.1).onW (f:=reference f.v) (z:=f) rfl
      (geometricLift f f.frob))).val = _
  rw [weight_lift,Change.onW_lift,same_value _ (show (F.localAt f.v).unramified from hv)]
  rfl

theorem reference_trace (h : AtReference Y.symbols.family.weilSystem Y.packets.spectrum x D s) :
    frobeniusTrace Y D x s := by
  let F := (Y.packets.spectrum.systems K (Fintype.card ι)).finitePart x
  apply eventually_cofinite.mpr
  apply ((Reduction.atPrime_finite K p).union F.finite).subset
  intro v hv
  by_contra hn
  have hp : Primes.below v ≠ p := Primes.below_ne.mpr (fun a ↦ hn (.inl a))
  have hu : (F.localAt v).unramified := by_contra fun a ↦ hn (.inr a)
  have ht := local_trace (h.atPlace v hp)
  let z := reference v
  change (Identified.complex D.j (indexed s) z.φ⁻¹).trace =
    (F.representation Y.symbols.family.weilSystem z (frob z)⁻¹).val.trace at ht
  rw [Identified.transported_eq,Identified.transported_trace,good_matrix F _ v hu,
    trace_smul,smul_eq_mul] at ht
  apply hv
  rw [normPower_eq v F.positive]
  exact D.j.symm_apply_eq.mp ht

end Potential
end BUFM.PositiveBG.SinglePlace
end

end


-- NormalizedWeilDeligne
section



/-! # Matching the Frobenius-semisimplified Weil–Deligne representation

We use one prolongation per prime. The integral coordinate and the logarithm of
inertia are constructed from the tame quotient and continuity. A comparison
matches the entire pair after the half-norm twist.
-/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
universe u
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



open Primes.Marking.Ambient.Projection
open LocalIndices.Roster.CMFactors LocalComparison LocalComparison.Common
open WD.SingleLift WD.SingleLift.OpenMonodromy WD.SingleLift.OpenMonodromy.LocalFormula
open ScalarTransport PlaceRing.LocalWeil
open DefiniteCatalogue.Intrinsic.Spherical
open scoped Classical


def markedQuotient (z : Frobenius K) (hp : Primes.below z.v ≠ p) :
    TameQuotient p z :=
  Classical.choice (Published.deriveTame.localTame.quotients K p Fact.out z hp)

def wdMatch (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (s : GK K →* GL ι (Closure V.D))
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (s g).val)
    (z : Frobenius K) (hp : Primes.below z.v ≠ p) : Prop :=
  let H := Published.deriveTame.localTame.quotients K p Fact.out
  let e := WD.TameCoordinate.complex V D
  let Q := markedQuotient z hp
  let h := LocalFormula.laws H e Q hp
  let hi := LocalFormula.integral_mark H e Q hp
  (computed (t:=s) hc Q hi).Matches h.1 h.2 Y.symbols.family.weilSystem
    ((Y.packets.spectrum.systems K _).finitePart x)

structure NormalizedWD (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (s : GK K →* GL ι (Closure V.D)) : Prop where
  semi : SingleBlock.Semisimple s.range
  continuous : letI := Valued.mk' D.A.valuation
               Continuous fun g ↦ (s g).val
  away : ∀ (v : Place K) (hp : Primes.below v ≠ p), wdMatch Y D x s continuous (reference v) hp

theorem NormalizedWD.reference (h : NormalizedWD Y D x s) :
    AtReference Y.symbols.family.weilSystem Y.packets.spectrum x D s := by
  refine ⟨h.semi,h.continuous,fun v hv ↦ ?_⟩
  let z := LocalWD.reference v
  let H := Published.deriveTame.localTame.quotients K p Fact.out
  let e := WD.TameCoordinate.complex V D
  let Q := markedQuotient z hv
  have l := LocalFormula.laws H e Q hv
  have hi := LocalFormula.integral_mark H e Q hv
  exact at_lift.of_matches (T:=computed (t:=s) h.continuous Q hi) l.1 l.2 hi (h.away v hv)

theorem NormalizedWD.trace (h : NormalizedWD Y D x s) : frobeniusTrace Y D x s :=
  reference_trace h.reference

/-- The image of an automorphic Galois representation in an arbitrary basis. -/
def AutomorphicWD (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (s : GK K →* GL ι (Closure V.D)) : Prop :=
  ∃ t : GK K →* GL ι (Closure V.D), NormalizedWD Y D x t ∧
    ∃ b : GL ι (Closure V.D), ∀ g, s g = b * t g * b⁻¹

theorem AutomorphicWD.trace (h : AutomorphicWD Y D x s) : frobeniusTrace Y D x s := by
  obtain ⟨t,ht,b,hb⟩ := h
  filter_upwards [ht.trace] with v hv
  rw [hb,Units.val_mul,Units.val_mul,Matrix.trace_units_conj]
  exact hv

end Potential
end BUFM.PositiveBG.SinglePlace
end

end


-- WDAttachment
section


/-! # One attached representation with normalized local compatibility

The real and CM assertions concern their respective cusps. The assertions
at the residue characteristic and away from it are imposed on the
same attached representation in each case.
-/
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

open Potential

def ordinaryOnField (W : Spectra.{u}) (P : DirectArtin.LocalSymbols.{u})
    (π : (W.systems K (Fintype.card ι)).Rep) (D : Coefficient.Comparison V.D)
    (t : GK K →* GL ι (Closure V.D)) : Prop :=
  let κ := (Coefficient.canonical p V.D).exists.choose
  (W.systems K _).classes.level p π →
    OnField P.family (Seed.fieldInc κ) t →
    ∀ v : Place K, (p : OK K) ∈ v.val →
      OrdinaryOperators.Maximal V D.j v (((W.systems K _).finitePart π).raw v)

structure WDAttachment (Φ : Rational.PeriodRings) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors)
    : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep),
    RealBase N → (A.cusps.π π).byDual (A.cusps.π π) →
    ∀ a : Highest.Weight N (Fintype.card ι), Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      ∃ t : GK N →* GL ι (Closure V.D), NormalizedWD Y c π t ∧
        Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t
          (Highest.numbers a) ∧
        (a = 0 → ordinaryOnField Y.packets.spectrum Y.symbols π c t)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ _ : CM Q, CMFunctions A π →
       Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      ∃ t : GK N →* GL ι (Closure V.D), NormalizedWD Y c π t ∧
        Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a) ∧
        OnePeriod Φ Y.symbols.family.weilSystem Y.packets.spectrum π c t ∧
        (1 < Fintype.card ι →
          (∃ s : N ≃ₐ[ℚ] N, RealPart L s ∧ ConjugateDual A π s) →
          symmetricForm Q t)





theorem WDAttachment.traces (H : WDAttachment Φ Y A) : FrobeniusAttachment Φ Y A := by
  constructor
  · intro N ι _ _ _ _ π hN hd a ha p _ V _ c
    obtain ⟨t,h,u,k⟩ := H.real π hN hd a ha V c
    refine ⟨⟨t,h.reference⟩,⟨t,h.semi,h.continuous,h.trace,u⟩,fun ha ↦
      ⟨t,h.semi,h.continuous,h.trace,?_⟩⟩
    intro hu hO
    exact k ha hu (oneOrdinaryFlag_iff.mp hO)
  intro L N ι _ _ _ _ _ _ _ Q π a hq hc ha p _ V _ c
  obtain ⟨t,h,u,k,o⟩ := H.cm Q π a hq hc ha V c
  exact ⟨⟨t,h.reference⟩,⟨t,h.semi,h.continuous,h.trace,u⟩,⟨t,h.semi,h.continuous,h.trace,k⟩,
    fun hi e ↦ ⟨t,h.semi,h.continuous,h.trace,o hi e⟩⟩

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- LiftingWithWD
section


/-! # Ordinary automorphy lifting with field characters and the attached representation -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange
open Matrix Module Primes Reduction Dwork.Correction AtCoefficient
open Coefficient OrderedFlag
universe u v
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 620000
namespace OrdinaryDual
open Satake.Cuspidal Satake.Cuspidal.LocalWD
open Seed Specialization AuxiliaryPrime Avoidance LargeResidual
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {κ : ℤ_[ℓ] →+* V.D} {r : GK K →* GL ι V.D} {J : GL ι V.D}
    {W : LocalWD.Polar.Spectra.{u}} {c : Closure V.D ≃+* Cplx.{u}}
    {π : (W.systems K (Fintype.card ι)).Rep} {z : Frobenius K}

open PlaceRing OrdinaryGrading
variable {Z : ReciprocitySystem.{u}} {b : Fin (Fintype.card ι) → ℤ}

open Matrix Module IsLocalRing Completions CyclicTower
open Dwork.Hecke SingleBlock Avoidance CutAt
variable {A₀ : ArtinInputs.{u}} {O : (W.catalogue.intrinsic A₀).OrdinaryClasses}
open LocalComparison.Common
namespace OrdinaryPair

open IntegralModels Dwork.Binary PadicInt
variable {μ : GK K →* V.Dˣ} {P₁ : PlaceRing.DirectArtin.Family.{u}}

open IsLocalRing Potential.Polarization
variable {t : GK K →* GL ι (Closure V.D)} {D : Coefficient.Comparison V.D}
    {w : GK K →* GL ι (Integers V.D (Closure V.D))}
    {f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D)}

open PlaceRing.DirectArtin

open LocalWD.Polar Published Published.CuspidalModel Crystalline
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Potential
variable {x : (Y.factors.all K (Fintype.card ι)).Rep}


variable {J₀ : FinitePairs.OneTraceAttachment Φ₀ Y A}
open Infinity Infinity.Global NormSymbol SinglePlace.Induction GlobalArtin
open scoped Classical
open Filter
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FiniteUnits

def LiftedWithWD (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (κ : ℤ_[ℓ] →+* V.D) (μ : GK K →* V.Dˣ) (D : Coefficient.Comparison V.D) (r : GK K →* GL ι V.D) : Prop :=
  ∃ (π : (Y.factors.all K (Fintype.card ι)).Rep) (a : Highest.Weight K (Fintype.card ι)),
    Highest.OfWeight (Y.packets.spectrum.systems K _).classes π a ∧ polarizesLift Y A κ D μ π ∧
    AutomorphicWD Y D π (scalarExtension (base V) r)


def LiftingWithWD (J₀ : FinitePairs.OneTraceAttachment Φ₀ Y A)
    : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {μ : GK K →* V.Dˣ},
    ∀ hK : RealBase K, 0 < Fintype.card ι → 2 < ℓ →
    (∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-Fintype.card ι)) →
    FiniteRamification r →
    (OnField Y.symbols.family (fieldInc κ) (scalarExtension (base V) r)) →
    Simple (geometric (LargeResidual.reduction r)).range →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    (∀ F : FieldView K (cyclotomicField K ℓ),
      let H := ((geometric (LargeResidual.reduction r)).comp F.emb).range
      Finite H ∧ Adequate H ℓ) →
    Simple (scalarExtension (base V) r).range →
    ∀ D : Coefficient.Comparison V.D, Crystalline.AtComparison κ D →
    Potential.Polarization.TotallyOdd D (MonoidHom.id (GK K))
      (scalarExtension (base V) r) (Potential.Polarization.extended μ) →
    seedAtReference J₀ hK D r (specialCharacter μ) →
      LiftedWithWD Y A κ μ D r


theorem LiftingWithWD.traces (H : LiftingWithWD J₀) : MultiplierLifting J₀ := by
  intro p hp K ι _ _ _ _ V _ r κ μ hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  obtain ⟨π,a,ha,hπ,h⟩ := H (r:=r) (κ:=κ) (μ:=μ) hK hn hp' hμ hr
    (oneOrdinaryFlag_iff.mp hO) hs ho hz ht D hd hodd hres
  exact ⟨π,a,ha,hπ,h.trace⟩

end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- PotentialWithWD
section


/-! # Potential automorphy in terms of the attached representation -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
universe u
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
inductive CMWithWD (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (r : GK K →* GL ι V.D) (D : Coefficient.Comparison V.D) (C : AlgebraicField K) : Prop
  | over (N : AlgebraicField K) [NumberField N] [IsGalois K N] (hz : N.LinearDisjoint C)
      (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι))
      (hp : CMFunctions A π)
      (hw : Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a)
      (agree : AutomorphicWD Y D π (scalarExtension (base V) (r.comp (FieldView.fromSubfield N).emb)))


def PotentialWithWD (M : Rational.Models) (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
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
      CMWithWD Y A r D C


theorem PotentialWithWD.traces {M : Rational.Models} (H : PotentialWithWD M Y A) :
    FrobeniusPotential M Y A := by
  intro p hp K H₀ _ _ _ _ _ V _ ι _ _ Q r κ hK hi hd hn hp' t hm hm' hb
    hr hκ ho hres hsimple hx hR ht C he hg D hc hD
  have a := H (Q:=Q) (r:=r) hK hi hd hn hp' t hm hm' hb hr hκ ho hres hsimple
    hx hR ht C he hg D hc hD
  cases a with
  | over N hz π a hp hw agree =>
    exact .over N hz π a hp hw agree.trace

end Potential
end BUFM.PositiveBG.SinglePlace
end

end


-- SharedFrobenius
section



/-! # Uniqueness for the common normalized attachment on a single choice of Frobenius -/

noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
universe u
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
variable {J₁ : FinitePairs.WDAttachment Φ₀ Y A}
set_option linter.unusedSectionVars false

/-- The same representation will be used at good places, in the residual
    congruence and in the comparison at the residue characteristic. -/
def sharesTraces (s t : GK K →* GL ι (Closure V.D)) : Prop :=
  ∀ᶠ v : Place K in cofinite,
    (s (reference v).φ⁻¹).val.trace = (t (reference v).φ⁻¹).val.trace

theorem sharesTraces.equal (C : Chebotarev K)
    (hs : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (s g).val)
    (ht : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (t g).val)
    (h : sharesTraces s t) : ∀ g, (s g).val.trace = (t g).val.trace := by
  letI := Valued.mk' D.A.valuation
  refine C.class_eq (f:=fun g ↦ (s g).val.trace) (g:=fun g ↦ (t g).val.trace)
    hs.matrix_trace ht.matrix_trace (trace_class s) (trace_class t) ?_
  let S := {v : Place K | (s (reference v).φ⁻¹).val.trace ≠ (t (reference v).φ⁻¹).val.trace}
  have hS : S.Finite := h
  exact ⟨S,hS,fun v hv ↦ ⟨reference v,rfl,not_not.mp hv⟩⟩

theorem sharesTraces.conjugate (C : Chebotarev K)
    (hs : Semisimple s.range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (s g).val)
    (ht : NormalizedWD Y D x t)
    (h : sharesTraces s t) : ∃ X, ∀ g, s g = X * t g * X⁻¹ := by
  obtain ⟨X,hX⟩ := TraceCriterion.conjugate ht.semi hs
    (fun g ↦ (h.equal (D:=D) C hc ht.continuous g).symm)
  exact ⟨X,fun g ↦ (hX g).symm⟩

theorem sharesTraces.automorphic (C : Chebotarev K)
    (hs : Semisimple s.range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (s g).val)
    (ht : NormalizedWD Y D x t)
    (h : sharesTraces s t) : AutomorphicWD Y D x s :=
  ⟨t,ht,h.conjugate C hs hc ht⟩

theorem AutomorphicWD.shares (hs : AutomorphicWD Y D x s)
    (ht : NormalizedWD Y D x t) : sharesTraces s t := by
  filter_upwards [hs.trace,ht.trace] with v h k
  exact h.trans k.symm

theorem normalized_unique (C : Chebotarev K)
    (hs : NormalizedWD Y D x s) (ht : NormalizedWD Y D x t) :
    ∃ X, ∀ g, s g = X * t g * X⁻¹ := by
  have h : AutomorphicWD Y D x s := ⟨s,hs,1,fun g ↦ by simp⟩
  exact (h.shares ht).conjugate C hs.semi hs.continuous ht

end Potential

end BUFM.PositiveBG.SinglePlace
end

end


-- SharedAutomorphy
section



/-! # Potential automorphy with one common Galois attachment -/

noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
universe u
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
variable {J₁ : FinitePairs.WDAttachment Φ₀ Y A}
set_option linter.unusedSectionVars false

inductive CMShared (J₁ : FinitePairs.WDAttachment Φ₀ Y A)
    (r : GK K →* GL ι V.D) (D : Coefficient.Comparison V.D) (C : AlgebraicField K) : Prop
  | over (N : AlgebraicField K) [NumberField N] [IsGalois K N] (hz : N.LinearDisjoint C)
      (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι))
      (hp : CMFunctions A π)
      (hw : Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a)
      (agree : ∀ {F : Type u} [Field F] [NumberField F] [Algebra F N]
        (Q : FieldView F N) (hQ : CM Q),
        sharesTraces (scalarExtension (base V) (r.comp (FieldView.fromSubfield N).emb))
          (J₁.cm (ι:=ι) Q π a hQ hp hw V D).choose)


def PotentialOnSystem (M : Rational.Models) (J₁ : FinitePairs.WDAttachment Φ₀ Y A)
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
      CMShared J₁ r D C



theorem CMShared.wd (dense : ∀ (N : Type u) [Field N] [NumberField N], Chebotarev N)
    (hs : Simple (scalarExtension (base V) r).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (h : CMShared J₁ r D C) : CMWithWD Y A r D C := by
  cases h with
  | over N hz π a hp hw agree =>
    let L := FieldView.fromSubfield N
    haveI : L.emb.range.Normal := Completions.normal_range L
    have ss := NormalBaseChange.restrict_ss L.emb (semisimple_simple hs)
    have hp' := hp
    obtain ⟨F,i,n,m,s,H,_⟩ := hp'
    let Q := FieldView.choose F N
    have hQ : CM Q := ⟨H.real,H.imaginary,H.degree⟩
    have ht := (J₁.cm (ι:=ι) Q π a hQ hp hw V D).choose_spec.1
    refine .over N hz π a hp hw ?_
    apply (agree Q hQ).automorphic (dense N) ss _ ht
    letI := Valued.mk' D.A.valuation
    exact hc.comp L.continuous

theorem CMWithWD.shared (J₁ : FinitePairs.WDAttachment Φ₀ Y A)
    (h : CMWithWD Y A r D C) : CMShared J₁ r D C := by
  cases h with
  | over N hz π a hp hw agree =>
    exact .over N hz π a hp hw fun Q hQ ↦
      agree.shares (J₁.cm (ι:=ι) Q π a hQ hp hw V D).choose_spec.1

theorem PotentialOnSystem.wd {M : Rational.Models} (H : PotentialOnSystem M J₁)
    (dense : ∀ (N : Type u) [Field N] [NumberField N], Chebotarev N) :
    PotentialWithWD M Y A := by
  intro p hp K H₀ _ _ _ _ _ V _ ι _ _ Q r κ hK hi hd hn hp' t hm hm' hb
    hr hκ ho hres hsimple hx hR ht C he hg D hc hD
  have a := H (Q:=Q) (r:=r) hK hi hd hn hp' t hm hm' hb hr hκ ho hres hsimple
    hx hR ht C he hg D hc hD
  obtain ⟨_,_,_,h⟩ := hD
  exact a.wd dense hsimple h.2.1

theorem PotentialWithWD.shared {M : Rational.Models} (H : PotentialWithWD M Y A)
    (J₁ : FinitePairs.WDAttachment Φ₀ Y A) : PotentialOnSystem M J₁ := by
  intro p hp K H₀ _ _ _ _ _ V _ ι _ _ Q r κ hK hi hd hn hp' t hm hm' hb
    hr hκ ho hres hsimple hx hR ht C he hg D hc hD
  exact (H (Q:=Q) (r:=r) hK hi hd hn hp' t hm hm' hb hr hκ ho hres hsimple
    hx hR ht C he hg D hc hD).shared J₁

end Potential

end BUFM.PositiveBG.SinglePlace
end

/-! # The reference lattice in the same attached Galois representation -/

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange
open Matrix Module Primes Reduction Dwork.Correction AtCoefficient
open Coefficient OrderedFlag
universe u v
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 620000
namespace OrdinaryDual
open Satake.Cuspidal Satake.Cuspidal.LocalWD
open Seed Specialization AuxiliaryPrime Avoidance LargeResidual
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {κ : ℤ_[ℓ] →+* V.D} {r : GK K →* GL ι V.D} {J : GL ι V.D}
    {W : LocalWD.Polar.Spectra.{u}} {c : Closure V.D ≃+* Cplx.{u}}
    {π : (W.systems K (Fintype.card ι)).Rep} {z : Frobenius K}

open PlaceRing OrdinaryGrading
variable {Z : ReciprocitySystem.{u}} {b : Fin (Fintype.card ι) → ℤ}

open Matrix Module IsLocalRing Completions CyclicTower
open Dwork.Hecke SingleBlock Avoidance CutAt
variable {A₀ : ArtinInputs.{u}} {O : (W.catalogue.intrinsic A₀).OrdinaryClasses}
open LocalComparison.Common
namespace OrdinaryPair

open IntegralModels Dwork.Binary PadicInt
variable {μ : GK K →* V.Dˣ} {P₁ : PlaceRing.DirectArtin.Family.{u}}

open IsLocalRing Potential.Polarization
variable {t : GK K →* GL ι (Closure V.D)} {D : Coefficient.Comparison V.D}
    {w : GK K →* GL ι (Integers V.D (Closure V.D))}
    {f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D)}

open PlaceRing.DirectArtin

open LocalWD.Polar Published Published.CuspidalModel Crystalline
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Potential
variable {x : (Y.factors.all K (Fintype.card ι)).Rep}


variable {J₀ : FinitePairs.OneTraceAttachment Φ₀ Y A}
open Infinity Infinity.Global NormSymbol SinglePlace.Induction GlobalArtin
open scoped Classical
open Filter
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FiniteUnits

variable {J₁ : FinitePairs.WDAttachment Φ₀ Y A}
set_option linter.unusedSectionVars false

def seedOnSystem (J₁ : FinitePairs.WDAttachment Φ₀ Y A) (hK : RealBase K)
    (D : Coefficient.Comparison V.D)
    (r : GK K →* GL ι V.D)
    (η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ) : Prop :=
  ResiduallyOdd (geometric (LargeResidual.reduction r)) η ∧
  ∃ (π : (Y.packets.spectrum.systems K (Fintype.card ι)).Rep)
    (he : (A.cusps.π π).byDual (A.cusps.π π))
    (hw : Highest.OfWeight (Y.packets.spectrum.systems K _).classes π 0),
    (Y.packets.spectrum.systems K _).classes.level ℓ π ∧
    (∀ v : Place K, (ℓ : OK K) ∈ v.val → OrdinaryOperators.Maximal V
      D.j v (((Y.packets.spectrum.systems K _).finitePart π).raw v)) ∧
    let H := J₁.real (ι:=ι) π hK he 0 hw V D
    η = trivialTwist K V (Fintype.card ι) ∧
      ∃ X : GL ι (AlgebraicClosure (ResidueField V.D)),
        ∀ g, X * reduceIn D H.choose H.choose_spec.1.continuous g * X⁻¹ =
          geometric (LargeResidual.reduction r) g


/-- Changing the attachment also changes the stable lattice and the residue embedding.
    The one residual congruence at the original reference suffices. -/
theorem transfer_seed [Nonempty ι] {A : Published.CuspidalModel.Family Y.factors}
    (E : Arithmetic.{u}) (l : LocalClassification Y)
    (C : Chebotarev K) (hs : Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    {t u : GK K →* GL ι (Closure V.D)}
    (ht : AttachedAt Y.packets.spectrum D x t) (hu : AttachedAt Y.packets.spectrum D x u)
    (h : ∃ X : GL ι (AlgebraicClosure (ResidueField V.D)),
      ∀ g, X * reduceIn D t ht.continuous g * X⁻¹ = geometric (LargeResidual.reduction r) g) :
    ∃ X : GL ι (AlgebraicClosure (ResidueField V.D)),
      ∀ g, X * reduceIn D u hu.continuous g * X⁻¹ = geometric (LargeResidual.reduction r) g := by
  haveI : CompactSpace (GK K) := inferInstanceAs
    (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have W := CompactBasis.exists_model D ht.continuous
  have f := residue_extension _ _ (closure_injective V.D)
  have hm := one_congruence (A:=A) (r:=r) l ht W.choose_spec f.choose_spec h
  exact ((hm.matches E l C hs hc hu).reduce hu.continuous).2

variable {hK : RealBase K}
    {η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ}

theorem seedAtReference.shared [Nonempty ι]
    (J₁ : FinitePairs.WDAttachment Φ₀ Y A) (hP : Y.symbols.SingleField)
    (E₀ : ArtinInputs.{u}) (E : Arithmetic.{u}) (l : LocalClassification Y)
    (C : Chebotarev K) (hs : Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (h : seedAtReference J₀ hK D r η) : seedOnSystem J₁ hK D r η := by
  obtain ⟨ho,π,he,hw,hl,hu,hη,hX⟩ := h
  let H := (J₀.real (ι:=ι) π hK he 0 hw V D).1
  let U := J₁.real (ι:=ι) π hK he 0 hw V D
  have ht := FinitePairs.reference_attached (W:=Y.packets.spectrum) (π:=π)
    (c:=D) (t:=H.choose) E₀ ⟨Y.symbols,hP,H.choose_spec⟩
  have ht' := FinitePairs.reference_attached (W:=Y.packets.spectrum) (π:=π)
    (c:=D) (t:=U.choose) E₀ ⟨Y.symbols,hP,U.choose_spec.1.reference⟩
  exact ⟨ho,π,he,hw,hl,hu,hη,transfer_seed (A:=A) E l C hs hc ht ht' hX⟩

theorem seedOnSystem.reference [Nonempty ι]
    (J₀ : FinitePairs.OneTraceAttachment Φ₀ Y A) (hP : Y.symbols.SingleField)
    (E₀ : ArtinInputs.{u}) (E : Arithmetic.{u}) (l : LocalClassification Y)
    (C : Chebotarev K) (hs : Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (h : seedOnSystem J₁ hK D r η) : seedAtReference J₀ hK D r η := by
  obtain ⟨ho,π,he,hw,hl,hu,hη,hX⟩ := h
  let H := (J₀.real (ι:=ι) π hK he 0 hw V D).1
  let U := J₁.real (ι:=ι) π hK he 0 hw V D
  have ht := FinitePairs.reference_attached (W:=Y.packets.spectrum) (π:=π)
    (c:=D) (t:=H.choose) E₀ ⟨Y.symbols,hP,H.choose_spec⟩
  have ht' := FinitePairs.reference_attached (W:=Y.packets.spectrum) (π:=π)
    (c:=D) (t:=U.choose) E₀ ⟨Y.symbols,hP,U.choose_spec.1.reference⟩
  exact ⟨ho,π,he,hw,hl,hu,hη,transfer_seed (A:=A) E l C hs hc ht' ht hX⟩

end OrdinaryPair
end OrdinaryDual

end BUFM.PositiveBG.SinglePlace.BaseChange
end

/-! # Recovering ordinary lifting with the very same attachment -/

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange
open Matrix Module Primes Reduction Dwork.Correction AtCoefficient
open Coefficient OrderedFlag
universe u v
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 620000
namespace OrdinaryDual
open Satake.Cuspidal Satake.Cuspidal.LocalWD
open Seed Specialization AuxiliaryPrime Avoidance LargeResidual
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {κ : ℤ_[ℓ] →+* V.D} {r : GK K →* GL ι V.D} {J : GL ι V.D}
    {W : LocalWD.Polar.Spectra.{u}} {c : Closure V.D ≃+* Cplx.{u}}
    {π : (W.systems K (Fintype.card ι)).Rep} {z : Frobenius K}

open PlaceRing OrdinaryGrading
variable {Z : ReciprocitySystem.{u}} {b : Fin (Fintype.card ι) → ℤ}

open Matrix Module IsLocalRing Completions CyclicTower
open Dwork.Hecke SingleBlock Avoidance CutAt
variable {A₀ : ArtinInputs.{u}} {O : (W.catalogue.intrinsic A₀).OrdinaryClasses}
open LocalComparison.Common
namespace OrdinaryPair

open IntegralModels Dwork.Binary PadicInt
variable {μ : GK K →* V.Dˣ} {P₁ : PlaceRing.DirectArtin.Family.{u}}

open IsLocalRing Potential.Polarization
variable {t : GK K →* GL ι (Closure V.D)} {D : Coefficient.Comparison V.D}
    {w : GK K →* GL ι (Integers V.D (Closure V.D))}
    {f : Integers V.D (Closure V.D) →+* AlgebraicClosure (ResidueField V.D)}

open PlaceRing.DirectArtin

open LocalWD.Polar Published Published.CuspidalModel Crystalline
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Potential
variable {x : (Y.factors.all K (Fintype.card ι)).Rep}


variable {J₀ : FinitePairs.OneTraceAttachment Φ₀ Y A}
open Infinity Infinity.Global NormSymbol SinglePlace.Induction GlobalArtin
open scoped Classical
open Filter
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open FiniteUnits

variable {J₁ : FinitePairs.WDAttachment Φ₀ Y A}
set_option linter.unusedSectionVars false

def liftedOnSystem (J₁ : FinitePairs.WDAttachment Φ₀ Y A) (hK : RealBase K)
    (κ : ℤ_[ℓ] →+* V.D) (μ : GK K →* V.Dˣ) (D : Coefficient.Comparison V.D) (r : GK K →* GL ι V.D) : Prop :=
  ∃ (π : (Y.factors.all K (Fintype.card ι)).Rep) (a : Highest.Weight K (Fintype.card ι)),
    ∃ hw : Highest.OfWeight (Y.packets.spectrum.systems K _).classes π a,
      polarizesLift Y A κ D μ π ∧
      ∀ hd : (A.cusps.π π).byDual (A.cusps.π π),
        sharesTraces (scalarExtension (base V) r) (J₁.real (ι:=ι) π hK hd a hw V D).choose


def LiftingOnSystem (J₁ : FinitePairs.WDAttachment Φ₀ Y A)
    : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {μ : GK K →* V.Dˣ},
    ∀ hK : RealBase K, 0 < Fintype.card ι → 2 < ℓ →
    (∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-Fintype.card ι)) →
    FiniteRamification r →
    (OnField Y.symbols.family (fieldInc κ) (scalarExtension (base V) r)) →
    Simple (geometric (LargeResidual.reduction r)).range →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    (∀ F : FieldView K (cyclotomicField K ℓ),
      let H := ((geometric (LargeResidual.reduction r)).comp F.emb).range
      Finite H ∧ Adequate H ℓ) →
    Simple (scalarExtension (base V) r).range →
    ∀ D : Coefficient.Comparison V.D, Crystalline.AtComparison κ D →
    Potential.Polarization.TotallyOdd D (MonoidHom.id (GK K))
      (scalarExtension (base V) r) (Potential.Polarization.extended μ) →
    seedOnSystem J₁ hK D r (specialCharacter μ) →
      liftedOnSystem J₁ hK κ μ D r



theorem liftedOnSystem.wd {hK : RealBase K}
    (l : LocalClassification Y) (hm : HeckeIndependence A) (C : Chebotarev K)
    (hμ : ∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-Fintype.card ι))
    (hs : Simple (scalarExtension (base V) r).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (h : liftedOnSystem J₁ hK κ μ D r) : LiftedWithWD Y A κ μ D r := by
  obtain ⟨π,a,hw,hπ,ht⟩ := h
  have hd := (hπ.good l hm hμ).dual l hm
  have ha := (J₁.real (ι:=ι) π hK hd a hw V D).choose_spec.1
  exact ⟨π,a,hw,hπ,(ht hd).automorphic C (semisimple_simple hs) hc ha⟩

theorem LiftedWithWD.shared (J₁ : FinitePairs.WDAttachment Φ₀ Y A) (hK : RealBase K)
    (h : LiftedWithWD Y A κ μ D r) : liftedOnSystem J₁ hK κ μ D r := by
  obtain ⟨π,a,hw,hπ,h⟩ := h
  exact ⟨π,a,hw,hπ,fun hd ↦ h.shares (J₁.real (ι:=ι) π hK hd a hw V D).choose_spec.1⟩

theorem LiftingOnSystem.wd (H : LiftingOnSystem J₁)
    (hP : Y.symbols.SingleField) (E₀ : ArtinInputs.{u}) (E : Arithmetic.{u})
    (l : LocalClassification Y) (hm : HeckeIndependence A)
    (C : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) :
    LiftingWithWD J₀ := by
  intro p hp K ι _ _ _ _ V _ r κ μ hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  haveI : Nonempty ι := Fintype.card_pos_iff.mp hn
  have h := hres.shared J₁ hP E₀ E l (C K) hs hodd.2.1
  exact (H (r:=r) (κ:=κ) (μ:=μ) hK hn hp' hμ hr hO hs ho hz ht D hd hodd h).wd
    l hm (C K) hμ ht hodd.2.1

theorem LiftingWithWD.shared (H : LiftingWithWD J₀) (J₁ : FinitePairs.WDAttachment Φ₀ Y A)
    (hP : Y.symbols.SingleField) (E₀ : ArtinInputs.{u}) (E : Arithmetic.{u})
    (l : LocalClassification Y)
    (C : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) :
    LiftingOnSystem J₁ := by
  intro p hp K ι _ _ _ _ V _ r κ μ hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  haveI : Nonempty ι := Fintype.card_pos_iff.mp hn
  have h := hres.reference J₀ hP E₀ E l (C K) hs hodd.2.1
  exact (H (r:=r) (κ:=κ) (μ:=μ) hK hn hp' hμ hr hO hs ho hz ht D hd hodd h).shared J₁ hK

end OrdinaryPair
end OrdinaryDual

end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- AutoGoodPlaces
section


/-! # Recovering the potential automorphy comparison from good places

The input is independent of the global attachment and of the choices
of maximal totally real subfields in its CM part. Both sides use the same
geometric Frobenius and the same normalization.
-/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
universe u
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
variable {J₁ : FinitePairs.WDAttachment Φ₀ Y A}
set_option linter.unusedSectionVars false

theorem frobeniusTrace.sharesOnSystem (h : frobeniusTrace Y D x s)
    (ht : NormalizedWD Y D x t) : sharesTraces s t := by
  filter_upwards [h,ht.trace] with v h₁ h₂
  exact h₁.trans h₂.symm

theorem FrobeniusCMFirst.onSystem (J₁ : FinitePairs.WDAttachment Φ₀ Y A)
    (h : FrobeniusCMFirst Y A r D C) : CMShared J₁ r D C := by
  cases h with
  | over N hz π a hp hw agree =>
    exact .over N hz π a hp hw fun Q hQ ↦
      agree.sharesOnSystem (J₁.cm (ι:=ι) Q π a hQ hp hw V D).choose_spec.1

theorem CMShared.goodPlaces (h : CMShared J₁ r D C) : FrobeniusCMFirst Y A r D C := by
  cases h with
  | over N hz π a hp hw agree =>
    have h₁ := hp
    obtain ⟨F,i,n,m,s,H,_⟩ := h₁
    let Q := FieldView.choose F N
    have hQ : CM Q := ⟨H.real,H.imaginary,H.degree⟩
    have ht := (J₁.cm (ι:=ι) Q π a hQ hp hw V D).choose_spec.1
    refine .over N hz π a hp hw ?_
    filter_upwards [agree Q hQ,ht.trace] with v ha hb
    exact ha.trans hb

theorem FrobeniusPotential.onSystem {M : Rational.Models} (H : FrobeniusPotential M Y A)
    (J₁ : FinitePairs.WDAttachment Φ₀ Y A) : PotentialOnSystem M J₁ := by
  intro p hp K H₀ _ _ _ _ _ V _ ι _ _ Q r κ hK hi hd hn hp' t hm hm' hb
    hr hκ ho hres hsimple hx hR ht C he hg D hc hD
  exact (H (Q:=Q) (r:=r) hK hi hd hn hp' t hm hm' hb hr hκ ho hres hsimple
    hx hR ht C he hg D hc hD).onSystem J₁

theorem PotentialOnSystem.goodPlaces {M : Rational.Models} (H : PotentialOnSystem M J₁) :
    FrobeniusPotential M Y A := by
  intro p hp K H₀ _ _ _ _ _ V _ ι _ _ Q r κ hK hi hd hn hp' t hm hm' hb
    hr hκ ho hres hsimple hx hR ht C he hg D hc hD
  exact (H (Q:=Q) (r:=r) hK hi hd hn hp' t hm hm' hb hr hκ ho hres hsimple
    hx hR ht C he hg D hc hD).goodPlaces

theorem potentialOnSystem_iff {M : Rational.Models} (J₁ : FinitePairs.WDAttachment Φ₀ Y A) :
    PotentialOnSystem M J₁ ↔ FrobeniusPotential M Y A :=
  ⟨PotentialOnSystem.goodPlaces, fun h ↦ h.onSystem J₁⟩

#print axioms FrobeniusPotential.onSystem
#print axioms potentialOnSystem_iff

end Potential
end BUFM.PositiveBG.SinglePlace
end

end
