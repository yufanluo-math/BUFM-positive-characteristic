import CoreBatch16179
import BUFM.DiscriminantChange
import CoreBatch10929


-- ReductionOfAttachment
section


/-! # A definite residual representation from the attached representation -/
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


omit [Fact ℓ.Prime] in
def reduceIn (D : Coefficient.Comparison V.D) (t : GK K →* GL ι (Closure V.D))
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (t g).val) :
    GK K →* GL ι (AlgebraicClosure (ResidueField V.D)) := by
  haveI : CompactSpace (GK K) := inferInstanceAs
    (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  let f := (residue_extension _ _ (closure_injective V.D)).choose
  exact (GeneralLinearGroup.map f).comp (CompactBasis.exists_model D hc).choose

theorem MatchesAt.reduce {s : GK K →* GL ι (AlgebraicClosure (ResidueField V.D))}
    {η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ}
    (h : MatchesAt D s η t) (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (t g).val) :
    η = trivialTwist K V (Fintype.card ι) ∧
      ∃ X : GL ι (AlgebraicClosure (ResidueField V.D)), ∀ g,
        X * reduceIn D t hc g * X⁻¹ = s g := by
  haveI : CompactSpace (GK K) := inferInstanceAs
    (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have W := CompactBasis.exists_model D hc
  have f := residue_extension _ _ (closure_injective V.D)
  exact (h.2.2.2 _ W.choose_spec _ f.choose_spec).2.2.2.2

end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- SeedAtReference
section


/-! # The ordinary seed uses the representation provided by the attachment theorem -/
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
def seedAtReference (J₀ : FinitePairs.OneTraceAttachment Φ₀ Y A) (hK : RealBase K)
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
    let H := (J₀.real (ι:=ι) π hK he 0 hw V D).1
    η = trivialTwist K V (Fintype.card ι) ∧
      ∃ X : GL ι (AlgebraicClosure (ResidueField V.D)),
        ∀ g, X * reduceIn D H.choose H.choose_spec.continuous g * X⁻¹ =
          geometric (LargeResidual.reduction r) g

theorem OneReduction.seed [Nonempty ι] (J₀ : FinitePairs.OneTraceAttachment Φ₀ Y A)
    (hK : RealBase K) (hP : Y.symbols.SingleField)
    (E₀ : ArtinInputs.{u}) (E : Arithmetic.{u}) (l : LocalClassification Y)
    (C : Chebotarev K) (hs : Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    {η : GK K →* (AlgebraicClosure (ResidueField V.D))ˣ}
    (h : OneReduction Y A D r η) : seedAtReference J₀ hK D r η := by
  obtain ⟨ho,π,he,hw,hl,hu,_,hh⟩ := h.every E l C hs hc
  refine ⟨ho,π,he,hw,hl,?_,?_⟩
  · intro v hv
    exact OrdinaryOperators.maximal_iff.mpr (OrdinaryOperators.uniform_iff.mp (hu v hv)).some
  let H := (J₀.real (ι:=ι) π hK he 0 hw V D).1
  have hyp := FinitePairs.reference_attached (W:=Y.packets.spectrum) (π:=π)
    (c:=D) (t:=H.choose) E₀ ⟨Y.symbols,hP,H.choose_spec⟩
  exact (hh H.choose hyp).reduce H.choose_spec.continuous

end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- LiftedAtOnePrime
section



/-! # Comparison of Hecke polynomials at a single lift of each good prime -/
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
def chosenPolynomial (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (r : GK K →* GL ι V.D) : Prop :=
  atOne fun z : Frobenius K ↦ ∃ a : Ix.{u} (Fintype.card ι) → ℂ, (A.cusps.π x).hecke z.v a ∧
    (scalarExtension (base V) r z.φ⁻¹).val.charpoly =
      Polynomial.map D.j.toRingHom (eulerAt z.v a)

def LiftedOnce (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D) (r : GK K →* GL ι V.D) : Prop :=
  ∃ (π : (Y.factors.all K (Fintype.card ι)).Rep) (a : Highest.Weight K (Fintype.card ι)),
    Highest.OfWeight (Y.packets.spectrum.systems K _).classes π a ∧ chosenPolynomial Y A D π r

omit [Fact ℓ.Prime] [CharZero V.D] in
theorem chosenPolynomial.all (hr : FiniteRamification r) (h : chosenPolynomial Y A D x r) :
    HeckePolynomial Y A D x r := by
  obtain ⟨S,hS,hs⟩ := h
  obtain ⟨T,hT,ht⟩ := hr
  refine ⟨S ∪ T,hS.union hT,?_⟩
  intro z hz
  obtain ⟨u,hu,a,ha,e⟩ := hs z.v (fun hx ↦ hz (.inl hx))
  obtain ⟨g,hg⟩ := (ht z.v (fun hx ↦ hz (.inr hx))).conjugatingFrob hu
  rw [hu] at ha e
  refine ⟨a,ha,?_⟩
  let f : GL ι V.D →* GL ι (Closure V.D) := GeneralLinearGroup.map ((base V).comp (inc V))
  have he := congrArg f hg
  rw [map_mul,map_mul,map_inv f (r g)] at he
  change (f (r z.φ⁻¹)).val.charpoly = _
  rw [← he]
  exact (BUFM.Discriminant.poly_conj (f (r g)) (f (r u.φ⁻¹)).val).trans e

omit [Fact ℓ.Prime] [CharZero V.D] in
theorem LiftedOnce.atGood (hr : FiniteRamification r) (h : LiftedOnce Y A D r) :
    LiftedHecke Y A D r := by
  obtain ⟨π,a,ha,hh⟩ := h
  exact ⟨π,a,ha,hh.all hr⟩

end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- LiftingAtReference
section



/-! # Lifting from the fixed residual representation and its multiplier -/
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
def LiftingAtReference (J₀ : FinitePairs.OneTraceAttachment Φ₀ Y A)
    : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {μ : GK K →* V.Dˣ},
    ∀ hK : RealBase K, 0 < Fintype.card ι → 2 < ℓ →
    (∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-Fintype.card ι)) →
    FiniteRamification r →
    (oneOrdinaryFlag Y.symbols (fieldInc κ) (scalarExtension (base V) r)) →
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
      LiftedOnce Y A D r

theorem LiftingAtReference.lift (H : LiftingAtReference J₀)
    (hP : Y.symbols.SingleField) (E₀ : ArtinInputs.{u}) (E : Arithmetic.{u})
    (l : LocalClassification Y) (C : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) :
    OrdinaryLiftingAtOneLattice Y A := by
  intro p hp K ι _ _ _ _ V _ r κ μ hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  haveI : Nonempty ι := Fintype.card_pos_iff.mp hn
  have h := hres.seed J₀ hK hP E₀ E l (C K) hs hodd.2.1
  exact (H (r:=r) (κ:=κ) (μ:=μ) hK hn hp' hμ hr hO hs ho hz ht D hd hodd h).atGood hr

end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- ScalarPolynomial
section



/-! # Recovering all Euler coefficients from separate spherical tests -/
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

open Jacquet
omit [Fact ℓ.Prime] [CharZero V.D] in
theorem recoverPolynomial {v : Place K} (a : Ix.{u} (Fintype.card ι) → ℂ)
    (M : Matrix ι ι (Closure V.D))
    (h : ∀ j : ℕ, 0 < j → j ≤ Fintype.card ι →
       (-1 : Closure V.D)^j * M.charpoly.coeff (Fintype.card ι - j) =
       (Primes.norm v : Closure V.D)^(triangles j) * D.j (normalizedValue v a j)) :
    M.charpoly = Polynomial.map D.j.toRingHom (eulerAt v a) := by
  have he : (eulerAt v a).natDegree = Fintype.card ι := by
    rw [eulerAt,charpoly_natDegree_eq_dim,Fintype.card_fin]
  have hm : (eulerAt v a).Monic := Matrix.charpoly_monic _
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_map]
  rcases lt_trichotomy i (Fintype.card ι) with hi|hi|hi
  · let j := Fintype.card ι - i
    have hj : 0 < j := Nat.sub_pos_of_lt hi
    have hn : j ≤ Fintype.card ι := Nat.sub_le _ _
    have hi' : Fintype.card ι - j = i := Nat.sub_sub_self hi.le
    have ha := congrArg D.j.toRingHom (normalizedCoefficient v a hj hn)
    simp only [map_mul,map_pow,map_neg,map_one,map_natCast,hi'] at ha
    have hb := h j hj hn
    rw [hi'] at hb
    exact mul_left_cancel₀ (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero)) (hb.trans ha.symm)
  · subst i
    have hm' := hm.coeff_natDegree
    rw [he] at hm'
    rw [hm',map_one,← charpoly_natDegree_eq_dim M,M.charpoly_monic.coeff_natDegree]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [charpoly_natDegree_eq_dim];exact hi),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [he];exact hi),map_zero]

end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- ScalarLifting
section


/-! # Ordinary lifting tested one spherical operator at a time -/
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

open Jacquet

def scalarPolynomial (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (r : GK K →* GL ι V.D) : Prop :=
  ∃ S : Set (Place K), S.Finite ∧ ∀ v ∉ S, ∀ j : ℕ, 0 < j → j ≤ Fintype.card ι →
    ∃ c : ℂ, (A.cusps.π x).scalarAt v j c ∧
      (-1 : Closure V.D)^j *
        (scalarExtension (base V) r (reference v).φ⁻¹).val.charpoly.coeff (Fintype.card ι - j) =
      (Primes.norm v : Closure V.D)^(triangles j) * D.j c

omit [Fact ℓ.Prime] [CharZero V.D] in
theorem scalarPolynomial.chosen (l : LocalClassification Y)
    (h : scalarPolynomial Y A D x r) : chosenPolynomial Y A D x r := by
  obtain ⟨S,hS,h⟩ := h
  refine ⟨S,hS,?_⟩
  intro v hv
  obtain ⟨c,hc,_⟩ := h v hv 1 zero_lt_one ((Y.factors.all K _).positive x)
  obtain ⟨a,ha,_⟩ := A.first_scalar l hc
  refine ⟨reference v,rfl,a,ha,recoverPolynomial (D:=D) (v:=v) a _ ?_⟩
  intro j hj hn
  obtain ⟨b,hb,e⟩ := h v hv j hj hn
  rw [A.scalar_value hb ha hj hn] at e
  exact e

def LiftedScalars (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D) (r : GK K →* GL ι V.D) : Prop :=
  ∃ (π : (Y.factors.all K (Fintype.card ι)).Rep) (a : Highest.Weight K (Fintype.card ι)),
    Highest.OfWeight (Y.packets.spectrum.systems K _).classes π a ∧ scalarPolynomial Y A D π r


def ScalarLifting (J₀ : FinitePairs.OneTraceAttachment Φ₀ Y A)
    : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {μ : GK K →* V.Dˣ},
    ∀ hK : RealBase K, 0 < Fintype.card ι → 2 < ℓ →
    (∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-Fintype.card ι)) →
    FiniteRamification r →
    (oneOrdinaryFlag Y.symbols (fieldInc κ) (scalarExtension (base V) r)) →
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
      LiftedScalars Y A D r


theorem ScalarLifting.one (H : ScalarLifting J₀)
    (l : LocalClassification Y) : LiftingAtReference J₀ := by
  intro p hp K ι _ _ _ _ V _ r κ μ hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  obtain ⟨π,a,ha,h⟩ := H (r:=r) (κ:=κ) (μ:=μ) hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  exact ⟨π,a,ha,h.chosen l⟩

end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- ScalarAttachment
section



/-! # Separate single-operator trace tests for auxiliary realizations -/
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
def SeenScalar (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (c : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep)
    (H : (GK K →* GL ι (Closure V.D)) → Prop) : Prop :=
  ∃ s : GK K →* GL ι (Closure V.D), SingleBlock.Semisimple s.range ∧
    (letI := Valued.mk' c.A.valuation
     Continuous fun g ↦ (s g).val) ∧ scalarTrace Y A c x s ∧ H s


omit [Fact p.Prime] [CharZero V.D] in
theorem SeenScalar.one {x : (Y.factors.all K (Fintype.card ι)).Rep}
    {J : (GK K →* GL ι (Closure V.D)) → Prop}
    (l : LocalClassification Y) (h : SeenScalar Y A c x J) : SeenAtOne Y A c x J := by
  obtain ⟨s,hs,hc,hg,hj⟩ := h
  exact ⟨s,hs,hc,hg.first l,hj⟩

structure ScalarAttachment (Φ : Rational.PeriodRings) (Y : Published.CuspidalData.{u})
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
        (AtReference Y.symbols.family.weilSystem Y.packets.spectrum π c t)) ∧
      SeenScalar Y A c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t
          (Highest.numbers a)) ∧
        (a = 0 → SeenScalar Y A c π fun t ↦ flagComparison Y.packets.spectrum Y.symbols π c t)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ _ : CM Q, CMFunctions A π →
       Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D),
        (AtReference Y.symbols.family.weilSystem Y.packets.spectrum π c t)) ∧
      SeenScalar Y A c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a)) ∧
        SeenScalar Y A c π (fun t ↦ OnePeriod Φ Y.symbols.family.weilSystem Y.packets.spectrum π c t) ∧
        (1 < Fintype.card ι →
          (∃ s : N ≃ₐ[ℚ] N, RealPart L s ∧ ConjugateDual A π s) →
          SeenScalar Y A c π (symmetricForm Q))




theorem ScalarAttachment.one (H : ScalarAttachment Φ Y A)
    (l : LocalClassification Y) : OneTraceAttachment Φ Y A := by
  constructor
  · intro N ι _ _ _ _ π hN hd a ha p _ V _ c
    obtain ⟨a,h,k⟩ := H.real π hN hd a ha V c
    exact ⟨a,h.one l,fun e ↦ (k e).one l⟩
  intro L N ι _ _ _ _ _ _ _ Q π a hq hc ha p _ V _ c
  obtain ⟨a,h,k,o⟩ := H.cm Q π a hq hc ha V c
  exact ⟨a,h.one l,k.one l,fun hi e ↦ (o hi e).one l⟩

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- FromFirstTrace
section




/-! # Recovering every normalized scalar from the first test -/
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

omit [Fact ℓ.Prime] in
theorem scalar_trace_determines {s : GK K →* GL ι (Closure V.D)}
    (l : LocalClassification Y) (C : Chebotarev K)
    (ht : AttachedAt Y.packets.spectrum D x t)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (s g).val)
    (h : scalarTrace Y A D x s) (g : GK K) :
    (s g).val.charpoly = (t g).val.charpoly := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp ((Y.factors.all K _).positive x)
  apply TracePairing.charpoly
  intro m _
  have e := (h.first l).agrees l C ht hc (g ^ m)
  rwa [map_pow,map_pow,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val] at e

omit [Fact ℓ.Prime] in
theorem toAllScalars (l : LocalClassification Y) (C : Chebotarev K)
    (ht : AttachedAt Y.packets.spectrum D x t)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (h : scalarTrace Y A D x (scalarExtension (base V) r)) :
    scalarPolynomial Y A D x r := by
  obtain ⟨S,hS,he⟩ := ht.polynomials
  let R := (Y.system.data K (Fintype.card ι)).finitePart x
  refine ⟨_,hS.union R.finite,?_⟩
  intro v hv j hj hn
  have hu := A.satake l x v (by exact Classical.byContradiction (fun e ↦ hv (.inr e)))
  refine ⟨_,hu.scalarAt hj hn,?_⟩
  have e := he (reference v) (fun e ↦ hv (.inl e))
  have eq : ((D.j.symm.trans std.{u}.symm).trans std).symm = D.j := by
    ext y
    simp only [RingEquiv.symm_trans_apply,RingEquiv.symm_symm,RingEquiv.apply_symm_apply]
  rw [eq] at e
  rw [scalar_trace_determines l C ht hc h,e,Polynomial.coeff_map]
  have ha := congrArg D.j.toRingHom (normalizedCoefficient v (Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.rootsAt (Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.finLabel (R.localAt v))) hj hn (n:=Fintype.card ι))
  rw [eulerAt_eq l hu] at ha
  simpa only [map_mul,map_pow,map_neg,map_one,map_natCast] using ha

end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- FirstLifting
section



/-! # A single Hecke trace in ordinary automorphy lifting -/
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
def LiftedFirst (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (D : Coefficient.Comparison V.D) (r : GK K →* GL ι V.D) : Prop :=
  ∃ (π : (Y.factors.all K (Fintype.card ι)).Rep) (a : Highest.Weight K (Fintype.card ι)),
    Highest.OfWeight (Y.packets.spectrum.systems K _).classes π a ∧ PolarAtGood A π ∧
    scalarTrace Y A D π (scalarExtension (base V) r)


def FirstLifting (J₀ : FinitePairs.OneTraceAttachment Φ₀ Y A)
    : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {μ : GK K →* V.Dˣ},
    ∀ hK : RealBase K, 0 < Fintype.card ι → 2 < ℓ →
    (∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-Fintype.card ι)) →
    FiniteRamification r →
    (oneOrdinaryFlag Y.symbols (fieldInc κ) (scalarExtension (base V) r)) →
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
      LiftedFirst Y A D r


theorem FirstLifting.scalars (H : FirstLifting J₀)
    (hP : Y.symbols.SingleField) (E : ArtinInputs.{u})
    (l : LocalClassification Y) (hm : HeckeIndependence A)
    (C : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) :
    ScalarLifting J₀ := by
  intro p hp K ι _ _ _ _ V _ r κ μ hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  obtain ⟨π,a,ha,hπ,h⟩ := H (r:=r) (κ:=κ) (μ:=μ) hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  obtain ⟨⟨t,ht⟩,_⟩ := J₀.real (ι:=ι) π hK (hπ.dual l hm) a ha V D
  have h' := FinitePairs.reference_attached (W:=Y.packets.spectrum) (π:=π) (c:=D) (t:=t) E
    ⟨Y.symbols,hP,ht⟩
  exact ⟨π,a,ha,toAllScalars l (C K) h' hodd.2.1 h⟩

end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- LiftingMultiplier
section

/-! The multiplier of an ordinary lift and its algebraic Hecke character. -/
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

def avatarOff (P : LocalSymbols.{u}) (D : Coefficient.Comparison V.D)
    (C : ClassChar K) (ρ : GK K →* (Closure V.D)ˣ) : Prop :=
  ∀ (v : Place K), v ∉ Reduction.atPrime K ℓ →
    ∀ (a : (panel v).Fˣ) (σ : GK K), projection _ σ = P.contribution v a →
      (ρ σ).val = D.j (C.fin (slot v a)).val

def multiplierAt (κ : ℤ_[ℓ] →+* V.D) (μ : GK K →* V.Dˣ)
    (ρ : GK K →* (Closure V.D)ˣ) (n : ℕ) : Prop :=
  ∀ g, extended μ g = ρ g *
    (Units.map ((base V).comp (inc V)).toMonoidHom (Units.map κ.toMonoidHom (epsilon K ℓ g))) ^
      ((1:ℤ)-n)

variable {C : ClassChar K} {ρ : GK K →* (Closure V.D)ˣ} {P : LocalSymbols.{u}}

theorem multiplierAt.cancel {n : ℕ} (h : multiplierAt κ μ ρ n)
    (hμ : ∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-n)) :
    ∀ σ, ρ σ = 1 := by
  intro σ
  have hx : extended μ σ =
      (Units.map ((base V).comp (inc V)).toMonoidHom (Units.map κ.toMonoidHom (epsilon K ℓ σ))) ^
        ((1:ℤ)-n) := by
    change Units.map _ (μ σ) = _
    rw [hμ,map_zpow]
  have e := (h σ).symm.trans hx
  exact mul_right_cancel (e.trans (one_mul _).symm)

theorem avatarOff.at_slot (h : avatarOff P D C ρ) (hρ : ∀ σ, ρ σ = 1)
    (v : Place K) (hv : v ∉ Reduction.atPrime K ℓ) (a : (panel v).Fˣ) :
    C.fin (slot v a) = 1 := by
  obtain ⟨σ,hσ⟩ := Infinity.Global.projection_onto K (P.contribution v a)
  apply Units.ext
  apply D.j.injective
  rw [← h v hv a σ hσ,hρ,Units.val_one,Units.val_one,map_one]

theorem avatarOff.good (h : avatarOff P D C ρ) (hρ : ∀ σ, ρ σ = 1) :
    ∀ᶠ v : Place K in cofinite, Angular.valueAt C.fin v = 1 := by
  have hp : (Reduction.atPrime K ℓ).Finite :=
    finite_modulus (Fact.out : ℓ.Prime).ne_zero K
  filter_upwards [show ∀ᶠ v : Place K in cofinite, v ∉ Reduction.atPrime K ℓ from
    eventually_cofinite.mpr (by simpa using hp)] with v hv
  exact h.at_slot hρ v hv _
end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- GoodFrobeniusTrace
section

/-! The half Tate normalization between geometric Frobenius and the first spherical operator. -/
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



def normPower (v : Place K) (n : ℕ) : ℂ :=
  (((Primes.norm v : ℝ)⁻¹ ^ (((1:ℝ) - n)/2) : ℝ) : ℂ)

theorem normPower_eq (v : Place K) {n : ℕ} (hn : 0 < n) :
    normPower v n = (LocalWD.factor v n).val := by
  have h : 0 ≤ (Primes.norm v : ℝ) := Nat.cast_nonneg _
  have he : -((1 - (n:ℝ)) / 2) = (1 / 2 : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn,Nat.cast_one]
    ring
  rw [normPower,Real.inv_rpow h,← Real.rpow_neg h,he,Real.rpow_mul h,
    Real.rpow_natCast,← Real.sqrt_eq_rpow,Complex.ofReal_pow,
    LocalWD.factor,Units.val_pow_eq_pow_val]
  rfl

def frobeniusTrace (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (s : GK K →* GL ι (Closure V.D)) : Prop :=
  ∀ᶠ v : Place K in cofinite,
    (s (reference v).φ⁻¹).val.trace =
      D.j (normPower v (Fintype.card ι) *
        (((Y.packets.spectrum.systems K _).finitePart x).raw v).val.trace)

omit [Fact p.Prime] [CharZero V.D] in
theorem frobeniusTrace.scalar (A : Published.CuspidalModel.Family Y.factors)
    (l : LocalClassification Y) (h : frobeniusTrace Y D x s) :
    scalarTrace Y A D x s := by
  let R := (Y.system.data K (Fintype.card ι)).finitePart x
  let S := {v : Place K | (s (reference v).φ⁻¹).val.trace ≠
    D.j (normPower v (Fintype.card ι) * (R.raw v).val.trace)}
  have hf : S.Finite := eventually_cofinite.mp h
  refine ⟨_,hf.union R.finite,?_⟩
  intro v hv
  have hn := (Y.factors.all K _).positive x
  have hu := A.satake l x v (by exact Classical.byContradiction (fun e ↦ hv (.inr e)))
  refine ⟨_,hu.scalarAt zero_lt_one hn,?_⟩
  have ht : (s (reference v).φ⁻¹).val.trace =
      D.j (normPower v (Fintype.card ι) * (R.raw v).val.trace) :=
    Classical.byContradiction (fun e ↦ hv (.inl e))
  rw [ht,normalizedFirst v _ hn,firstValue_eq l hu,normPower_eq v hn]
  change _ = D.j (((LocalWD.factor v (Fintype.card ι)).val • (R.raw v).val).trace)
  rw [Matrix.trace_smul,smul_eq_mul]

end Potential
end BUFM.PositiveBG.SinglePlace
end

end


-- PolarizedLift
section


/-! Read the polarized pair in the direction π ≃ πᵛ ⊗ χ and use the actual multiplier. -/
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

def polarizesLift (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (κ : ℤ_[ℓ] →+* V.D) (D : Coefficient.Comparison V.D)
    (μ : GK K →* V.Dˣ) {n : ℕ} (π : (Y.factors.all K n).Rep) : Prop :=
  ∃ (τ : (Y.factors.all K n).Rep) (C : ClassChar K) (ρ : GK K →* (Closure V.D)ˣ),
    (A.cusps.π π).byDual (A.cusps.π τ) ∧
    (A.cusps.π τ).byTwist (A.cusps.π π) C.fin ∧
    avatarOff Y.symbols D C ρ ∧ multiplierAt κ μ ρ n

theorem polarizesLift.good {n : ℕ} {π : (Y.factors.all K n).Rep}
    (h : polarizesLift Y A κ D μ π) (l : LocalClassification Y) (hm : HeckeIndependence A)
    (hμ : ∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-n)) :
    PolarAtGood A π := by
  obtain ⟨τ,C,ρ,hd,ht,hv,hmul⟩ := h
  have hc := hv.good (hmul.cancel hμ)
  have he : π = τ := A.trivialAway l hm (π:=τ) (τ:=π) (C:=C) ht hc
  subst τ
  exact ⟨π,C,hd,ht,hc⟩
end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- FrobeniusAttachment
section



/-! # Separate geometric Frobenius trace tests for auxiliary realizations -/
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
def SeenFrobenius (Y : Published.CuspidalData.{u})
    (c : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep)
    (H : (GK K →* GL ι (Closure V.D)) → Prop) : Prop :=
  ∃ s : GK K →* GL ι (Closure V.D), SingleBlock.Semisimple s.range ∧
    (letI := Valued.mk' c.A.valuation
     Continuous fun g ↦ (s g).val) ∧ frobeniusTrace Y c x s ∧ H s


omit [Fact p.Prime] [CharZero V.D] in
theorem SeenFrobenius.scalar {x : (Y.factors.all K (Fintype.card ι)).Rep}
    {J : (GK K →* GL ι (Closure V.D)) → Prop}
    (l : LocalClassification Y) (h : SeenFrobenius Y c x J) : SeenScalar Y A c x J := by
  obtain ⟨s,hs,hc,hg,hj⟩ := h
  exact ⟨s,hs,hc,hg.scalar A l,hj⟩

structure FrobeniusAttachment (Φ : Rational.PeriodRings) (Y : Published.CuspidalData.{u})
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
        (AtReference Y.symbols.family.weilSystem Y.packets.spectrum π c t)) ∧
      SeenFrobenius Y c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t
          (Highest.numbers a)) ∧
        (a = 0 → SeenFrobenius Y c π fun t ↦ flagComparison Y.packets.spectrum Y.symbols π c t)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ _ : CM Q, CMFunctions A π →
       Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D),
        (AtReference Y.symbols.family.weilSystem Y.packets.spectrum π c t)) ∧
      SeenFrobenius Y c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a)) ∧
        SeenFrobenius Y c π (fun t ↦ OnePeriod Φ Y.symbols.family.weilSystem Y.packets.spectrum π c t) ∧
        (1 < Fintype.card ι →
          (∃ s : N ≃ₐ[ℚ] N, RealPart L s ∧ ConjugateDual A π s) →
          SeenFrobenius Y c π (symmetricForm Q))




theorem FrobeniusAttachment.scalars (H : FrobeniusAttachment Φ Y A)
    (l : LocalClassification Y) : ScalarAttachment Φ Y A := by
  constructor
  · intro N ι _ _ _ _ π hN hd a ha p _ V _ c
    obtain ⟨a,h,k⟩ := H.real π hN hd a ha V c
    exact ⟨a,h.scalar l,fun e ↦ (k e).scalar l⟩
  intro L N ι _ _ _ _ _ _ _ Q π a hq hc ha p _ V _ c
  obtain ⟨a,h,k,o⟩ := H.cm Q π a hq hc ha V c
  exact ⟨a,h.scalar l,k.scalar l,fun hi e ↦ (o hi e).scalar l⟩

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- OrdinaryMultiplier
section


/-! Ordinary automorphy lifting with the matching multiplier of the automorphic pair. -/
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

def LiftedPair (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (κ : ℤ_[ℓ] →+* V.D) (μ : GK K →* V.Dˣ) (D : Coefficient.Comparison V.D) (r : GK K →* GL ι V.D) : Prop :=
  ∃ (π : (Y.factors.all K (Fintype.card ι)).Rep) (a : Highest.Weight K (Fintype.card ι)),
    Highest.OfWeight (Y.packets.spectrum.systems K _).classes π a ∧ polarizesLift Y A κ D μ π ∧
    frobeniusTrace Y D π (scalarExtension (base V) r)


def MultiplierLifting (J₀ : FinitePairs.OneTraceAttachment Φ₀ Y A)
    : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {μ : GK K →* V.Dˣ},
    ∀ hK : RealBase K, 0 < Fintype.card ι → 2 < ℓ →
    (∀ g, μ g = (Units.map κ.toMonoidHom (epsilon K ℓ g)) ^ ((1:ℤ)-Fintype.card ι)) →
    FiniteRamification r →
    (oneOrdinaryFlag Y.symbols (fieldInc κ) (scalarExtension (base V) r)) →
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
      LiftedPair Y A κ μ D r


theorem MultiplierLifting.first (H : MultiplierLifting J₀)
    (l : LocalClassification Y) (hm : HeckeIndependence A) :
    FirstLifting J₀ := by
  intro p hp K ι _ _ _ _ V _ r κ μ hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  obtain ⟨π,a,ha,hπ,h⟩ := H (r:=r) (κ:=κ) (μ:=μ) hK hn hp' hμ hr hO hs ho hz ht D hd hodd hres
  exact ⟨π,a,ha,hπ.good l hm hμ,h.scalar A l⟩
end OrdinaryPair
end OrdinaryDual
end BUFM.PositiveBG.SinglePlace.BaseChange
end

end


-- PotentialOneLift
section


/-! # Potential automorphy with one first trace per good prime -/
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
inductive CMFirst (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (r : GK K →* GL ι V.D) (D : Coefficient.Comparison V.D) (C : AlgebraicField K) : Prop
  | over (N : AlgebraicField K) [NumberField N] [IsGalois K N] (hz : N.LinearDisjoint C)
      (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι))
      (hp : CMFunctions A π)
      (hw : Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a)
      (agree : firstChoice Y A D π (scalarExtension (base V) (r.comp (FieldView.fromSubfield N).emb)))

omit [NumberField K] in
theorem CMFirst.trace (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (J : FinitePairs.ChosenAttachment Φ₀ Y A)
    (hP : Y.symbols.SingleField) (E : ArtinInputs.{u}) (l : LocalClassification Y)
    (dense : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F)
    (a : CMFirst Y A r D C) : PotentialTrace Y A r D C := by
  cases a with
  | over N hz π a hp hw agree =>
    have hp' := hp
    obtain ⟨F,i,g,m,s,h,_⟩ := hp'
    obtain ⟨⟨t,ht⟩,_⟩ := J.cm (ι:=ι) (FieldView.choose F N) π a
      ⟨h.real,h.imaginary,h.degree⟩ hp hw V D
    have h' := FinitePairs.reference_attached (W:=Y.packets.spectrum) (π:=π) (c:=D) (t:=t) E
      ⟨Y.symbols,hP,ht⟩
    exact .over N hz π a hp hw (agree.all l (dense N) h' (by
      letI := Valued.mk' D.A.valuation
      exact hc.comp (FieldView.fromSubfield N).continuous))

def CMOneLift (M : Rational.Models) (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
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
      CMFirst Y A r D C

theorem CMOneLift.good {M : Rational.Models} (H : CMOneLift M Y A)
    (J : FinitePairs.ChosenAttachment Φ₀ Y A)
    (hP : Y.symbols.SingleField) (E : ArtinInputs.{u}) (l : LocalClassification Y)
    (dense : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) :
    CMAtGoodPrimes M Y A := by
  intro p hp K H₀ _ _ _ _ _ V _ ι _ _ Q r κ hK hi hd hn hp' t hm hm' hb
    hr hκ ho hres hsimple hx hR ht C he hg D hc hD
  have a := H (Q:=Q) (r:=r) hK hi hd hn hp' t hm hm' hb hr hκ ho hres hsimple
    hx hR ht C he hg D hc hD
  obtain ⟨d,χ,hχ,hpol⟩ := hD
  exact a.trace hpol.2.1 J hP E l dense

end Potential
end BUFM.PositiveBG.SinglePlace
end

end
