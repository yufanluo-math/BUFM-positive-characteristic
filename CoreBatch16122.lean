import CoreBatch16117
import CoreBatch00576
import CoreBatch16120
import CoreBatch10925
import CoreBatch00582
import CoreBatch10770


-- LinearSamples
section



/-! # The finite sample criterion on a vector quotient -/

noncomputable section
namespace BUFM.Fourier
universe u v w
open MeasureTheory Topology
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
variable {A K : Type u} [Field K] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    {I J : Type u}
namespace Data
variable (D : Data K A)

open BUFM.PositiveBG.Published.CuspidalModel.Adelic
variable {D}

theorem Periodic.by_samples {f : (I → A) → ℂ} (hf : D.Periodic f) (hc : Continuous f)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (b : Fin (m+1) → I → A),
      ∀ z, ‖∑ i, f (b i + z)‖ < ε * ((m : ℝ) + 1)) : D.avg f = 0 := by
  let G := Multiplicative (D.Torus I)
  letI : CompactSpace G := D.compact I
  letI : MeasurableSpace G := D.measurable I
  letI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := D.mass I
  haveI : IsProbabilityMeasure μ := D.prob I
  haveI : μ.IsMulLeftInvariant := ⟨fun a ↦
    Measure.IsAddLeftInvariant.map_add_left_eq_self (μ:=D.mass I) a.toAdd⟩
  let F := fun z : G ↦ f (D.rep z.toAdd)
  have hF : Continuous F := hf.descend hc
  apply CompactMean.zero_of_small (μ:=μ) hF
  intro ε hε
  obtain ⟨m,b,hb⟩ := hs ε hε
  refine ⟨m,fun i ↦ Multiplicative.ofAdd (D.q (b i)),fun z ↦ ?_⟩
  obtain ⟨x,hx⟩ := D.qonto I z.toAdd
  change ‖∑ i, f (D.rep (D.q (b i) + z.toAdd))‖ < _
  simp only [← hx,← D.qadd,hf.eval]
  exact hb x

end Data
end BUFM.Fourier
end

end


-- ConjugateFactors
section


/-! # Identifying each member of the Galois orbit with the actual pullback -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open PlaceRing.DirectArtin.FiniteComparison LocalWD.SplitPair
variable {Z : UnitaryParameters.{u}} (p : Z.Laws) (d : Fields.{u}) (Λ : correspondenceAt d)

theorem pull_conjugate (X : ClassicalSpace K n) (s : K ≃ₐ[ℚ] K) :
    ((classical p).realizations.all K n).viaAutomorphism s.symm X (conjugate X s) := by
  letI := s.toRingEquiv.toRingHom.toAlgebra
  intro w
  let v := Conjugation.moved s.symm.toRingEquiv w
  let R := (classical p).realizations.all K n
  let Y := conjugate X s
  let M := (chosen p).cusps.models
  exact change_local s (fun _ ↦ rfl) (Polar.place_of_inverse s.symm w).1
    (over_moved s.symm w).ring (relabel_integers s.symm w)
    (R.simple X v) (R.simple Y w)
    (M.tensor (K:=K) (n:=n) X v) (M.tensor (K:=K) (n:=n) Y w)
    (atField s (n:=n)).surjective (X.contains_field s (fun _ ↦ rfl))

variable [Algebra L K]

set_option maxHeartbeats 1800000 in
theorem orbit_eq (l : LocalClassification (data p d Λ)) (t : separated.{u})
    (X : ClassicalSpace K n) (s : K ≃ₐ[L] K) :
    CuspOrbit.atAut (F:=L) (D:=K) (n:=n) (data p d Λ).packets X s =
      conjugate X (s.restrictScalars ℚ) := by
  let W := data p d Λ
  have ht : SatakeChoice.Independence W.system :=
    HeckeIndependence.traces (W:=W) (A:=chosen p) (independent p t) l
  have he := pull_conjugate p X (s.restrictScalars ℚ)
  have hg := LocalFactorsOfCusps.viaAutomorphism.good (W.factors.all K n) l.1 he
  exact Independence.recover (K:=K) (n:=n) ht X hg.fits

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- UnitaryInduction
section



/-! # A strong cyclic descent comparison with one local copy at each split place -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open PlaceRing.DirectArtin.FiniteComparison LocalWD.SplitPair
variable {Z : UnitaryParameters.{u}} {m : ℕ}

/-- The local constituent of the orbit product is needed for a single
ordering, at a single prime over each completely split place. -/
def splitProduct [Algebra K L] (X : ClassicalSpace L n) (Y : ClassicalSpace K m) : Prop :=
  ∀ v : Place K, Nat.card (Fibre L v) = finrank K L →
    productAt v (fun a : L ≃ₐ[K] L ↦ functions (conjugate X (a.restrictScalars ℚ))) (functions Y)

/-- The cuspidal descent of the product over a free prime cyclic orbit. -/
def descent (Z : UnitaryParameters.{u}) : Prop :=
  ∀ {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D] [Algebra F D]
    [IsGalois F D] [IsCyclic (D ≃ₐ[F] D)] {n : ℕ} (X : ClassicalSpace D n)
    (hX : OnUnitarySpectrum X), (finrank F D).Prime → distinctConjugates F X →
    ∃ (Y : ClassicalSpace F (finrank F D * n)) (hY : OnUnitarySpectrum Y),
      (∀ (s : Emb F) (z : ℂˣ), (Z.parameters Y hY s).trace z =
        ∑ t : Emb D, if t.comp (IsScalarTower.toAlgHom ℚ F D) = s
          then (Z.parameters X hX t).trace z else 0) ∧
      (∀ᶠ w : Place D in cofinite, sumAtOrbits (functions X) (functions Y) w) ∧
      splitProduct X Y

variable (p : Z.Laws) (d : Fields.{u}) (Λ : correspondenceAt d)
variable [Algebra K L] [IsGalois K L]

set_option maxHeartbeats 1850000 in
theorem splitProduct.read (l : LocalClassification (data p d Λ)) (t : separated.{u})
    (J : FieldView K L) (X : ClassicalSpace L n) (Y : ClassicalSpace K m)
    (h : splitProduct X Y) :
    CuspOrbit.oneProduct (n:=n) (m:=m) (data p d Λ) J X Y := by
  intro E v hs
  let A := (classical p).realizations
  let f (a : L ≃ₐ[K] L) := conjugate X (a.restrictScalars ℚ)
  let U (x : Fibre L v) (a : L ≃ₐ[K] L) := (A.all L n).space (f a) x.val
  let V := (A.all K m).space Y v
  have he (a : L ≃ₐ[K] L) : CuspOrbit.atAut (F:=K) (D:=L) (n:=n)
      (data p d Λ).packets X a = f a := orbit_eq p d Λ l t X a
  obtain ⟨x,hx⟩ := (h v (count_split (v:=v) E hs)).choose_models
    (fun a ↦ (chosen p).cusps.simple (K:=L) (n:=n) (f a))
    ((chosen p).cusps.simple (K:=K) (n:=m) Y)
    U V (fun x a ↦ local_copy p (f a) x.val) (local_copy p Y v) E hs
  refine ⟨x,?_⟩
  simp only [he]
  exact hx

omit [Algebra K L] [IsGalois K L] in
theorem descent.read (h : descent Z) (l : LocalClassification (data p d Λ))
    (t : separated.{u}) : InductionOnSpaces (data p d Λ) (chosen p) := by
  intro F D _ _ _ _ _ _ _ J n π hp hu ho
  let X : ClassicalSpace D n := π
  have hX := recognize p X hu
  have hG : distinctConjugates F X := free X (L:=F) ho
  obtain ⟨Y,hY,ha,hw,hs⟩ := h (F:=F) X hX hp hG
  refine ⟨Y,?_, hw.mono (fun _ e _ ↦ e), splitProduct.read p d Λ l t J X Y hs⟩
  intro s z
  refine (read_arch p Y hY s z).trans ((ha s z).trans ?_)
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · exact (read_arch p X hX a z).symm
  rfl

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- NormTwists
section




/-! # Removing a choice of generator from the cyclic self-twist test -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

theorem character_eq {C D : ClassChar K} (h : ∀ z, C.full z = D.full z) : C = D := by
  have e : C.fin = D.fin := by
    apply MonoidHom.ext
    intro a
    have t : C.fin a * C.inf 1 = D.fin a * D.inf 1 := h (a,1)
    simpa only [map_one,mul_one] using t
  have f : C.inf = D.inf := by
    apply MonoidHom.ext
    intro b
    have t : C.fin 1 * C.inf b = D.fin 1 * D.inf b := h (1,b)
    simpa only [map_one,one_mul] using t
  cases C
  cases D
  simp only [ClassChar.mk.injEq]
  exact ⟨e,f⟩

theorem powers_fix (X : ClassicalSpace K n) (D : ClassChar K)
    (h : X.twist D = X) (m : ℕ) :
    ∃ E : ClassChar K, X.twist E = X ∧ ∀ z, E.full z = D.full z ^ (m+1) := by
  induction m with
  | zero => exact ⟨D,h,fun _ ↦ (pow_one _).symm⟩
  | succ m ih =>
    obtain ⟨C,hC,he⟩ := ih
    refine ⟨times C D,by rw [← twice_twist,hC,h],?_⟩
    rintro ⟨a,b⟩
    rw [pow_succ,← he]
    exact mul_mul_mul_comm (C.fin a) (D.fin a) (C.inf b) (D.inf b)

open LocalWD.Infinity.Global
variable [Algebra K L] [IsGalois K L]

/-- Triviality on all norms, without the choice of a primitive character. -/
def noNormTwist (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (X : ClassicalSpace K n) : Prop :=
  ∀ D : ClassChar K, (∀ (a : Idelic K) (b : Idelic L), NormOf a b → D.full a = 1) →
    X.twist D = X → D.full = 1

theorem norm_test (hp : (finrank K L).Prime)
    (C : ClassChar K) (hc : ∀ a, C.full a = 1 ↔ PrincipalNorm L a)
    (X : ClassicalSpace K n) (ht : X.twist C ≠ X) : noNormTwist L X := by
  have hpow (a : Idelic K) : C.full a ^ finrank K L = 1 := by
    rw [← map_pow,hc]
    exact power_in_norm L a
  intro D hD he
  by_contra hne
  have hker (a : Idelic K) (e : C.full a = 1) : D.full a = 1 := by
    obtain ⟨b,y,hy⟩ := (hc a).mp e
    have hp' : D.full (principal K b) = 1 := D.full_principal b
    have hy' := hD _ _ hy
    rwa [map_div,hp',div_one] at hy'
  obtain ⟨m,hm⟩ := generated_by_every_nontrivial hp hpow hker hne
  obtain ⟨E,hE,h'⟩ := powers_fix X D he m
  have hEC : E = C := character_eq fun z ↦ (h' z).trans (hm z)
  exact ht (hEC ▸ hE)

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- UnitaryRestriction
section



/-! # Prime cyclic lifting on the unitary cuspidal spectrum -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

variable {Z : UnitaryParameters.{u}}

/-- Prime cyclic base change. Both source and target have unitary central
character. The condition on the source is intrinsic to its space of functions. -/
def restriction (Z : UnitaryParameters.{u}) : Prop :=
  ∀ {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)] {n : ℕ} (X : ClassicalSpace F n)
    (hX : OnUnitarySpectrum X), (finrank F L).Prime → noNormTwist L X →
    ∃ (Y : ClassicalSpace L n) (hY : OnUnitarySpectrum Y),
      (∀ᶠ w in cofinite, restrictionAt (functions X) (functions Y) w) ∧
      ∀ (s : Emb L) (z : ℂˣ), (Z.parameters X hX (s.comp (IsScalarTower.toAlgHom ℚ F L))).trace z =
        (Z.parameters Y hY s).trace z

open PlaceRing.DirectArtin.FiniteComparison
theorem restriction.read (h : restriction Z) (p : Z.Laws)
    (d : Fields.{u}) (Λ : correspondenceAt d) :
    RestrictionOnSpaces (data p d Λ) (chosen p) := by
  intro F L _ _ _ _ _ _ _ n π hu hp C hc ho
  let X : ClassicalSpace F n := π
  have hX : OnUnitarySpectrum X := recognize p X hu
  have hT : X.twist C ≠ X := fun he ↦ ho (twist_operator X C he)
  obtain ⟨Y,hY,hw,ha⟩ := h (L:=L) X hX hp (norm_test hp C hc X hT)
  refine ⟨Y, hw, fun s z ↦ ?_⟩
  exact (read_arch p X hX (s.comp (IsScalarTower.toAlgHom ℚ F L)) z).trans
    ((ha s z).trans (read_arch p Y hY s z).symm)

end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
