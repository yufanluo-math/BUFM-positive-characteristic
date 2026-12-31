import Lean
import Verify
import CoreBatch10915


-- CenteredTransfers
section





/-! # The centers and all rows of definite transfer on a fixed cuspidal family -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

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
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain

attribute [local instance 4000] instDecidableEqIx

variable {L : Type u} [Field L] [NumberField L] {D E : Type u}
    {X : Space D K n} {Y : Space E L n}

open SinglePlace.Induction.IdeleOrder
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses

open SatakeChoice

open SinglePlace.Induction.CMNorm

open StringLabel
variable {A : Family W.factors}

theorem transfer_block {v w : Place K} (hn : 0 < n)
    (hvw : Primes.norm w = Primes.norm v) {M N : GL (Fin n) ℂ}
    (h : N.val.charpoly = M⁻¹.val.charpoly) (b : ℕ) :
    blockPoly w b N = dualBlockPoly v b M := by
  unfold blockPoly dualBlockPoly
  let e : Equiv.Perm (Fin b) :=
    ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  refine Fintype.prod_equiv e _ _ ?_
  intro j
  have hv : normPower w (shift b j) = normPower v (shift b j) := by
    apply Units.ext
    change (((Primes.norm w : ℝ) ^ (-shift b j) : ℝ) : ℂ) =
      (((Primes.norm v : ℝ) ^ (-shift b j) : ℝ) : ℂ)
    rw [hvw]
  rw [show e j = j.rev from rfl,shift_rev,normPower_neg,inv_inv,OrdinaryDual.transpose,hv]
  exact same_scaled hn _ h

theorem transfer_cusp {Z : Cusps K n} (z : Z.Spherical)
    (π : Z.Rep) (b : ℕ) {s : K ≃ₐ[ℚ] K}
    (hc : Z.move s π = Z.dual π) :
    ∀ᶠ v : Place K in cofinite,
      let D := Z.finitePart π
      let w := Conjugation.moved s.toRingEquiv v
      blockPoly w b (D.raw w) = dualBlockPoly v b (D.raw v) := by
  filter_upwards [good_family (Z.finitePart π),
    eventually_moved s (good_family (Z.finitePart π))] with v hv hw
  apply transfer_block (Z.finitePart π).positive (Conjugation.norm_eq s.toRingEquiv v)
  rw [← z.transport π s v hw,hc,z.dual π v hv]

def LocalCompatibility (W : CuspidalData.{u}) : Prop :=
  degreeOneLaw W.correspondence ∧ dualCompatibility W.correspondence

theorem Family.euler_laws (A : Family W.factors)
    (h : LocalCompatibility W) (m : SatakeChoice.Independence W.system) :
    Euler.Laws W.packets.spectrum.catalogue := by
  have h₀ := Occurs.equivariant (W:=W) A.realizes.irreducible.occurs h.1 h.2
  exact (h₀.intrinsic.laws.components.laws m).euler

theorem Family.labels (A : Family W.factors)
    (l : LocalCompatibility W) (m : SatakeChoice.Independence W.system)
    (π : (W.factors.all K n).Rep) (s : K ≃ₐ[ℚ] K) :
    ConjugateDual A π s ↔ (W.packets.spectrum.systems K n).move s π =
      (W.packets.spectrum.systems K n).dual π := by
  letI := s.symm.toRingEquiv.toRingHom.toAlgebra
  let hf : ∀ x, s.symm x = algebraMap K K x := fun _ ↦ rfl
  let F := W.factors.all K n
  have move (τ : F.Rep) (h : (A.cusps.π π).byMove (A.cusps.π τ) s) :
      (W.packets.spectrum.systems K n).move s π = τ := by
    obtain ⟨σ,h⟩ := h
    have hp : F.viaAutomorphism s π τ := fun w ↦
      change_local s.symm hf (Polar.place_of_inverse s w).1 _ (relabel_integers s w)
        (F.simple π _) (F.simple τ w) (A.cusps.models.tensor π _) (A.cusps.models.tensor τ w)
        σ.surjective h
    exact Independence.recover m π (LocalFactorsOfCusps.viaAutomorphism.good F l.1 hp).fits
  have dual (τ : F.Rep) (h : (A.cusps.π π).byDual (A.cusps.π τ)) :
      (W.packets.spectrum.systems K n).dual π = τ := by
    obtain ⟨σ,h⟩ := h
    have hp : LocalFactorsOfCusps.paired (F:=F) π τ :=
      fun v ↦ dual_local (F.simple π v) (F.simple τ v)
        (A.cusps.models.tensor π v) (A.cusps.models.tensor τ v) σ.surjective h
    have hw := (A.laws.fourier π).localize
    have ht := dual_unramified_class (W.system.data K n)
      (π:=π) (τ:=τ) (fun v ↦ (LocalFactorsOfCusps.paired.gives (F:=F) hp
        (degreeOneLaw.isomorphic l.1) (hw.generic (A.cusps.models.tensor π v))).identify l.2)
    exact Independence.recover m π ht.fits
  constructor
  · rintro ⟨τ,h,k⟩
    exact (move τ h).trans (dual τ k).symm
  intro h
  obtain ⟨τ,σ,_,ht⟩ := A.laws.fields π s.symm hf
  obtain ⟨ρ,i,hr⟩ := A.laws.dual π
  have e : τ = ρ := (move τ ⟨σ,ht⟩).symm.trans (h.trans (dual ρ ⟨i,hr⟩))
  subst ρ
  exact ⟨τ,⟨σ,ht⟩,⟨i,hr⟩⟩

open CuspidalData PlaceRing.DirectArtin in
def LocalClassification (W : CuspidalData.{u}) : Prop :=
  degreeOneLaw W.correspondence ∧ dualCompatibility W.correspondence ∧
    ∃ b : UnshiftedInduction.{u},
      (∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        ∃ _O : LocalSupport.FixedParabolicClassification
          (W.correspondence.inverse.all (inductionFromParameters W b)).models v,
          ∀ χ : ClassChar N, discreteCharacter
            (W.correspondence.inverse.all (inductionFromParameters W b)).models
            W.symbols.family.weilSystem v χ.fin)

def Family.twistedClass {Z : Realizations.{u}} (A : Family Z) (π : (Z.all K n).Rep) (r : ℝ) :
    (Z.all K n).Rep :=
  (A.laws.twist π (Modulus.power K r)).choose

theorem Family.twist_by_class (A : Family W.factors) (l : LocalClassification W)
    {π τ : (W.factors.all K n).Rep} {C : ClassChar K}
    (ht : (A.cusps.π π).byTwist (A.cusps.π τ) C.fin) :
    LocalTwist W.symbols.family.weilSystem (W.packets.spectrum.systems K n) π τ C.fin := by
  obtain ⟨a,ha⟩ := ht
  have ho := A.realizes.irreducible.occurs
  have hW := Occurs.equivariant (W:=W) ho l.1 l.2.1
  obtain ⟨b,hj⟩ := l.2.2
  intro v
  obtain ⟨O,hO⟩ := hj v
  let F := W.factors.all K n
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,F.positive π⟩⟩⟩
  have hw := onFin_whittaker W.correspondence (W.inductionFromParameters b)
    (F.parameter W.correspondence π v) (F.space π v) (F.simple π v)
    (F.parameter_label W.correspondence π v) (hW.generic n π v)
  obtain ⟨s,hn,hs,h⟩ := O.ordered.composition.generic
    (F.positive π) _ (W.semisimple_at π v) hw
  have eq := raw_code (v:=v) W π
  have hh := h.trans (congrArg (fun x : CodeAt v ↦ ({x} : FactorsAt v)) eq)
  change Twisted W.symbols.family.weilSystem
    (((W.packets.classes K n).finitePart π).localAt v)
    (((W.packets.classes K n).finitePart τ).localAt v) C.fin
  apply twist_of_all_operators
  rw [eq,raw_code W τ]
  exact commonParabolic.identified W.correspondence (W.inductionFromParameters b)
    (degreeOneLaw.isomorphic hW.naturality) O.ordered O.layers (hO C)
    (F.space π v) (F.space τ v) (F.simple π v) (F.simple τ v)
    (local_twist (F.simple π v) (F.simple τ v)
      (A.cusps.models.tensor π v) (A.cusps.models.tensor τ v) ha) hn hs hh

theorem Family.twistedClass_twist (A : Family W.factors)
    (l : LocalClassification W) (π : (W.factors.all K n).Rep) (r : ℝ) :
    (W.packets.spectrum.catalogue.cusps K n).RealTwist π (A.twistedClass π r) r := by
  let C := Modulus.power K r
  let ρ := A.twistedClass π r
  obtain ⟨a,he,ht⟩ := (A.laws.twist π C).choose_spec
  have harch : ComplexTwist (W.packets.spectrum.systems K n) π ρ C :=
    Infinity.LocalType.Logarithm.tensor (Z:=W.packets.classes K n) he
  have hf := A.twist_by_class l (π:=π) (τ:=ρ) (C:=C) ⟨a,ht⟩
  refine ⟨harch.shift (power_type K r),fun v ↦ level_iff (hf v) (units_power v r),?_⟩
  intro v _
  have hv := hf.polynomial (units_power v r)
  rw [prime_power] at hv
  exact hv

/-- The data of cuspidal centers and their string lengths. -/
structure Centers (W : CuspidalData.{u}) (A : Family W.factors)
    (K : Type u) [Field K] [NumberField K] where
  I : Type u
  [finite : Fintype I]
  rank : I → ℕ
  len : I → ℕ
  positive : ∀ i, 0 < len i
  cusp : ∀ i, (W.factors.all K (rank i)).Rep
  conjugate : ∀ i, ∀ s : K ≃ₐ[ℚ] K, ActsAsConjugation s → ConjugateDual A (cusp i) s

attribute [instance] Centers.finite

namespace Centers
variable (Z : Centers W A K)

def discrete (l : LocalCompatibility W) (m : SatakeChoice.Independence W.system) :
    DiscreteFamily W.packets.spectrum.catalogue K where
  I := Z.I
  block i :=
    { a := Z.rank i
      b := Z.len i
      pos := (W.factors.all K _).positive (Z.cusp i)
      length := Z.positive i
      center := Z.cusp i
      csd := fun s hs ↦ transfer_cusp
        ((A.euler_laws l m).traces.spherical K (Z.rank i)) (Z.cusp i) (Z.len i)
        ((A.labels l m _ s).mp (Z.conjugate i s hs)) }

abbrev positions := Σ i : Z.I, Fin (Z.len i)

def row (b : Z.positions) : (W.factors.all K (Z.rank b.1)).Rep :=
  A.twistedClass (Z.cusp b.1) (shift (Z.len b.1) b.2)

abbrev space := (b : Z.positions) → Fin (Z.rank b.1) → ℂ

end Centers

theorem LocalClassification.compatible (l : LocalClassification W) :
    LocalCompatibility W := ⟨l.1,l.2.1⟩

namespace Centers

variable (Z : Centers W A K)

abbrev slots := Σ b : Z.positions, Fin (Z.rank b.1)

def arch (a : (K →ₐ[ℚ] ℂ) → Fin n → ℤ) : Prop :=
  ∀ s : K →ₐ[ℚ] ℂ, ∃ e : Z.slots ≃ Fin n, ∀ b : Z.slots,
    (W.packets.spectrum.catalogue.cusps K (Z.rank b.1.1)).infinitesimal
      (Z.row b.1) s b.2 = (a s (e b) : ℂ) + Isobaric.Ranks.exponent n (e b)

theorem weights (l : LocalClassification W) (m : SatakeChoice.Independence W.system)
    {a : (K →ₐ[ℚ] ℂ) → Fin n → ℤ} (h : Z.arch a) :
    (Z.discrete l.compatible m).matchesWeight a := by
  intro s
  obtain ⟨e,he⟩ := h s
  choose u hu using fun b : Z.positions ↦
    (A.twistedClass_twist l (Z.cusp b.1) (shift (Z.len b.1) b.2)).infinity s
  let f : (Z.discrete l.compatible m).entries ≃ Z.slots :=
    { toFun b := ⟨⟨b.1,b.2.2⟩,u ⟨b.1,b.2.2⟩ b.2.1⟩
      invFun b := ⟨b.1.1,(u b.1).symm b.2,b.1.2⟩
      left_inv := by
        rintro ⟨i,j,k⟩
        dsimp
        rw [Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨⟨i,k⟩,j⟩
        dsimp
        rw [Equiv.apply_symm_apply] }
  refine ⟨f.trans e,fun b ↦ ?_⟩
  rw [Equiv.trans_apply,← he]
  exact ((hu ⟨b.1,b.2.2⟩ b.2.1).trans
    (congrArg (_ + ·) (shift_cast (Z.len b.1) b.2.2))).symm

end Centers

namespace Centers
variable (Z : Centers W A K) {y : Place K}

def parameter (b : Z.positions) (y : Place K) :=
  ((W.packets.spectrum.catalogue.cusps K (Z.rank b.1)).finitePart (Z.row b)).localAt y

/-- An isomorphism with the direct sum of parameters belonging to
the same ordered list of cusps at all places. -/
def sumAt (y : Place K) (D : LocalWD.Parameter (reference y) n) : Prop :=
  ∃ e : (Fin n → ℂ) ≃ₗ[ℂ] Z.space,
    (∀ x b, e (D.N *ᵥ x) b = (Z.parameter b y).N *ᵥ e x b) ∧
    ∀ g x b, e ((D.r g).val *ᵥ x) b = ((Z.parameter b y).r g).val *ᵥ e x b

theorem read (l : LocalClassification W) (m : SatakeChoice.Independence W.system)
    {D : LocalWD.Parameter (reference y) n} (h : Z.sumAt y D) :
    Nonempty (langlandsRows y (Z.discrete l.compatible m) D) := by
  obtain ⟨e,hN,hW⟩ := h
  exact ⟨⟨Z.row,fun b ↦ A.twistedClass_twist l (Z.cusp b.1) (shift (Z.len b.1) b.2),
    e,hN,hW⟩⟩

end Centers

/-- A discrete block specified by its good polynomials determines
a conjugate self-dual center on the chosen functions. -/
theorem Family.center_of_block (A : Family W.factors)
    (l : LocalCompatibility W) (m : SatakeChoice.Independence W.system)
    (E : ArtinInputs.{u}) (d : DiscreteCenter W.packets.spectrum.catalogue K)
    (s : K ≃ₐ[ℚ] K) (hs : ActsAsConjugation s) :
    ConjugateDual A d.center s := by
  have hd := pairedAtGoodPlaces.selfdual (A.euler_laws l m) (d.label E) (d.paired E)
  exact (A.labels l m d.center s).mpr ((conjugate_iff (d.label E)).mp hd s hs)

theorem Family.only_row (A : Family W.factors)
    (l : LocalClassification W) (m : SatakeChoice.Independence W.system)
    {π τ : (W.factors.all K n).Rep} {r : ℝ}
    (h : (W.packets.spectrum.catalogue.cusps K n).RealTwist π τ r) :
    τ = A.twistedClass π r := by
  apply Catalogue.IndependentTraces.single (X:=W.packets.spectrum.catalogue)
    (K:=K) (n:=n) m.traces
  filter_upwards [good_family ((W.packets.spectrum.catalogue.cusps K n).finitePart π)] with v hv
  exact (h.finite v hv).trans ((A.twistedClass_twist l π r).finite v hv).symm

end CuspidalModel
end Published
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7900000
set_option synthInstance.maxHeartbeats 7900000
namespace DefiniteCatalogue
open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}
open LocalIndices LocalIndices.Roster
open CMFactors.CuspidalBlocks Completions
variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
open LocalWD.LinearLabels
open CMFactors.FullComponents.LocalFactors
open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}
variable {ι κ : Type u} [Fintype ι] [Fintype κ]
open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods
open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}
open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical
open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 7900000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}
variable {P : SphericalTorus Q} {d : localSource Q}
open scoped BigOperators
variable {I₀ : InertTransforms Q}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

def fromCenters (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (P : SphericalTorus Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) (d : localSource Q) : Prop :=
  ∃ Z : Published.CuspidalModel.Centers Y A K', Z.arch d.a ∧
    (∀ (v : Place K) (hs : Completions.SplitAt J v),
      Z.sumAt (selectedPrime J v)
        (SplitPair.pull E hs (sourceParameter Y.correspondence hQ hs (d.parts v)) _
          (above_selected J v))) ∧
    ∀ y : Place K', ¬ Completions.SplitAt J (Reduction.below K y) →
      HasFixed ((d.parts (Reduction.below K y)).r.comp (Q.B.K (Reduction.below K y)).subtype) →
      ∃ D : LocalWD.Parameter (reference y) n,
        P.standard y (d.parts (Reduction.below K y)) D ∧ Z.sumAt y D

theorem fromCenters.rows (l : LocalClassification Y) (m : SatakeChoice.Independence Y.system)
    (h : fromCenters Y A P E hQ d) :
    Nonempty (baseChangeRows P Y.packets.spectrum.catalogue E Y.correspondence hQ d) := by
  obtain ⟨Z,hZ,hs,hi⟩ := h
  refine ⟨⟨Z.discrete l.compatible m,Z.weights l m hZ,
    fun v h ↦ Z.read l m (hs v h),?_⟩⟩
  intro y h hy
  obtain ⟨D,hD,he⟩ := hi y h hy
  exact ⟨D,hD,Z.read l m he⟩

def descentTo (U₀ : Set (localSource Q)) (P₁ : SphericalTorus Q)
    (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  let X := Y.packets.spectrum.catalogue
  ∀ {S : Set (Place K)} {ℓ : ℕ}, Admissible J S ℓ →
  ∀ U : Subgroup (∀ v, Q.B.K v), ProductLevel S ℓ U →
  ∀ π : (X.cusps K' n).Rep, CM J → (X.cusps K' n).zero π →
  (∀ s, ActsAsConjugation s → ConjugateDual A π s) →
  (∀ y : Place K', Reduction.below K y ∉ S → ((X.cusps K' n).finitePart π |>.localAt y).unramified) →
  ∃ d ∈ U₀, (∀ v ∉ S, HasFixed ((d.parts v).r.comp (Q.B.K v).subtype)) ∧
    ∃ c, ActsAsConjugation c ∧ almostSpherical P₁ E Y.correspondence hQ d c π

def sameCusps (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∃ (I₀ : InertTransforms Q) (U₀ : Set (localSource Q)),
    scalarSpectrum U₀ ∧ (∀ d ∈ U₀, fromCenters Y A I₀.torus E hQ d) ∧
      descentTo U₀ I₀.torus Y A E hQ

theorem sameCusps.all (l : LocalClassification Y) (m : SatakeChoice.Independence Y.system)
    (h : sameCusps Y A E hQ) :
    oneSpectrum Y.packets.spectrum.catalogue E Y.correspondence hQ := by
  obtain ⟨I₀,U₀,hs,hf,hd⟩ := h
  refine ⟨I₀,U₀,hs,fun d he ↦ (hf d he).rows l m,?_⟩
  intro S ℓ hS U hU π hcm hw hπ hp
  exact hd hS U hU π hcm hw (fun s h ↦ (A.labels l.compatible m π s).mpr (hπ s h)) hp

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7900000
set_option synthInstance.maxHeartbeats 7900000

namespace DefiniteCatalogue

open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}

variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
namespace Spherical

variable {T : LocalSupport.Bijections R₂} {B₀ : LocalTheorems.{u}}

open SatakeChoice Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

def onForms (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), sameCusps Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)

theorem onForms.spectrum {H : Definite.BorelTheorem E}
    (l : LocalClassification Y) (m : SatakeChoice.Independence Y.system)
    (h : onForms Y A H) : onOneSpectrum Y.system H Y.correspondence := by
  intro F L _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension F L := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  exact fun b ↦ (h J f n hn b).all l m

def LocalAndTransfer (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) : Prop :=
  LocalClassification Y ∧ ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), onForms Y A H

theorem LocalAndTransfer.combine (h : LocalAndTransfer Y A)
    (m : SatakeChoice.Independence Y.system) : Y.localAndDefinite := by
  obtain ⟨l,hb⟩ := h
  obtain ⟨b,hc⟩ := l.2.2
  exact ⟨l.1,l.2.1,b,hc,fun E H ↦ onForms.spectrum (H:=H) (A:=A) l m (hb E H)⟩

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Family W)
    (iC : Published.CuspidalModel.BaseChangeAt (Published.withFiniteData d.theorems.fields Λ.flags W).core U) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.theorems.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags W).core U)
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags W).core U)

variable (A : Potential.CMOnForms (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags W).core U hr)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromSamples (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InduceAt (Published.withFiniteData d.theorems.fields Λ.flags W).core U)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOnForms (Published.withFiniteData d.theorems.fields Λ.flags W).core U hr)
    (e : RealCohomology.IntegralPencil.EvenFromSamples.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_centered_transfers : Boston.Inertial.{u,u} :=
  torsion_from_functional_attachment d Λ W E₁ L T
    U iC m₁ B P hs hf hx hΦ hP (hL.combine m₁) hr
    A S T₀ g c' a₀ r e M

theorem away_from_centered_transfers : Boston.FiniteImage.{u,u} :=
  away_from_functional_attachment d Λ W E₁ L T
    U iC m₁ B P hs hf hx hΦ hP (hL.combine m₁) hr
    A S T₀ g c' a₀ r e M

theorem statements_from_centered_transfers : Boston.FullResults.{u} :=
  statements_from_functional_attachment d Λ W E₁ L T
    U iC m₁ B P hs hf hx hΦ hP (hL.combine m₁) hr
    A S T₀ g c' a₀ r e M

theorem witt_from_centered_transfers : Deformation.FullWittCorollary.{u} :=
  witt_from_functional_attachment d Λ W E₁ L T
    U iC m₁ B P hs hf hx hΦ hP (hL.combine m₁) hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end



end


-- HeckeActions
section





/-! # Cyclic comparisons and independence measured on Hecke eigenvectors -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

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
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain

attribute [local instance 4000] instDecidableEqIx

variable {L : Type u} [Field L] [NumberField L] {D E : Type u}
    {X : Space D K n} {Y : Space E L n}

open SinglePlace.Induction.IdeleOrder
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses

open SatakeChoice

open SinglePlace.Induction.CMNorm

open StringLabel
variable {A : Family W.factors}

open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary

theorem move_diagonal {v : Place K} {V : Type u}
    [AddCommGroup V] [Module (ULift.{u} ℂ) V]
    {r : LocalGL n v →* Module.End (ULift.{u} ℂ) V} {z : Ix.{u} n → ℂ}
    (h : diagonalTest (panel v) (ComplexRoots.root complexLift.{u}.toRingHom v)
      (fun i ↦ complexLift (z i)) r)
    (f : V →ₗ[ULift.{u} ℂ] X.functions) (hi : Function.Injective f)
    (he : ∀ g x, f (r g x) = X.localAt v g (f x)) :
    diagonalTest (panel v) (ComplexRoots.root complexLift.{u}.toRingHom v)
      (fun i ↦ complexLift (z i)) (X.localAt v) := by
  obtain ⟨x,hx,hk,hD⟩ := h
  refine ⟨f x,fun hf ↦ hx (hi (hf.trans (map_zero f).symm)),fun g ↦ ?_,?_⟩
  · rw [← he,hk g]
  intro j hj hnj
  obtain ⟨D,T,i,R,hR⟩ := hD j hj hnj
  refine ⟨D,T,i,R,?_⟩
  have hr := congrArg f hR
  simp only [LinearMap.sum_apply,map_sum,he,map_smul] at hr ⊢
  exact hr

def Space.hecke (X : Space D K n) (v : Place K) (z : Ix.{u} n → ℂ) : Prop :=
  diagonalTest (panel v) (ComplexRoots.root complexLift.{u}.toRingHom v)
    (fun i ↦ complexLift (z i)) (X.localAt v)

theorem Family.satake (A : Family W.factors)
    (l : LocalClassification W) (π : (W.factors.all K n).Rep) (v : Place K)
    (h : (((W.system.data K n).finitePart π).localAt v).unramified) :
    (A.cusps.π π).hecke v
      (rootsAt (ι:=Ix.{u} n) (finLabel (((W.system.data K n).finitePart π).localAt v))) := by
  let F := W.factors.all K n
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,F.positive π⟩⟩⟩
  obtain ⟨b,_⟩ := l.2.2
  let B : LocalTheorems.{u} := W.inductionFromParameters b
  let p := finLabel (F.parameter W.correspondence π v)
  let L := W.correspondence.inverse.all B
  have hu : Parameter.LocalClass.spherical p :=
    (cardChange_spherical _ _).mpr h
  have hv := (L.local_test (ι:=Ix.{u} n) v p).eigenvalues hu
  obtain ⟨e,he⟩ := inverse_at_forward W.correspondence B (F.space π v) (F.simple π v)
    p (F.parameter_label W.correspondence π v)
  obtain ⟨f,hf,ht⟩ := A.cusps.copies π v
  refine move_diagonal hv (f.comp e.toLinearMap)
    ((ht.injective (isSimple (F.simple π v)) hf).comp e.injective) ?_
  intro g x
  exact (congrArg f (he g x)).trans (ht g (e x))

theorem trace_roots {v : Place K} {ι : Type u} [Fintype ι] [Nonempty ι]
    (h : n = Fintype.card ι) (T : LocalWD.Parameter (reference v) n) (m : ℕ) :
    ((T.r (LocalWeil.geometricLift (reference v) (reference v).frob)).val ^ m).trace =
      ∑ i : ι, rootsAt (cardChange h T.label) i ^ m := by
  subst n
  letI : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0,Fintype.card_pos⟩⟩
  rw [TracePairing.powers_of_characteristic (Parameter.LocalClass.polynomial T),diagonal_pow,
    trace_diagonal]
  exact (Equiv.sum_comp (Fintype.equivFin ι)
    (fun j ↦ Parameter.LocalClass.roots T.label j ^ m)).symm

theorem rawTraces (T : LocalWD.Family K n) (v : Place K) (m : ℕ) :
    ((T.raw v).val ^ m).trace = ∑ i : Ix.{u} n, rootsAt (finLabel (T.localAt v)) i ^ m := by
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,T.positive⟩⟩⟩
  exact trace_roots (ι:=Ix.{u} n) (by simp) (T.localAt v) m

/-- Independence of traces stated only in terms of the minuscule
Hecke operators on the chosen spaces of global functions. -/
def HeckeIndependence {Z : Realizations.{u}} (A : Family Z) : Prop :=
  ∀ {K I : Type u} [Field K] [NumberField K] [Fintype I]
    (d : I → ℕ) (π : ∀ i, (Z.all K (d i)).Rep),
    Function.Injective (fun i ↦ (⟨d i,π i⟩ : Σ n, (Z.all K n).Rep)) →
    ∀ (S : Set (Place K)), S.Finite →
    ∀ a : ∀ i, Place K → Ix.{u} (d i) → ℂ,
    (∀ i v, v ∉ S → (A.cusps.π (π i)).hecke v (a i v)) →
    ∀ c : I → ℂ, (∀ v ∉ S, ∀ m : ℕ, 0 < m →
      ∑ i, c i * ∑ j, a i v j ^ m = 0) →
      ∀ i, c i = 0

theorem HeckeIndependence.traces (h : HeckeIndependence A)
    (l : LocalClassification W) : SatakeChoice.Independence W.system := by
  intro F I _ _ _ d π _ hi S hs hu c hc
  let g (i : I) := (W.system.data F (d i)).finitePart (π i)
  let a (i : I) (v : Place F) (j : Ix.{u} (d i)) := rootsAt (finLabel ((g i).localAt v)) j
  refine h (K:=F) d π hi S hs a
    (fun i v hv ↦ A.satake l _ v (hu i v hv)) c ?_
  intro v hv m hm
  refine Eq.trans (Finset.sum_congr rfl ?_) (hc v hv m hm)
  intro i _
  exact congrArg (c i * ·) (rawTraces (g i) v m).symm

theorem Space.hecke.lower {v : Place K} {z : Ix.{u} n → ℂ}
    (h : X.hecke v z) {U : LocalSpace (panel v) (Ix.{u} n)}
    (e : Realizes (v:=v) X U) :
    diagonalTest (panel v) (ComplexRoots.root complexLift.{u}.toRingHom v)
      (fun i ↦ complexLift (z i)) U.r := by
  obtain ⟨x,hx,hk,hD⟩ := h
  obtain ⟨T⟩ := e
  obtain ⟨f,hf,he⟩ := T.separate hx
  refine ⟨f x,hf,fun g ↦ ?_,?_⟩
  · rw [← he,hk g]
  intro j hj hnj
  obtain ⟨D,T,i,R,hR⟩ := hD j hj hnj
  refine ⟨D,T,i,R,?_⟩
  have hr := congrArg f hR
  simp only [LinearMap.sum_apply,map_sum,he,map_smul] at hr ⊢
  exact hr

theorem Family.fixed_of_test (A : Family W.factors)
    {π : (W.factors.all K n).Rep} {v : Place K} {z : Ix.{u} n → ℂ}
    (h : (A.cusps.π π).hecke v z) :
    (((W.system.data K n).finitePart π).localAt v).unramified := by
  obtain ⟨x,hx,hk,_⟩ := h.lower (A.cusps.models.tensor π v)
  exact ((W.factors.all K n).fixed_iff W.correspondence π v).mp ⟨x,hx,hk⟩

theorem Family.unique_hecke (A : Family W.factors)
    {π : (W.factors.all K n).Rep} {v : Place K} {z z' : Ix.{u} n → ℂ}
    (h : (A.cusps.π π).hecke v z) (h' : (A.cusps.π π).hecke v z') :
    ∃ e : Equiv.Perm (Ix.{u} n), ∀ i, z i = z' (e i) := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  letI : IsAlgClosed (ULift.{u} ℂ) := LocalWD.copyClosed
  letI : CharZero (ULift.{u} ℂ) := (complexLift.{u}).symm.toRingHom.charZero
  let F := W.factors.all K n
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,F.positive π⟩⟩⟩
  let V := F.space π v
  have hi : Panel.FullLevel.HasVector (A:=panel v) V.r := by
    obtain ⟨x,hx,hk,_⟩ := h.lower (A.cusps.models.tensor π v)
    exact ⟨x,hx,fun g hg ↦ hk ⟨g,Panel.Place.include_ordinary hg⟩⟩
  obtain ⟨ξ,hξ,⟨a⟩⟩ := Panel.Frame.Spherical.of_iwahori
    (UpperPoints.atPrime v (Ix.{u} n) 1) V.r (panelVal v)
    (ComplexRoots.root (complexLift.{u}).toRingHom v).ne_zero
    ((placeTopology v).compact_gl _) ((placeTopology v).unit_open (panelVal v))
    (F.simple π v) hi
  obtain ⟨e,he⟩ := (h.lower (A.cusps.models.tensor π v)).roots a hξ
    (by rw [ComplexRoots.square,PlaceRing.size])
  obtain ⟨f,hf⟩ := (h'.lower (A.cusps.models.tensor π v)).roots a hξ
    (by rw [ComplexRoots.square,PlaceRing.size])
  refine ⟨e.symm.trans f,fun i ↦ ?_⟩
  apply complexLift.{u}.injective
  rw [Equiv.trans_apply,← hf,he,e.apply_symm_apply]

theorem Family.power_sum (A : Family W.factors) (l : LocalClassification W)
    {π : (W.factors.all K n).Rep} {v : Place K} {z : Ix.{u} n → ℂ}
    (h : (A.cusps.π π).hecke v z) (m : ℕ) :
    ∑ j, z j ^ m = ((((W.system.data K n).finitePart π).raw v).val ^ m).trace := by
  obtain ⟨e,he⟩ := A.unique_hecke h (A.satake l π v (A.fixed_of_test h))
  rw [rawTraces]
  simp_rw [he]
  exact Equiv.sum_comp e (fun j : Ix.{u} n ↦
    rootsAt (finLabel (((W.system.data K n).finitePart π).localAt v)) j ^ m)

theorem Family.hecke_iff (A : Family W.factors) (l : LocalClassification W) :
    HeckeIndependence A ↔ SatakeChoice.Independence W.system := by
  refine ⟨fun h ↦ HeckeIndependence.traces h l,?_⟩
  intro h F I _ _ _ d π hi S hs a ha c hc
  refine h (K:=F) d π (fun i ↦ (W.factors.all F _).positive (π i)) hi S hs
    (fun i v hv ↦ A.fixed_of_test (ha i v hv)) c ?_
  intro v hv m hm
  refine Eq.trans (Finset.sum_congr rfl ?_) (hc v hv m hm)
  intro i _
  exact congrArg (c i * ·) (A.power_sum l (ha i v hv) m).symm

/-- The eigenvalues for cyclic restriction, measured on the functions. -/
def restrictionAt {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] {D E : Type u} (X : Space D F n) (Y : Space E L n) (w : Place L) :=
  ∃ a : Ix.{u} n → ℂ, X.hecke (Reduction.below F w) a ∧
    Y.hecke w (fun i ↦ a i ^ residuePower F w)

theorem Family.restriction {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] (A : Family W.factors) (l : LocalClassification W)
    {π : (W.factors.all F n).Rep} {σ : (W.factors.all L n).Rep} {w : Place L}
    (h : restrictionAt (A.cusps.π π) (A.cusps.π σ) w) :
    ((((W.packets.classes F n).finitePart π).raw (Reduction.below F w)).val ^
      residuePower F w).charpoly = (((W.packets.classes L n).finitePart σ).raw w).val.charpoly := by
  obtain ⟨a,ha,hb⟩ := h
  letI : Nonempty (Fin n) := ⟨⟨0,(W.factors.all F n).positive π⟩⟩
  apply TracePairing.charpoly
  intro m _
  rw [← pow_mul]
  exact (A.power_sum l ha (residuePower F w * m)).symm.trans
    ((Finset.sum_congr rfl (fun i _ ↦ pow_mul (a i) (residuePower F w) m)).trans
      (A.power_sum l hb m))

def RestrictionOnSpaces (W : CuspidalData.{u}) (A : Family W.factors) : Prop :=
  ∀ {N K : Type u} [Field N] [NumberField N] [Field K] [NumberField K] [Algebra N K]
    [IsGalois N K] [IsCyclic (K ≃ₐ[N] K)] {n : ℕ}
    (π : (W.packets.classes N n).Rep), A.centralUnit π → (finrank N K).Prime →
    ∀ C : ClassChar N, (∀ a, C.full a = 1 ↔ Infinity.Global.PrincipalNorm K a) →
    ¬ (A.cusps.π π).intertwinesTwist C →
      ∃ σ : (W.packets.classes K n).Rep, (∀ᶠ v in cofinite,
        restrictionAt (A.cusps.π π) (A.cusps.π σ) v) ∧
      ∀ s : Emb K, ∀ w,
        total ((W.packets.classes N n).arch π (s.comp (IsScalarTower.toAlgHom ℚ N K))) w =
          total ((W.packets.classes K n).arch σ s) w

theorem RestrictionOnSpaces.cyclic (h : RestrictionOnSpaces W A)
    (l : LocalClassification W) : BaseChangeAt W A := by
  intro N K _ _ _ _ _ _ _ n π hu hp C hC ho
  obtain ⟨σ,hs,harch⟩ := h (K:=K) π hu hp C hC ho
  exact ⟨σ,hs.mono fun _ hv ↦ A.restriction l hv,harch⟩

/-- On restriction to the upper field the multiset of Satake
roots is the disjoint union over the conjugate places. -/
def sumAtOrbits {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] {D E : Type u} {m : ℕ} (X : Space D L n) (Y : Space E F m) (w : Place L) :=
  ∃ (a : Ix.{u} m → ℂ) (b : (L ≃ₐ[F] L) → Ix.{u} n → ℂ),
    Y.hecke (Reduction.below F w) a ∧
    (∀ g : L ≃ₐ[F] L, X.hecke (Conjugation.moved g.symm.toRingEquiv w) (b g)) ∧
    ∃ e : Ix.{u} m ≃ Σ _ : L ≃ₐ[F] L, Ix.{u} n,
      ∀ i, a i ^ residuePower F w = b (e i).1 (e i).2

theorem Family.orbit_sum {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] [IsGalois F L] (A : Family W.factors) (l : LocalClassification W)
    (t : SatakeChoice.Independence W.system)
    {π : (W.factors.all L n).Rep} {σ : (W.factors.all F (finrank F L * n)).Rep} {w : Place L}
    (h : sumAtOrbits (A.cusps.π π) (A.cusps.π σ) w) :
    ((((W.packets.classes F (finrank F L * n)).finitePart σ).raw (Reduction.below F w)).val ^
      residuePower F w).charpoly =
      (blockDiagonal' (CuspOrbit.blocks (n:=n) W.packets F π w)).charpoly := by
  obtain ⟨a,b,ha,hb,e,he⟩ := h
  letI : Nonempty (Fin (finrank F L * n)) := ⟨⟨0,(W.factors.all F _).positive σ⟩⟩
  letI : Nonempty (Fin n) := ⟨⟨0,(W.factors.all L _).positive π⟩⟩
  apply Step.powers_determine
  · rw [Fintype.card_sigma]
    simp [IsGalois.card_aut_eq_finrank]
  intro d hd
  rw [← pow_mul,← blockDiagonal'_pow,trace_blockDiagonal']
  refine (A.power_sum l ha (residuePower F w * d)).symm.trans ?_
  have hm := (A.euler_laws l.compatible t).traces.spherical L n
  let f (j : Σ _ : L ≃ₐ[F] L, Ix.{u} n) := b j.1 j.2 ^ d
  refine (Finset.sum_congr rfl (fun i _ ↦ show a i ^ (residuePower F w * d) = f (e i) by
    rw [pow_mul,he])).trans ((Equiv.sum_comp e f).trans ?_)
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro g _
  have hu := A.fixed_of_test (hb g)
  have eq := hm.transport π (g.symm.restrictScalars ℚ) w hu
  exact (A.power_sum l (hb g) d).trans (TracePairing.powers_of_characteristic eq d).symm

def InductionOnSpaces (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  let W := Y.packets
  ∀ {F D : Type u} [Field F] [NumberField F] [Field D] [NumberField D]
    [Algebra F D] [IsGalois F D] [IsCyclic (D ≃ₐ[F] D)]
    (J : FieldView F D) {n : ℕ} (π : (W.spectrum.catalogue.cusps D n).Rep), (finrank F D).Prime →
    A.centralUnit π → freeOrbit A F π →
    ∃ (σ : (W.spectrum.catalogue.cusps F (finrank F D * n)).Rep),
      CuspOrbit.archSum (F:=F) (D:=D) (n:=n) (m:=finrank F D * n) W π σ ∧
      (∀ᶠ w : Place D in cofinite, ¬ Completions.SplitAt J (Reduction.below F w) →
        sumAtOrbits (A.cusps.π π) (A.cusps.π σ) w) ∧
      CuspOrbit.oneProduct (n:=n) (m:=finrank F D * n) Y J π σ

theorem InductionOnSpaces.induce (h : InductionOnSpaces W A)
    (l : LocalClassification W) (t : SatakeChoice.Independence W.system) :
    InduceAt W A := by
  intro F D _ _ _ _ _ _ _ J n π hp hu hi
  obtain ⟨σ,ha,hf,hs⟩ := h J (n:=n) π hp hu hi
  exact ⟨σ,ha,hf.mono (fun w hw hn ↦ A.orbit_sum l t (hw hn)),hs⟩

end CuspidalModel
end Published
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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Family W)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags W).core U) (m₁ : Published.CuspidalModel.HeckeIndependence U)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags W).core U)
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags W).core U)

variable (A : Potential.CMOnForms (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags W).core U hr)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromSamples (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags W).core U)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOnForms (Published.withFiniteData d.theorems.fields Λ.flags W).core U hr)
    (e : RealCohomology.IntegralPencil.EvenFromSamples.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_hecke_actions : Boston.Inertial.{u,u} :=
  torsion_from_centered_transfers d Λ W E₁ L T
    U (iC.cyclic hL.1) (m₁.traces hL.1) B P hs hf hx hΦ hP hL hr
    A S T₀ g (c'.induce hL.1 (m₁.traces hL.1)) a₀ r e M

theorem away_from_hecke_actions : Boston.FiniteImage.{u,u} :=
  away_from_centered_transfers d Λ W E₁ L T
    U (iC.cyclic hL.1) (m₁.traces hL.1) B P hs hf hx hΦ hP hL hr
    A S T₀ g (c'.induce hL.1 (m₁.traces hL.1)) a₀ r e M

theorem statements_from_hecke_actions : Boston.FullResults.{u} :=
  statements_from_centered_transfers d Λ W E₁ L T
    U (iC.cyclic hL.1) (m₁.traces hL.1) B P hs hf hx hΦ hP hL hr
    A S T₀ g (c'.induce hL.1 (m₁.traces hL.1)) a₀ r e M

theorem witt_from_hecke_actions : Deformation.FullWittCorollary.{u} :=
  witt_from_centered_transfers d Λ W E₁ L T
    U (iC.cyclic hL.1) (m₁.traces hL.1) B P hs hf hx hΦ hP hL hr
    A S T₀ g (c'.induce hL.1 (m₁.traces hL.1)) a₀ r e M

end BUFM.PositiveBG

end



end


-- AdmissibleForms
section





/-! # Deriving the local factors from admissible functions -/

noncomputable section
namespace BUFM.PositiveBG.CuspidalTensor
open LinearMap Module Jacquet Jacquet.UnitaryForm
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 405000
variable {k G V W : Type u} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {r : G →* Module.End k V} {s : G →* Module.End k W} {H : Subgroup G}
    {U : Submodule k V} {x : V}

theorem map_differences {f : V →ₗ[k] W}
    (hf : ∀ g y, f (r g y) = s g (f y)) (h : x ∈ differences r) :
    f x ∈ differences s := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g,w,rfl⟩ := hy
    rw [map_sub,hf]
    exact Submodule.subset_span ⟨g,f w,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ a hb

/-- All local translates vanish in the compact coinvariants. -/
def invisible (r : G →* Module.End k V) (H : Subgroup G) : Submodule k V where
  carrier := {x | ∀ g, r g x ∈ differences (r.comp H.subtype)}
  zero_mem' g := by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' := fun {x y} hx hy g ↦ by rw [map_add]; exact Submodule.add_mem _ (hx g) (hy g)
  smul_mem' := fun a x hx g ↦ by rw [map_smul]; exact Submodule.smul_mem _ a (hx g)

theorem invisible_invariant (r : G →* Module.End k V) (H : Subgroup G) :
    Preserved r (invisible r H) :=
  fun g x hx b ↦ by rw [← Module.End.mul_apply,← map_mul]; exact hx (b*g)

theorem invisible_commutes (f : Module.End k V) (hf : ∀ g y, f (r g y) = r g (f y))
    (h : x ∈ invisible r H) : f x ∈ invisible r H := by
  intro g
  rw [← hf]
  exact map_differences (r:=r.comp H.subtype) (s:=r.comp H.subtype)
    (f:=f) (fun a ↦ hf a.val) (h g)

theorem detected [CharZero k] (hr : Smooth (r.comp H.subtype))
    (h₀ : invisible r H = ⊥) (hU : Preserved r U) (hne : U ≠ ⊥) :
    U ⊓ FixSpace (r.comp H.subtype) ≠ ⊥ := by
  intro he
  apply hne
  apply eq_bot_iff.mpr
  rw [← h₀]
  intro x hx g
  let a := r.comp H.subtype
  have hu : Preserved a U := fun b ↦ hU b.val
  have hs : Smooth hu.subaction := by
    intro v
    obtain ⟨L,hL,f⟩ := hr v.val
    exact ⟨L,hL,fun b hb ↦ Subtype.ext (f b hb)⟩
  let z : U := ⟨r g x,hU g _ hx⟩
  obtain ⟨y,hy,hz⟩ := average_mod hs z
  have ey : y.val = 0 := by
    have h : y.val ∈ U ⊓ FixSpace (r.comp H.subtype) :=
      ⟨y.property,fun b ↦ congrArg Subtype.val (hy b)⟩
    rwa [he,Submodule.mem_bot] at h
  have h := map_differences (s:=a) (f:=U.subtype) (fun b v ↦ rfl) hz
  simp only [map_sub,Submodule.subtype_apply,ey,sub_zero] at h
  exact h

def translates (r : G →* Module.End k V) (D : Submodule k V) :=
  Submodule.span k {x : V | ∃ g : G, ∃ y ∈ D, r g y = x}

theorem translates_preserved (r : G →* Module.End k V) (D : Submodule k V) :
    Preserved r (translates r D) := by
  intro g x hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b,y,hy,rfl⟩ := hz
    exact Submodule.subset_span ⟨g*b,y,hy,by rw [map_mul]; rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy

theorem translates_le {D : Submodule k V} (h : Preserved r U) (hv : D ≤ U) :
    translates r D ≤ U := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g,y,hy,rfl⟩
  exact h g y (hv hy)

theorem le_translates (r : G →* Module.End k V) (D : Submodule k V) : D ≤ translates r D :=
  fun x hx ↦ Submodule.subset_span ⟨1,x,hx,by rw [map_one]; rfl⟩

/-- A nonzero space with finite-dimensional fixed vectors suffices
if the subgroup detects every nonzero subrepresentation. -/
theorem simple_of_detection {D : Submodule k V}
    (h : ∀ M : Submodule k V, Preserved r M → M ≠ ⊥ → M ⊓ D ≠ ⊥)
    (hp : Preserved r U) (hu : U ≠ ⊥) (hf : FiniteDimensional k (U ⊓ D : Submodule k V)) :
    ∃ M : Submodule k V, SimplePart r M := by
  let P (d : ℕ) := ∃ M : Submodule k V, M ≤ U ∧ Preserved r M ∧ M ≠ ⊥ ∧
    finrank k ↥(M ⊓ D : Submodule k V) = d
  have hP : ∃ d, P d := ⟨_,U,le_rfl,hp,hu,rfl⟩
  obtain ⟨M,hm,hM,hne,hf'⟩ := Nat.find_spec hP
  let N := translates r (M ⊓ D)
  have lo : M ⊓ D ≤ N := le_translates _ _
  have hi : N ≤ M := translates_le hM inf_le_left
  refine ⟨N,fun he ↦ h _ hM hne (eq_bot_iff.mpr (lo.trans_eq he)),
    translates_preserved _ _,?_⟩
  intro R hR hr
  by_cases e : R = ⊥
  · exact .inl e
  have hmin := Nat.find_min' hP (m:=finrank k ↥(R ⊓ D : Submodule k V))
    ⟨R,hR.trans (hi.trans hm),hr,e,rfl⟩
  haveI : FiniteDimensional k ↥(M ⊓ D : Submodule k V) :=
    Submodule.finiteDimensional_of_le (inf_le_inf_right _ hm)
  have eq : R ⊓ D = M ⊓ D := Submodule.eq_of_le_of_finrank_le
    (inf_le_inf_right _ (hR.trans hi)) (hf'.le.trans hmin)
  exact .inr (le_antisymm hR (translates_le hr (eq.ge.trans inf_le_left)))

end BUFM.PositiveBG.CuspidalTensor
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
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain

attribute [local instance 4000] instDecidableEqIx

variable {L : Type u} [Field L] [NumberField L] {D E : Type u}
    {X : Space D K n} {Y : Space E L n}

open SinglePlace.Induction.IdeleOrder
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses

open SatakeChoice

open SinglePlace.Induction.CMNorm

open StringLabel
variable {A : Family W.factors}

open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary

open Jacquet.Parabolic Jacquet.UnitaryForm

/-- Simplicity for the global operators and their commutant propagates
one fixed vector to detection on the whole space. -/
theorem Space.invisible_eq {v : Place K} {H : Subgroup (LocalGL n v)}
    (hX : X.simpleWithCommutant) (hr : Jacquet.Smooth ((X.localAt v).comp H.subtype))
    (hf : Jacquet.Parabolic.HasFixed ((X.localAt v).comp H.subtype)) :
    invisible (X.localAt v) H = ⊥ := by
  letI : CharZero (ULift.{u} ℂ) := (complexLift.{u}).symm.toRingHom.charZero
  refine (hX _ ?_ ?_).resolve_right ?_
  · intro g x hx
    obtain ⟨a,z,rfl,ha⟩ := split_component v g
    rw [map_mul,Module.End.mul_apply]
    refine invisible_commutes (r:=X.localAt v) (H:=H) (X.action a) ?_
      (invisible_invariant _ _ z x hx)
    exact fun w y ↦ DFunLike.congr_fun ((ha w).map X.action).eq y
  · intro T e x hx
    exact invisible_commutes (r:=X.localAt v) (H:=H) T (fun w ↦ e (onePlace v n w)) hx
  · intro h
    obtain ⟨x,hx,hK⟩ := hf
    have hi : x ∈ invisible (X.localAt v) H := by rw [h]; trivial
    have hx' := hi 1
    rw [map_one,Module.End.one_apply] at hx'
    exact hx (Jacquet.fixed_injective hr hx' hK)
/-- Factored compact open levels, with full integral factor off a finite set. -/
structure FiniteLevel (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  group : ∀ v : Place K, Subgroup (LocalGL n v)
  opened : ∀ v, letI := (placeTopology v).top
                IsOpen (group v : Set (LocalGL n v))
  compact : ∀ v, letI := (placeTopology v).top
                 IsCompact (group v : Set (LocalGL n v))
  outside : ∀ᶠ v in cofinite, group v = (panel v).hyp (Ix.{u} n)

def FiniteLevel.product (L : FiniteLevel K n) : Subgroup (FiniteGL K n) :=
  ⨅ v : Place K, (L.group v).comap (projection v n)

theorem FiniteLevel.one_mem_product (L : FiniteLevel K n) (v : Place K)
    (g : LocalGL n v) (hg : g ∈ L.group v) : onePlace v n g ∈ L.product := by
  apply Subgroup.mem_iInf.mpr
  intro w
  change projection w n (onePlace v n g) ∈ L.group w
  rcases eq_or_ne w v with rfl | hw
  · rwa [projection_slot]
  have h : projection w n (onePlace v n g) = 1 := Units.ext (atOnePlace_ne hw g.val)
  rw [h]
  exact (L.group w).one_mem

/-- Use admissibility only on a cyclic subspace of the finite adelic action.
All translates of one vector have the same finite set of archimedean types. -/
structure Space.Admissible (X : Space D K n) : Prop where
  smooth : ∀ x, ∃ L : FiniteLevel K n, ∀ g ∈ L.product, X.action g x = x
  finite : ∃ x : X.functions, x ≠ 0 ∧ ∀ L : FiniteLevel K n,
    FiniteDimensional (ULift.{u} ℂ) ↥(translates X.action
      (Submodule.span (ULift.{u} ℂ) {x}) ⊓ FixSpace (X.action.comp L.product.subtype) :
        Submodule (ULift.{u} ℂ) X.functions)
theorem Space.Admissible.at_place (h : X.Admissible) (v : Place K) :
    letI := (placeTopology v).top
    letI := (placeTopology v).ring
    ∀ x, ∃ H : OpenSubgroup (LocalGL n v), ∀ g ∈ H, X.localAt v g x = x := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  intro x
  obtain ⟨L,hL⟩ := h.smooth x
  exact ⟨⟨L.group v,L.opened v⟩,fun g hg ↦ hL _ (L.one_mem_product v g hg)⟩

theorem Space.Admissible.on_level (h : X.Admissible) (v : Place K) (L : FiniteLevel K n) :
    Smooth ((X.localAt v).comp (L.group v).subtype) := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  letI : CompactSpace (L.group v) := isCompact_iff_compactSpace.mp (L.compact v)
  apply smooth_of_open
  intro y
  obtain ⟨U,hu⟩ := h.at_place v y
  exact ⟨U.comap (L.group v).subtype continuous_subtype_val,fun g hg ↦ hu g.val hg⟩
/-- Away from v any level element with trivial v-component fixes
the span of the v-translates of a level-fixed vector. -/
theorem Space.fixes_translates {v : Place K} {a : FiniteGL K n} {x : X.functions}
    (ha : projection v n a = 1) (hx : X.action a x = x) :
    ∀ y ∈ translates (X.localAt v) (Submodule.span (ULift.{u} ℂ) {x}), X.action a y = y := by
  let F := LinearMap.ker (X.action a - LinearMap.id)
  have e : ∀ z, z ∈ F ↔ X.action a z = z := by
    intro z
    simp only [F,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
  have hf : Preserved (X.localAt v) F := by
    intro g z hz
    apply (e _).mpr
    have eq : X.action a (X.localAt v g z) = X.localAt v g (X.action a z) :=
      DFunLike.congr_fun ((trivial_component a ha g).map X.action).eq z
    rw [eq,(e _).mp hz]
  have hs : Submodule.span (ULift.{u} ℂ) {x} ≤ F :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((e x).mpr hx))
  exact fun y hy ↦ (e y).mp (translates_le hf hs hy)

/-- Admissibility for a single global level descends without a tensor decomposition. -/
theorem Space.finite_at {v : Place K} {x : X.functions} {L : FiniteLevel K n}
    (hx : ∀ g ∈ L.product, X.action g x = x)
    (hf : FiniteDimensional (ULift.{u} ℂ) ↥(translates X.action
      (Submodule.span (ULift.{u} ℂ) {x}) ⊓ FixSpace (X.action.comp L.product.subtype) :
        Submodule (ULift.{u} ℂ) X.functions)) :
    FiniteDimensional (ULift.{u} ℂ) ↥(translates (X.localAt v)
      (Submodule.span (ULift.{u} ℂ) {x}) ⊓ FixSpace ((X.localAt v).comp (L.group v).subtype) :
        Submodule (ULift.{u} ℂ) X.functions) := by
  have ht : translates (X.localAt v) (Submodule.span (ULift.{u} ℂ) {x}) ≤
      translates X.action (Submodule.span (ULift.{u} ℂ) {x}) :=
    translates_le (fun g ↦ translates_preserved X.action _ (onePlace v n g))
      (le_translates _ _)
  refine Submodule.finiteDimensional_of_le (S₂:=translates X.action
      (Submodule.span (ULift.{u} ℂ) {x}) ⊓ FixSpace (X.action.comp L.product.subtype)) ?_
  rintro y ⟨hy,fy⟩
  refine ⟨ht hy,?_⟩
  rintro ⟨a,ha⟩
  let b := projection v n a
  have hb : b ∈ L.group v := Subgroup.mem_iInf.mp (show a ∈ ⨅ w : Place K, (L.group w).comap (projection w n) from ha) v
  have he : X.action (onePlace v n b) y = y := fy ⟨b,hb⟩
  have hu : a * (onePlace v n b)⁻¹ ∈ L.product :=
    L.product.mul_mem ha (L.product.inv_mem (L.one_mem_product v b hb))
  have hp : projection v n (a * (onePlace v n b)⁻¹) = 1 := by
    rw [map_mul,map_inv,projection_slot]; exact mul_inv_cancel b
  have e := X.fixes_translates hp (hx _ hu) y hy
  change X.action a y = y
  calc
    _ = X.action (a * (onePlace v n b)⁻¹) (X.action (onePlace v n b) y) := by
      rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel_right]
    _ = y := by rw [he,e]
theorem Space.local_part (hX : X.simpleWithCommutant) (h : X.Admissible) (v : Place K) :
    ∃ U : LocalSpace (panel v) (Ix.{u} n), U.simple ∧ HasCopy (v:=v) X U := by
  letI : CharZero (ULift.{u} ℂ) := (complexLift.{u}).symm.toRingHom.charZero
  obtain ⟨x,hx,hf⟩ := h.finite
  obtain ⟨L,hL⟩ := h.smooth x
  have hr := h.on_level v L
  have he := Space.invisible_eq hX hr ⟨x,hx,fun a ↦ hL _ (L.one_mem_product v a.val a.property)⟩
  have hn : translates (X.localAt v) (Submodule.span (ULift.{u} ℂ) {x}) ≠ ⊥ := by
    intro e
    have hi := le_translates (X.localAt v) (Submodule.span (ULift.{u} ℂ) {x})
      (Submodule.subset_span (Set.mem_singleton x))
    rw [e,Submodule.mem_bot] at hi
    exact hx hi
  obtain ⟨M,hM⟩ := simple_of_detection (fun _ ↦ detected hr he)
    (translates_preserved _ _) hn (Space.finite_at (v:=v) hL (hf L))
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  refine ⟨{ space := M, module := M.module, r := hM.2.1.subaction },?_,Jacquet.inclusion_of_factor hM⟩
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hM.1,?_,Jacquet.irreducible_factor hM⟩
  intro z
  obtain ⟨U,hU⟩ := h.at_place v z.val
  exact ⟨U,fun g hg ↦ Subtype.ext (hU g hg)⟩
theorem Space.almost_all (hX : X.simpleWithCommutant) (h : X.Admissible)
    (U : ∀ v : Place K, LocalSpace (panel v) (Ix.{u} n))
    (hu : ∀ v, (U v).simple ∧ HasCopy (v:=v) X (U v)) :
    {v | ¬ HasFixed (U v).compact.act}.Finite := by
  obtain ⟨x,hx⟩ := exists_ne (0 : X.functions)
  obtain ⟨L,hL⟩ := h.smooth x
  suffices h' : ∀ᶠ v in cofinite, HasFixed (U v).compact.act from h'
  filter_upwards [L.outside] with v hv
  obtain ⟨f⟩ := Space.separates hX (hu v).1 (hu v).2
  obtain ⟨a,hn,ha⟩ := f.separate hx
  refine ⟨a x,hn,?_⟩
  intro g
  have hg : g.val ∈ L.group v := by rw [hv]; exact g.property
  exact (ha g.val x).symm.trans (congrArg a (hL _ (L.one_mem_product v _ hg)))
/-- Global classes in fixed rank. No local constituent is specified. -/
structure Forms (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  Rep : Type u
  positive : Rep → 0 < n
  arch : Rep → Emb K → Fin n → LocalWD.Infinity.LocalType.Logarithm.Character
  conjugate : ∀ π s w, total (arch π s) (LocalWD.Infinity.LocalType.Logarithm.bar w) =
    total (arch π (mate s)) w
  domain : Type u
  π : Rep → Space domain K n
  simple : ∀ x, (π x).simpleWithCommutant
  adm : ∀ x, (π x).Admissible

def Forms.factors (Z : Forms K n) : LocalFactorsOfCusps K n where
  Rep := Z.Rep
  positive := Z.positive
  arch := Z.arch
  conjugate := Z.conjugate
  space x v := (Space.local_part (Z.simple x) (Z.adm x) v).choose
  simple x v := (Space.local_part (Z.simple x) (Z.adm x) v).choose_spec.1
  finite x := Space.almost_all (Z.simple x) (Z.adm x) _
    (fun v ↦ (Space.local_part (Z.simple x) (Z.adm x) v).choose_spec)

structure GlobalForms.{a} where
  all : ∀ (K : Type a) [Field K] [NumberField K] (n : ℕ), Forms K n

def GlobalForms.realizations (Z : GlobalForms.{u}) : Realizations.{u} where
  all K _ _ n := (Z.all K n).factors

def GlobalForms.single (Z : GlobalForms.{u}) : SingleCopies Z.realizations where
  D K _ _ n := (Z.all K n).domain
  π {K} _ _ {n} := (Z.all K n).π
  simple {K} _ _ {n} := (Z.all K n).simple
  copies {K} _ _ {n} x v := (Space.local_part ((Z.all K n).simple x)
    ((Z.all K n).adm x) v).choose_spec.2

def GlobalForms.model (Z : GlobalForms.{u}) (h : Whittaker Z.realizations Z.single.models) :
    Family Z.realizations := ⟨Z.single,h⟩
end CuspidalModel
end Published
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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMOnForms (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U) hr)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromSamples (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOnForms (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U) hr)
    (e : RealCohomology.IntegralPencil.EvenFromSamples.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_admissible_forms : Boston.Inertial.{u,u} :=
  torsion_from_hecke_actions d Λ Z.realizations E₁ L T
    (Z.model U) iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_admissible_forms : Boston.FiniteImage.{u,u} :=
  away_from_hecke_actions d Λ Z.realizations E₁ L T
    (Z.model U) iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_admissible_forms : Boston.FullResults.{u} :=
  statements_from_hecke_actions d Λ Z.realizations E₁ L T
    (Z.model U) iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_admissible_forms : Deformation.FullWittCorollary.{u} :=
  witt_from_hecke_actions d Λ Z.realizations E₁ L T
    (Z.model U) iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end



end
