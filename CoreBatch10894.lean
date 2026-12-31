import Lean
import Verify
import CoreBatch10889


-- SeparateComparisons
section





/-!
# The two directions of definite transfer and independent local symbols

The forward and descent statements on a definite spectrum require no
preselected common list. The local field input quantifies over one finite
abelian extension at a time.
-/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 129000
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
variable [IsGalois K K'] {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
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
set_option maxHeartbeats 2450000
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

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem langlandsRows.at_infinity (L : langlandsRows y Z D)
    {a : (K' →ₐ[ℚ] ℂ) → Fin n → ℤ} (ha : Z.matchesWeight a)
    (τ : K' →ₐ[ℚ] ℂ) (z : ℂ) :
    ((Finset.univ.val.map (Z.listOf L.row)).map (infinitesimalFactor τ z)).prod =
      hcValue (a τ) z := by
  obtain ⟨e,he⟩ := ha τ
  have hp : (∏ b : Z.entries, (z - Z.inf τ b)) = hcValue (a τ) z :=
    Fintype.prod_equiv e _ (fun i ↦ z - ((a τ i : ℂ) + Isobaric.Ranks.exponent n i))
      fun b ↦ congrArg (z - ·) (he b)
  rw [← hp, Multiset.map_map]
  change ∏ b : Z.positions, infinitesimalFactor τ z (Z.listOf L.row b) = _
  rw [Fintype.prod_sigma, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_prod_type, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  obtain ⟨f,hf⟩ := (L.twist ⟨i,j⟩).infinity τ
  symm
  unfold infinitesimalFactor
  apply Fintype.prod_equiv f
  intro k
  apply congrArg (z - ·)
  exact (show _ from (hf k).trans (by rw [shift_cast]; rfl)).symm

/-- Applying the forward comparison to an occurrence selected by descent
produces the required common list, including its infinity type. -/
theorem baseChangeRows.global_list (L : baseChangeRows P X E T hQ d)
    {ℓ : ℕ} (hS : Admissible J S ℓ) (ha : ActsAsConjugation c)
    (hw : almostSpherical P E T hQ d c π) :
    ∃ s : Multiset (X.Term K'), agreesAtGood s {⟨n,π⟩} ∧
      ∀ τ z, (s.map (infinitesimalFactor τ z)).prod = hcValue (d.a τ) z := by
  haveI : Fact ℓ.Prime := ⟨hS.prime⟩
  obtain ⟨v,hv⟩ := RationalSet.exists_place K ℓ
  obtain ⟨M⟩ := L.split v (hS.extra v hv).2
  refine ⟨_,?_,M.at_infinity L.infinity⟩
  filter_upwards [DiscreteFamily.eventually_polynomial M.twist, L.weak_of_almost ha hw] with y hg hy
  rw [Euler.product_equiv, hg, hy, euler, Multiset.map_singleton, Multiset.prod_singleton]
  rfl

/-- Occurrences of scalar classes. The local models may be any representatives. -/
def scalarSpectrum (A : Set (localSource Q)) : Prop :=
  ∀ i : Copy.Spectrum Q, ∃ d ∈ A, ∃ hz : ∀ τ j, d.a τ j = 0, (d.scalar hz).index = i

/-- Forward strong transfer on the specified definite spectrum. -/
def forwardOn (A : Set (localSource Q)) (P : SphericalTorus Q) (X : LocalWD.Catalogue.{u})
    (E : Arithmetic.{u}) (T : LocalSupport.Bijections R₂) (hQ : usualCharts Q) : Prop :=
  ∀ d ∈ A, Nonempty (baseChangeRows P X E T hQ d)

/-- Descent with the prescribed finite level. There is no assertion about
an infinity type, a list of cuspidal terms or its equality with a given transfer. -/
def levelDescent (A : Set (localSource Q)) (P₁ : SphericalTorus Q) (X : LocalWD.Catalogue.{u})
    (E : Arithmetic.{u}) (T : LocalSupport.Bijections R₂)
    (hQ : usualCharts Q) : Prop :=
    ∀ {S : Set (Place K)} {ℓ : ℕ}, Admissible J S ℓ →
    ∀ U : Subgroup (∀ v, Q.B.K v), ProductLevel S ℓ U →
    ∀ π : (X.cusps K' n).Rep, CM J → (X.cusps K' n).zero π →
    (∀ s, ActsAsConjugation s → (X.cusps K' n).move s π = (X.cusps K' n).dual π) →
    (∀ y : Place K', Reduction.below K y ∉ S → ((X.cusps K' n).finitePart π |>.localAt y).unramified) →
    ∃ d ∈ A, (∀ v ∉ S, HasFixed ((d.parts v).r.comp (Q.B.K v).subtype)) ∧
      ∃ c, ActsAsConjugation c ∧ almostSpherical P₁ E T hQ d c π

def oneSpectrum (X : LocalWD.Catalogue.{u}) (E : Arithmetic.{u})
    (T : LocalSupport.Bijections R₂) (hQ : usualCharts Q) : Prop :=
  ∃ (I₀ : InertTransforms Q) (A : Set (localSource Q)),
    scalarSpectrum A ∧ forwardOn A I₀.torus X E T hQ ∧ levelDescent A I₀.torus X E T hQ

theorem oneSpectrum.weak (hi : respectsIsomorphisms T) (h : oneSpectrum X E T hQ) :
    classRowsAtGood X E T hQ := by
  obtain ⟨I₀,A,hs,hF,hD⟩ := h
  refine ⟨I₀,?_,?_⟩
  · intro i
    obtain ⟨d,ha,hz,he⟩ := hs i
    obtain ⟨L⟩ := hF d ha
    refine ⟨d.scalar hz,he,d.parts,d.occurs hz,⟨L.change hi ?_ ?_⟩⟩
    · funext τ j
      exact hz τ j
    · exact fun v ↦ (localSetoid Q v).refl _
  intro S ℓ hS U hU π hcm hw hπ hp
  obtain ⟨d,ha,hf,c,hc,he⟩ := hD hS U hU π hcm hw hπ hp
  obtain ⟨L⟩ := hF d ha
  exact ⟨d,hf,⟨c,hc,he⟩,L.global_list hS hc he⟩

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
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 510000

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
variable {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
namespace Spherical

variable {T : LocalSupport.Bijections R₂} {B₀ : LocalTheorems.{u}}

def SpectrumAtRank (X : LocalWD.Catalogue.{u}) {E : Arithmetic.{u}}
    (B : Definite.BorelTheorem E) (T : LocalSupport.Bijections R₂)
    (f : Eligible J) (hn : 0 < n) : Prop :=
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  ∀ b : Nonempty (Definite.Setup J), oneSpectrum X E T
    (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)

theorem SpectrumAtRank.weak {B : Definite.BorelTheorem E} {f : Eligible J}
    {hn : 0 < n} (hi : respectsIsomorphisms T)
    (h : SpectrumAtRank X B T f hn) :
    WeakAtRank X B T f hn := by
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  exact fun b ↦ (h b).weak hi

open SatakeChoice
variable {W : LocalWD.SatakeChoice.System.{u}}

def onOneSpectrum (W : SatakeChoice.System.{u}) {E : Arithmetic.{u}}
    (B : Definite.BorelTheorem E) (T : LocalSupport.Bijections R₂) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n, SpectrumAtRank W.packets.spectrum.catalogue B T f hn

theorem onOneSpectrum.weak {H : Definite.BorelTheorem E}
    (hi : respectsIsomorphisms T)
    (h : onOneSpectrum W H T) : weakPerClass W H T := by
  intro F L _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension F L := ⟨f.quadratic⟩
  exact fun n hn ↦ (h J f n hn).weak hi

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
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})

namespace CuspidalData
open PlaceRing.DirectArtin

def oneDefiniteSpectrum (W : CuspidalData.{u}) : Prop :=
  W.factors.Equivariant W.correspondence ∧
    ∃ b : UnshiftedInduction.{u},
      (∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        ∃ _O : LocalSupport.FixedParabolicClassification
          (W.correspondence.inverse.all (inductionFromParameters W b)).models v,
          ∀ χ : ClassChar N, discreteCharacter
            (W.correspondence.inverse.all (inductionFromParameters W b)).models
            W.symbols.family.weilSystem v χ.fin) ∧
      ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E),
        onOneSpectrum W.system H W.correspondence

theorem oneDefiniteSpectrum.weak {W : CuspidalData.{u}}
    (h : W.oneDefiniteSpectrum) :
    W.transferAtGood := by
  obtain ⟨hc,b,hb,hQ⟩ := h
  exact ⟨hc,b,hb,fun E H ↦ onOneSpectrum.weak (H:=H) (degreeOneLaw.isomorphic hc.naturality) (hQ E H)⟩

end CuspidalData
end Published
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 115000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent

/-- An individual quotient isomorphism. The formula is tested only on
norms of prime elements at which this finite representation is unramified. -/
abbrev Iso (A : Layer (FractionRing R)) :=
  ((FractionRing R)ˣ ⧸ A.normGroup) ≃* A.Automorphism

abbrev art {A : Layer (FractionRing R)} (e : Iso A) :=
  e.toMonoidHom.comp (QuotientGroup.mk' A.normGroup)

def normalized {A : Layer (FractionRing R)} (e : Iso A) : Prop :=
  ∀ {S : Type u}
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsTopologicalRing S]
    (j : R →+* S) [IsLocalHom j] (f : FractionRing R →+* FractionRing S),
    f.Finite → (∀ x, f (into R x) = into S (j x)) →
    letI := f.toAlgebra
    ∀ (J : FieldView (FractionRing R) (FractionRing S)),
      (∀ γ : LocalGroup S, ResiduePower S γ 1 → A.res (J.emb γ) = 1) →
      ∀ β : LocalGroup S, ResiduePower S β (Nat.card (ResidueField S)) →
      ∀ y : S, ∀ hy : Irreducible y,
        art e (Units.map (Algebra.norm (FractionRing R)) (parameterUnit y hy)) =
          (A.res (J.emb β))⁻¹

/-- No compatibility or simultaneous choice of isomorphisms is assumed. -/
structure FiniteLaws : Prop where
  existence : ∀ D : Subgroup (FractionRing R)ˣ, D.FiniteIndex →
    IsOpen ((unitsInto R) ⁻¹' (D : Set (FractionRing R)ˣ)) →
    ∃ B : Layer (FractionRing R), B.normGroup = D
  conductor : ∀ B : Layer (FractionRing R),
    (∀ x : Rˣ, unitsInto R x ∈ B.normGroup) ↔
      ∀ a : LocalGroup R, ResiduePower R a 1 → B.res a = 1
  single : ∀ B : Layer (FractionRing R), ∃ e : Iso B, normalized e

variable {A B : Layer (FractionRing R)}

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
  [Finite (ResidueField R)] [TopologicalSpace R] [CompactSpace R] [T2Space R]
  [IsTopologicalRing R] in
theorem onto (e : Iso A) : Function.Surjective (art e) :=
  e.surjective.comp (QuotientGroup.mk'_surjective _)

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
  [Finite (ResidueField R)] [TopologicalSpace R] [CompactSpace R] [T2Space R]
  [IsTopologicalRing R] in
theorem kernel (e : Iso A) : (art e).ker = A.normGroup := by
  ext x
  change e (QuotientGroup.mk' A.normGroup x) = 1 ↔ x ∈ A.normGroup
  rw [← map_one e, EmbeddingLike.apply_eq_iff_eq]
  exact QuotientGroup.eq_one_iff _

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
  [Finite (ResidueField R)] [TopologicalSpace R] [CompactSpace R] [T2Space R]
  [IsTopologicalRing R] in
theorem norm_le (h : B.E ≤ A.E) : A.normGroup ≤ B.normGroup := by
  letI : Algebra B.E A.E := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower (FractionRing R) B.E A.E :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rintro _ ⟨x,rfl⟩
  exact ⟨Units.map (Algebra.norm (↥B.E) (S:=↥A.E)) x, Units.ext (Algebra.norm_norm (R:=FractionRing R) (S:=↥B.E) (a:=x.val))⟩

theorem base_frobenius {e : Iso A} (H : normalized e)
    (hu : ∀ a : LocalGroup R, ResiduePower R a 1 → A.res a = 1)
    (z : R) (hz : Irreducible z) (b : LocalGroup R)
    (hb : ResiduePower R b (Nat.card (ResidueField R))) :
    art e (parameterUnit z hz) = (A.res b)⁻¹ := by
  have h : (RingHom.id (FractionRing R)).Finite :=
    show Module.Finite (FractionRing R) (FractionRing R) from inferInstance
  have hi (x : (FractionRing R)ˣ) :
      Units.map (Algebra.norm (FractionRing R) (S:=FractionRing R)) x = x := by
    apply Units.ext
    change Algebra.norm (FractionRing R) (algebraMap (FractionRing R) (FractionRing R) x.val) = _
    rw [Algebra.norm_algebraMap,Module.finrank_self,pow_one]
  have q := H (RingHom.id R) (RingHom.id _) h (fun _ ↦ rfl)
    (FieldView.identity _) (by simpa only [FieldView.id_point] using hu) b hb z hz
  simpa only [FieldView.id_point,hi] using q

theorem factor_onto {U V W : Type*} [Group U] [Group V] [Group W]
    (p : U →* V) (hp : Function.Surjective p) (q : U →* W) (hk : p.ker ≤ q.ker) :
    ∃ f : V →* W, ∀ x, f (p x) = q x :=
  ⟨p.liftOfSurjective hp ⟨q,hk⟩, fun x ↦ p.liftOfRightInverse_comp_apply _ _ _ x⟩

variable {H : Type u} [CommGroup H] [Finite H]
variable (F : FiniteLaws (R:=R))

include F in
theorem unramified_value {α : LocalGroup R}
    (hα : ResiduePower R α (Nat.card (ResidueField R))) (z : H) :
    ∃ f : LocalGroup R →* H, IsLocallyConstant f ∧
      f α = z ∧ ∀ β : LocalGroup R, ResiduePower R β 1 → f β = 1 := by
  obtain ⟨π,h⟩ := IsDiscreteValuationRing.exists_irreducible R
  let d := PlaceRing.Local.order (PlaceRing.Local.factors h)
  let χ : (FractionRing R)ˣ →* H :=
    { toFun := fun x ↦ z⁻¹ ^ d.order x
      map_one' := by
        have h0 := d.mul 1 1
        rw [one_mul] at h0
        rw [show d.order 1 = 0 from (left_eq_add.mp h0),zpow_zero]
      map_mul' := fun x y ↦ by rw [d.mul,zpow_add] }
  have hu (u : Rˣ) : χ (unitsInto R u) = 1 := by
    have hz : d.order (unitsInto R u) = 0 := by
      apply PlaceRing.Local.read_ord (PlaceRing.Local.factors h) (u:=Units.map (integralCopy R).toRingHom.toMonoidHom u)
      rw [zpow_zero,one_mul]
      rfl
    change z⁻¹ ^ d.order (unitsInto R u) = 1
    rw [hz,zpow_zero]
  have hc : IsLocallyConstant (χ.comp (unitsInto R)) := by
    rw [show χ.comp (unitsInto R) = 1 from MonoidHom.ext hu]
    exact IsLocallyConstant.const _
  obtain ⟨B,hB⟩ := F.existence χ.ker (by infer_instance) (hc.isOpen_fiber 1)
  obtain ⟨e,he⟩ := F.single B
  have hi := (F.conductor B).mp (fun x ↦ by rw [hB]; exact hu x)
  obtain ⟨g,hg⟩ := factor_onto _ (onto e) χ (by rw [kernel,hB])
  refine ⟨g.comp B.res, B.locally.comp g, ?_, ?_⟩
  · have ha := base_frobenius he hi π h α hα
    have hr : B.res α = (art e (parameterUnit π h))⁻¹ := by rw [ha,inv_inv]
    exact (congrArg g hr).trans ((map_inv g _).trans ((congrArg Inv.inv (hg _)).trans (by
      change (z⁻¹ ^ d.order (parameterUnit π h))⁻¹ = z
      rw [show d.order (parameterUnit π h) = 1 from d.uniformizer,zpow_one,inv_inv])))

  · intro β hβ
    exact (congrArg g (hi β hβ)).trans (map_one g)

include F in
theorem auxiliary (A : Layer (FractionRing R)) {α : LocalGroup R}
    (hα : ResiduePower R α (Nat.card (ResidueField R))) :
    ∃ E : IntermediateField (FractionRing R) (Coefficient.Closure R),
      FiniteDimensional (FractionRing R) E ∧ α ∈ E.fixingSubgroup ∧
      ∀ β ∈ E.fixingSubgroup, ResiduePower R β 1 → A.res β = 1 := by
  letI : CommGroup A.Automorphism :=
    { (inferInstance : Group A.Automorphism) with mul_comm := A.ab }
  obtain ⟨f,hf,ha,hI⟩ := unramified_value F hα (A.res α)
  let χ : LocalGroup R →* A.Automorphism := A.res
  let ρ : LocalGroup R →* A.Automorphism := χ / f
  have hρ : IsLocallyConstant ρ := (show IsLocallyConstant χ from A.locally).div hf
  have ho : IsOpen (ρ.ker : Set (LocalGroup R)) := hρ.isOpen_fiber 1
  let E := fixedField ρ.ker
  have hk : E.fixingSubgroup = ρ.ker :=
    fixingSubgroup_fixedField ⟨ρ.ker,ρ.ker.isClosed_of_isOpen ho⟩
  have hm := (isOpen_and_normal_iff_finite_and_isGalois E).mp
    (by rw [hk]; exact ⟨ho,inferInstance⟩)
  refine ⟨E,hm.1,?_,?_⟩
  · rw [hk]
    change χ α / f α = 1
    exact div_eq_one.mpr ha.symm
  · intro β hb hβ
    rw [hk] at hb
    change A.res β / f β = 1 at hb
    exact (div_eq_one.mp hb).trans (hI _ hβ)

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
  [Finite (ResidueField R)] [TopologicalSpace R] [CompactSpace R] [T2Space R]
  [IsTopologicalRing R] in
theorem restrict_ker (h : B.E ≤ A.E) : A.res.ker ≤ B.res.ker := by
  rw [A.ker,B.ker]
  exact IntermediateField.fixingSubgroup_anti h

include F in
theorem common_prime {e : Iso A} {f : Iso B} (he : normalized e) (hf : normalized f)
    (h : B.E ≤ A.E) {α : LocalGroup R}
    (hα : ResiduePower R α (Nat.card (ResidueField R))) :
    ∃ x, art e x = (A.res α)⁻¹ ∧ art f x = (B.res α)⁻¹ := by
  obtain ⟨E,hE,ha,hi⟩ := auxiliary F A hα
  obtain ⟨d,hd⟩ := integer_model E
  rw [← hd] at ha hi
  obtain ⟨β,hβ⟩ := ha
  obtain ⟨y,hy⟩ := IsDiscreteValuationRing.exists_irreducible d.S
  have hb : ResiduePower R (d.resHom β) (Nat.card (ResidueField R)) := by rw [hβ]; exact hα
  have hb' : ResiduePower d.S β (Nat.card (ResidueField d.S)) := by
    rw [d.same_card β hb]
    exact (d.power_iff β _).mp hb
  have hu (γ : LocalGroup d.S) (hg : ResiduePower d.S γ 1) :=
    hi (d.resHom γ) ⟨γ,rfl⟩ ((d.power_iff γ 1).mpr hg)
  haveI := FiniteDVR.is_local d.finite.to_isIntegral
  rw [← hβ]
  exact ⟨d.norm (parameterUnit y hy),
    he d.j d.f d.relative d.over d.J hu β hb' y hy,
    hf d.j d.f d.relative d.over d.J (fun γ hg ↦ restrict_ker h (hu γ hg)) β hb' y hy⟩

include F in
/-- The full Frobenius coset generates every finite abelian quotient.
The quotient in question only needs the unramified part of the prime formula. -/
theorem detected (q : LocalGroup R →* H) (hq : IsLocallyConstant q)
    (hf : ∀ α : LocalGroup R, ResiduePower R α (Nat.card (ResidueField R)) → q α = 1) :
    ∀ g, q g = 1 := by
  obtain ⟨ℓ,hℓ⟩ := CharP.exists (ResidueField R)
  haveI : Fact ℓ.Prime := ⟨CharP.char_is_prime (ResidueField R) ℓ⟩
  obtain ⟨β,hβ⟩ := TameGeometry.MatrixTheorem.arithmetic_lift (A:=R) ℓ
  have hi (γ : LocalGroup R) (hγ : ResiduePower R γ 1) : q γ = 1 := by
    have h : ResiduePower R (γ*β) (Nat.card (ResidueField R)) := by
      letI := integral_local R (ValRing R)
      intro x
      have hg := hγ (integralAction β x)
      rw [pow_one] at hg
      exact hg.trans (hβ x)
    have ht := hf _ h
    rw [map_mul, hf _ hβ,mul_one] at ht
    exact ht
  obtain ⟨f,hf',he⟩ := Global.abelian (χ:=q) hq
  let t : Test (Target R) := { H:=H, χ:=f, locally:=hf' }
  let D := cut t
  have hD (a : LocalGroup R) : D.i (D.layer.res a) = q a := (D.eval _).trans (he _)
  have ht (a : LocalGroup R) (ha : q a = 1) : D.layer.res a = 1 :=
    D.inj ((hD a).trans (ha.trans (map_one _).symm))
  obtain ⟨e,hn⟩ := F.single D.layer
  have h₀ : art e = 1 := by
    apply ext_on_prime_elements
    intro π hπ
    rw [base_frobenius hn (fun g hg ↦ ht _ (hi g hg)) π hπ β hβ,
      ht β (hf β hβ), inv_one]
    rfl
  intro g
  obtain ⟨x,hx⟩ := onto e (D.layer.res g)
  rw [← hD,← hx,h₀, MonoidHom.one_apply,map_one]

include F in
/-- The symbols of two fields may be chosen independently. -/
theorem restriction {e : Iso A} {f : Iso B} (he : normalized e) (hf : normalized f)
    (h : B.E ≤ A.E) (x : (FractionRing R)ˣ) (a : LocalGroup R)
    (ha : A.res a = art e x) : B.res a = art f x := by
  letI : CommGroup B.Automorphism :=
    { (inferInstance : Group B.Automorphism) with mul_comm := B.ab }
  obtain ⟨g,hg⟩ := factor_onto _ (onto e) (art f) (by rw [kernel,kernel]; exact norm_le h)
  let p : LocalGroup R →* B.Automorphism := g.comp A.res
  let q : LocalGroup R →* B.Automorphism := B.res
  have hp : IsLocallyConstant p := A.locally.comp g
  have hq : IsLocallyConstant q := B.locally
  have hd : ∀ α : LocalGroup R, ResiduePower R α (Nat.card (ResidueField R)) →
      (p / q) α = 1 := by
    intro α hα
    obtain ⟨z,hz,hw⟩ := common_prime F he hf h hα
    apply div_eq_one.mpr
    have hu : g ((A.res α)⁻¹) = (B.res α)⁻¹ := (congrArg g hz.symm).trans ((hg z).trans hw)
    rw [map_inv] at hu
    exact inv_injective hu
  have H₀ : g (A.res a) = B.res a := div_eq_one.mp (detected F (p/q) (hp.div hq) hd a)
  exact H₀.symm.trans ((congrArg g ha).trans (hg x))

include F in
theorem unique {e f : Iso A} (he : normalized e) (hf : normalized f) : e = f := by
  apply MulEquiv.ext
  intro t
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective A.normGroup t
  obtain ⟨a,ha⟩ := A.onto (art e x)
  exact ha.symm.trans (restriction F he hf le_rfl x a ha)

namespace FiniteLaws

def localData (F : FiniteLaws (R:=R)) : Local R where
  symbol A := art (F.single A).choose
  onto A := Independent.onto (F.single A).choose
  kernel A := Independent.kernel (F.single A).choose
  restrict A B h x a := restriction F (F.single A).choose_spec (F.single B).choose_spec h x a
  existence := F.existence
  conductor := F.conductor
  frobenius A := base_frobenius (F.single A).choose_spec

def symbol (F : FiniteLaws (R:=R)) : CompleteSymbol R :=
  F.localData.data.realization.choose

include F in
theorem evaluations (t : Test (Target R)) :
    t.χ.comp F.symbol.art = F.localData.atTest t :=
  F.localData.data.realization.choose_spec t

include F in
theorem prime : F.symbol.PrimeTest := by
  intro S _ _ _ _ _ _ _ _ _ _ j _ f h hf
  letI := f.toAlgebra
  intro J V _ _ χ hχ hu β hβ y hy
  let q : Test (Target R) := { H := V, χ := χ, locally := hχ }
  have hi (γ : LocalGroup S) (hg : ResiduePower S γ 1) :
      (cut q).layer.res (J.emb γ) = 1 := by
    apply (cut q).inj
    exact ((cut q).eval _).trans ((hu γ hg).trans (map_one _).symm)
  refine (DFunLike.congr_fun (F.evaluations q) _).trans ?_
  have he := (F.single (cut q).layer).choose_spec j f h hf J hi β hβ y hy
  exact (congrArg (cut q).i he).trans ((map_inv _ _).trans (congrArg Inv.inv ((cut q).eval _)))

end FiniteLaws

/-- Pullback of every finite test, now on arbitrary elements. -/
theorem diagram {S : Type u}
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsTopologicalRing S]
    (F : FiniteLaws (R:=R)) (G : FiniteLaws (R:=S))
    (j : R →+* S) [IsLocalHom j] (f : FractionRing R →+* FractionRing S)
    (h : f.Finite) (hf : ∀ x, f (into R x) = into S (j x)) :
    letI := f.toAlgebra
    ∀ (J : FieldView (FractionRing R) (FractionRing S)) (t : Test (Target R))
      (x : (FractionRing S)ˣ),
      F.localData.atTest t (Units.map (Algebra.norm (FractionRing R)) x) =
        G.localData.atTest (pull J t) x := by
  letI := f.toAlgebra
  intro J t x
  rw [← F.evaluations, ← G.evaluations]
  exact congrArg t.χ (CompleteSymbol.PrimeTest.norm F.prime G.prime j f h hf J x).symm

def EveryField.{a} : Prop :=
  ∀ (R : Type a) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R],
    FiniteLaws (R:=R)

def EveryField.theorems (F : EveryField.{u}) : Theorems.{u} where
  localData R := (F R).localData
  norm := by
    intro R S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j _ f hf he
    letI := f.toAlgebra
    intro J A B hab
    obtain ⟨t,rfl⟩ := realizes A
    have hB : B = (cut (pull J t)).layer := layer_eq (hab.trans (inverse_image J t).symm)
    subst B
    intro x b hb
    apply (cut t).inj
    exact ((cut t).eval _).trans ((pull_at J t b).symm.trans
      (((F S).localData.toReciprocity.at_restriction (pull J t) x b hb).symm.trans
        (diagram (F R) (F S) j f hf he J t x).symm))

end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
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
    (U : Published.CharacterTensor (Published.withFiniteData d.theorems.fields Λ.flags W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.theorems.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.theorems.fields Λ.flags W).core.oneDefiniteSpectrum)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromProjectiveBetti (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.theorems.fields Λ.flags W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenFromProjectiveBetti.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_independent_symbols : Boston.Inertial.{u,u} :=
  torsion_from_weak_descent d.theorems Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL.weak
    hr
    A S T₀ g c' a₀ r e M

theorem away_from_independent_symbols : Boston.FiniteImage.{u,u} :=
  away_from_weak_descent d.theorems Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL.weak
    hr
    A S T₀ g c' a₀ r e M

theorem statements_from_independent_symbols : Boston.FullResults.{u} :=
  statements_from_weak_descent d.theorems Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL.weak
    hr
    A S T₀ g c' a₀ r e M

theorem witt_from_independent_symbols : Deformation.FullWittCorollary.{u} :=
  witt_from_weak_descent d.theorems Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL.weak
    hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end


-- FixedPointCharts
section





/-! # Finite étale fixed point schemes and the projective trace comparison -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe u v w b t
set_option maxHeartbeats 1220000
set_option synthInstance.maxHeartbeats 148000
variable {F : Type t} [Field F] {I : Type b} [Fintype I]
    {m r : ℕ} {x : F} {T : Twist I F}
namespace Twist
namespace FixedChart
theorem etale_of_unramified (A : Type t) [CommRing A] [Algebra F A]
    [Algebra.FiniteType F A] [Algebra.FormallyUnramified F A] :
    Module.Finite F A ∧ Algebra.Etale F A := by
  haveI := Algebra.FormallyUnramified.finite_of_free F A
  haveI := Algebra.FormallyUnramified.isReduced_of_field F A
  haveI : IsArtinianRing A := isArtinian_of_tower F inferInstance
  letI : Fintype (MaximalSpectrum A) := (nonempty_fintype _).some
  let e : A ≃ₐ[F] _ := { __ := IsArtinianRing.equivPi A, commutes' := fun r ↦ rfl }
  have h := (Algebra.FormallyUnramified.iff_of_equiv e).mp inferInstance
  rw [Algebra.FormallyUnramified.pi_iff] at h
  refine ⟨inferInstance,(Algebra.Etale.iff_exists_algEquiv_prod F A).mpr
    ⟨MaximalSpectrum A,inferInstance,(fun i ↦ A ⧸ i.asIdeal),(fun i ↦ Ideal.Quotient.field _),
      (fun i ↦ inferInstance),e,fun i ↦ ⟨?_,?_⟩⟩⟩
  · exact Module.Finite.of_surjective ((Pi.evalAlgHom F _ i).comp e.toAlgHom).toLinearMap
      ((Function.surjective_eval i).comp e.surjective)
  · letI := Ideal.Quotient.field i.asIdeal
    exact (Algebra.FormallyUnramified.iff_isSeparable F (A ⧸ i.asIdeal)).mp (h i)

abbrev Index (I : Type b) [Fintype I] := Option (Fin (Fintype.card I))
abbrev Poly (I : Type b) [Fintype I] (F : Type t) [Field F] := MvPolynomial (Index I) F

def coordinates {B : Type t} (v : Index I → B) (j : I) : B := v (some (Fintype.equivFin I j))

variable {B C : Type t} [CommRing B] [CommRing C] [Algebra F B] [Algebra F C]

/-- The affine chart has one extra variable for the inverse of the multiplier. -/
def relation (T : Twist I F) (m : ℕ) (x : F) (r : ℕ) (i : I) (v : Index I → B)
    (k : Option (Option (Option I))) : B :=
  let y := coordinates v
  let z := T.extend r (algebraMap F B) y
  match k with
  | none => y i - 1
  | some none => form m (algebraMap F B x) y
  | some (some none) => z i * v none - 1
  | some (some (some j)) => z j - z i * y j

theorem natural (T : Twist I F) (m : ℕ) (x : F) (r : ℕ) (i : I) (v : Index I → B)
    (k : Option (Option (Option I))) (f : B →ₐ[F] C) :
    f (relation T m x r i v k) = relation T m x r i (f ∘ v) k := by
  rcases k with _ | (_ | (_ | j)) <;>
    simp only [relation,coordinates,extend,form,Function.comp_apply,map_sub,map_one,
      map_mul,map_pow,map_sum,map_prod,map_natCast,AlgHom.commutes]

def ideal (T : Twist I F) (m : ℕ) (x : F) (r : ℕ) (i : I) : Ideal (Poly I F) :=
  Ideal.span (Set.range (relation T m x r i MvPolynomial.X))

abbrev RingAt (T : Twist I F) (m : ℕ) (x : F) (r : ℕ) (i : I) :=
  Poly I F ⧸ ideal T m x r i

variable {i : I}
def sectionOf (f : RingAt T m x r i →ₐ[F] B) (k : Index I) : B :=
  f (Ideal.Quotient.mk _ (MvPolynomial.X k))

theorem equations (f : RingAt T m x r i →ₐ[F] B) (k) :
    relation T m x r i (sectionOf f) k = 0 := by
  let j := Ideal.Quotient.mkₐ F (ideal T m x r i)
  have h : j (relation T m x r i MvPolynomial.X k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k,rfl⟩)
  exact (natural _ _ _ _ _ MvPolynomial.X k (f.comp j)).symm.trans
    ((congrArg f h).trans (map_zero _))

theorem ext {f g : RingAt T m x r i →ₐ[F] B} (h : sectionOf f = sectionOf g) : f = g := by
  let j := Ideal.Quotient.mkₐ F (ideal T m x r i)
  have e : f.comp j = g.comp j := MvPolynomial.algHom_ext fun k ↦ congrFun h k
  apply AlgHom.ext
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective F _ z
  exact DFunLike.congr_fun e p

theorem represent (v : Index I → B) (h : ∀ k, relation T m x r i v k = 0) :
    ∃! f : RingAt T m x r i →ₐ[F] B, sectionOf f = v := by
  let a : Poly I F →ₐ[F] B := MvPolynomial.aeval v
  have hk : ideal T m x r i ≤ RingHom.ker a := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [natural]
    have e : a ∘ MvPolynomial.X = v := funext fun k ↦ MvPolynomial.aeval_X v k
    rw [e]
    exact h k
  let f := Ideal.Quotient.liftₐ (ideal T m x r i) a hk
  have e : sectionOf f = v := funext fun k ↦ MvPolynomial.aeval_X v k
  exact ⟨f,e,fun g hg ↦ ext (hg.trans e.symm)⟩

theorem as_point (f : RingAt T m x r i →ₐ[F] B) :
    let y := coordinates (sectionOf f)
    y i = 1 ∧ form m (algebraMap F B x) y = 0 ∧
      ∃ c : Bˣ, T.extend r (algebraMap F B) y = c • y ∧ c⁻¹.val = sectionOf f none := by
  let y := coordinates (sectionOf f)
  let z := T.extend r (algebraMap F B) y
  have he : z i * sectionOf f none = 1 := sub_eq_zero.mp (equations f (some (some none)))
  let c : Bˣ := ⟨z i, sectionOf f none, he, (mul_comm _ _).trans he⟩
  exact ⟨sub_eq_zero.mp (equations f none),equations f (some none),c,
    funext fun j ↦ sub_eq_zero.mp (equations f (some (some (some j)))),rfl⟩

theorem ext_coordinates {f g : RingAt T m x r i →ₐ[F] B}
    (h : coordinates (sectionOf f) = coordinates (sectionOf g)) : f = g := by
  obtain ⟨hf,_,c,hc,he⟩ := as_point f
  obtain ⟨_,_,d,hd,hd'⟩ := as_point g
  rw [← h] at hd
  have hu : c = d := by
    apply Units.ext
    have hh := congrFun (hc.symm.trans hd) i
    simpa only [Pi.smul_apply,Units.smul_def,smul_eq_mul,hf,mul_one] using hh
  apply ext
  funext k
  rcases k with _ | k
  · rw [← he,← hd',hu]
  · obtain ⟨j,rfl⟩ := (Fintype.equivFin I).surjective k
    exact congrFun h j

theorem unramified (ht : T.Transverse r) :
    Algebra.FormallyUnramified F (RingAt T m x r i) := by
  apply Algebra.FormallyUnramified.iff_comp_injective.mpr
  intro B _ _ J hj f g h
  obtain ⟨hf,_,c,hc,_⟩ := as_point f
  obtain ⟨hg,_,c',hc',_⟩ := as_point g
  let y := coordinates (sectionOf f)
  let z := coordinates (sectionOf g)
  have hd (k : I) : (z - y) k ^ 2 = 0 := by
    have hz : z k - y k ∈ J :=
      Ideal.Quotient.eq.mp (DFunLike.congr_fun h.symm
        (Ideal.Quotient.mk _ (MvPolynomial.X (some (Fintype.equivFin I k)))))
    have hh := Ideal.pow_mem_pow hz 2
    rw [hj] at hh
    exact hh
  have hi : (z - y) i = 0 := by
    change z i - y i = 0
    exact sub_eq_zero.mpr (hg.trans hf.symm)
  have h₀ := ht (algebraMap F B) y (z-y) i hf hi hd c c' hc
    (by rw [add_sub_cancel]; exact hc')
  exact ext_coordinates (sub_eq_zero.mp h₀).symm

theorem etale (ht : T.Transverse r) :
    Module.Finite F (RingAt T m x r i) ∧ Algebra.Etale F (RingAt T m x r i) := by
  haveI := unramified (m:=m) (x:=x) (i:=i) ht
  exact etale_of_unramified _

abbrev Point (T : Twist I F) (m : ℕ) (x : F) (r : ℕ) (i : I) :=
  RingAt T m x r i →ₐ[F] F

theorem nonzero (f : Point T m x r i) : coordinates (sectionOf f) ≠ 0 := by
  intro h
  exact one_ne_zero ((as_point f).1.symm.trans (congrFun h i))

theorem fixed (f : Point T m x r i) :
    ∃ c : Fˣ, c • coordinates (sectionOf f) = T.transform r (coordinates (sectionOf f)) := by
  obtain ⟨c,hc,_⟩ := (as_point f).2.2
  exact ⟨c,hc.symm⟩

def project (f : Point T m x r i) : T.geometric m x r :=
  ⟨Projectivization.mk F _ (nonzero f), by
    obtain ⟨c,hc⟩ := fixed f
    have ht : T.transform r (coordinates (sectionOf f)) ≠ 0 := by
      rw [← hc,Units.smul_def]
      exact smul_ne_zero c.ne_zero (nonzero f)
    exact ⟨_,nonzero f,ht,sub_eq_zero.mp (as_point f).2.1,rfl,
      (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr ⟨c,hc⟩⟩⟩

theorem injective : Function.Injective (project (T:=T) (m:=m) (x:=x) (r:=r) (i:=i)) := by
  intro f g h
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ (nonzero f) (nonzero g)).mp
    (congrArg Subtype.val h)
  have he := congrFun hc i
  rw [Pi.smul_apply,smul_eq_mul,(as_point g).1,(as_point f).1,mul_one] at he
  rw [he,one_smul] at hc
  exact ext_coordinates hc.symm

theorem realize {y : I → B} (hi : y i = 1)
    (h : form m (algebraMap F B x) y = 0) {c : Bˣ}
    (hc : T.extend r (algebraMap F B) y = c • y) :
    ∃! f : RingAt T m x r i →ₐ[F] B, coordinates (sectionOf f) = y := by
  let v : Index I → B := fun k ↦ match k with
    | none => c⁻¹.val
    | some j => y ((Fintype.equivFin I).symm j)
  have e : coordinates v = y := by
    funext j
    exact congrArg y ((Fintype.equivFin I).symm_apply_apply j)
  have he (k) : relation T m x r i v k = 0 := by
    simp only [relation,e,hc]
    rcases k with _ | (_ | (_ | j))
    · exact sub_eq_zero.mpr hi
    · exact h
    · change c.val * y i * c.inv - 1 = 0
      rw [hi,mul_one,c.val_inv,sub_self]
    · change c.val * y j - c.val * y i * y j = 0
      rw [hi,mul_one,sub_self]
  obtain ⟨f,hf,_⟩ := represent v he
  have hu := (congrArg coordinates hf).trans e
  exact ⟨f,hu,fun g hg ↦ ext_coordinates (hg.trans hu.symm)⟩

theorem scale_form (hm : Fintype.card I = m) (b : F) (y : I → F) :
    form m x (b • y) = b^m * form m x y := by
  simp only [form, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ, hm, mul_sub]
  ring

theorem on_chart (hm : Fintype.card I = m) (y : I → F) (hi : y i ≠ 0)
    (h : form m x y = 0) (c : Fˣ) (hc : c • y = T.transform r y) :
    ∃ f : Point T m x r i, coordinates (sectionOf f) = (y i)⁻¹ • y := by
  let a := (Units.mk0 (y i) hi)⁻¹
  let z := a.val • y
  have hz : z i = 1 := inv_mul_cancel₀ hi
  have he : form m x z = 0 := by unfold z; rw [scale_form hm,h,mul_zero]
  have hp : T.extend r (algebraMap F F) z = (a^r * c * a⁻¹) • z := by
    have hf : T.extend r (algebraMap F F) y = c • y := hc.symm
    change T.extend r _ (a.val • y) = _ • (a • y)
    rw [T.homogeneous r, hf, ← MulAction.mul_smul (a^r * c * a⁻¹) a,inv_mul_cancel_right]
    exact (MulAction.mul_smul (a^r) c y).symm
  exact (realize (x:=x) hz he hp).exists

abbrev Atlas (T : Twist I F) (m : ℕ) (x : F) (r : ℕ) :=
  Σ i : I, Point T m x r i

def image (a : Atlas T m x r) := project a.2

theorem covers (hm : Fintype.card I = m) :
    Function.Surjective (image (T:=T) (m:=m) (x:=x) (r:=r)) := by
  rintro ⟨z,y,hy,ht,hf,rfl,h⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ ht hy).mp h
  obtain ⟨f,he⟩ := on_chart (i:=i) (x:=x) hm y hi (sub_eq_zero.mpr hf) c hc
  exact ⟨⟨i,f⟩,Subtype.ext ((Projectivization.mk_eq_mk_iff' F _ _ (nonzero f) hy).mpr
    ⟨_,he.symm⟩)⟩

def lineOf (a : Atlas T m x r) : Projectivization F (I → F) :=
  Projectivization.mk F _ (nonzero a.2)

abbrev Points (T : Twist I F) (m : ℕ) (x : F) (r : ℕ) :=
  Quotient (Setoid.ker (lineOf (T:=T) (m:=m) (x:=x) (r:=r)))

theorem overlap (a b : Atlas T m x r) :
    lineOf a = lineOf b ↔ ∃ c : Fˣ, c • coordinates (sectionOf b.2) =
      coordinates (sectionOf a.2) :=
  Projectivization.mk_eq_mk_iff _ _ _ _ _

def compare (hm : Fintype.card I = m) :
    Points T m x r ≃ T.geometric m x r :=
  (Quotient.congr (Equiv.refl _) (fun _ _ ↦
    ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩)).trans
      (Setoid.quotientKerEquivOfSurjective _ (covers hm))

theorem finite (ht : T.Transverse r) : Finite (Points T m x r) := by
  haveI : ∀ i : I, Finite (Point T m x r i) := fun i ↦ by
    haveI := (etale (x:=x) (m:=m) (i:=i) ht).1
    exact Finite.algHom _ _ _
  unfold Points
  infer_instance

end FixedChart
end Twist
end BUFM.PositiveBG.Hypersurface
end

noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe u v w b t
set_option maxHeartbeats 1220000
set_option synthInstance.maxHeartbeats 148000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {m q : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}

namespace Geometric
open Twist.FixedChart
/-- Trace on a proper smooth hypersurface with finite étale fixed locus.
The hypothesis on the charts is scheme-theoretic, with the stored coordinate rings. -/
structure EtaleTrace (m q : ℕ) (x : F) (w : G → Twist I F)
    (R : Matrix V V E) (a : G → Matrix V V E) where
  spaces : Pullbacks (m-2) q R a
  fixed : IsAlgClosed F → Fintype.card I = m → Nonsingular I m x →
    ∀ (l : List (Option G)) (T : Twist I F) (r : ℕ), 0 < r →
      T.Homogeneous r → T.Everywhere → T.Preserves m x r →
      (∀ {B : Type t} [CommRing B] (φ : F →+* B) (y : I → B),
        applyWord w q φ y l = T.extend r φ y) →
      (∀ i : I, Module.Finite F (RingAt T m x r i) ∧ Algebra.Etale F (RingAt T m x r i)) →
      Finite (Points T m x r) → (Nat.card (Points T m x r) : E) = spaces.alternating l

omit [DecidableEq V] in
theorem EtaleTrace.intersection [IsAlgClosed F] (hm : Fintype.card I = m)
    (h : Nonempty (EtaleTrace m q x w R a)) : Nonempty (Intersection m q x w R a) := by
  obtain ⟨L⟩ := h
  refine ⟨⟨L.spaces,?_⟩⟩
  intro hn l T r outer hp he _
  rw [← Nat.card_congr (Twist.FixedChart.compare (T:=T) (x:=x) (r:=r) hm)]
  exact L.fixed inferInstance hm hn l T r hp.positive hp.homogeneous hp.everywhere hp.preserves
    he (fun _ ↦ Twist.FixedChart.etale hp.transverse) (Twist.FixedChart.finite hp.transverse)

end Geometric
end BUFM.PositiveBG.Hypersurface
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

open Hypersurface
attribute [local instance] Middle.fullResidue

def FermatFibre.etaleIntersection (F : FermatFibre O Q p) (g : GK L)
    {v : Place N} (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  exact Nonempty (Geometric.EtaleTrace D.m (Primes.norm v)
    (0 : AlgebraicClosure (residueAt v))
    (Hypersurface.diagonal (m:=D.m) (I:=Slots (labels D e)))
    ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (F.A.action g))
    (fun z ↦ (Int.castRingHom ℚ_[p]).mapMatrix
      (O.a (matchRoots (PositiveBG.Orientation.tag_primitive hz hv) (anchor_primitive hz) ∘ z))))

def FermatFibre.etaleFermat (F : FermatFibre O Q p) : Prop :=
  ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m,
    F.etaleIntersection (Q.emb z.φ⁻¹) hv

omit [NumberField L] in
theorem FermatFibre.etaleFermat.apply {A : FermatFibre O Q p}
    (h : A.etaleFermat) : A.atFermat := by
  intro z hp hm
  haveI := res_max z.v
  exact Geometric.EtaleTrace.intersection (Operators.OddTable.ready D e).slots (h z hp hm)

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

open Hypersurface
namespace IntegralStalk
open RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue
variable {X : Betti A e hz}
variable (T : IntegralStalk X δ p) {β t : K} {v : Place K} (J : Path δ pr Q')

def etaleMoving (hb : IsPrimitiveRoot β D.m) (r : ReductionAt v t D.m) (g : GK K) :
    Prop := by
  haveI := res_max v
  exact Nonempty (Geometric.EtaleTrace D.m (Primes.norm v) r.geometric
    (fun z : Diagonal.symmetry (labels D e) _ ↦ Hypersurface.diagonal z.val)
    (T.matrixAt (J.inside g)) (fun z ↦ symAt X p (PositiveBG.Orientation.tag_primitive hb r.good) z.val))

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in
theorem etaleMoving.apply (hb : IsPrimitiveRoot β D.m) (r : ReductionAt v t D.m)
    (g : GK K) (h : T.etaleMoving J hb r g) : T.intersectionMoving J hb r g := by
  haveI := res_max v
  exact Geometric.EtaleTrace.intersection (Operators.OddTable.ready D e).slots h

end IntegralStalk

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

attribute [local instance] Sheaf.atPrimeField Sheaf.residueField

namespace PrimeAction
variable (T : PrimeAction G p) (Z : LinePaths π m)

def etaleTrace (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          Nonempty (Hypersurface.Geometric.EtaleTrace m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) (T.rational (Z.path Y x hx z.φ⁻¹))
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))

theorem etaleTrace.apply {hω : IsPrimitiveRoot ω m}
    (h : T.etaleTrace Z hω) : T.smoothTrace Z hω := by
  intro L _ _ _ Y hL x hx z hp a
  exact Hypersurface.Geometric.EtaleTrace.intersection (Fintype.card_fin m)
    (h Y hL x hx z hp a)

end PrimeAction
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

namespace IntegralStalk
variable {X : Betti A e hz}
def etaleSections (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      ∀ z : Frobenius K, z.v ∉ atPrime K p →
        ∀ r : ReductionAt z.v (algebraMap H K t) D.m, T.etaleMoving J ht' r z.φ⁻¹

omit [NumberField N] in
theorem etaleSections.apply {P : LinePaths pr D.m}
    {T : IntegralStalk X (quadraticSign Q d) p}
    (h : T.etaleSections hn P) : T.smoothSections hn P := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w W hr hk hs t ht
  simp only
  intro z hp a
  exact etaleMoving.apply _ _ _ _ _ (h w W hr hk hs t ht z hp a)

end IntegralStalk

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
inductive EvenEtale (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K) (U : Circles Y.betti (s₀.line K m).pr)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hd : Circles.NodalPresentation (Y.ranked hω) U)
    (s : Circles.full_prime_images hω (Y.ranked hω) (Fintype.card ι) U)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ T : EvenCovariant (s₀.line K m) U p,
          let X := T.full.system ((hd.deck hω ho).geometric ho)
          (((hd.deck hω ho).geometric ho).prime X).integral.action.etaleTrace (s₀.line K m).sections hω ∧
          (((hd.deck hω ho).geometric ho).prime X).integral.action.completedComparison P M (s₀.line K m).sections hω (Fintype.card ι))

theorem EvenEtale.restrict (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    EvenEtale P s₀ M m K ι ht dim ho he →
    EvenProjective P s₀ M m K ι ht dim ho he := by
  rintro ⟨Y,U,hω,hd,h,H⟩
  refine .sheaves Y U hω hd h ?_
  intro p fp hp hm
  obtain ⟨Z,ht₁,ht₂⟩ := H p hp hm
  exact ⟨Z,PrimeAction.etaleTrace.apply _ _ ht₁,ht₂⟩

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
def EvenFixedCharts (s₀ : AllPoints.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenEtale Q.family.inertiaSystem s₀ M m K ι ht dim ho he

theorem EvenFixedCharts.restrict {s₀ : AllPoints.{u}} {M : Rational.Models}
    (e : EvenFixedCharts s₀ M) :
    EvenFromProjectiveBetti s₀ M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenEtale.restrict _ _ _ _ _ _ _ _ _ _ hQ.2⟩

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
inductive OddEtale (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (R : RootLoops (s₀.line L D.m).pr D.m) (Y : OnProjective e N) (hb : (Y.ops hz).boundaryInvariants)
    (hp : (Y.ops hz).LocalVariation)
    (hi : oneBasedCircuit Q d (s₀.line L D.m) R)
    (atTwo : ∃ F : OddCovariant (s₀.line L D.m) R (Y.ops hz) Q 2, F.full.fermatFibre.etaleFermat ∧
      let X := F.full.covers.levels
      ((hp.turn.comparison X).compared hr hn d).stalk.etaleSections hn (s₀.line L D.m).sections)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ F : OddCovariant (s₀.line L D.m) R (Y.ops hz) Q ℓ, F.full.fermatFibre.etaleFermat ∧
          let T := F.full.covers.levels
          ((hp.turn.comparison T).compared hr hn d).stalk.etaleSections hn (s₀.line L D.m).sections ∧
          ((hp.turn.comparison T).compared hr hn d).stalk.oneBundle R₀ H₀ h₀ P₀ hn (s₀.line L D.m).sections D₀)

theorem OddEtale.restrict (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddEtale R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
      OddProjective R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro ⟨R,Y,hb,hp,hi,h₂,H⟩
  refine .sheaves R Y hb hp hi ?_ ?_
  · obtain ⟨F,hf,hs⟩ := h₂
    exact ⟨F,FermatFibre.etaleFermat.apply hf,IntegralStalk.etaleSections.apply hs⟩
  · obtain ⟨C,hC,b,h₀⟩ := H
    refine ⟨C,hC,b,?_⟩
    dsimp only
    intro ℓ fp hℓ hdim hsplit
    obtain ⟨F,hf,hs,hw⟩ := h₀ ℓ hℓ hdim hsplit
    exact ⟨F,FermatFibre.etaleFermat.apply hf,IntegralStalk.etaleSections.apply hs,hw⟩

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
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
def OddFixedCharts (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddEtale F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e

theorem OddFixedCharts.specialize {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFixedCharts T H) : OddFromProjectiveBetti T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddEtale.restrict _ _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)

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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.theorems.fields Λ.flags W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.theorems.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.theorems.fields Λ.flags W).core.oneDefiniteSpectrum)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFixedCharts (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.theorems.fields Λ.flags W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenFixedCharts.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_etale_fixed_points : Boston.Inertial.{u,u} :=
  torsion_from_independent_symbols d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e.restrict M

theorem away_from_etale_fixed_points : Boston.FiniteImage.{u,u} :=
  away_from_independent_symbols d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e.restrict M

theorem statements_from_etale_fixed_points : Boston.FullResults.{u} :=
  statements_from_independent_symbols d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e.restrict M

theorem witt_from_etale_fixed_points : Deformation.FullWittCorollary.{u} :=
  witt_from_independent_symbols d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e.restrict M

end BUFM.PositiveBG

end


end
