import CoreBatch16169
import Packed743.B0061
import CoreBatch10782
import CoreBatch10469
import CoreBatch00487


-- ShiftOperators
section


/-! # Conjugate the local center and its nilpotent in the same basis -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
set_option maxHeartbeats 4200000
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


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



open LocalWD.Infinity LocalWD.Infinity.Modulus


namespace TermBasis
variable {Z₀ : Published.CuspidalModel.Centers Y A K'}
variable (R : TermBasis Z₀ y)
variable (b : Z₀.positions) (x : Z₀.space)

omit [IsGalois K K'] in
theorem move_nil : (R.M b).val *ᵥ ((plain Z₀ b y).N *ᵥ x b) =
    (Z₀.parameter b y).N *ᵥ R.changeBasis x b :=
  forward_conjugation _ (R.nil b) _

omit [IsGalois K K'] in
theorem move_inertia (i : inertia (reference y).w) :
    (R.M b).val *ᵥ (((plain Z₀ b y).r (LocalWeil.incl (reference y) i)).val *ᵥ x b) =
    ((Z₀.parameter b y).r (LocalWeil.incl (reference y) i)).val *ᵥ R.changeBasis x b := by
  have h := R.weil b (LocalWeil.incl (reference y) i)
  rw [exponentAt_inertia,zpow_zero,Units.val_one,one_smul] at h
  exact forward_conjugation _ h _

omit [IsGalois K K'] in
theorem move_frobenius :
    (R.M b).val *ᵥ (((weightAt Z₀ b y).val •
      ((plain Z₀ b y).r (LocalWeil.frob (reference y))⁻¹).val) *ᵥ x b) =
    ((Z₀.parameter b y).r (LocalWeil.frob (reference y))⁻¹).val *ᵥ R.changeBasis x b := by
  have h := R.weil b (LocalWeil.frob (reference y))⁻¹
  rw [exponentAt_geometric,zpow_one] at h
  exact forward_conjugation _ h _
end TermBasis

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- InertCenterParameters
section



/-! # The inert norm parameter without chosen globally twisted representatives -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
set_option maxHeartbeats 4200000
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


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



open LocalWD.Infinity LocalWD.Infinity.Modulus


/-- In the standard coordinates the unramified quadratic restriction has
Frobenius equal to the twisted square. The right hand side uses the
untranslated cuspidal centers and the real powers of the residue norm. -/
structure CenterFrame {X : LocalWD.Catalogue.{u}} (y : Place K')
    (L : DiscreteFamily X K') (t : Twisted.Diag n) where
  e : (Twisted.Slots n → ℂ) ≃ₗ[ℂ] L.space
  nil : ∀ x b, ((L.dataAt b.1).localAt y).N *ᵥ e x b = 0
  inertia : ∀ σ x b, (((L.dataAt b.1).localAt y).r
    (LocalWeil.incl (reference y) σ)).val *ᵥ e x b = e x b
  frobenius : ∀ x b, e (Twisted.square t *ᵥ x) b =
    ((LocalWD.normPower y (shift (L.block b.1).b b.2)).val •
      ((L.dataAt b.1).raw y).val) *ᵥ e x b

variable {L : DiscreteFamily Y.packets.spectrum.catalogue K'}
    (A : Published.CuspidalModel.Family Y.factors) (l : LocalClassification Y)
    (m : SatakeChoice.Independence Y.system) (E₀ : ArtinInputs.{u})

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem CenterFrame.transport {t : Twisted.Diag n} (h : CenterFrame y L t) :
    Nonempty (NormFrame y (shiftedTerms (actualCenters A l m E₀ L)) t) := by
  let Z₀ := actualCenters A l m E₀ L
  obtain ⟨R⟩ := term_bases Z₀ l y
  refine ⟨h.e.trans R.changeBasis,?_,?_,?_⟩
  · intro x b
    change (Z₀.parameter b y).N *ᵥ R.changeBasis (h.e x) b = 0
    rw [← R.move_nil]
    change (R.M b).val *ᵥ (((L.dataAt b.1).localAt y).N *ᵥ h.e x b) = _
    rw [h.nil,mulVec_zero]
  · intro i x b
    change ((Z₀.parameter b y).r (LocalWeil.incl (reference y) i)).val *ᵥ
      R.changeBasis (h.e x) b = _
    rw [← R.move_inertia]
    change (R.M b).val *ᵥ ((((L.dataAt b.1).localAt y).r
      (LocalWeil.incl (reference y) i)).val *ᵥ h.e x b) = _
    rw [h.inertia]
    rfl
  intro x b
  change (R.M b).val *ᵥ h.e (Twisted.square t *ᵥ x) b = _
  rw [h.frobenius]
  exact R.move_frobenius b (h.e x)

def oneInertList (L : DiscreteFamily X K') (Ξ : InertDecompositions Q)
    (d : localSource Q) : Prop :=
  ∀ (y : Place K') (hs : ¬ Completions.SplitAt J (Reduction.below K y)),
    let v := Reduction.below K y
    HasFixed ((d.parts v).r.comp (Q.B.K v).subtype) →
    ∃ t : Twisted.Diag n,
      ((Ξ.chart v hs).A.principal (Twisted.component t)).Constituent (d.parts v).r ∧
        Nonempty (CenterFrame y L t)

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem read_inert_list (h : oneInertList L Ξ d) :
    sphericalRows Ξ d (actualCenters A l m E₀ L) := by
  intro y hs _ hf
  obtain ⟨t,ht,⟨H⟩⟩ := h y hs hf
  exact ⟨t,ht,H.transport A l m E₀⟩

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- SplitCenterParameters
section




/-! # Local parameters at split primes from unshifted cuspidal centers -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
set_option maxHeartbeats 4200000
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


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



open LocalWD.Infinity LocalWD.Infinity.Modulus


variable {L : DiscreteFamily Y.packets.spectrum.catalogue K'}
    (A : Published.CuspidalModel.Family Y.factors) (l : LocalClassification Y)
    (m : SatakeChoice.Independence Y.system) (E₀ : ArtinInputs.{u})

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem split_from_blocks (h : LocalBlockSum y L D) : (actualCenters A l m E₀ L).sumAt y D := by
  let Z₀ := actualCenters A l m E₀ L
  obtain ⟨R⟩ := term_bases Z₀ l y
  refine ⟨h.iso.trans R.changeBasis,?_,?_⟩
  · intro x b
    change (R.M b).val *ᵥ (h.iso (D.N *ᵥ x) b) = _
    rw [h.nil]
    exact R.move_nil b (h.iso x)
  intro g x b
  let e := h.iso.trans R.changeBasis
  apply on_weil_elements D.r (Z₀.parameter b y).r (fun u ↦ e u b) _ _ g x
  · intro i u
    change (R.M b).val *ᵥ h.iso ((D.r (LocalWeil.incl (reference y) i)).val *ᵥ u) b = _
    rw [h.inertial]
    exact R.move_inertia b (h.iso u) i
  · intro u
    change (R.M b).val *ᵥ h.iso ((D.r (LocalWeil.frob (reference y))⁻¹).val *ᵥ u) b = _
    rw [h.frobenius]
    exact R.move_frobenius b (h.iso u)

def oneSplitList (L : DiscreteFamily Y.packets.spectrum.catalogue K')
    (E : Arithmetic.{u}) (hQ : usualCharts Q) (d : localSource Q) : Prop :=
  ∀ (v : Place K) (hs : Completions.SplitAt J v),
    Nonempty (LocalBlockSum (selectedPrime J v) L
      (SplitPair.pull E hs (sourceParameter Y.correspondence hQ hs (d.parts v)) _
        (above_selected J v)))

theorem read_split_list (h : oneSplitList (Y:=Y) L E hQ d) :
    splitRows Y (actualCenters A l m E₀ L) E hQ d :=
  fun v hs ↦ split_from_blocks A l m E₀ (h v hs).some

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- OneSideDescent
section


/-! # Conjugate duality recovers the other Euler factor in descent -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
set_option maxHeartbeats 4200000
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


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



/-- Compare only at the chosen member of each split pair.
At an inert place the same norm test is used. -/
def chosenComparison (Ξ : InertDecompositions Q) (E : Arithmetic.{u})
    (T : LocalSupport.Bijections R₂) (hQ : usualCharts Q)
    (d : localSource Q) (π : (X.cusps K' n).Rep) : Prop :=
  ∀ᶠ v : Place K in cofinite,
    if hs : Completions.SplitAt J v then
      let z := selectedPrime J v
      let G := pull E hs (sourceParameter T hQ hs (d.parts v)) z (above_selected J v)
      (((X.cusps K' n).finitePart π).raw z).val.charpoly =
        (G.r (LocalWeil.frob (reference z))⁻¹).val.charpoly
    else ∀ y : Place K', Reduction.below K y = v →
      normTest Ξ v (d.parts v) (((X.cusps K' n).finitePart π).raw y).val.charpoly

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem opposite_factor {Z₀ : LocalWD.Cusps K' n}
    (z : Z₀.Spherical) {π : Z₀.Rep} (hc : Z₀.move c π = Z₀.dual π) :
    ∀ᶠ y : Place K' in cofinite, ∀ w : Place K', y = Conjugation.moved c.toRingEquiv w →
      ((Z₀.finitePart π).raw y).val.charpoly = ((Z₀.finitePart π).raw w)⁻¹.val.charpoly := by
  have h := good_family (Z₀.finitePart π)
  have hu := eventually_cofinite.mp (h.and (eventually_moved c h))
  filter_upwards [(hu.image (Conjugation.moved c.toRingEquiv)).compl_mem_cofinite] with y hy
  intro w hw
  subst y
  have hh : ((Z₀.finitePart π).localAt w).unramified ∧
      ((Z₀.finitePart π).localAt (Conjugation.moved c.toRingEquiv w)).unramified :=
    of_not_not fun hn ↦ hy ⟨w,hn,rfl⟩
  rw [← z.transport π c w hh.2,hc,z.dual π w hh.1]

theorem chosenComparison.both (f : Eligible J)
    (z : (X.cusps K' n).Spherical) (hc : ActsAsConjugation c)
    (hp : (X.cusps K' n).move c π = (X.cusps K' n).dual π)
    (h : chosenComparison Ξ E T hQ d π) :
    normComparison Ξ E T hQ d ({⟨n,π⟩} : Multiset (X.Term K')) := by
  have h' := (eventually_cofinite.mpr (above_finite (L:=K') (eventually_cofinite.mp h)))
  filter_upwards [h',opposite_factor z hp] with y hy ho
  dsimp only
  rw [euler,Multiset.map_singleton,Multiset.prod_singleton]
  by_cases hs : Completions.SplitAt J (Reduction.below K y)
  · rw [dif_pos hs] at hy ⊢
    by_cases ey : y = selectedPrime J (Reduction.below K y)
    · rw [if_pos ey]
      exact (congrArg (fun w ↦ (((X.cusps K' n).finitePart π).raw w).val.charpoly) ey).trans hy
    rw [if_neg ey]
    exact (ho _ (exchanged_primes f hc (above_selected J _) rfl ey)).trans
      (TracePairing.inverse_characteristic hy)
  rw [dif_neg hs] at hy ⊢
  exact hy y rfl

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- OneSideSpectrum
section



/-! # Local transfer on one complete family of unitary representations -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
set_option maxHeartbeats 4200000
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


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



def chosenDescent (P : RationalChart Q) (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  let X := Y.packets.spectrum.catalogue
  ∀ {S : Set (Place K)} {ℓ : ℕ}, Admissible J S ℓ →
  ∀ U : Subgroup (∀ v, Q.B.K v), ProductLevel S ℓ U →
  ∀ π : (X.cusps K' n).Rep, CM J → (X.cusps K' n).zero π →
  (∀ s, ActsAsConjugation s → ConjugateDual A π s) →
  (∀ y : Place K', Reduction.below K y ∉ S → ((X.cusps K' n).finitePart π |>.localAt y).unramified) →
  ∃ W : FiniteVector Q, ∃ hw : ClassicalAt P W,
    let d := localData P W hw
    (∀ v ∉ S, HasFixed ((d.parts v).r.comp (Q.B.K v).subtype)) ∧
    chosenComparison (X:=X) Ξ E Y.correspondence hQ d π



theorem chosenDescent.restore (f : Eligible J) (l : LocalClassification Y)
    (m : SatakeChoice.Independence Y.system)
    (h : chosenDescent P Y A Ξ E hQ) : classicalDescent P Y A Ξ E hQ := by
  intro S ℓ hS U hU π hcm hw hπ hp
  obtain ⟨W,hW,hf,hg⟩ := h hS U hU π hcm hw hπ hp
  obtain ⟨c,hc⟩ := cm_involution f.real f.imaginary f.quadratic
  exact ⟨W,hW,hf,hg.both f ((A.euler_laws l.compatible m).traces.spherical K' n)
    hc ((A.labels l.compatible m π c).mp (hπ c hc))⟩

def fromOneSide (P : RationalChart Q) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∃ D : Elementary Q,
    strongTransfer P Y A D.haar.count.original E hQ ∧
    chosenDescent P Y A D.haar.count.original E hQ


theorem fromOneSide.recover (f : Eligible J) (l : LocalClassification Y)
    (m : SatakeChoice.Independence Y.system)
    (h : fromOneSide P Y A E hQ) : withWalls P Y A E hQ := by
  obtain ⟨D,hf,hd⟩ := h
  exact ⟨D,hf.forward f l m,hd.restore f l m⟩

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- OneProjectionRank
section



/-! # One side of each split prime suffices for forward transfer and descent -/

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


def oneProjection (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), FiniteVector.fromOneSide
        (FiniteVector.standardRational (n:=n) B b.some.valid (Definite.plain b.some.real)) Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)


theorem oneProjection.rootData {B : Definite.BorelTheorem E} (l : LocalClassification Y) (m : SatakeChoice.Independence Y.system)
    (h : oneProjection Y A B) :
    onRootData Y A B := by
  intro K K' _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact (h J f n hn b).recover f l m

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- CenterSpectrum
section




/-! # Build the automorphic transfer list from unshifted centers -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
set_option maxHeartbeats 4200000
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


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



open LocalWD.Infinity LocalWD.Infinity.Modulus


def discreteTransfer (P : RationalChart Q) (Y : Published.CuspidalData.{u})
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∀ W : FiniteVector Q, ∀ hw : ClassicalAt P W,
    let d := localData P W hw
    ∃ L : DiscreteFamily Y.packets.spectrum.catalogue K', L.matchesWeight d.a ∧
      oneSplitList (Y:=Y) L E hQ d ∧ oneInertList L Ξ d

theorem discreteTransfer.read (A : Published.CuspidalModel.Family Y.factors)
    (l : LocalClassification Y) (m : SatakeChoice.Independence Y.system) (E₀ : ArtinInputs.{u})
    (h : discreteTransfer P Y Ξ E hQ) : strongTransfer P Y A Ξ E hQ := by
  intro W hw
  obtain ⟨L,ha,hs,hi⟩ := h W hw
  exact ⟨actualCenters A l m E₀ L,center_weights A l m E₀ L ha,
    read_split_list A l m E₀ hs,read_inert_list A l m E₀ hi⟩

def fromBlocks (P : RationalChart Q) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∃ D : Elementary Q,
    discreteTransfer P Y D.haar.count.original E hQ ∧
    chosenDescent P Y A D.haar.count.original E hQ

theorem fromBlocks.read (l : LocalClassification Y)
    (m : SatakeChoice.Independence Y.system) (E₀ : ArtinInputs.{u})
    (h : fromBlocks P Y A E hQ) : fromOneSide P Y A E hQ := by
  obtain ⟨D,hf,hd⟩ := h
  exact ⟨D,hf.read A l m E₀,hd⟩

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- BlockProjections
section



/-! # The isobaric sums at the fixed integral charts -/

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


def blockProjection (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), FiniteVector.fromBlocks
        (FiniteVector.standardRational (n:=n) B b.some.valid (Definite.plain b.some.real)) Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)


theorem blockProjection.selected {B : Definite.BorelTheorem E} (l : LocalClassification Y) (m : SatakeChoice.Independence Y.system)
    (E₀ : ArtinInputs.{u}) (h : blockProjection Y A B) :
    oneProjection Y A B := by
  intro K K' _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact (h J f n hn b).read l m E₀

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- SeriesTransfer
section



/-! # The local induction inputs after proving transitivity -/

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


open CuspidalData

def CuspEmbedding.{a} : Prop :=
  ∀ {N : Type a} [Field N] [NumberField N] (v : Place N), LocalSpace.cuspidalEmbedding v

theorem CuspEmbedding.ordinary (H : CuspEmbedding.{u}) : UnshiftedInduction.{u} :=
  fun v ↦ ⟨H v, LocalSpace.smooth_transitivity v⟩

open CuspidalData PlaceRing.DirectArtin in
def SeriesTransfer (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (IsomorphicFields Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∃ B : CuspEmbedding.{u},
      ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.FixedParabolicClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y B.ordinary)).models v)) ∧
    ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), onRootData Y A H


theorem SeriesTransfer.structural {A : Family W.factors} (h : SeriesTransfer W A) :
    StructuralTransfer W A := by
  obtain ⟨⟨ha,hb,hc,B,hB⟩,hd⟩ := h
  exact ⟨⟨ha,hb,hc,B.ordinary,hB⟩,hd⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- InductionTransfer
section



/-! # No parabolic induction premise in the local transfer hypotheses -/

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


open CuspidalData

theorem actualEmbedding : CuspEmbedding.{u} :=
  fun v ↦ LocalSpace.maximal_cuspidal v

theorem actualInduction : UnshiftedInduction.{u} := actualEmbedding.ordinary

open CuspidalData PlaceRing.DirectArtin in
def InductionTransfer (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (IsomorphicFields Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.FixedParabolicClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y actualInduction)).models v)) ∧
    ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E), onRootData Y A H


theorem InductionTransfer.series {A : Family W.factors} (h : InductionTransfer W A) :
    SeriesTransfer W A := by
  obtain ⟨⟨ha,hb,hc,hB⟩,hd⟩ := h
  exact ⟨⟨ha,hb,hc,actualEmbedding,hB⟩,hd⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- SelectedTransfer
section




/-! # Apply the local classification before using the two global transfer theorems -/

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


open CuspidalData


open CuspidalData PlaceRing.DirectArtin in
def SelectedTransfer (E₀ : Arithmetic.{u}) (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (IsomorphicFields Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.FixedParabolicClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y actualInduction)).models v)) ∧
    oneProjection Y A (Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₀))



variable {E₁ : Arithmetic.{u}}

theorem SelectedTransfer.classification {A : Family W.factors} (h : SelectedTransfer E₁ W A)
    (E : ArtinInputs.{u}) (ht : respectsIsomorphisms W.correspondence)
    (hχ : LocalCharacter.Compatible W.correspondence) : LocalClassification W := by
  obtain ⟨⟨hj,hc⟩,hG,hD,hB⟩ := h.1
  refine CompleteClassification.classify ⟨closeFieldsLaw.completed (hc.level E) hj,
    LocalLanglands.SmoothDual.comparison W.correspondence ht hG hD,actualInduction,?_⟩
  intro N _ _ v
  exact ⟨(hB v).some,LocalCharacter.inverse_formula (T:=W.correspondence)
    hχ (CuspidalData.inductionFromParameters W actualInduction) v⟩

theorem SelectedTransfer.induction {A : Family W.factors} (h : SelectedTransfer E₁ W A)
    (E : ArtinInputs.{u}) (ht : respectsIsomorphisms W.correspondence)
    (hχ : LocalCharacter.Compatible W.correspondence) (m : HeckeIndependence A) :
    InductionTransfer W A := by
  have l := h.classification E ht hχ
  have hI : SatakeChoice.Independence W.system := m.traces l
  exact ⟨h.1,fun E₀ H ↦ oneProjection.rootData (B:=H) l hI h.2⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- BlockTransfer
section



/-! # Specialize to the chosen discrete family on the standard definite groups -/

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


open CuspidalData


open CuspidalData PlaceRing.DirectArtin in
def BlockTransfer (E₀ : Arithmetic.{u}) (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (IsomorphicFields Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.FixedParabolicClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y actualInduction)).models v)) ∧
    blockProjection Y A (Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₀))


variable {E₁ : Arithmetic.{u}}

theorem BlockTransfer.selected {A : Family W.factors} (h : BlockTransfer E₁ W A)
    (E : ArtinInputs.{u}) (ht : respectsIsomorphisms W.correspondence)
    (hχ : LocalCharacter.Compatible W.correspondence) (m : HeckeIndependence A) :
    SelectedTransfer E₁ W A := by
  have hc : CompleteClassification W := by
    obtain ⟨⟨hj,hl⟩,hG,hD,hB⟩ := h.1
    refine ⟨closeFieldsLaw.completed (hl.level E) hj,
      LocalLanglands.SmoothDual.comparison W.correspondence ht hG hD,actualInduction,?_⟩
    intro N _ _ v
    exact ⟨(hB v).some,LocalCharacter.inverse_formula (T:=W.correspondence)
      hχ (CuspidalData.inductionFromParameters W actualInduction) v⟩
  exact ⟨h.1,blockProjection.selected (B:=Definite.ReferenceClassNumber.borel
    (Definite.Adelic.class_numbers E₁)) hc.classify (m.traces hc.classify) E h.2⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- MatchedBlockRoots
section



/-! # The polynomial criterion for the full translated block action -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
set_option maxHeartbeats 4200000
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


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



open LocalWD.Infinity LocalWD.Infinity.Modulus


namespace RootOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Type u} [Fintype B] {d : B → ℕ}

def regroup (e : (Σ b, Fin (d b)) ≃ ι) :
    (ι → ℂ) ≃ₗ[ℂ] ((b : B) → Fin (d b) → ℂ) where
  toFun x b j := x (e ⟨b,j⟩)
  invFun f i := f (e.symm i).1 (e.symm i).2
  left_inv x := by
    ext i
    change x (e (e.symm i)) = x i
    rw [Equiv.apply_symm_apply]
  right_inv f := by
    ext b j
    change f (e.symm (e ⟨b,j⟩)).1 (e.symm (e ⟨b,j⟩)).2 = f b j
    exact congrArg (fun w : Σ b, Fin (d b) ↦ f w.1 w.2) (e.symm_apply_apply ⟨b,j⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def degree (c : B → ℂ) (a : (b : B) → Fin (d b) → ℂ)
    (z : Σ b, Fin (d b)) := c z.1 * a z.1 z.2

theorem scaled {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (U : GL (Fin r) ℂ)
    (a : Fin r → ℂ) (h : M = U.val * diagonal a * U.inv) (c : ℂ) :
    c • M = U.val * diagonal (c • a) * U.inv := by
  rw [h,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

theorem list_roots (M : Isobaric.Blocks d ℂ) (c : B → ℂ)
    (U : (b : B) → GL (Fin (d b)) ℂ) (a : (b : B) → Fin (d b) → ℂ)
    (h : ∀ b, M b = (U b).val * diagonal (a b) * (U b).inv) :
    (∏ b : B, (c b • M b).charpoly) =
      ∏ z : Σ b, Fin (d b), (Polynomial.X - Polynomial.C (degree c a z)) := by
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro b _
  rw [scaled (U b) (a b) (h b),Discriminant.poly_conj,LocalBasis.diagonal_poly]
  rfl

theorem read_polynomial (M : Isobaric.Blocks d ℂ) (c : B → ℂ) (a : ι → ℂ)
    (hs : ∀ b, Module.End.IsSemisimple (Matrix.toLin' (M b)))
    (hp : (∏ b : B, (c b • M b).charpoly) = (diagonal a).charpoly) :
    ∃ e : (ι → ℂ) ≃ₗ[ℂ] ((b : B) → Fin (d b) → ℂ),
      ∀ x b, e (diagonal a *ᵥ x) b = (c b • M b) *ᵥ e x b := by
  choose U z hz using fun b ↦ SatakePolynomial.diagonalization (hs b)
  rw [list_roots M c U z hz,LocalBasis.diagonal_poly] at hp
  obtain ⟨e,he⟩ := SatakePolynomial.matching (degree c z) a hp
  let F := LinearEquiv.piCongrRight fun b : B ↦
    (Matrix.GeneralLinearGroup.toLin (U b)).toLinearEquiv
  refine ⟨(regroup e).trans F,fun x b ↦ ?_⟩
  change (U b).val *ᵥ regroup e (diagonal a *ᵥ x) b =
    (c b • M b) *ᵥ ((U b).val *ᵥ regroup e x b)
  rw [← forward_conjugation _ (scaled (U b) (z b) (hz b) (c b))]
  apply congrArg (fun y ↦ (U b).val *ᵥ y)
  funext i
  change (diagonal a *ᵥ x) (e ⟨b,i⟩) = _
  rw [mulVec_diagonal,mulVec_diagonal,← he]
  rfl
end RootOrder

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- OneInertPolynomial
section



/-! # Spherical inert comparison from the single characteristic polynomial -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
set_option maxHeartbeats 4200000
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


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



open LocalWD.Infinity LocalWD.Infinity.Modulus


variable {L : DiscreteFamily Y.packets.spectrum.catalogue K'}

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem inert_eigenbasis {t : Twisted.Diag n}
    (hp : L.polynomial y = (Twisted.square t).charpoly) :
    ∃ e : (Twisted.Slots n → ℂ) ≃ₗ[ℂ] L.space, ∀ x b,
      e (Twisted.square t *ᵥ x) b =
        ((LocalWD.normPower y (shift (L.block b.1).b b.2)).val •
          ((L.dataAt b.1).raw y).val) *ᵥ e x b := by
  let d (b : L.positions) := (L.block b.1).a
  let M : Isobaric.Blocks d ℂ := fun b ↦ ((L.dataAt b.1).raw y).val
  let c (b : L.positions) := (LocalWD.normPower y (shift (L.block b.1).b b.2)).val
  have hs (b : L.positions) : Module.End.IsSemisimple (Matrix.toLin' (M b)) :=
    Y.semisimple_at (n:=(L.block b.1).a) (L.block b.1).center y
  have hi : (∏ b : L.positions, (c b • M b).charpoly) = L.polynomial y := by
    rw [Fintype.prod_sigma]
    rfl
  rw [Twisted.square,Matrix.diagonal_mul_diagonal] at hp ⊢
  exact RootOrder.read_polynomial M c _ hs (hi.trans hp)

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem inert_frame {t : Twisted.Diag n}
    (hu : ∀ i, ((L.dataAt i).localAt y).unramified)
    (hp : L.polynomial y = (Twisted.square t).charpoly) : Nonempty (CenterFrame y L t) := by
  obtain ⟨e,he⟩ := inert_eigenbasis (Y:=Y) (L:=L) hp
  refine ⟨e,?_,?_,he⟩
  · intro x b
    rw [(hu b.1).1,zero_mulVec]
  · intro σ x b
    have h : ((L.dataAt b.1).localAt y).r (LocalWeil.incl (reference y) σ) = 1 :=
      DFunLike.congr_fun (hu b.1).2 σ
    rw [h,Units.val_one,one_mulVec]

/-- No ordering of Frobenius eigenvalues, choice of split coordinates
for the sum or compatibility of bases occurs in this test. -/
def inertBlocks (L : DiscreteFamily X K') (Ξ : InertDecompositions Q)
    (d : localSource Q) : Prop :=
  ∀ (y : Place K') (hs : ¬ Completions.SplitAt J (Reduction.below K y)),
    let v := Reduction.below K y
    HasFixed ((d.parts v).r.comp (Q.B.K v).subtype) →
    ∃ t : Twisted.Diag n,
      ((Ξ.chart v hs).A.principal (Twisted.component t)).Constituent (d.parts v).r ∧
      (∀ i, ((L.dataAt i).localAt y).unramified) ∧
      L.polynomial y = (Twisted.square t).charpoly

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem inertBlocks.frames (h : inertBlocks L Ξ d) : oneInertList L Ξ d := by
  intro y hs _ hf
  obtain ⟨t,ht,hu,hp⟩ := h y hs hf
  exact ⟨t,ht,inert_frame (Y:=Y) (L:=L) hu hp⟩

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- EulerTransfer
section



/-! # Reduce the inert comparison in discrete transfer to one polynomial -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 4200000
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
set_option maxHeartbeats 4200000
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


open BUFM.Control.Adeles.CompactPoints


open BUFM.DefiniteWeight
namespace FiniteVector


variable {P : RationalChart Q} {W : FiniteVector Q}

variable {Ξ : InertDecompositions Q}



open LocalWD.Infinity LocalWD.Infinity.Modulus


def eulerTransfer (P : RationalChart Q) (Y : Published.CuspidalData.{u})
    (Ξ : InertDecompositions Q) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∀ W : FiniteVector Q, ∀ hw : ClassicalAt P W,
    let d := localData P W hw
    ∃ L : DiscreteFamily Y.packets.spectrum.catalogue K', L.matchesWeight d.a ∧
      oneSplitList (Y:=Y) L E hQ d ∧ inertBlocks L Ξ d


theorem eulerTransfer.read (h : eulerTransfer P Y Ξ E hQ) : discreteTransfer P Y Ξ E hQ := by
  intro W hw
  obtain ⟨L,ha,hs,hi⟩ := h W hw
  exact ⟨L,ha,hs,inertBlocks.frames (Y:=Y) hi⟩

def fromEuler (P : RationalChart Q) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors) (E : Arithmetic.{u}) (hQ : usualCharts Q) : Prop :=
  ∃ D : Elementary Q,
    eulerTransfer P Y D.haar.count.original E hQ ∧
    chosenDescent P Y A D.haar.count.original E hQ

theorem fromEuler.read (h : fromEuler P Y A E hQ) : fromBlocks P Y A E hQ := by
  obtain ⟨D,hf,hd⟩ := h
  exact ⟨D,hf.read,hd⟩

end FiniteVector

def eulerProjection (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n,
      letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
      ∀ b : Nonempty (Definite.Setup J), FiniteVector.fromEuler
        (FiniteVector.standardRational (n:=n) B b.some.valid (Definite.plain b.some.real)) Y A E
        (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)


theorem eulerProjection.blocks {B : Definite.BorelTheorem E} (h : eulerProjection Y A B) :
    blockProjection Y A B := by
  intro K K' _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  intro n hn
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  intro b
  exact (h J f n hn b).read

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.PositiveBG
universe u
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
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


open CuspidalData


open CuspidalData PlaceRing.DirectArtin in
def EulerTransfer (E₀ : Arithmetic.{u}) (Y : CuspidalData.{u}) (A : Family Y.factors) : Prop :=
  (IsomorphicFields Y.correspondence ∧ LocalLanglands.SmoothDual.GelfandKazhdan.{u} ∧
    LocalLanglands.SmoothDual.DualLaw Y.correspondence ∧
    ∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        Nonempty (LocalSupport.FixedParabolicClassification
          (Y.correspondence.inverse.all (inductionFromParameters Y actualInduction)).models v)) ∧
    eulerProjection Y A (Definite.ReferenceClassNumber.borel (Definite.Adelic.class_numbers E₀))


variable {E₁ : Arithmetic.{u}}

theorem EulerTransfer.blocks {A : Family W.factors} (h : EulerTransfer E₁ W A) :
    BlockTransfer E₁ W A :=
  ⟨h.1,eulerProjection.blocks (B:=Definite.ReferenceClassNumber.borel
    (Definite.Adelic.class_numbers E₁)) h.2⟩

end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
