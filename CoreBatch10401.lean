import CoreBatch10396
import CoreBatch10398
import CoreBatch10392
import CoreBatch10358
import CoreBatch10308
import CoreBatch10310
import CoreBatch10374
import CoreBatch10309
import CoreBatch10317
import CoreBatch10320


-- Positive.RationalStepAndCoefficientProjectorOverBothScalarExtensions
section


/-! # Descent of commutation to the finite coefficient field and extension to the tensor product -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E]
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}


open Evaluation
namespace TensorImage
variable {K : Type u} [Field K] [Algebra ℚ_[p] K] [Algebra ℚ_[p] E]
    (φ₀ : K ≃ₐ[ℚ_[p]] K)
    (R : Matrix W W ℚ_[p])
    (P : Matrix W W E)

theorem unit (h : IsUnit ((algebraMap ℚ_[p] F).mapMatrix R)) : IsUnit R := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at h ⊢
  exact fun e ↦ h (by rw [← RingHom.map_det,e,map_zero])

theorem descend [Algebra E F] [IsScalarTower ℚ_[p] E F]
    (hP : (algebraMap E F).mapMatrix P = A)
    (h : Commute ((algebraMap ℚ_[p] F).mapMatrix R) A) :
    Commute ((algebraMap ℚ_[p] E).mapMatrix R) P := by
  have e : (algebraMap E F).mapMatrix ((algebraMap ℚ_[p] E).mapMatrix R) =
      (algebraMap ℚ_[p] F).mapMatrix R := by
    ext i j
    exact (IsScalarTower.algebraMap_apply ℚ_[p] E F (R i j)).symm
  have g : Function.Injective (fun X : Matrix W W E ↦ (algebraMap E F).mapMatrix X) := by
    intro X Y hh
    ext i j
    exact (algebraMap E F).injective (congrFun (congrFun hh i) j)
  apply g
  dsimp only
  rw [map_mul,map_mul,e,hP]
  exact h

theorem extend (K : Type u) [Field K] [Algebra ℚ_[p] K]
    (h : Commute ((algebraMap ℚ_[p] E).mapMatrix R) P) :
    Commute ((algebraMap ℚ_[p] (K ⊗[ℚ_[p]] E)).mapMatrix R) ((right p K).toRingHom.mapMatrix P) := by
  have e : (right p K (E:=E)).toRingHom.mapMatrix ((algebraMap ℚ_[p] E).mapMatrix R) =
      (algebraMap ℚ_[p] (K ⊗[ℚ_[p]] E)).mapMatrix R := by
    ext i j
    exact (right p K).commutes (R i j)
  rw [← e]
  exact h.map _

end TensorImage

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.ChangingTheCoordinatesOnAnImageInTheSplitCrystal
section


/-! # Restricting an invertible linear map to an invariant projector image -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}


namespace Rotation
variable {R : Matrix W W F} (hR : IsUnit R) (hA : Commute R A)

omit [DecidableEq W] in
include hA in
theorem restricts (P : (W → F) ≃ₗ[F] (W → F)) (h : ∀ x, P x = R *ᵥ x) :
    (space F A).map P.toLinearMap = space F A := by
  have hiff (x : W → F) : x ∈ space F A ↔ P x ∈ space F A := by
    change A *ᵥ x = x ↔ A *ᵥ P x = P x
    refine (show P (A *ᵥ x) = P x ↔ A *ᵥ x = x from P.injective.eq_iff).symm.trans ?_
    rw [h,h,mulVec_mulVec,mulVec_mulVec,hA.eq]
  ext x
  obtain ⟨y,rfl⟩ := P.surjective x
  rw [Submodule.mem_map,← hiff]
  constructor
  · rintro ⟨z,hz,hz'⟩
    exact P.injective hz' ▸ hz
  · exact fun h ↦ ⟨y,h,rfl⟩

include hR hA in
def onPiece : space F A ≃ₗ[F] space F A :=
  let P := Matrix.toLinearEquiv' R hR.invertible
  P.ofSubmodules _ _ (restricts hA P fun _ ↦ rfl)

include hR hA in
theorem onPiece_apply (x : space F A) : (onPiece hR hA x).val = R *ᵥ x.val := rfl

end Rotation

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.MovingOneCoefficientComponentByAPowerAndAScalar
section


/-! # A Frobenius power on one coefficient component with a nonzero scalar -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}


namespace Rotation
variable {R : Matrix W W F} (hR : IsUnit R) (hA : Commute R A)

variable (τ : F ≃+* F) (hτ : R.map τ = R) {b : F} (hb : b ≠ 0)

omit [DecidableEq W] in
include hτ hA in
theorem comm_conjugate : Commute R (A.map τ) := by
  have h := hA.map τ.toRingHom.mapMatrix
  change Commute (R.map τ) (A.map τ) at h
  rwa [hτ] at h

def move (n : ℕ) : space F (A.map τ) ≃ₗ[F] space F (A.map τ) :=
  (onPiece (hR.pow n) ((comm_conjugate hA τ hτ).pow_left n)).trans
    (LinearEquiv.smulOfNeZero F _ (b^n) (pow_ne_zero n hb))

theorem move_apply (n : ℕ) (x : space F (A.map τ)) :
    (move hR hA τ hτ hb n x).val = b^n • (R^n *ᵥ x.val) := rfl

theorem back_move (n : ℕ) (x : space F (A.map τ)) :
    (back τ (move hR hA τ hτ hb n x)).val =
      (τ.symm (b^n)) • (R^n *ᵥ (back τ x).val) := by
  have eq : (R^n).map τ = R^n := by
    change τ.toRingHom.mapMatrix (R^n) = R^n
    rw [map_pow]
    exact congrArg (· ^ n) hτ
  have h := mapped τ (R^n) x.val
  rw [eq] at h
  change τ.symm ∘ (move hR hA τ hτ hb n x).val =
    _ • (R^n *ᵥ (τ.symm ∘ x.val))
  rw [move_apply,← h]
  ext j
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,
    RingEquiv.symm_apply_apply]

end Rotation

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.SimultaneousMembershipInTheConjugateHodgeFiltrations
section


/-! # The subspace cut out by the filtration conditions at all embeddings -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 540000

variable {τ : S × J → F ≃+* F}

def conditions (τ : S × J → F ≃+* F) (D₀ : S → ℤ → Submodule F (space F A)) (j : ℤ) :
    Submodule F (slots A τ) where
  carrier := {x | levels A τ D₀ j x}
  zero_mem' := by
    intro i
    rw [show back (τ i) ((0 : slots A τ) i) = 0 from Subtype.ext (funext fun _ ↦ map_zero _)]
    exact (D₀ i.1 j).zero_mem
  add_mem' := by
    intro x y hx hy i
    have e : back (τ i) ((x+y) i) = back (τ i) (x i) + back (τ i) (y i) :=
      Subtype.ext (funext fun _ ↦ map_add _ _ _)
    rw [e]
    exact (D₀ i.1 j).add_mem (hx i) (hy i)
  smul_mem' := by
    intro a x hx i
    have e : back (τ i) ((a • x) i) = (τ i).symm a • back (τ i) (x i) :=
      Subtype.ext (funext fun _ ↦ map_mul _ _ _)
    rw [e]
    exact (D₀ i.1 j).smul_mem _ (hx i)

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TransportAcrossAllConjugatesOfAProjectedFiltration
section


/-! # Transport of the intersection filtrations on every coefficient component -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}


namespace Rotation
variable {R : Matrix W W F} (hR : IsUnit R) (hA : Commute R A)

variable (τ : S × J → F ≃+* F) (hτ : ∀ i, R.map (τ i) = R) {b : F} (hb : b ≠ 0)
    (a : S → ℕ)

def moveAll : slots A τ ≃ₗ[F] slots A τ :=
  LinearEquiv.piCongrRight fun i ↦ move hR hA (τ i) (hτ i) hb (a i.1)

theorem moveAll_apply (x : slots A τ) (i : S × J) :
    (moveAll hR hA τ hτ hb a x i).val =
      b^(a i.1) • (R^(a i.1) *ᵥ (x i).val) := rfl

theorem membership {D₁ : S → ℤ → Submodule F (space F A)}
    (h : ∀ s j (x y : space F A), y.val = R^(a s) *ᵥ x.val → (y ∈ D₁ s j ↔ x ∈ D₀ s j))
    (j : ℤ) (x : slots A τ) :
    levels A τ D₁ j (moveAll hR hA τ hτ hb a x) ↔ levels A τ D₀ j x := by
  refine forall_congr' fun i ↦ ?_
  let v := back (τ i) (x i)
  let y := onPiece (hR.pow (a i.1)) (hA.pow_left (a i.1)) v
  have eq : back (τ i) (moveAll hR hA τ hτ hb a x i) =
      (τ i).symm (b^(a i.1)) • y := Subtype.ext (back_move hR hA (τ i) (hτ i) hb _ _)
  rw [eq,Submodule.smul_mem_iff _ ((map_ne_zero_iff _ (τ i).symm.injective).mpr (pow_ne_zero _ hb))]
  exact h i.1 j v y rfl

end Rotation

end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.OrdinaryPredicateOnClasses
section



/-! # Recovering the ordinary predicate from the class-level theorem -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.Intrinsic
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized Coefficient
open Seed Induction Dwork.Hecke OrdinaryGrading PlaceRing
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 370000

variable {Y : Intrinsic.{u}} {P : Y.data.WeilTable}
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {π : (Y.classes K (Fintype.card ι)).Rep} {Z : ReciprocitySystem.{u}}
    {κ : ℤ_[ℓ] →+* V.D} {c : Coefficient.Comparison V.D}
    {e : Closure V.D ≃+* Y.C} {y : GK K →* GL ι (Closure V.D)}

variable {O : Y.OrdinaryClasses}

theorem OrdinaryClasses.ofGalois.graded (ha : O.ofGalois Z P) (E : Arithmetic.{u})
    (h : Y.AllWeights P) : FromGradedGalois Z O.spectrum Y.data.tower.space := by
  intro ℓ hℓ K ι _ _ _ _ V _ a κ e c y hK _ hl hy ho
  obtain ⟨π,hu,hz,hd,rfl⟩ := hl
  obtain ⟨t,ht⟩ := h.real (ι:=ι) π hK hz hd V (atEmbedding (Y:=Y) c e)
  obtain ⟨X,hX⟩ := identify_real (Y:=Y) (e:=e) (c:=c) (π:=π) (P:=P) E hy ht
  exact ⟨π,hz,hd,ha c hK hz hd hu ht (ho.move hX),rfl⟩

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.Intrinsic

end
end


-- Positive.ResidualOnOrdinaryClass
section


/-! # The residual lattice on a single ordinary automorphic class -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.Intrinsic
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized Coefficient
open Seed Induction Dwork.Hecke OrdinaryGrading PlaceRing
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 370000

variable {Y : Intrinsic.{u}} {P : Y.data.WeilTable}
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {π : (Y.classes K (Fintype.card ι)).Rep} {Z : ReciprocitySystem.{u}}
    {κ : ℤ_[ℓ] →+* V.D} {c : Coefficient.Comparison V.D}
    {e : Closure V.D ≃+* Y.C} {y : GK K →* GL ι (Closure V.D)}

open LargeResidual Specialization AuxiliaryPrime OrderedFlag SingleBlock Avoidance AtCoefficient CutAt
variable {O : Y.OrdinaryClasses} {r : GK K →* GL ι V.D}

/-- A stable lattice of the attachment to a specified ordinary
self-dual cuspidal representation. The intertwiner on the reduction
is taken over the algebraic closure of the residue field. -/
structure OrdinaryClasses.Residual (O : Y.OrdinaryClasses) (P : Y.data.WeilTable)
    (r : GK K →* GL ι V.D) where
  π : (Y.classes K (Fintype.card ι)).Rep
  zero : (Y.classes K _).weightZero π
  dual : π = (Y.classes K _).dual π
  e : Closure V.D ≃+* Y.C
  ordinary : O.ordinary V e π
  c : Coefficient.Comparison V.D
  t : GK K →* GL ι (Closure V.D)
  attached : Realization (P.values π) (atEmbedding (Y:=Y) c e) t
  s : GK K →* GL ι V.D
  X : GL ι (Closure V.D)
  realizes : ∀ g, X * t g * X⁻¹ = scalarExtension (base V) s g
  congruent : ConjugateReduction r s

theorem OrdinaryClasses.residual (E : Arithmetic.{u}) (h : Y.AllWeights P) (hK : RealBase K)
    (m : OrdinaryModel O.spectrum r) : Nonempty (O.Residual P r) := by
  obtain ⟨a,_,e,ho,c,y,hy,s,X,hX,hs⟩ := m
  obtain ⟨π,hz,hd,hπ,rfl⟩ := ho
  obtain ⟨t,ht⟩ := h.real (ι:=ι) π hK hz hd V (atEmbedding (Y:=Y) c e)
  obtain ⟨B,hB⟩ := identify_real (Y:=Y) (e:=e) (c:=c) (π:=π) (P:=P) E hy ht
  refine ⟨π,hz,hd,e,hπ,c,t,ht,s,X * B⁻¹,?_,hs⟩
  intro g
  rw [← hB,← hX]
  group

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.Intrinsic

end
end


-- Positive.LiftingOnOrdinaryClasses
section


/-! # Ordinary automorphy lifting on the real cuspidal spectrum -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.Intrinsic
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized Coefficient
open Seed Induction Dwork.Hecke OrdinaryGrading PlaceRing
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 370000

variable {Y : Intrinsic.{u}} {P : Y.data.WeilTable}
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {π : (Y.classes K (Fintype.card ι)).Rep} {Z : ReciprocitySystem.{u}}
    {κ : ℤ_[ℓ] →+* V.D} {c : Coefficient.Comparison V.D}
    {e : Closure V.D ≃+* Y.C} {y : GK K →* GL ι (Closure V.D)}

open LargeResidual Specialization AuxiliaryPrime OrderedFlag SingleBlock Avoidance AtCoefficient CutAt
variable {O : Y.OrdinaryClasses} {r : GK K →* GL ι V.D}

/-- BLGGT 2.4.1, specialized to multiplier epsilon^(1-n).
The input and the output use the same spectrum as base change.
Only the good traces of the lift are requested. -/
def OrdinaryClasses.lifting (O : Y.OrdinaryClasses) (Z : ReciprocitySystem.{u})
    (P : Y.data.WeilTable) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] [NumberField K]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {J : GL ι V.D} {κ : ℤ_[ℓ] →+* V.D},
    RealBase K → 0 < Fintype.card ι → 2 < ℓ →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    IntegralSimilitude κ r J → J.valᵀ = -J.val →
    OddTate K κ ((Fintype.card ι : ℤ) - 1) →
    (∀ m, IsLocallyConstant (modLevel r m)) → FiniteRamification r →
    OnUnits Z (fieldInc κ) (scalarExtension (base V) r) →
    Simple (geometric (LargeResidual.reduction r)).range →
    Adequate (geometric (LargeResidual.restricted r)).range ℓ →
    Nonempty (O.Residual P r) →
    ∃ (e : Closure V.D ≃+* Y.C) (π : (Y.classes K (Fintype.card ι)).Rep),
      (Y.classes K _).weightZero π ∧ π = (Y.classes K _).dual π ∧
      AtGood fun z : Frobenius K ↦
        Y.complex (e ((scalarExtension (base V) r z.φ⁻¹).val.trace)) =
          (((Y.classes K _).parameter π).good z.v).val.trace

theorem OrdinaryClasses.lifting.graded (ha : O.lifting Z P) (E : Arithmetic.{u})
    (h : Y.AllWeights P) : GradedLifting Z O.spectrum := by
  intro ℓ hℓ K _ _ ι _ _ V _ r J κ hK hn hl hz hs hJ ht hc hf ho hu hv hM
  obtain ⟨m⟩ := hM
  obtain ⟨e,π,hw,hd,S,hS,ha⟩ := ha hK hn hl hz hs hJ ht hc hf ho hu hv (residual E h hK m)
  exact ⟨e,Y.data.read ι π,⟨hK,π,hw,hd,Y.data.read_ok ι π⟩,S,hS,
    fun z hz ↦ Y.complex.eq_symm_apply.mpr (ha z hz)⟩

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.Intrinsic

end
end


-- Positive.TheRationalCyclotomicCharacterOnLocalInertia
section



/-! # Cyclotomic units on the inertia of the chosen rational closure -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Module Primes Reduction SinglePlace.Induction
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 440000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}

theorem full_cyclotomic (u : ℤ_[p]ˣ) : ∃ g : G p, Inertia g ∧ χ g = u := by
  obtain ⟨v⟩ := pointAt ℚ p
  have hv : (p : OK ℚ) ∈ v.v.val := (not_iff_not.mp below_ne).mp v.char
  obtain ⟨s,hs,he⟩ := Primes.Rational.rational_inertia ℚ (finrank_self ℚ) p v.v hv v.w v.above u
  let D := Crystalline.Rational.position v
  let z := AtCoefficient.incl v.w ⟨s,hs⟩
  exact ⟨D.lift z,(D.inertial z).mpr hs,(D.cyclotomic z).trans he⟩

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.VanishingOfTateInvariantsFromFiniteLineOrbits
section




/-! # A nonzero Tate period would have infinitely many inertia conjugates -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Module Primes Reduction SinglePlace.Induction
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 440000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}

theorem finiteOrbits.vanishing (h : finiteOrbits B) : noInvariants B := by
  intro j hj x hx
  by_contra hne
  have eq (g : G p) (hg : Inertia g) :
      operation B g x = factor B g (-(j : ℤ)) * x := by
    simpa only [← mul_assoc,factor_cancel,one_mul] using
      congrArg (fun y ↦ factor B g (-(j : ℤ)) * y) (hx g hg)
  let L : IntermediateField ℚ_[p] (A p) := ⊥
  have hs : stablyGenerated B L x :=
    fun g _ hg ↦ ⟨⟨_,L.algebraMap_mem (algebraMap ℤ_[p] ℚ_[p] (χ g ^ (-(j : ℤ))).val)⟩,
      eq g hg⟩
  have hf := h x hne hs
  obtain ⟨u,hu⟩ := Completions.infinite_unit p
  let f : ℕ → B.C := fun n ↦ emb B (base p (u ^ (n*j)).val) * x
  have hi : Function.Injective f := by
    intro i k e
    apply Nat.mul_right_cancel hj
    apply AtCoefficient.powers_inj hu
    apply Units.ext
    apply PadicInt.ext
    apply (algebraMap ℚ_[p] (A p)).injective
    exact (emb B).injective (mul_right_cancel₀ hne e)
  apply Set.infinite_range_of_injective hi
  apply hf.subset
  rintro _ ⟨n,rfl⟩
  obtain ⟨g,hg,e⟩ := full_cyclotomic ((u ^ n)⁻¹)
  refine ⟨g,hg,?_⟩
  rw [eq g hg,factor,e,zpow_neg,zpow_natCast,inv_pow,inv_inv,← pow_mul]

theorem senRational.vanishing (h : senRational) : hyodo := by
  intro p _
  obtain ⟨D,hD⟩ := h.orbits p
  exact ⟨D,hD.vanishing⟩

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.TheInertialCharacterDataOfAWeightZeroModule
section




/-! # A single comparison obtained from the periods of its line subquotients -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Weil.Splitting.Spectral Patch.Monodromy.Expansion
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
variable {G H I S F ι : Type u} [Group G] [Group H] [Group I] [Field F]
    [Fintype ι] [DecidableEq ι] {q n : ℕ}
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {u₁ : I →* H} {ε : I → F}
    {ν : Slope F q} {r : H →* Matrix ι ι F}
    {Φ M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {A : I → Matrix (Fin n) (Fin n) F}
open scoped Classical
open CharacterPeriods
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {B : I → R →ₐ[ℚ_[p]] R} {c : I → R} {χ : H →* ℤ_[p]ˣ}
    {s : H →* Matrix (Fin n) (Fin n) F}
open BUFM.PositiveBG.SinglePlace.Hodge BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

variable [TopologicalSpace F] [T1Space F] [IsTopologicalRing F]

variable [IsAlgClosed F] [FiniteDimensional ℚ_[p] F₀]

def WithLines.finite (Z : WithLines κ s u₁ B c ν Φ A F₀ d)
    (hc : Covers F₀ d) (he : ∀ g, χ (u₁ g) = TateFixed.χ (d g))
    (hκ : Continuous (fun g ↦ κ (χ (u₁ g)).val))
    (hf : SameFixed B) (hp : TatePeriod B (fun g ↦ rationalCyc χ (u₁ g)))
    (hs : senRational) (hi : ∀ g, ε g = (κ (χ (u₁ g)).val)⁻¹) :
    NumberedComparison κ s u₁ ε ν Φ A :=
  ((Z.labelled hc he hκ hp hs.vanishing).bases hc he hs hs.vanishing).finite hf hp hi

end BUFM.Periods.LocalComparison

end
end


-- Positive.ParallelOrdinaryAtEachPlace
section


/-! # Parallel ordinary filtrations on an open subgroup of the local units -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Induction PlaceRing
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 360000
variable {K ι E : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι] [Field E]
    [CharZero E] {ℓ : ℕ} [Fact ℓ.Prime]
    {v : PointAt K ℓ} {R : GK K →* GL ι E} {Z : ReciprocitySystem.{u}} {i : ℤ_[ℓ] →+* E}

/-- No particular Hodge–Tate weights are built into this filtration. -/
structure LinesAt (R : GK K →* GL ι E) (v : PointAt K ℓ) where
  Fil : ℕ → Submodule E (ι → E)
  start : Fil 0 = ⊤
  stop : Fil (Fintype.card ι) = ⊥
  decreasing : Antitone Fil
  stable : ∀ j, ∀ g : decomp v.w, ∀ x ∈ Fil j, (R g.val).val *ᵥ x ∈ Fil j
  dim : ∀ j : Fin (Fintype.card ι),
    finrank E (Fil j.val ⧸ (Fil (j.val+1)).submoduleOf (Fil j.val)) = 1
  χ : Fin (Fintype.card ι) → decomp v.w →* Eˣ
  graded : ∀ j : Fin (Fintype.card ι), ∀ g : decomp v.w, ∀ x ∈ Fil j.val,
    (R g.val).val *ᵥ x - (χ j g).val • x ∈ Fil (j.val+1)

/-- Parallel exponents in the order of the decreasing filtration.
The open subgroup at a place works for all lines simultaneously. -/
def Parallel (Z : ReciprocitySystem.{u}) (i : ℤ_[ℓ] →+* E) (R : GK K →* GL ι E)
    (b : Fin (Fintype.card ι) → ℤ) :=
  StrictMono b ∧ ∀ v : PointAt K ℓ, ∃ F : LinesAt R v, ∃ U : OpenSubgroup (O v.v)ˣ,
    ∀ j, ∀ x ∈ U, ∀ g : inertia v.w, (reciprocity v Z).δ g = x →
      (F.χ j (AtCoefficient.incl v.w g)).val = labels v i x (b j)

theorem OnUnits.parallel (h : OnUnits Z i R) : Parallel Z i R unitPower := by
  refine ⟨unitPower_strict,fun v ↦ ?_⟩
  obtain ⟨A,hA⟩ := h v
  let F : LinesAt R v :=
    ⟨A.Fil,A.start,A.stop,A.decreasing,A.stable,A.dim,A.χ,A.graded⟩
  refine ⟨F,⊤,fun j x _ g hg ↦ ?_⟩
  rw [← A.formula j]
  exact hA j x g hg

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.ConjugatingParallelOrdinaryLines
section



/-! # Parallel ordinary filtrations are invariant under a change of basis -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Induction PlaceRing
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 360000
variable {K ι E : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι] [Field E]
    [CharZero E] {ℓ : ℕ} [Fact ℓ.Prime]
    {v : PointAt K ℓ} {R : GK K →* GL ι E} {Z : ReciprocitySystem.{u}} {i : ℤ_[ℓ] →+* E}

variable {S : GK K →* GL ι E} {X : GL ι E} {b : Fin (Fintype.card ι) → ℤ}

/- The auxiliary indices in the filtered flag are forgotten after
transport. The original characters and their prescribed exponents
on the open unit group are unchanged. -/
omit [NumberField K] [Fact ℓ.Prime] [CharZero E] in
def LinesAt.move (T : LinesAt R v) (h : ∀ g, X * R g * X⁻¹ = S g) : LinesAt S v := by
  let L : Filtered R v := ⟨T.Fil,T.start,T.stop,T.decreasing,T.stable,T.dim,T.χ,T.graded,
    unitPower,unitPower_strict,fun j ↦ by
      simpa only [Fin.rev_rev,neg_neg] using congrArg Neg.neg (unitPower_rev j.rev)⟩
  let B := L.move h
  exact ⟨B.Fil,B.start,B.stop,B.decreasing,B.stable,B.dim,T.χ,B.graded⟩

theorem Parallel.move (hr : Parallel Z i R b) (h : ∀ g, X * R g * X⁻¹ = S g) :
    Parallel Z i S b := by
  refine ⟨hr.1,fun v ↦ ?_⟩
  obtain ⟨T,U,ht⟩ := hr.2 v
  exact ⟨T.move h,U,ht⟩

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.OrdinaryFiltrationsWithAnExponentForEveryEmbedding
section



/-! # Ordinarity with strictly increasing exponents at every local embedding -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Induction PlaceRing
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 360000
variable {K ι E : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι] [Field E]
    [CharZero E] {ℓ : ℕ} [Fact ℓ.Prime]
    {v : PointAt K ℓ} {R : GK K →* GL ι E} {Z : ReciprocitySystem.{u}} {i : ℤ_[ℓ] →+* E}

open Periods Periods.Weil Crystalline

/-- The filtration is allowed to vary with the place, and each
embedding has its own list of exponents on the same graded lines. -/
def Labelled (Z : ReciprocitySystem.{u}) (i : ℤ_[ℓ] →+* E) (R : GK K →* GL ι E) : Prop :=
  ∀ v : PointAt K ℓ,
    letI := structureMap v
    letI := (coeff i).toAlgebra
    haveI : FiniteDimensional ℚ_[ℓ] (localField v) := finite v
    ∃ (F : LinesAt R v) (U : OpenSubgroup (O v.v)ˣ)
      (b : (localField v →ₐ[ℚ_[ℓ]] E) → Fin (Fintype.card ι) → ℤ),
      (∀ τ, StrictMono (b τ)) ∧
      ∀ j, ∀ x ∈ U, ∀ g : inertia v.w, (reciprocity v Z).δ g = x →
        (F.χ j (AtCoefficient.incl v.w g)).val =
          ∏ τ : localField v →ₐ[ℚ_[ℓ]] E, τ (unitImage v x).val ^ (b τ j)

theorem Parallel.labelled {b : Fin (Fintype.card ι) → ℤ} (h : Parallel Z i R b) :
    Labelled Z i R := by
  intro v
  obtain ⟨F,U,hF⟩ := h.2 v
  exact ⟨F,U,fun _ ↦ b,fun _ ↦ h.1,hF⟩

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.TheOrdinaryFlagOnTheMultiplicativeGroupOfTheField
section



/-! # The ordinary flag and its characters on an open subgroup of the field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Induction PlaceRing
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 360000
variable {K ι E : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι] [Field E]
    [CharZero E] {ℓ : ℕ} [Fact ℓ.Prime]
    {v : PointAt K ℓ} {R : GK K →* GL ι E} {Z : ReciprocitySystem.{u}} {i : ℤ_[ℓ] →+* E}

open Periods Periods.Weil Crystalline


open DirectArtin

def OnField (P : DirectArtin.Family.{u}) (i : ℤ_[ℓ] →+* E) (R : GK K →* GL ι E) : Prop :=
  ∀ v : PointAt K ℓ,
    letI := structureMap v
    letI := (coeff i).toAlgebra
    letI := (placeTopology v.v).top
    haveI : FiniteDimensional ℚ_[ℓ] (localField v) := finite v
    ∃ (F : LinesAt R v) (U : OpenSubgroup (panel v.v).Fˣ)
      (b : (localField v →ₐ[ℚ_[ℓ]] E) → Fin (Fintype.card ι) → ℤ)
      (ψ : Fin (Fintype.card ι) → ab v.w →* Eˣ),
      (∀ τ, StrictMono (b τ)) ∧
      (∀ j g, ψ j (proj v.w g) = F.χ j g) ∧
      ∀ j, ∀ x ∈ U, (ψ j ((P.atPlace v.v v.w v.above).recMap x)).val =
        ∏ τ : localField v →ₐ[ℚ_[ℓ]] E, τ x.val ^ (b τ j)

theorem Labelled.onField {P : DirectArtin.Family.{u}}
    (h : Labelled P.inertiaSystem i R) : OnField P i R := by
  intro v
  letI := structureMap v
  letI := (coeff i).toAlgebra
  letI := (placeTopology v.v).top
  haveI : FiniteDimensional ℚ_[ℓ] (localField v) := finite v
  obtain ⟨F,U,b,hb,he⟩ := h v
  let m (j : Fin (Fintype.card ι)) (x : (panel v.v).Fˣ) :=
    ∏ τ : localField v →ₐ[ℚ_[ℓ]] E, τ x.val ^ (b τ j)
  have h₁ (j) : m j 1 = 1 := by simp [m]
  have u (j) := (P.atPlace v.v v.w v.above).factorCharacter v.above (F.χ j)
    U (m j) (h₁ j) (he j)
  choose ψ hψ hm using u
  exact ⟨F,atUnits v.v U,b,ψ,hb,hψ,hm⟩

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.TheWeightZeroFlagOnAllIntegralUnitsOfTheSplitPrime
section



/-! # Weight zero and the Artin formula on the full unit group at a split prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
open Dwork.Correction Coefficient

namespace Untwisted
open SinglePlace.Middle Polynomial
variable {S : Untwisted π ι V m} {Y : FieldView K L}
    {x : L} {hx : x ^ m ≠ 1}

open scoped TensorProduct
open Induction AtCoefficient.Origin Periods Periods.Weil
variable [CharZero V.D]


open DirectArtin

def onAllUnits (S : Untwisted π ι V m) (P : DirectArtin.Family.{u}) (T : GK L →* GL ι V.D)
    (v : PointAt L p) : Prop :=
  let i := (base V).comp ((inc V).comp S.κ)
  let R := scalarExtension (base V) T
  letI := structureMap v
  letI := (coeff i).toAlgebra
  haveI : FiniteDimensional ℚ_[p] (localField v) := finite v
  ∃ (F : LinesAt R v) (ψ : Fin (Fintype.card ι) → ab v.w →* (Closure V.D)ˣ),
    (∀ j g, ψ j (proj v.w g) = F.χ j g) ∧
    ∀ j (x : (O v.v)ˣ),
      (ψ j ((P.atPlace v.v v.w v.above).recMap (toField v.v x))).val =
        ∏ τ : localField v →ₐ[ℚ_[p]] Closure V.D,
          τ (unitImage v x).val ^ ((j.val : ℤ) + 1 - Fintype.card ι)

omit [NumberField K] [Algebra K L] in
theorem onAllUnits.ordinary {P : DirectArtin.Family.{u}}
    {T : GK L →* GL ι V.D} {v : PointAt L p} (h : S.onAllUnits P T v) :
    S.ordinaryAt P.inertiaSystem T v := by
  obtain ⟨F,ψ,hψ,hu⟩ := h
  let i := (base V).comp ((inc V).comp S.κ)
  let F' : OrdinaryGrading.Filtered (scalarExtension (base V) T) v :=
    ⟨F.Fil,F.start,F.stop,F.decreasing,F.stable,F.dim,F.χ,F.graded,unitPower,unitPower_strict,
      fun j ↦ by simpa only [Fin.rev_rev,neg_neg] using congrArg Neg.neg (unitPower_rev j.rev)⟩
  refine ⟨F',⊤,?_⟩
  intro j x _ g hg
  let Z := P.atPlace v.v v.w v.above
  have he : proj v.w (AtCoefficient.incl v.w g) = Z.recMap (toField v.v x) :=
    (Z.allRepresentatives v.above x _).mpr ⟨g,hg,rfl⟩
  change (F.χ j (AtCoefficient.incl v.w g)).val = labels v i x (unitPower j)
  rw [← hψ,he]
  exact hu j x

end Untwisted
end RealCohomology
end BUFM.PositiveBG

end
end
