import CoreBatch10381
import CoreBatch10383
import CoreBatch00282
import CoreBatch10373
import CoreBatch10006
import CoreBatch10341


-- Positive.CrystallineComparisonByNaturalityOnRationalInclusions
section



/-! # Functorial crystalline comparison for inclusions of rational objects -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates
namespace Component
variable (X : Component P D)
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F}


variable {p : ℕ} [Fact p.Prime]
open BUFM.PositiveBG.Crystalline RationalDescent

open RationalDescent.ComparisonMaps
structure Comparison (X : Component P D) [Algebra ℚ_[p] P.K] [Algebra ℚ_[p] X.E]
    (η : P.K ⊗[ℚ_[p]] X.E ≃ₐ[P.K] X.R)
    (Z : RationalPeriods ℚ_[p] G) [Algebra P.K Z.R] (s : G →* Matrix ι ι X.E) where
  e : (Z.R ⊗[P.K] P.V) ≃ₗ[Z.R] (Z.R ⊗[ℚ_[p]] (ι → X.E))
  coefficients : ∀ a x, operate (AlgHom.id ℚ_[p] Z.R) (scalarOp ℚ_[p] ι a) (value e x) =
    value e (X.coefficientAction η a x)
  galois : ∀ g x, operate (Z.σ g).toAlgHom (matrixOp ℚ_[p] s g) (value e x) = value e x
  admissible : ∀ C, P.weakAt p C → realized e C
  subrepresentation : ∀ U : Submodule ℚ_[p] (ι → X.E), (∀ g, ∀ y ∈ U, s g *ᵥ y ∈ U) →
    strictImage e (P.weakAt p) U

def Comparison.diagram {X : Component P D} [Algebra ℚ_[p] P.K] [Algebra ℚ_[p] X.E]
    {η : P.K ⊗[ℚ_[p]] X.E ≃ₐ[P.K] X.R}
    {Z : RationalPeriods ℚ_[p] G} [Algebra P.K Z.R] {s : G →* Matrix ι ι X.E}
    (D₁ : X.Comparison η Z s) :
    X.Diagram η Z s where
  e := D₁.e
  coefficients := D₁.coefficients
  galois := D₁.galois
  admissible := fun C h ↦ (D₁.admissible C h).matching
  subrepresentation := fun U h ↦ ⟨periods D₁.e U, on_subrepresentations (D₁.subrepresentation U h)⟩

end Component
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ChangingTheRationalVectorSpaceInACrystallineComparison
section


/-! # Transport of the rational comparison and its semilinear operations -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}


namespace ComparisonMaps
variable {D M : Type u} [AddCommGroup D] [Module K D]
  [AddCommGroup M] [Module k M]
  {N : Type u} [AddCommGroup N] [Module k N]

def change (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (u : W ≃ₗ[k] N) :=
  e.trans (LinearEquiv.baseChange k R W N u)

theorem change_value (u : W ≃ₗ[k] N) (x : V) :
    value (change e u) x = u.toLinearMap.baseChange R (value e x) := rfl

theorem change_operator (u : W ≃ₗ[k] N) (σ : R →ₐ[k] R)
    (g : W →ₗ[k] W) (h : N →ₗ[k] N) (he : ∀ x, u (g x) = h (u x))
    (z : R ⊗[k] W) :
    operate σ h (u.toLinearMap.baseChange R z) =
      u.toLinearMap.baseChange R (operate σ g z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hz ht => rw [map_add,map_add,hz,ht,map_add,map_add]
  | tmul a b => rw [LinearMap.baseChange_tmul,operate_tmul,operate_tmul,
      LinearMap.baseChange_tmul];exact congrArg (fun t ↦ σ a ⊗ₜ[k] t) (he b).symm
end ComparisonMaps
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheCoefficientObjectFromTheComparisonOnArrows
section



/-! # The coefficient comparison from its action on rational maps -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

variable {p : ℕ} [Fact p.Prime] [IsAlgClosed F]
open Unramified BUFM.PositiveBG.Crystalline

namespace ResidueData
variable (Y : ResidueData p P a)

variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F} {Z : RationalPeriods ℚ_[p] G}

def withMaps (Z : RationalPeriods ℚ_[p] G) (r : G →* Matrix ι ι F) : Prop :=
  letI := Y.base
  ∃ (ι₀ : P.K ≃ₐ[ℚ_[p]] Z.F) (s : G →* Matrix ι ι Y.E),
    (∀ g, (algebraMap Y.E F).mapMatrix (s g) = r g) ∧
    letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
    letI : Algebra ℚ_[p] Y.asSingle.assembled.E := Y.coeff
    Nonempty (Y.asSingle.assembled.Comparison AlgEquiv.refl Z s)

theorem fromMaps (h : Y.withMaps Z r) : Y.realizes Z r := by
  letI := Y.base
  obtain ⟨ι₀,s,hs,⟨h₀⟩⟩ := h
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  letI : Algebra ℚ_[p] Y.asSingle.assembled.E := Y.coeff
  exact ⟨ι₀,s,hs,⟨h₀.diagram⟩⟩

end ResidueData
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.BothDirectionsOfNaturalityUnderARationalLinearIsomorphism
section


/-! # Transport of admissible inclusions and of rational subrepresentations -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}


namespace ComparisonMaps
variable {D M : Type u} [AddCommGroup D] [Module K D]
  [AddCommGroup M] [Module k M]
  {N : Type u} [AddCommGroup N] [Module k N]

theorem extend_square (u : W ≃ₗ[k] N) (b : M →ₗ[k] W)
    (z : R ⊗[k] M) :
    u.toLinearMap.baseChange R (b.baseChange R z) =
      (u.toLinearMap.comp b).baseChange R z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h g => rw [map_add,map_add,h,g,map_add]
  | tmul a b => simp only [LinearMap.baseChange_tmul,LinearMap.comp_apply]

theorem realized.change_space (h : realized e C) (u : W ≃ₗ[k] N) :
    realized (change e u) C := by
  obtain ⟨M,hM,hk,s,b,hs⟩ := h
  refine ⟨M,hM,hk,s,u.toLinearMap.comp b,fun x ↦ ?_⟩
  rw [change_value,hs,extend_square]

theorem strictImage.change_space {weak : Submodule K V → Prop} (u : W ≃ₗ[k] N)
    (B : Submodule k N) (h : strictImage e weak (B.comap u.toLinearMap)) :
    strictImage (change e u) weak B := by
  let A := B.comap u.toLinearMap
  let v := u.ofSubmodules A B (Submodule.map_comap_eq_of_surjective u.surjective B)
  obtain ⟨D,hD,hK,s,a,ha,hs⟩ := h
  refine ⟨D,hD,hK,change s v,a,ha,fun x ↦ ?_⟩
  rw [change_value,hs,change_value]
  generalize value s x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hz ht => rw [map_add,map_add,hz,ht,map_add,map_add]
  | tmul a b =>
    simp only [LinearMap.baseChange_tmul]
    rfl
end ComparisonMaps
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheFunctorialCrystallineComparisonBeforeChoosingCoordinates
section


/-! # The comparison over a finite coefficient field in an arbitrary vector space -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates
namespace Component
variable (X : Component P D)
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F}


variable {p : ℕ} [Fact p.Prime]
open BUFM.PositiveBG.Crystalline RationalDescent

open RationalDescent.ComparisonMaps


structure LinearComparison (X : Component P D) [Algebra ℚ_[p] P.K] [Algebra ℚ_[p] X.E]
    (η : P.K ⊗[ℚ_[p]] X.E ≃ₐ[P.K] X.R)
    (Z : RationalPeriods ℚ_[p] G) [Algebra P.K Z.R]
    {M : Type u} [AddCommGroup M] [Module X.E M] [Module ℚ_[p] M]
    [IsScalarTower ℚ_[p] X.E M] (s : G → M →ₗ[X.E] M) where
  e : (Z.R ⊗[P.K] P.V) ≃ₗ[Z.R] (Z.R ⊗[ℚ_[p]] M)
  coefficients : ∀ a x, operate (AlgHom.id ℚ_[p] Z.R)
    ((LinearMap.lsmul X.E M a).restrictScalars ℚ_[p]) (value e x) =
      value e (X.coefficientAction η a x)
  galois : ∀ g x, operate (Z.σ g).toAlgHom ((s g).restrictScalars ℚ_[p]) (value e x) = value e x
  admissible : ∀ C, P.weakAt p C → realized e C
  subrepresentation : ∀ U : Submodule ℚ_[p] M,
    (∀ g, ∀ y ∈ U, s g y ∈ U) → strictImage e (P.weakAt p) U
end Component
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.PassingFromTheIntrinsicComparisonToAnyEquivariantBasis
section


/-! # The comparison in every equivariant basis of the finite coefficient space -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] [Fintype S] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates
namespace Component
variable (X : Component P D)
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F}


variable {p : ℕ} [Fact p.Prime]
open BUFM.PositiveBG.Crystalline RationalDescent

open RationalDescent.ComparisonMaps


def LinearComparison.matrix {X : Component P D} [Algebra ℚ_[p] P.K] [Algebra ℚ_[p] X.E]
    {η : P.K ⊗[ℚ_[p]] X.E ≃ₐ[P.K] X.R}
    {Z : RationalPeriods ℚ_[p] G} [Algebra P.K Z.R]
    {M : Type u} [AddCommGroup M] [Module X.E M] [Module ℚ_[p] M]
    [IsScalarTower ℚ_[p] X.E M] {s : G → M →ₗ[X.E] M}
    (C : X.LinearComparison η Z s) (u : M ≃ₗ[X.E] (ι → X.E))
    (t : G →* Matrix ι ι X.E) (hu : ∀ g x, u (s g x) = t g *ᵥ u x) :
    X.Comparison η Z t where
  e := change C.e (u.restrictScalars ℚ_[p])
  coefficients a x := by
    rw [change_value,change_value,change_operator _ _
      ((LinearMap.lsmul X.E M a).restrictScalars ℚ_[p]) _
        (fun y ↦ u.map_smul a y),C.coefficients]
  galois g x := by
    rw [change_value,change_operator _ _ ((s g).restrictScalars ℚ_[p]) _ (hu g),C.galois]
  admissible V h := (C.admissible V h).change_space _
  subrepresentation U hu' := by
    apply strictImage.change_space
    apply C.subrepresentation
    intro g y hy
    change u (s g y) ∈ U
    rw [hu]
    exact hu' g _ hy
end Component
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheRationalPointsOfAProjectorOverACoefficientExtension
section



/-! # The projected space over a finite field of definition inside its algebraic closure -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] [Algebra E F]
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {U : Matrix W J E} {L : Matrix J W E}

def space (E : Type u) [Field E] [Algebra E F] (A : Matrix W W F) :
    Submodule E (W → E) where
  carrier := {z | A *ᵥ (algebraMap E F ∘ z) = algebraMap E F ∘ z}
  zero_mem' := by
    have e : (algebraMap E F ∘ (0 : W → E)) = 0 := funext fun _ ↦ map_zero _
    simp only [Set.mem_setOf_eq,e,mulVec_zero]
  add_mem' := by
    intro x y hx hy
    have e : algebraMap E F ∘ (x+y) = (algebraMap E F ∘ x) + (algebraMap E F ∘ y) :=
      funext fun _ ↦ map_add _ _ _
    simp only [Set.mem_setOf_eq] at *
    rw [e,mulVec_add,hx,hy]
  smul_mem' := by
    intro c x hx
    have e : algebraMap E F ∘ (c • x) = algebraMap E F c • (algebraMap E F ∘ x) :=
      funext fun _ ↦ map_mul _ _ _
    simp only [Set.mem_setOf_eq] at *
    rw [e,mulVec_smul,hx]

def view (x : space E A) : W → F := algebraMap E F ∘ x.val

omit [Fintype W] [DecidableEq W] [DecidableEq J] in
theorem view_mul (U : Matrix W J E) (x : J → E) :
    algebraMap E F ∘ (U *ᵥ x) =
      U.map (algebraMap E F) *ᵥ (algebraMap E F ∘ x) :=
  funext fun i ↦ (algebraMap E F).map_mulVec U x i

omit [DecidableEq W] in
theorem view_injective : Function.Injective (view (E:=E) (A:=A)) :=
  fun _ _ h ↦ Subtype.ext (funext fun i ↦ (algebraMap E F).injective (congrFun h i))
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.AFrameForTheRationalPointsOfTheProjectedSpace
section


/-! # The root-space inclusion and retraction furnish coordinates over the coefficient field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] [Algebra E F]
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {U : Matrix W J E} {L : Matrix J W E}

structure Lift (E : Type u) [Field E] [Algebra E F] (P : Frame A J) where
  inclusion : Matrix W J E
  coordinates : Matrix J W E
  up : inclusion.map (algebraMap E F) = P.U
  down : coordinates.map (algebraMap E F) = P.L

namespace Lift
variable {P : Frame A J} (d : Lift E P)

def embed (z : J → E) : space E A := by
  refine ⟨d.inclusion *ᵥ z,?_⟩
  change A *ᵥ (algebraMap E F ∘ (d.inclusion *ᵥ z)) = _
  have ha := congrArg (fun M ↦ M * P.U) P.ul
  dsimp only at ha
  rw [Matrix.mul_assoc,P.lu,Matrix.mul_one] at ha
  rw [view_mul,d.up,mulVec_mulVec,← ha]

omit [DecidableEq W] in
theorem view_embed (z : J → E) :
    view (d.embed z) = P.U *ᵥ (algebraMap E F ∘ z) := by
  change algebraMap E F ∘ (d.inclusion *ᵥ z) = _
  rw [view_mul,d.up]

def coord : space E A ≃ₗ[E] (J → E) where
  toFun x := d.coordinates *ᵥ x.val
  invFun := d.embed
  map_add' x y := mulVec_add _ _ _
  map_smul' c z := mulVec_smul _ _ _
  left_inv x := by
    apply view_injective
    rw [d.view_embed,view_mul,d.down,mulVec_mulVec,P.ul]
    exact x.property
  right_inv z := by
    funext i
    apply (algebraMap E F).injective
    refine congrFun (show algebraMap E F ∘ (d.coordinates *ᵥ (d.embed z).val) =
      algebraMap E F ∘ z from ?_) i
    rw [view_mul,d.down]
    change P.L *ᵥ view (d.embed z) = _
    rw [d.view_embed,mulVec_mulVec,P.lu,one_mulVec]

end Lift
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.EquivarianceOfTheCoordinatesOfAnyLiftedProjectorFrame
section


/-! # Equivariance of a projected action in the basis determined by a frame -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] [Algebra E F]
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {U : Matrix W J E} {L : Matrix J W E}

namespace Lift
variable {P : Frame A J}

omit [DecidableEq W] in
theorem intertwines (d : Lift E P) (r : Matrix W W F) (c : F) (s : Matrix J J E)
    (T : space E A →ₗ[E] space E A)
    (hT : ∀ x, view (T x) = c • (r *ᵥ view x))
    (hs : c • (r * P.U) = P.U * s.map (algebraMap E F)) (x : space E A) :
    d.coord (T x) = s *ᵥ d.coord x := by
  apply d.coord.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change T x = d.embed _
  apply view_injective
  have he : view x = P.U *ᵥ (algebraMap E F ∘ d.coord x) :=
    (congrArg view (d.coord.symm_apply_apply x)).symm.trans (d.view_embed _)
  rw [hT,he,mulVec_mulVec,← smul_mulVec_assoc,hs,d.view_embed,view_mul,mulVec_mulVec]

omit [DecidableEq W] in
theorem idem (P : Frame A J) : IsIdempotentElem A := by
  calc
    A * A = (P.U * P.L) * (P.U * P.L) := congrArg₂ (· * ·) P.ul.symm P.ul.symm
    _ = A := by rw [Matrix.mul_assoc,← Matrix.mul_assoc P.L,P.lu,Matrix.one_mul,P.ul]

end Lift
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheTateTwistOfTheRationalStalkOverAnyCoefficientField
section


/-! # The twisted stalk representation as a matrix action -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 450000
namespace Projected
variable {Q : Type} {E F W G H : Type u} [Field Q] [Field E] [Field F]
    [Algebra Q E] [Algebra Q F] [Algebra E F] [IsScalarTower Q E F]
    [Fintype W] [DecidableEq W] [Group G]
    {A : Matrix W W F} (r : G →* Matrix W W Q) (χ : G →* Qˣ) (k : ℤ)
namespace RationalStalk

def twist (E : Type u) [Field E] [Algebra Q E] : G →* Matrix W W E where
  toFun g := (algebraMap Q E (χ g).val ^ (-k)) • (algebraMap Q E).mapMatrix (r g)
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul,Units.val_mul,mul_zpow]
    rw [Matrix.smul_mul,Matrix.mul_smul,MulAction.mul_smul]

theorem extend (g : G) :
    (algebraMap E F).mapMatrix (twist r χ k E g) = twist r χ k F g := by
  ext i j
  change algebraMap E F ((algebraMap Q E (χ g).val ^ (-k)) * algebraMap Q E (r g i j)) =
    (algebraMap Q F (χ g).val ^ (-k)) * algebraMap Q F (r g i j)
  rw [map_mul,map_zpow₀,IsScalarTower.algebraMap_apply Q E F (χ g).val,
    IsScalarTower.algebraMap_apply Q E F (r g i j)]

end RationalStalk
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.StabilityOfTheProjectedRationalStalkUnderTwistedMatrices
section


/-! # Stability of projector equations over a field of definition -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 450000
namespace Projected
variable {Q : Type} {E F W G H : Type u} [Field Q] [Field E] [Field F]
    [Algebra Q E] [Algebra Q F] [Algebra E F] [IsScalarTower Q E F]
    [Fintype W] [DecidableEq W] [Group G]
    {A : Matrix W W F} (r : G →* Matrix W W Q) (χ : G →* Qˣ) (k : ℤ)
namespace RationalStalk

theorem keeps (h : ∀ g, Commute ((algebraMap Q F).mapMatrix (r g)) A)
    (g : G) (x : W → E) (hx : x ∈ space E A) :
    (twist r χ k E g).mulVecLin x ∈ space E A := by
  change A *ᵥ (algebraMap E F ∘ x) = algebraMap E F ∘ x at hx
  change A *ᵥ (algebraMap E F ∘ (twist r χ k E g *ᵥ x)) = _
  have he : algebraMap E F ∘ (twist r χ k E g *ᵥ x) =
      twist r χ k F g *ᵥ (algebraMap E F ∘ x) := by
    rw [← extend (E:=E) (F:=F)]
    exact view_mul (F:=F) (twist r χ k E g) x
  have hc : Commute (twist r χ k F g) A :=
    (h g).smul_left _
  change _ = (algebraMap E F ∘ (twist r χ k E g *ᵥ x))
  rw [he, mulVec_mulVec,← hc.eq,← mulVec_mulVec,hx]

end RationalStalk
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheRestrictionOfTheRationalStalkAsACoefficientLinearRepresentation
section


/-! # Restriction of the twisted stalk as a representation on the coefficient space -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 450000
namespace Projected
variable {Q : Type} {E F W G H : Type u} [Field Q] [Field E] [Field F]
    [Algebra Q E] [Algebra Q F] [Algebra E F] [IsScalarTower Q E F]
    [Fintype W] [DecidableEq W] [Group G]
    {A : Matrix W W F} (r : G →* Matrix W W Q) (χ : G →* Qˣ) (k : ℤ)
namespace RationalStalk

variable (h : ∀ g, Commute ((algebraMap Q F).mapMatrix (r g)) A)

def action (E : Type u) [Field E] [Algebra Q E] [Algebra E F] [IsScalarTower Q E F] :
    G →* Module.End E (space E A) where
  toFun g := (twist r χ k E g).mulVecLin.restrict (keeps r χ k h g)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change twist r χ k E 1 *ᵥ x.val = x.val
    rw [map_one,one_mulVec]
  map_mul' g t := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change twist r χ k E (g*t) *ᵥ x.val =
      twist r χ k E g *ᵥ (twist r χ k E t *ᵥ x.val)
    rw [map_mul,mulVec_mulVec]

theorem formula (g : G) (x : space E A) :
    view (action r χ k h E g x) = algebraMap Q F (χ g).val ^ (-k) •
      ((algebraMap Q F).mapMatrix (r g) *ᵥ view x) := by
  have he := (view_mul (F:=F) (twist r χ k E g) x.val)
  change view (action r χ k h E g x) = (algebraMap E F).mapMatrix (twist r χ k E g) *ᵥ view x at he
  rw [he,extend]
  exact Matrix.smul_mulVec_assoc (algebraMap Q F (χ g).val ^ (-k)) ((algebraMap Q F).mapMatrix (r g)) (view x)

end RationalStalk
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.LocalSupportOfTransfer
section



/-! # Identifying the inducing characters of a constituent of the restriction -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

open Jacquet Jacquet.UnitaryForm Isobaric Isobaric.Chamber
variable {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {Y : Submodule F (D.A → F)}
    {f : D.model.AutomorphicPart Y} {σ : D'.G} {π : D'.linear}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
open scoped Classical
omit [Fintype T]

variable {A' : SplitModels ι D' F}

open Patch.Monodromy Patch.Monodromy.Expansion
variable {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}

variable {B : CuspidalList ι K F} {D}

namespace CuspidalList

def localSupport (B : CuspidalList ι K F) (v : Place K) (w : RootIdeal K)
    (j : ℂ ≃+* F) {W : Type u} [AddCommGroup W] [Module F W]
    (r : GL ι (panel v).F →* Module.End F W) : Prop :=
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  ∀ ψ, (UpperPoints.atPrime v ι 1).PrincipalEmbedding (panelVal v)
    (ComplexRoots.root j.toRingHom v).ne_zero r ψ →
    ∃ x, B.characters v w x ∧ B.assembles (v:=v) j ψ x

def Occurs (B : CuspidalList ι K F) (v : Place K) (w : RootIdeal K)
    (j : ℂ ≃+* F) (f : D.model.AutomorphicPart Y)
    (i : GL ι (panel v).F →* D.model.H) : Prop :=
  ∃ W : Submodule F Y, ∃ b : SimplePart (f.atPlace i) W,
    B.localSupport v w j (W:=↥W) b.2.1.subaction

theorem Decomposes.constituent (h : B.Decomposes A' M j π)
    (hc : A'.Classification M j) (ht : D'.Change σ π)
    (hs : Completions.SplitAt J v) (hw : Above w v)
    (c : D.B.Chart ι v (panel v))
    (he : ∀ W : Submodule F Y, ∀ b : SimplePart (f.atPlace c.incl) W,
      A'.occurs w (D'.localChange σ v) (W:=↥W) b.2.1.subaction) :
    B.Occurs (D:=D) v w j f c.incl := by
  obtain ⟨W,b⟩ := c.has_chart_simple (D:=D.D) f j
  refine ⟨W,b,?_⟩
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  intro ψ hp
  have e := hc.cuspidal hs hw (he W b) ψ hp
  rw [ht.2 _ (.inl hs)] at e
  exact h.split _ _ hs hw ψ e

end CuspidalList

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.AuxiliaryCuspidalSupport
section



/-! # Cuspidal support with a unit multiple of the chosen uniformizer -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

open Jacquet Jacquet.UnitaryForm Isobaric Isobaric.Chamber
variable {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {Y : Submodule F (D.A → F)}
    {f : D.model.AutomorphicPart Y} {σ : D'.G} {π : D'.linear}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
open scoped Classical


variable {A' : SplitModels ι D' F}

open Patch.Monodromy Patch.Monodromy.Expansion
variable {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}

variable {B : CuspidalList ι K F} {D}
namespace Models
variable (h : D.Models A' σ f) (hc : A'.Classification M j)
    (ht : D'.Change σ π) (hb : B.Decomposes A' M j π)
include h hc ht hb

theorem marked_support [DecidableEq N.J] {m : ℕ}
    (u : ∀ k : N.J, (panel (marked N m k)).Oˣ) (k : N.J) :
    B.Occurs (D:=D) (marked N m k) (N.run.y m k).w j f
      ((D.fresh sp u).sel.inl.comp (Panel.enter (markedFamily u) ι k)) := by
  rw [(D.fresh sp u).single_inl]
  exact hb.constituent hc ht (sp (markedFixed N m k)) (N.run.y m k).frob.1
    (D.away (N.run.y m k) (marked_outside m k) (sp (markedFixed N m k)))
    (h.outside (N.run.y m k) (marked_outside m k) (sp (markedFixed N m k)))

end Models

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OriginalCuspidalSupport
section



/-! # Cuspidal support on the original matrix factors -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

open Jacquet Jacquet.UnitaryForm Isobaric Isobaric.Chamber
variable {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {Y : Submodule F (D.A → F)}
    {f : D.model.AutomorphicPart Y} {σ : D'.G} {π : D'.linear}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
open scoped Classical


variable {A' : SplitModels ι D' F}

open Patch.Monodromy Patch.Monodromy.Expansion
variable {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}

variable {B : CuspidalList ι K F} {D}
namespace Models
variable (h : D.Models A' σ f) (hc : A'.Classification M j)
    (ht : D'.Change σ π) (hb : B.Decomposes A' M j π)
include h hc ht hb

theorem primary_support (hs : ∀ v ∈ S, Completions.SplitAt J v) (k : X.t) :
    B.Occurs (D:=D) (L.primes k).val (L.w k) j f (localFactor (D.c X) k).inl := by
  have e : (localFactor (D.c X) k).inl = (D.chosen k).incl := (D.source X).single_inl k
  rw [e]
  exact hb.constituent hc ht (hs _ (L.primes k).prop) (L.above k)
    (D.chosen k) (h.original k)

theorem old_support (hs : ∀ v ∈ S, Completions.SplitAt J v) (k : X.s) :
    B.Occurs (D:=D) (L.primes k).val (L.w k) j f
      ((D.o X).factorMap.inl.comp (Panel.enter (oldFamily X) ι k)) := by
  have e : (D.o X).factorMap.inl.comp (Panel.enter (oldFamily X) ι k) = (D.chosen k).incl :=
    (D.previous X).single_inl k
  rw [e]
  exact hb.constituent hc ht (hs _ (L.primes k).prop) (L.above k)
    (D.chosen k) (h.original k)

end Models

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ProductOfSplitComponents
section



/-! # One Steinberg constituent for all the places above a rational prime -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000


open Jacquet Jacquet.UnitaryForm Isobaric Isobaric.Chamber
variable {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {Y : Submodule F (D.A → F)}
    {f : D.model.AutomorphicPart Y} {σ : D'.G} {π : D'.linear}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
open scoped Classical


variable {A' : SplitModels ι D' F}

variable {D}

theorem Models.steinberg_simultaneous [CharZero F] (j : ℂ ≃+* F)
    (h : D.Models A' σ f) (u : LocalSteinberg A' M) (ht : D.Canonical)
    (s : ∀ v ∈ S, Completions.SplitAt J v)
    (hi : ∀ i, M.steinberg (above X i) (D'.localChange σ (above X i))) :
    letI := D.t X
    letI := D.tg X
    SpecialConstituent (D.c X) f := by
  letI : Fintype (primary X).V := inferInstanceAs (Fintype X.t)
  letI : ∀ v, TopologicalSpace ((primary X).groupAtOne v) := (D.source X).factorTop
  letI : ∀ v, IsTopologicalGroup ((primary X).groupAtOne v) :=
    fun v ↦ (@NonarchimedeanGroup.toIsTopologicalGroup _ _ _
      (((D.source X).unit v).t.nonarch_gl ι))
  let m : ∀ v, Selector D.model.H ((primary X).groupAtOne v) :=
    fun v ↦ D.B.atOne ((D.source X).unit v).e
  refine Grid.special_of_factors (C := primary X) (T := D.model)
    (a := f) (c := D.c X) j (D.primary_applied X) ?_ m ?_ ?_ ?_
  · intro v
    exact Rect.lower_compact ((D.source X).unit v).t (panelVal (above X v)) ι
  · intro v x
    letI : DecidableEq X.t := Classical.typeDecidableEq _
    exact DFunLike.congr_fun ((D.source X).single_inl v) x
  · intro v g
    exact congrFun ((D.source X).sel.left g) v
  · intro v
    exact h.steinberg_local j u ht (show X.t from v) (s _ (L.primes (show X.t from v)).prop) (hi v)

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end
