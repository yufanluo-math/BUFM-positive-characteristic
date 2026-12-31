import CoreBatch10384
import CoreBatch10371
import CoreBatch00362
import CoreBatch10314
import CoreBatch10288
import Mathlib.RingTheory.Norm.Transitivity


-- Positive.HodgeTateComparisonOverTheFieldOfSemistability
section



/-! # The rational Hodge–Tate comparison over the entire field of semistability -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F] [Normal ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}
variable {R : Type u} [CommRing R] [Algebra ℚ_[p] R]
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {ψ : G →* ℚ_[p]ˣ}
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}




open RationalDescent Polynomial
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 650000
variable {model : G →* Matrix (Numbered.{u} n) (Numbered.{u} n) Y.X.E}

open RationalWeights
namespace Ambient
variable (D : Y.Ambient u₁ S c model)

open BUFM.PositiveBG.Crystalline.Rational Filter Topology

def allForms (d : G →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p) : Prop :=
  letI := ringOver (Y:=Y) D.j
  ∀ (C T : Submodule Y.X.K Y.X.V), Y.period.weak C → Y.period.weak T → C ≤ T →
    ∀ (U V : Submodule ℚ_[p] (Numbered.{u} n → Y.X.E)),
      RationalDescent.Matched D.rational.e C U → RationalDescent.Matched D.rational.e T V →
      overKernel D.rational.π model U → overKernel D.rational.π model V → U ≤ V →
      onPiece d (MonoidHom.id G) model D.rational.π U V
        (fun j ↦ finrank Y.X.L (Y.onQuotient C T j))

theorem allForms.hodge {d₀ : G →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}
    (h : D.allForms d₀) : D.hodge (d₀.comp u₁) := by
  intro C T hc ht hct U V hu hv hu' hv' huv
  exact (h C T hc ht hct U V hu hv hu' hv' huv).along u₁

end Ambient
end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.RationalComparisonBeforeTakingAnyLabelledLine
section


/-! # Rational comparison before adding descent to the subobjects or reading the labels -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F] [Normal ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {ψ : G →* ℚ_[p]ˣ}
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

variable [TopologicalSpace F]


open RationalDescent Polynomial
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 650000
variable {model : G →* Matrix (Numbered.{u} n) (Numbered.{u} n) Y.X.E}

structure UnderlyingComparison (Y : Description κ ν Φ M)
    (s : G →* Matrix (Fin n) (Fin n) F) (u₁ : I →* G)
    (S : I → R →ₐ[ℚ_[p]] R) (c : I → R)
    (d₀ : G →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p) where
  model : G →* Matrix (Numbered.{u} n) (Numbered.{u} n) Y.X.E
  realizes : ∀ g, (algebraMap Y.X.E F).mapMatrix (model g) = reorder Equiv.ulift.{u}.symm s g
  diagram : Y.Ambient u₁ S c model
  fields : diagram.fields d₀
  forms : diagram.allForms d₀

open Filter Topology
variable [IsTopologicalGroup I] {d₀ : G →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

def UnderlyingComparison.rational (Z : Y.UnderlyingComparison s u₁ S c d₀)
    (hi : ∀ t, Inertia (d₀ (u₁ t)))
    (hd : ∀ x, ∀ᶠ t in 𝓝 (1 : I), d₀ (u₁ t) x = x) :
    Y.RationalComparison s u₁ S c F₀ (d₀.comp u₁) where
  model := Z.model
  realizes := Z.realizes
  diagram := Z.diagram
  locally := Z.diagram.restriction_lc (Ambient.fields.respects Z.diagram Z.fields) hd
  unramified := Ambient.fields.restrict Z.diagram Z.fields hi
  labels := Z.diagram.labels (Ambient.fields.respects Z.diagram Z.fields)
    (Ambient.allForms.hodge Z.diagram Z.forms)

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ThePeriodModuleWithoutARegularityAssumption
section



/-! # The period module before determining the filtration ranks -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 460000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open scoped Classical
variable [Algebra ℚ_[p] F] [Normal ℚ_[p] F]

structure Unprojected (κ : ℤ_[p] →+* F) (ν : Slope F q)
    (Φ M : Matrix (Fin n) (Fin n) F) where
  field : CompletionData κ
  agrees : ∀ x, algebraMap ℚ_[p] F x = j field x
  unit : ∀ z, ‖field.i z‖ = 1 → ν.val z = 0
  X : Coefficient.Source ℚ_[p] F n
  spans : X.spans
  degree : q = p ^ X.f
  relation : ∀ z, X.monodromy (X.φ z) = (p:X.K) • X.φ (X.monodromy z)
  geometric : ∀ z, X.read (X.op X.lift (X.φ^[X.f] z)) = Φ *ᵥ X.read z
  nil : ∀ z, X.read (X.monodromy z) = M *ᵥ X.read z

namespace Unprojected
variable (D : Unprojected κ ν Φ M)

def withFlags (h : D.X.regular) : Description κ ν Φ M where
  field := D.field
  agrees := D.agrees
  unit := D.unit
  X := D.X
  regular := h
  degree := D.degree
  relation := D.relation
  geometric := D.geometric
  nil := D.nil

theorem withFlags_weak (h : D.X.regular) :
    (D.withFlags h).period.weak = D.X.weak ν := rfl

end Unprojected
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheValuationOfANormFromTheUnramifiedField
section





/-! # Rational valuations of determinants over the unramified field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Unprojected
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}

variable (D : Unprojected κ ν Φ M)

open BUFM.PositiveBG.SinglePlace.Hodge

theorem rational_norm (t : ℚ_[p]) : ‖D.field.i (algebraMap ℚ_[p] F t)‖ = ‖t‖ := by
  rw [D.agrees]
  exact D.field.extends_padic _

theorem value_equal {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : ‖D.field.i x‖ = ‖D.field.i y‖) :
    ν.val x = ν.val y := by
  have hu : ν.val (x / y) = 0 := D.unit _ (by rw [map_div₀,norm_div,h,
    div_self (norm_ne_zero_iff.mpr ((map_ne_zero D.field.i).mpr hy))])
  calc
    _ = ν.val (x / y * y) := by rw [div_mul_cancel₀ _ hy]
    _ = _ := by rw [ν.product _ _ (div_ne_zero hx hy) hy,hu,zero_add]

theorem val_rational (t : ℚ_[p]) (ht : t ≠ 0) :
    (D.X.f : ℚ) * ν.val (algebraMap ℚ_[p] F t) = t.valuation := by
  rw [← valuation_power ν ((map_ne_zero (algebraMap ℚ_[p] F)).mpr ht),← map_pow]
  apply BUFM.PositiveBG.AtCoefficient.Origin.OrderedLines.normalized_value ν _ _ D.degree t ht
  exact fun x hx ↦ D.unit _ ((D.rational_norm x).trans hx)

theorem fixed_degree : FiniteDimensional ℚ_[p] D.X.K :=
  FiniteDimensional.left ℚ_[p] D.X.K D.X.E

theorem same_value (σ : D.X.K ≃ₐ[ℚ_[p]] D.X.K) (t : D.X.K) (ht : t ≠ 0) :
    ν.val (algebraMap D.X.K F (σ t)) = ν.val (algebraMap D.X.K F t) := by
  haveI := D.fixed_degree
  apply D.value_equal ((map_ne_zero _).mpr ((map_ne_zero σ).mpr ht)) ((map_ne_zero _).mpr ht)
  let i := D.field.i.comp (algebraMap D.X.K F)
  have he (r : ℚ_[p]) : ‖i (algebraMap ℚ_[p] D.X.K r)‖ = ‖r‖ := by
    unfold i
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply]
    exact D.rational_norm _
  exact Norms.algebraic (F := ℚ_[p]) (i.comp σ.toRingEquiv.toRingHom) i
    (fun r ↦ by change ‖i (σ (algebraMap ℚ_[p] D.X.K r))‖ = _; rw [σ.commutes,he]) he t

end Spectral.Unprojected
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheRationalValuationAndTheResidueFieldNormalization
section


/-! # The rational valuation of a norm from the coefficient subfield -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Unprojected
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}

variable (D : Unprojected κ ν Φ M)

theorem val_norm (t : D.X.K) (ht : t ≠ 0) :
    ((Algebra.norm ℚ_[p] t).valuation : ℚ) = finrank ℚ_[p] D.X.K *
      ((D.X.f : ℚ) * ν.val (algebraMap D.X.K F t)) := by
  haveI := D.fixed_degree
  letI : IsGalois ℚ_[p] D.X.K := IsGalois.mk
  rw [← D.val_rational _ (Algebra.norm_ne_zero_iff.mpr ht),
    IsScalarTower.algebraMap_apply ℚ_[p] D.X.K F,
    Algebra.norm_eq_prod_automorphisms,map_prod]
  let y (σ : D.X.K ≃ₐ[ℚ_[p]] D.X.K) := algebraMap D.X.K F (σ t)
  have hn (σ) : y σ ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero σ).mpr ht)
  have he (s : Finset (D.X.K ≃ₐ[ℚ_[p]] D.X.K)) :
      ν.val (∏ σ ∈ s, y σ) = s.card * ν.val (algebraMap D.X.K F t) := by
    induction s using Finset.induction_on with
    | empty => rw [prod_empty,ν.trivial,card_empty,Nat.cast_zero,zero_mul]
    | @insert a s ha ih =>
      rw [prod_insert ha,ν.product _ _ (hn a) (prod_ne_zero_iff.mpr (fun σ _ ↦ hn σ)),
        ih,show ν.val (y a) = _ from D.same_value a t ht,
        card_insert_of_not_mem ha,Nat.cast_add,Nat.cast_one]
      ring
  rw [he univ,card_univ,IsGalois.card_aut_eq_finrank]
  ring

end Spectral.Unprojected
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheNewtonNumberFromTheRationalDeterminant
section



/-! # The Newton number from the determinant on restriction of scalars -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv

variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra ℚ_[p] F]
    {n : ℕ} (P : Source ℚ_[p] F n) (U : Submodule P.K P.V)
open Jacquet

theorem det_iterate_ne_zero (h : P.stableUnderFrobenius U) :
    LinearMap.det (P.linearPower.restrict (P.power_stable h)) ≠ 0 := by
  apply IsUnit.ne_zero
  apply LinearMap.isUnit_det
  rw [LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot]
  exact fun x y he ↦ Subtype.ext ((P.φ.injective.iterate (P.f * P.k)) (congrArg Subtype.val he))

attribute [local instance] overBase tower_base

def rationalNewton (h : P.stableUnderFrobenius U) : ℚ :=
  ((LinearMap.det (P.rationalFrob U h)).valuation : ℚ) / (finrank ℚ_[p] P.K : ℚ)

end BUFM.Periods.Weil.Splitting.Coefficient.Source

namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Unprojected
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}

variable (D : Unprojected κ ν Φ M)

theorem newton_eq (U : Submodule D.X.K D.X.V) (h : D.X.stableUnderFrobenius U) :
    D.X.degreeN ν U h = D.X.rationalNewton U h := by
  haveI := D.fixed_degree
  have e := D.val_norm _ (D.X.det_iterate_ne_zero U h)
  rw [D.X.det_norm,Padic.valuation_pow,Int.cast_mul,Int.cast_natCast] at e
  have hd : (finrank ℚ_[p] D.X.K : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  have hp : ((D.X.f * D.X.k : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero D.X.residue.ne' D.X.pos)
  unfold Coefficient.Source.degreeN Coefficient.Source.rationalNewton
  rw [div_eq_div_iff hp hd,mul_comm _ (finrank ℚ_[p] D.X.K : ℚ),← e,mul_comm]

end Spectral.Unprojected
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheActionOfSemilinearFrobeniusOnTheDeterminantLine
section


/-! # The induced semilinear endomorphism of the determinant line -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv

variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra ℚ_[p] F]
    {n : ℕ} (P : Source ℚ_[p] F n) (U : Submodule P.K P.V)
open Jacquet

open Matrix
variable {ι : Type v} [Fintype ι] [DecidableEq ι] (h : P.stableUnderFrobenius U) (b : Basis ι P.K U)

attribute [local instance] overBase tower_base

omit [Fintype ι] [DecidableEq ι] in
theorem frob_scalar (x : P.K) (v : U) :
    P.rationalFrob U h (x • v) = P.σ x • P.rationalFrob U h v :=
  Subtype.ext (P.semi x v.val)

omit [DecidableEq ι] in
theorem frob_expand (u : U) :
    P.rationalFrob U h u = ∑ i, P.σ (b.repr u i) • P.rationalFrob U h (b i) := by
  conv_lhs => rw [← b.sum_repr u,map_sum]
  simp only [frob_scalar]

theorem frob_matrix (v : ι → U) :
    b.toMatrix (P.rationalFrob U h ∘ v) =
    b.toMatrix (P.rationalFrob U h ∘ b) * P.σ.mapMatrix (b.toMatrix v) := by
  ext i j
  rw [Basis.toMatrix_apply,Function.comp_apply,P.frob_expand U h b,map_sum,
    Finsupp.finset_sum_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem frob_wedge (v : ι → U) :
    b.det (P.rationalFrob U h ∘ v) = b.det (P.rationalFrob U h ∘ b) * P.σ (b.det v) := by
  rw [Basis.det_apply,P.frob_matrix,Matrix.det_mul,Basis.det_apply,Basis.det_apply,P.σ.map_det]

end BUFM.Periods.Weil.Splitting.Coefficient.Source

end
end


-- Positive.RationalWeakAdmissibilityForEveryStableSubspace
section


/-! # Comparing both numerical criteria on every subobject -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv

variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra ℚ_[p] F]
    {n : ℕ} (P : Source ℚ_[p] F n) (U : Submodule P.K P.V)
open Jacquet

def rationalWeak (A : Submodule P.K P.V) : Prop :=
  ∃ h : P.stableUnderFrobenius A, (∀ x ∈ A, P.monodromy x ∈ A) ∧
    P.degreeH A = P.rationalNewton A h ∧
    ∀ C ≤ A, ∀ hc : P.stableUnderFrobenius C, (∀ x ∈ C, P.monodromy x ∈ C) →
      P.degreeH C ≤ P.rationalNewton C hc

end BUFM.Periods.Weil.Splitting.Coefficient.Source

namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Unprojected
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}

variable (D : Unprojected κ ν Φ M)

theorem weak_rational : D.X.weak ν = D.X.rationalWeak := by
  funext U
  simp only [Coefficient.Source.weak,Coefficient.Source.rationalWeak,D.newton_eq]

end Spectral.Unprojected
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheScalarOnTheTopExteriorPowerAfterAnyIteration
section


/-! # The semilinear determinant under iteration -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv

variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra ℚ_[p] F]
    {n : ℕ} (P : Source ℚ_[p] F n) (U : Submodule P.K P.V)
open Jacquet

open Matrix
variable {ι : Type v} [Fintype ι] [DecidableEq ι] (h : P.stableUnderFrobenius U) (b : Basis ι P.K U)

attribute [local instance] overBase tower_base

def exteriorScalar (m : ℕ) : P.K :=
  b.det (⇑(P.rationalFrob U h ^ m) ∘ b)

theorem exterior_zero : P.exteriorScalar U h b 0 = 1 := by
  rw [exteriorScalar,pow_zero]
  exact b.det_self

theorem exterior_one : P.exteriorScalar U h b 1 = b.det (P.rationalFrob U h ∘ b) := by
  rw [exteriorScalar,pow_one]

theorem exterior_step (m : ℕ) :
    P.exteriorScalar U h b (m+1) = P.exteriorScalar U h b 1 * P.σ (P.exteriorScalar U h b m) := by
  rw [P.exterior_one,exteriorScalar,pow_succ']
  exact P.frob_wedge U h b (⇑(P.rationalFrob U h ^ m) ∘ b)

theorem exterior_linear :
    P.exteriorScalar U h b (P.f * P.k) =
    LinearMap.det (P.linearPower.restrict (P.power_stable h)) := by
  rw [exteriorScalar,P.rational_linear_power]
  change b.det (⇑(P.linearPower.restrict (P.power_stable h)) ∘ b) = _
  rw [Basis.det_comp,Basis.det_self,mul_one]

theorem exterior_ne_zero (m : ℕ) : P.exteriorScalar U h b m ≠ 0 := by
  have h₁ : P.exteriorScalar U h b 1 ≠ 0 := by
    have hp : 0 < P.f * P.k := Nat.mul_pos P.residue (Nat.pos_of_ne_zero P.pos)
    have ht := P.det_iterate_ne_zero U h
    rw [← P.exterior_linear U h b,← Nat.succ_pred_eq_of_pos hp,P.exterior_step] at ht
    exact left_ne_zero_of_mul ht
  induction m with
  | zero => rw [P.exterior_zero];exact one_ne_zero
  | succ m ih => rw [P.exterior_step];exact mul_ne_zero h₁ ((map_ne_zero P.σ).mpr ih)

end BUFM.Periods.Weil.Splitting.Coefficient.Source

end
end


-- Positive.ValuationOfTheSemilinearDeterminantAndItsIterates
section



/-! # Valuation of the scalar on the determinant line -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Unprojected
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}

variable (D : Unprojected κ ν Φ M)

open Coefficient.Source
attribute [local instance] overBase tower_base
variable (U : Submodule D.X.K D.X.V) (h : D.X.stableUnderFrobenius U)
    {J : Type v} [Fintype J] [DecidableEq J] (b : Basis J D.X.K U)

theorem iterate_index (m : ℕ) :
    ν.val (algebraMap D.X.K F (D.X.exteriorScalar U h b m)) =
      (m : ℚ) * ν.val (algebraMap D.X.K F (D.X.exteriorScalar U h b 1)) := by
  induction m with
  | zero => rw [exterior_zero,map_one,ν.trivial,Nat.cast_zero,zero_mul]
  | succ m ih =>
    have hn := D.X.exterior_ne_zero U h b
    rw [exterior_step,map_mul,ν.product _ _ ((map_ne_zero _).mpr (hn 1))
      ((map_ne_zero _).mpr ((map_ne_zero D.X.σ).mpr (hn m))),D.same_value _ _ (hn m),
      ih,Nat.cast_succ,add_mul,one_mul,add_comm]

theorem degree_exterior :
    D.X.degreeN ν U h =
      D.X.f * ν.val (algebraMap D.X.K F (b.det (D.X.rationalFrob U h ∘ b))) := by
  have hp : ((D.X.f * D.X.k : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero D.X.residue.ne' D.X.pos)
  rw [degreeN,← D.X.exterior_linear U h b,D.iterate_index,exterior_one,
    mul_left_comm, mul_div_cancel_left₀ _ hp]

end Spectral.Unprojected
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheCanonicalDegreeOfTheDeterminantLine
section


/-! # The Newton number of the determinant line in any basis -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv

variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra ℚ_[p] F]
    {n : ℕ} (P : Source ℚ_[p] F n) (U : Submodule P.K P.V)
open Jacquet

open Matrix
variable {ι : Type v} [Fintype ι] [DecidableEq ι] (h : P.stableUnderFrobenius U) (b : Basis ι P.K U)

attribute [local instance] overBase tower_base

def orderAtP (t : P.K) : ℚ :=
  ((Algebra.norm ℚ_[p] t).valuation : ℚ) / (finrank ℚ_[p] P.K : ℚ)

def detDegree : ℚ :=
  P.orderAtP (b.det (P.rationalFrob U h ∘ b))

def newton : ℚ :=
  P.detDegree U h (Module.finBasis P.K U)

end BUFM.Periods.Weil.Splitting.Coefficient.Source

namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Unprojected
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}

variable (D : Unprojected κ ν Φ M)

open Coefficient.Source
attribute [local instance] overBase tower_base
variable (U : Submodule D.X.K D.X.V) (h : D.X.stableUnderFrobenius U)
    {J : Type v} [Fintype J] [DecidableEq J] (b : Basis J D.X.K U)

theorem order_normalized {x : D.X.K} (hx : x ≠ 0) :
    D.X.orderAtP x = D.X.f * ν.val (algebraMap D.X.K F x) := by
  haveI := D.fixed_degree
  rw [orderAtP,D.val_norm x hx,mul_div_cancel_left₀ _ (by exact_mod_cast Module.finrank_pos.ne')]

theorem order_p : D.X.orderAtP (p : D.X.K) = 1 := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hv := D.val_rational _ hp
  rw [map_natCast,Padic.valuation_p,Int.cast_one] at hv
  have he : (p : D.X.K) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ_[p] D.X.K)]
    exact (map_ne_zero _).mpr hp
  rw [D.order_normalized he,map_natCast,hv]

theorem determinant_degree : D.X.detDegree U h b = D.X.rationalNewton U h := by
  have ht := D.X.exterior_ne_zero U h b 1
  rw [exterior_one] at ht
  rw [detDegree,D.order_normalized ht,← D.degree_exterior U h b,D.newton_eq]

theorem choice_free : D.X.detDegree U h b = D.X.newton U h := by
  rw [Coefficient.Source.newton,D.determinant_degree,D.determinant_degree]

end Spectral.Unprojected
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.EveryIntegerStepOfTheFilteredPeriodModule
section



/-! # All integer steps of the filtration and the induced Hodge numbers -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv

variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra ℚ_[p] F]
    {n : ℕ} (P : Source ℚ_[p] F n) (U : Submodule P.K P.V)
open Jacquet

open Matrix
variable {ι : Type v} [Fintype ι] [DecidableEq ι] (h : P.stableUnderFrobenius U) (b : Basis ι P.K U)



structure AllSteps where
  step : ℤ → Submodule P.L (P.L ⊗[P.K] P.V)
  mono : Antitone step
  atNat : ∀ j : ℕ, step j = P.fil j

namespace AllSteps
variable {P} (H : P.AllSteps)

def size {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    (M A B : Submodule L V) := finrank L ((M ⊓ A : Submodule L V) ⧸
    (M ⊓ B : Submodule L V).submoduleOf (M ⊓ A))

def jump (U : Submodule P.K P.V) (j : ℤ) : ℕ :=
  size (U.baseChange P.L) (H.step j) (H.step (j+1))

def hodge (U : Submodule P.K P.V) : ℚ :=
  ∑ᶠ j : ℤ, (j : ℚ) * H.jump U j

theorem jump_nat (U : Submodule P.K P.V) (j : ℕ) :
    H.jump U j = quotientRank (U.baseChange P.L) P.fil j := by
  rw [jump,← Nat.cast_add_one,H.atNat,H.atNat]
  rfl

theorem same_size {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (M A : Submodule L V) : size M A A = 0 := by
  let N := M ⊓ A
  change finrank L (N ⧸ N.submoduleOf N) = 0
  have hx : N.submoduleOf N = ⊤ := by
    ext x
    exact iff_of_true x.property Submodule.mem_top
  rw [hx]
  have hs := (⊤ : Submodule L N).finrank_quotient_add_finrank
  rw [finrank_top] at hs
  omega

theorem jump_zero (U : Submodule P.K P.V) (j : ℤ) (he : H.step (j+1) = H.step j) :
    H.jump U j = 0 := by
  rw [jump,he]
  exact same_size _ _

end AllSteps

end BUFM.Periods.Weil.Splitting.Coefficient.Source

end
end


-- Positive.TheFullIntegerHodgeNumberHasNoOmittedTerms
section


/-! # The full integer Hodge number on every subspace, without a truncation assumption -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.Coefficient.Source
open Module
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
attribute [local instance] RingHomInvPair.of_ringEquiv

variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra ℚ_[p] F]
    {n : ℕ} (P : Source ℚ_[p] F n) (U : Submodule P.K P.V)
open Jacquet

open Finset
namespace AllSteps
variable {P} (H : P.AllSteps) (h₀ : P.fil 0 = ⊤) (hn : P.fil n = ⊥)

include h₀ in
theorem before {i : ℤ} (hi : i ≤ 0) : H.step i = ⊤ := by
  apply top_unique
  rw [← h₀,← H.atNat]
  exact H.mono hi

include hn in
theorem after {i : ℤ} (hi : (n : ℤ) ≤ i) : H.step i = ⊥ := by
  apply bot_unique
  rw [← hn,← H.atNat]
  exact H.mono hi

include h₀ hn in
theorem range_bound (U : Submodule P.K P.V) (i : ℤ) (hi : H.jump U i ≠ 0) :
    0 ≤ i ∧ i < (n : ℤ) := by
  constructor
  · by_contra! he
    exact hi (H.jump_zero _ _ ((H.before h₀ (by omega)).trans (H.before h₀ (by omega)).symm))
  by_contra! he
  exact hi (H.jump_zero _ _ ((H.after hn (by omega)).trans (H.after hn he).symm))

include h₀ hn in
theorem hodge_number (U : Submodule P.K P.V) : H.hodge U = P.degreeH U := by
  let g := fun j : ℤ ↦ (j : ℚ) * H.jump U j
  have hs : Function.support g ⊆ ((range n).image (fun i : ℕ ↦ (i : ℤ)) : Finset ℤ) := by
    intro j hj
    have hx : H.jump U j ≠ 0 := by
      intro hz
      exact hj (by simp [g,hz])
    obtain ⟨ha,hb⟩ := H.range_bound h₀ hn U j hx
    exact mem_image.mpr ⟨j.toNat,mem_range.mpr (by omega),Int.toNat_of_nonneg ha⟩
  rw [hodge,finsum_eq_sum_of_support_subset g hs,
    sum_image (fun _ _ _ _ e ↦ Int.ofNat_inj.mp e),degreeH]
  simp only [g,Int.cast_natCast,H.jump_nat]

def admissibleTest (A : Submodule P.K P.V) : Prop :=
  ∃ h : P.stableUnderFrobenius A, (∀ x ∈ A, P.monodromy x ∈ A) ∧
    H.hodge A = P.newton A h ∧
    ∀ C ≤ A, ∀ hc : P.stableUnderFrobenius C, (∀ x ∈ C, P.monodromy x ∈ C) →
      H.hodge C ≤ P.newton C hc
end AllSteps

end BUFM.Periods.Weil.Splitting.Coefficient.Source

end
end


-- Positive.LiftingACanonicalComparisonFromTheAssociatedGraded
section


/-! # From maps on the associated graded to ambient linear maps -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.GradedSpace
open Module Finset
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V]
    {C : Type v} [Field C] [Algebra L C]
    {Z : Type w} [AddCommGroup Z] [Module C Z] [Module L Z] [IsScalarTower L C Z]
    (A : ℤ → Submodule L V)

abbrev degree (j : ℤ) := (A j) ⧸ (A (j+1)).submoduleOf (A j)

def projection (j : ℤ) : A j →ₗ[L] degree A j :=
  ((A (j+1)).submoduleOf (A j)).mkQ

theorem onto (j : ℤ) : Function.Surjective (projection A j) :=
  Submodule.mkQ_surjective _

theorem kills (j : ℤ) {x : A j} (hx : x.val ∈ A (j+1)) : projection A j x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr hx

variable {A} {j : ℤ} (f : C ⊗[L] degree A j →ₗ[C] Z)

def onStep : A j →ₗ[L] Z :=
  (f.restrictScalars L).comp ((TensorProduct.mk L C _ 1).comp (projection A j))

def extension : V →ₗ[L] Z :=
  Classical.choose (LinearMap.exists_extend (onStep f))

theorem extends_on (x : A j) :
    extension f x.val = f ((1:C) ⊗ₜ[L] projection A j x) := by
  have e := Classical.choose_spec (LinearMap.exists_extend (onStep f))
  exact DFunLike.congr_fun e x

theorem annihilates (ha : Antitone A) (x : V) (hx : x ∈ A (j+1)) :
    extension f x = 0 := by
  let u : A j := ⟨x,ha (by omega : j ≤ j+1) hx⟩
  change extension f u.val = 0
  rw [extends_on,kills A j (x:=u) hx,TensorProduct.tmul_zero,map_zero]

end BUFM.Periods.Weil.RationalDescent.GradedSpace

end
end


-- Positive.ExtendingTheMapInducedOnAFilteredQuotient
section


/-! # Extending the linear maps on all graded quotients -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

theorem descend {L Y : Type u} [Field L] [AddCommGroup Y] [Module L Y]
    {B : Type w} {Z : Type (max u w)} [Field B] [Algebra L B] [AddCommGroup Z] [Module B Z] [Module L Z]
    [IsScalarTower L B Z] (f : ℤ → Submodule L Y)
    (m : ∀ n, f n →ₗ[L] Z) (hm : ∀ n, (f (n+1)).submoduleOf (f n) ≤ LinearMap.ker (m n)) :
    ∃ g : ∀ n, B ⊗[L] GradedSpace.degree f n →ₗ[B] Z, ∀ n (y : f n),
      g n ((1:B) ⊗ₜ[L] GradedSpace.projection f n y) = m n y := by
  let w (n : ℤ) : GradedSpace.degree f n →ₗ[L] Z :=
    ((f (n+1)).submoduleOf (f n)).liftQ (m n) (hm n)
  refine ⟨fun n ↦ LinearMap.liftBaseChange B (w n),?_⟩
  intro n y
  rw [LinearMap.liftBaseChange_tmul,one_smul]
  rfl

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ChangingTheLiftInTheCoefficientsOfAFrobeniusModule
section


/-! # Changing a geometric lift by an element fixing the unramified field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 460000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open scoped Classical
variable [Algebra ℚ_[p] F] [Normal ℚ_[p] F]


variable {Ψ : Matrix (Fin n) (Fin n) F}

section
variable [Algebra ℚ_[p] F]

def chooseLift (P : Coefficient.Source ℚ_[p] F n) (i : P.H)
    (h : i.val.restrictNormal P.K = 1) : Coefficient.Source ℚ_[p] F n :=
  { P with
    lift := i * P.lift
    geometric := by
      let r := AlgEquiv.restrictNormalHom (F:=ℚ_[p]) (K₁:=P.E) P.K
      change r (i.val * P.lift.val) = _
      rw [map_mul,show r i.val = 1 from h,one_mul]
      exact P.geometric }

end

def Unprojected.changeLift (Y : Unprojected κ ν Φ M)
    (i : Y.X.H) (h : i.val.restrictNormal Y.X.K = 1)
    (hi : ∀ z, Y.X.read (Y.X.op i z) = Ψ *ᵥ Y.X.read z) :
    Unprojected κ ν (Ψ * Φ) M where
  field := Y.field
  agrees := Y.agrees
  unit := Y.unit
  X := chooseLift Y.X i h
  spans := Y.spans
  degree := Y.degree
  relation := Y.relation
  geometric z := by
    change Y.X.read (Y.X.op (i * Y.X.lift) (Y.X.φ^[Y.X.f] z)) =
      (Ψ * Φ) *ᵥ Y.X.read z
    rw [Y.X.compose,hi,Y.geometric,Matrix.mulVec_mulVec]
  nil := Y.nil

end Spectral
end BUFM.Periods.Weil.Splitting

end
end
