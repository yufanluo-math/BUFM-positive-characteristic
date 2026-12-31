import CoreBatch10381
import CoreBatch10319
import CoreBatch10371
import CoreBatch10368
import CoreBatch10326


-- Positive.AFunctionalForEvaluatingALineQuotient
section


/-! # A linear functional cutting out a nonzero vector in the quotient line -/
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

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Fintype ι] [DecidableEq ι] [Group G] [Group H]

variable {S : Type u} [CommRing S] [Algebra k S]
    {A B : Submodule E (ι → E)}
    (i : R →ₐ[k] S) (j : E →ₐ[k] S) (ℓ : (ι → E) →ₗ[E] E)

omit [Fintype ι] [DecidableEq ι] in
theorem line_coordinate (hab : A ≤ B) (hd : finrank E B = finrank E A + 1) :
    ∃ ℓ : (ι → E) →ₗ[E] E, (∀ x ∈ A, ℓ x = 0) ∧ ∃ y ∈ B, ℓ y = 1 := by
  obtain ⟨y,hy,hu⟩ := one_more hab hd
  let b := Module.Free.chooseBasis E ((ι → E) ⧸ A)
  have he : ∃ t, b.coord t (A.mkQ y) ≠ 0 := by
    by_contra! hh
    apply hu
    rw [← Submodule.Quotient.mk_eq_zero]
    apply b.repr.injective
    rw [map_zero]
    exact Finsupp.ext hh
  obtain ⟨t,ht⟩ := he
  let m := (b.coord t).comp A.mkQ
  refine ⟨(m y)⁻¹ • m,fun x hx ↦ ?_,y,hy,?_⟩
  · have hz : A.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero A).mpr hx
    rw [LinearMap.smul_apply,show m x = 0 by rw [show m x = b.coord t (A.mkQ x) from rfl,
      hz,map_zero],smul_zero]
  · exact inv_mul_cancel₀ (show m y ≠ 0 from ht)

def project :
    (R ⊗[k] (ι → E)) →ₗ[k] S :=
  (Algebra.TensorProduct.productMap i j).toLinearMap.comp
    (TensorProduct.map LinearMap.id (ℓ.restrictScalars k))

omit [Fintype ι] [DecidableEq ι] in
theorem project_tmul (a : R) (x : ι → E) :
    project i j ℓ (a ⊗ₜ[k] x) = i a * j (ℓ x) := by
  unfold project
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem project_smul (a : R) (x : R ⊗[k] (ι → E)) :
    project i j ℓ (a • x) = i a * project i j ℓ x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,mul_zero]
  | tmul b y => rw [smul_tmul',project_tmul,project_tmul,smul_eq_mul,map_mul,mul_assoc]
  | add _ _ h h' => rw [smul_add,map_add,h,h',map_add,mul_add]

end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheQuotientPeriodsGenerateTheUnitIdeal
section


/-! # The projected periods kill the lower subspace and generate the unit ideal -/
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

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

variable {S : Type u} [CommRing S] [Algebra k S]
    {A B : Submodule E (ι → E)}
    (i : R →ₐ[k] S) (j : E →ₐ[k] S) (ℓ : (ι → E) →ₗ[E] E)

variable {b : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))}

theorem project_zero (h : ∀ x ∈ A, ℓ x = 0)
    {z : R ⊗[k] (ι → E)} (hz : z ∈ (A.restrictScalars k).baseChange R) :
    project i j ℓ z = 0 := by
  rw [generators] at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,hx,rfl⟩ := hy
    rw [TensorProduct.mk_apply,project_tmul,h x hx,map_zero,mul_zero]
  | zero => exact map_zero _
  | add _ _ _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | smul a x _ hx => rw [project_smul,hx,mul_zero]

theorem project_generates (h : Matched b C (B.restrictScalars k))
    (hy : ∃ y ∈ B, ℓ y = 1) :
    Ideal.span (Set.range fun x : C ↦ project i j ℓ (value b x.val)) = ⊤ := by
  let J := Ideal.span (Set.range fun x : C ↦ project i j ℓ (value b x.val))
  have hJ : ∀ z ∈ (B.restrictScalars k).baseChange R, project i j ℓ z ∈ J := by
    intro z hz
    rw [h.span] at hz
    induction hz using Submodule.span_induction with
    | mem y hu =>
      obtain ⟨x,hx,rfl⟩ := hu
      exact Ideal.subset_span ⟨⟨x,hx⟩,rfl⟩
    | zero => rw [map_zero]; exact J.zero_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact J.add_mem ha hb
    | smul a x _ hx => rw [project_smul]; exact J.mul_mem_left _ hx
  obtain ⟨x,hx,hℓ⟩ := hy
  have h₁ := hJ _ (Submodule.tmul_mem_baseChange_of_mem 1
    (show x ∈ B.restrictScalars k from hx))
  rw [project_tmul,hℓ,map_one,map_one,mul_one] at h₁
  exact (Ideal.eq_top_iff_one J).mpr h₁

theorem project_coefficient (a : E) (z : R ⊗[k] (ι → E)) :
    project i j ℓ (operate (AlgHom.id k R) (scalarOp k ι a) z) = j a * project i j ℓ z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,mul_zero]
  | tmul x y =>
    rw [operate_tmul,project_tmul,project_tmul]
    change i x * j (ℓ (a • y)) = _
    rw [map_smul,smul_eq_mul,map_mul,mul_left_comm]
  | add _ _ h h' => rw [map_add,map_add,h,h',map_add,mul_add]

end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheSemilinearActionOnTheProjectedPeriod
section


/-! # Semilinear equivariance on the projected period of a scalar quotient -/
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

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Fintype ι] [DecidableEq ι] [Group G] [Group H]

variable {S : Type u} [CommRing S] [Algebra k S]
    {A B : Submodule E (ι → E)}
    (i : R →ₐ[k] S) (j : E →ₐ[k] S) (ℓ : (ι → E) →ₗ[E] E)

variable {b : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))}
    {r : G →* Matrix ι ι E} {δ : G →* E}

theorem project_descent (h : ∀ x ∈ A, ℓ x = 0) (hs : ByScalar r A B δ) (g : G)
    (σ : R →ₐ[k] R) (τ : S →+* S)
    (hi : ∀ x, τ (i x) = i (σ x)) (hj : ∀ a, τ (j a) = j a)
    {z : R ⊗[k] (ι → E)} (hz : z ∈ (B.restrictScalars k).baseChange R) :
    project i j ℓ (operate σ (matrixOp k r g) z) =
      j (δ g) * τ (project i j ℓ z) := by
  rw [generators] at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,hx,rfl⟩ := hy
    have he := h _ (hs g x hx)
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
    rw [TensorProduct.mk_apply,operate_tmul,project_tmul,project_tmul,
      map_one,map_one,one_mul,one_mul,hj]
    change j (ℓ (r g *ᵥ x)) = _
    rw [he,map_mul]
  | zero => rw [map_zero,map_zero,map_zero,mul_zero]
  | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,map_add,mul_add]
  | smul a x _ hx =>
    rw [operate_semi,project_smul,hx,project_smul,map_mul,hi,mul_left_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem project_ground (a : K) (v : V) :
    project i j ℓ (value b (a • v)) = i (algebraMap K R a) * project i j ℓ (value b v) := by
  have he : (1:R) ⊗ₜ[K] (a • v) = algebraMap K R a • ((1:R) ⊗ₜ[K] v) := by
    rw [← TensorProduct.smul_tmul,smul_tmul',Algebra.smul_def,smul_eq_mul]
  rw [value,he,map_smul,project_smul]
  rfl

end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TwoEmbeddingsIntoThePolynomialPeriodRing
section



/-! # The comparison maps into the semistable ring with coefficients -/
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

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Fintype ι] [DecidableEq ι] [Group G] [Group H]


open Polynomial
open BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open Splitting.Spectral.CharacterPeriods
variable (E) (γ : R →ₐ[k] R) (u₀ : R)

def extendRing : R[X] →ₐ[k] (E ⊗[k] R)[X] :=
  mapAlgHom Algebra.TensorProduct.includeRight

def extendCoefficient (k R : Type*) [Field k] [CommRing R] [Algebra k R]
    [Algebra k E] : E →ₐ[k] (E ⊗[k] R)[X] :=
  CAlgHom.comp Algebra.TensorProduct.includeLeft

theorem on_constant (x : R) :
    extendRing (k:=k) E (Polynomial.C x) = Polynomial.C (1 ⊗ₜ[k] x) := by
  change Polynomial.map _ (Polynomial.C _) = _
  rw [map_C]
  rfl

theorem on_X :
    extendRing (k:=k) (R:=R) E X = X := map_X _

def localAction : R[X] →ₐ[k] R[X] :=
  ((aeval (R:=R) (X + Polynomial.C u₀)).restrictScalars k).comp (mapAlgHom γ)

theorem local_constant (x : R) :
    localAction γ u₀ (Polynomial.C x) = Polynomial.C (γ x) := by
  change aeval (X + Polynomial.C u₀) (Polynomial.map γ.toRingHom (Polynomial.C x)) = _
  rw [map_C,aeval_C]
  rfl

theorem local_X : localAction γ u₀ X = X + Polynomial.C u₀ := by
  change aeval (X + Polynomial.C u₀) (Polynomial.map γ.toRingHom X) = _
  rw [map_X,aeval_X]

end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.EquivarianceOfTheTwoCoefficientEmbeddings
section


/-! # Equivariance of the two maps into the polynomial period ring -/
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

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Fintype ι] [DecidableEq ι] [Group G] [Group H]


open Polynomial
open BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open BUFM.PositiveBG.SinglePlace.OrdinaryGrading.PeriodMinors
open Splitting.Spectral.CharacterPeriods
variable (E) (γ : R →ₐ[k] R) (u₀ : R)

theorem extend_action (x : R[X]) :
    semistable E γ u₀ (extendRing E x) = extendRing E (localAction γ u₀ x) := by
  have h : (semistable E γ u₀).comp (extendRing E).toRingHom =
      (extendRing E).toRingHom.comp (localAction γ u₀).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change semistable E γ u₀ (extendRing E (Polynomial.C a)) =
        extendRing E (localAction γ u₀ (Polynomial.C a))
      rw [on_constant,semistable_constant,local_constant,on_constant]
      rfl
    change semistable E γ u₀ (extendRing E X) = extendRing E (localAction γ u₀ X)
    rw [on_X,local_X,map_add,on_constant,on_X]
    unfold semistable
    change (Polynomial.map _ X).comp _ = _
    rw [map_X,X_comp]
  exact DFunLike.congr_fun h x

theorem extend_fixed (x : E) :
    semistable E γ u₀ (extendCoefficient E k R x) = extendCoefficient E k R x := by
  change semistable E γ u₀ (Polynomial.C (x ⊗ₜ[k] (1:R))) = Polynomial.C (x ⊗ₜ[k] (1:R))
  rw [semistable_constant]
  change Polynomial.C (x ⊗ₜ[k] γ 1) = _
  rw [map_one]

end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.AComparisonOnTheUnderlyingRationalRepresentation
section


/-! # A single comparison on the underlying rational representation -/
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

def ringOver (j : Y.X.K →ₐ[ℚ_[p]] R) : Algebra Y.X.K R[X] :=
  (Polynomial.C.comp j.toRingHom).toAlgebra

abbrev rationalProblem (Y : Description κ ν Φ M) (j : Y.X.K →ₐ[ℚ_[p]] R)
    (r : G →* Matrix (Numbered.{u} n) (Numbered.{u} n) Y.X.E) :=
  letI := ringOver (Y:=Y) j
  RationalDescent.Rational (K:=Y.X.K) (V:=Y.X.V) ℚ_[p] R[X] (fun a x ↦ Y.X.act a x)
    (fun t x ↦ Y.X.op t x) r Y.period.weak

structure Ambient (Y : Description κ ν Φ M) (u₁ : I →* G)
    (S : I → R →ₐ[ℚ_[p]] R) (c : I → R)
    (r : G →* Matrix (Numbered.{u} n) (Numbered.{u} n) Y.X.E) where
  j : Y.X.K →ₐ[ℚ_[p]] R
  rational : rationalProblem Y j r
  ramified : letI := ringOver (Y:=Y) j
             ∀ t, rational.σ (u₁ t) = localAction (S t) (c t)

namespace Ambient
variable (D : Y.Ambient u₁ S c model)

def restriction : I →* Y.X.H :=
  letI := ringOver (Y:=Y) D.j
  D.rational.π.comp u₁

def restore :
    Y.gradedObjects ≃o {B : Submodule Y.X.E (Numbered.{u} n → Y.X.E) // Stable model B} :=
  letI := ringOver (Y:=Y) D.j
  D.rational.objects

omit [TopologicalSpace I] [TopologicalSpace F] in
theorem dimensions (U : Y.gradedObjects) :
    finrank Y.X.K U.val = finrank ℚ_[p] Y.X.E * finrank Y.X.E (D.restore U).val := by
  letI := ringOver (Y:=Y) D.j
  exact D.rational.dimension U

end Ambient
end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheProjectionOfTheAmbientComparison
section


/-! # Projection of the ambient comparison on the coefficient line -/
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

namespace Ambient
variable (D : Y.Ambient u₁ S c model)
    {U W : Y.gradedObjects} {δ : G →* Y.X.E}
    (ℓ : (Numbered.{u} n → Y.X.E) →ₗ[Y.X.E] Y.X.E)

def row : Y.X.V →+ (Y.X.E ⊗[ℚ_[p]] R)[X] :=
  letI := ringOver (Y:=Y) D.j
  let b := D.rational.e
  let i := extendRing (k:=ℚ_[p]) (R:=R) Y.X.E
  let j := extendCoefficient Y.X.E ℚ_[p] R
  ((RationalDescent.project i j ℓ).toAddMonoidHom).comp
    (b.toLinearMap.toAddMonoidHom.comp (TensorProduct.mk Y.X.K R[X] Y.X.V 1).toAddMonoidHom)

theorem ground (a : Y.X.K) (x : Y.X.V) :
    D.row ℓ (a • x) = Polynomial.C (1 ⊗ₜ[ℚ_[p]] D.j a) * D.row ℓ x := by
  letI := ringOver (Y:=Y) D.j
  let i := extendRing (k:=ℚ_[p]) (R:=R) Y.X.E
  let j := extendCoefficient Y.X.E ℚ_[p] R
  have he := RationalDescent.project_ground (b:=D.rational.e) i j ℓ a x
  rw [show i (algebraMap Y.X.K R[X] a) =
    Polynomial.C (1 ⊗ₜ[ℚ_[p]] D.j a) from on_constant Y.X.E (D.j a)] at he
  exact he

theorem scalar (a : Y.X.E) (x : Y.X.V) :
    D.row ℓ (Y.X.act a x) =
      Polynomial.C (algebraMap Y.X.E (Y.X.E ⊗[ℚ_[p]] R) a) * D.row ℓ x := by
  letI := ringOver (Y:=Y) D.j
  let i := extendRing (k:=ℚ_[p]) (R:=R) Y.X.E
  let j := extendCoefficient Y.X.E ℚ_[p] R
  have he := RationalDescent.project_coefficient i j ℓ a (value D.rational.e x)
  rw [D.rational.coefficients] at he
  exact he

end Ambient
end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.InertiaAndTheImageOfAQuotientPeriod
section


/-! # Inertia and the image of a period of a quotient line -/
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
variable {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {ψ : G →* ℚ_[p]ˣ}
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}




open RationalDescent Polynomial
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 650000
variable {model : G →* Matrix (Numbered.{u} n) (Numbered.{u} n) Y.X.E}

namespace Ambient
variable (D : Y.Ambient u₁ S c model)
    {U W : Y.gradedObjects} {δ : G →* Y.X.E}
    (ℓ : (Numbered.{u} n → Y.X.E) →ₗ[Y.X.E] Y.X.E)

theorem vanishes (h : ∀ x ∈ (D.restore U).val, ℓ x = 0) (x : Y.X.V) (hx : x ∈ U.val) :
    D.row ℓ x = 0 := by
  letI := ringOver (Y:=Y) D.j
  let i := extendRing (k:=ℚ_[p]) (R:=R) Y.X.E
  let j := extendCoefficient Y.X.E ℚ_[p] R
  exact RationalDescent.project_zero i j ℓ h (((D.rational.match_objects U).left _).mpr hx)

theorem generates (h : ∃ y ∈ (D.restore W).val, ℓ y = 1) :
    Ideal.span (Set.range fun x : W.val ↦ D.row ℓ x.val) = ⊤ := by
  letI := ringOver (Y:=Y) D.j
  let i := extendRing (k:=ℚ_[p]) (R:=R) Y.X.E
  let j := extendCoefficient Y.X.E ℚ_[p] R
  exact RationalDescent.project_generates i j ℓ (D.rational.match_objects W) h

theorem action (h : ∀ x ∈ (D.restore U).val, ℓ x = 0)
    (hs : ByScalar model (D.restore U).val (D.restore W).val δ)
    (t : I) (x : Y.X.V) (hx : x ∈ W.val) :
    D.row ℓ (Y.X.op (D.restriction t) x) =
      Polynomial.C (algebraMap Y.X.E (Y.X.E ⊗[ℚ_[p]] R) (δ (u₁ t))) *
        semistable Y.X.E (S t) (c t) (D.row ℓ x) := by
  letI := ringOver (Y:=Y) D.j
  let i := extendRing (k:=ℚ_[p]) (R:=R) Y.X.E
  let j := extendCoefficient Y.X.E ℚ_[p] R
  have he := RationalDescent.project_descent i j ℓ h hs (u₁ t) (localAction (S t) (c t))
    (semistable Y.X.E (S t) (c t))
    (extend_action Y.X.E (S t) (c t)) (extend_fixed Y.X.E (S t) (c t))
    (((D.rational.match_objects W).left x).mpr hx)
  rw [← D.ramified, D.rational.descent] at he
  exact he

end Ambient
end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.EveryQuotientPeriodFromOneComparison
section


/-! # A comparison on every scalar quotient from a single rational comparison -/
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
variable {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {ψ : G →* ℚ_[p]ˣ}
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}




open RationalDescent Polynomial
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 650000
variable {model : G →* Matrix (Numbered.{u} n) (Numbered.{u} n) Y.X.E}

namespace Ambient
variable (D : Y.Ambient u₁ S c model)
    {U W : Y.gradedObjects} {δ : G →* Y.X.E}
    (ℓ : (Numbered.{u} n → Y.X.E) →ₗ[Y.X.E] Y.X.E)

theorem quotient (h : U ≤ W)
    (hd : finrank Y.X.E (D.restore W).val = finrank Y.X.E (D.restore U).val + 1)
    (hs : ByScalar model (D.restore U).val (D.restore W).val δ) :
    Nonempty (Y.SpanningLine S c (δ.comp u₁) D.restriction
      (Y.toGraded.symm U) (Y.toGraded.symm W)) := by
  obtain ⟨a,ha,he⟩ := line_coordinate (A:=(D.restore U).val) (B:=(D.restore W).val)
    (D.restore.monotone h) hd
  exact ⟨{
    j := D.j
    read := (D.row a).comp W.val.subtype.toAddMonoidHom
    kill := fun x hx ↦ D.vanishes a ha x.val hx
    base := fun t x ↦ D.ground a t x.val
    coeff := fun x t ↦ D.scalar a t x.val
    generates := D.generates a he
    equivariant := fun t x ↦ D.action a ha hs t x.val x.prop
  }⟩

end Ambient
end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheRationalComparisonAndItsLabelledGrading
section


/-! # Rational comparison together with the labelled filtration of line quotients -/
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

structure RationalComparison (Y : Description κ ν Φ M)
    (s : G →* Matrix (Fin n) (Fin n) F) (u₁ : I →* G)
    (S : I → R →ₐ[ℚ_[p]] R) (c : I → R)
    (F₀ : IntermediateField ℚ_[p] (A p))
    (d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p) where
  model : G →* Matrix (Numbered.{u} n) (Numbered.{u} n) Y.X.E
  realizes : ∀ g, (algebraMap Y.X.E F).mapMatrix (model g) = reorder Equiv.ulift.{u}.symm s g
  diagram : Y.Ambient u₁ S c model
  locally : IsLocallyConstant diagram.restriction
  unramified : ∀ t, (diagram.restriction t).val.restrictNormal Y.X.K = 1
  labels : ∀ (C D : Y.gradedObjects) (δ : G →* Y.X.E), C ≤ D →
    finrank Y.X.E (diagram.restore D).val = finrank Y.X.E (diagram.restore C).val + 1 →
    Weil.ByScalar model (diagram.restore C).val (diagram.restore D).val δ →
    (∃ w : (Y.X.E →ₐ[ℚ_[p]] A p) → ℤ,
      (∀ σ, CoefficientLabels.has F₀ d (δ.comp u₁) σ (w σ)) ∧
      ∀ j : ℕ, finrank Y.X.L (Y.onQuotient C.val D.val j) =
        (Finset.univ.filter (fun i ↦ (j:ℤ) ≤ w i)).card)

def RationalComparison.graded (Z : Y.RationalComparison s u₁ S c F₀ d)
    (hc : ∀ i j, Continuous (fun g ↦ s (u₁ g) i j)) :
    Y.GradedComparison s u₁ S c F₀ d where
  restrict := Z.diagram.restriction
  locally := Z.locally
  unramified := Z.unramified
  continuous := hc
  model := Z.model
  realizes := Z.realizes
  objects := Z.diagram.restore
  dimension := Z.diagram.dimensions
  line C D δ h hd hs :=
    ⟨Z.labels C D δ h hd hs, Z.diagram.quotient h hd hs⟩

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.RestrictingTheComparisonToTheSemistableField
section



/-! # The subgroup fixing the normal coefficients acts over the field of semistability -/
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
variable {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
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

def respects (d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p) :=
  ∃ a : Y.X.E →ₐ[ℚ_[p]] A p, ∀ t x, d t (a x) = a ((D.restriction t).val x)

omit [Nontrivial R] in
theorem respects.kernel (h : D.respects d) (t : I) (ht : fixes F₀ Y.X.E (d t)) :
    D.restriction t = 1 := by
  obtain ⟨a,ha⟩ := h
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  exact a.injective ((ha t x).symm.trans (ht.2 a x))

def hodge (d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p) : Prop :=
  letI := ringOver (Y:=Y) D.j
  ∀ (C T : Submodule Y.X.K Y.X.V), Y.period.weak C → Y.period.weak T → C ≤ T →
    ∀ (U V : Submodule ℚ_[p] (Numbered.{u} n → Y.X.E)),
      RationalDescent.Matched D.rational.e C U → RationalDescent.Matched D.rational.e T V →
      overKernel D.rational.π model U → overKernel D.rational.π model V → U ≤ V →
      onPiece d u₁ model D.rational.π U V
        (fun j ↦ finrank Y.X.L (Y.onQuotient C T j))

end Ambient
end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.AllLabelledJumpsFromRationalSubquotientComparison
section


/-! # Labelled jumps on all lines from the rational subquotient comparison -/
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
variable {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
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

theorem labels (he : D.respects d) (ht : D.hodge d)
    (C T : Y.gradedObjects) (δ : G →* Y.X.E) (h : C ≤ T)
    (hd : finrank Y.X.E (D.restore T).val = finrank Y.X.E (D.restore C).val + 1)
    (hs : Weil.ByScalar model (D.restore C).val (D.restore T).val δ) :
    ∃ w : (Y.X.E →ₐ[ℚ_[p]] A p) → ℤ,
      (∀ σ, CoefficientLabels.has F₀ d (δ.comp u₁) σ (w σ)) ∧
      ∀ j : ℕ, finrank Y.X.L (Y.onQuotient C.val T.val j) =
        (Finset.univ.filter (fun i ↦ (j:ℤ) ≤ w i)).card := by
  letI := ringOver (Y:=Y) D.j
  have hCT : (D.restore C).val ≤ (D.restore T).val := D.restore.monotone h
  have hz := ht C.val T.val C.prop.2 T.prop.2 h
    ((D.restore C).val.restrictScalars ℚ_[p]) ((D.restore T).val.restrictScalars ℚ_[p])
    (D.rational.match_objects C) (D.rational.match_objects T)
    (fun g _ ↦ (D.restore C).prop g) (fun g _ ↦ (D.restore T).prop g) hCT
  exact hz.labels hCT hd (D.restore T).prop hs (respects.kernel D he)

end Ambient
end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.LocalConstancyOnTheDescentGroupFromFiniteCoefficients
section



/-! # Local constancy of the descent map on inertia from finite coefficients -/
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

variable [TopologicalSpace I] [IsTopologicalGroup I]

theorem restriction_lc (h : D.respects d)
    (hd : ∀ x, ∀ᶠ t in 𝓝 (1 : I), d t x = x) :
    IsLocallyConstant D.restriction := by
  obtain ⟨a,ha⟩ := h
  let b := Module.finBasis ℚ_[p] Y.X.E
  have h1 : ∀ᶠ t in 𝓝 (1 : I), D.restriction t = 1 := by
    filter_upwards [eventually_all.mpr (fun i ↦ hd (a (b i)))] with t ht
    apply Subtype.ext
    apply AlgEquiv.toLinearEquiv_injective
    apply LinearMap.ext_on_range b.span_eq
    intro i
    exact a.injective ((ha t (b i)).symm.trans (ht i))
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  have hr : Tendsto (fun s : I ↦ t⁻¹ * s) (𝓝 t) (𝓝 1) := by
    simpa using (continuous_const.mul continuous_id : Continuous (fun s : I ↦ t⁻¹ * s)).tendsto t
  filter_upwards [hr.eventually h1] with s hs
  rw [map_mul,map_inv,inv_mul_eq_one] at hs
  exact hs.symm

end Ambient
end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheRationalDescentFieldAtTheChosenProlongation
section



/-! # The descent field and its unramified subfield at the chosen prolongation -/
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

variable {d₀ : G →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

def fields (d₀ : G →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p) :=
  letI := ringOver (Y:=Y) D.j
  ∃ a : Y.X.E →ₐ[ℚ_[p]] A p,
    (∀ g x, d₀ g (a x) = a ((D.rational.π g).val x)) ∧
    ∀ x : Y.X.K, a (algebraMap Y.X.K Y.X.E x) ∈ maximalUnramified p

theorem fields.respects (h : D.fields d₀) : D.respects (d₀.comp u₁) := by
  obtain ⟨a,ha,_⟩ := h
  exact ⟨a,fun t ↦ ha (u₁ t)⟩

theorem fields.restrict (h : D.fields d₀)
    (hi : ∀ t, Inertia (d₀ (u₁ t))) (t : I) :
    (D.restriction t).val.restrictNormal Y.X.K = 1 := by
  obtain ⟨a,ha,hk⟩ := h
  apply AlgEquiv.ext
  intro x
  apply (algebraMap Y.X.K Y.X.E).injective
  rw [AlgEquiv.restrictNormal_commutes]
  apply a.injective
  exact (ha (u₁ t) _).symm.trans
    ((OverUnramified.inertia_iff _).mp (hi t) ⟨_,hk x⟩)

end Ambient
end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end
