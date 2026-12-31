import CoreBatch19276
import CoreBatch19217
import CoreBatch19198
import CoreBatch10687
import IActual
import CoreBatch19183
import CoreBatch19249
import CoreBatch19240
import CoreBatch19278
import CoreBatch19280
import CoreBatch19274


-- IFinal
section














-- ISuite
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]

open BUFM.Periods.FilteredDescent
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
open Shared.LocalScalars AtCoefficient.PrimitiveDescent
namespace At
variable (T : At P W) {K V L N : Type u} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    [Field N] [Algebra ℚ_[p] N] [FiniteDimensional ℚ_[p] N]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[ℚ_[p]] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
set_option maxHeartbeats 7800000
set_option maxRecDepth 12000

attribute [local instance] Canonical.restricted Canonical.tower

structure Suite (T : At P W) : Prop where
  agreement : Consistent P
  ratios : basicRatios P
  eigenlog : ∀ g, D.φ (D.c g) = (p:B.R)*D.c g
  difference : ∀ x : B.R, ∃ y, D.φ y-y=x
  graph : BUFM.Periods.Specializations.Ray.Alternative.{0,0,u,0} T.ray
  poles : ∀ y : P.Y, ∃ n : ℕ, W.t^n*y ∈ W.O

variable {T} (S : Suite T)
include S in
theorem Suite.simple_cover
    (b : L →ₐ[ℚ_[p]] RootA) (e : K →ₐ[ℚ_[p]] L) (σ : K ≃ₐ[ℚ_[p]] K)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x=y)
    (j : K →ₐ[ℚ_[p]] ULift.{u} B.R)
    (hσ : ∀ x, copyOp.{u} (Change.frobenius D) (C (j x)) = C (j (σ x))) :
    letI := e.toRingHom.toAlgebra
    letI := (C.comp j.toRingHom).toAlgebra
    ∀ [Algebra K P.Y] (i : rawRing.{u} B →ₐ[K] P.Y) (l : L →ₐ[K] P.Y),
      (∀ x, i x=P.j x) → (∀ y, l y=P.ι (b y)) →
      SimpleCover (Shared.compatibility j σ hσ) i l W.t W.O.toSubring (AtCoefficient.PrimitiveDescent.degree p) := by
  letI := e.toRingHom.toAlgebra
  letI := (C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl
  haveI : IsDomain (rawRing.{u} B) := P.inclusion.isDomain P.j
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hi' : Function.Injective i := by
    intro x y h
    apply P.inclusion
    rwa [←hi,←hi]
  have hl' (a) : l a ∈ W.O := by rw [hl];exact algebraic_integral W _
  have hk (a : K) : algebraMap K P.Y a ∈ W.O := by rw [←l.commutes];exact hl' _
  have hr' := fixed_ratio (b:=b) S.ratios (show ∀ y, b y ∈ maximalUnramified p ↔
    ∃ x, algebraMap K L x = y from he) i l hi hl
  have hg := twists T S.eigenlog i l b hi hl
  have hs := T.lines hσ i hi hk
  have hm := T.moving (j:=j) i hi S.graph
  intro V _ _ _ ψ f hf hb hs' x hne hx
  exact hs'.cover x hne hx hg hi' W.nz W.positive hl' hr' hf hs hm S.poles ⟨1,pow_one _⟩ hb

def smaller (P : ScalarPeriods.{u} D) (W : P.ValuationData) (n : ℕ) : Prop :=
  ∀ {L K : Type u} [Field L] [Field K] [Algebra ℚ_[p] L] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] L] [FiniteDimensional ℚ_[p] K]
    (b : L →ₐ[ℚ_[p]] RootA) (e : K →ₐ[ℚ_[p]] L) (σ : K ≃ₐ[ℚ_[p]] K)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x=y),
    let j := Shared.LocalScalars.natural B b e he
    ∀ hσ : (∀ x, copyOp.{u} (Change.frobenius D) (C (j x)) = C (j (σ x))),
    letI := e.toRingHom.toAlgebra
    letI := (C.comp j.toRingHom).toAlgebra
    ∀ [Algebra K P.Y] (i : rawRing.{u} B →ₐ[K] P.Y) (l : L →ₐ[K] P.Y),
      (∀ x, i x=P.j x) → (∀ y, l y=P.ι (b y)) →
      Smaller (Shared.compatibility j σ hσ) i l W.t W.O.toSubring (AtCoefficient.PrimitiveDescent.degree p) (p:K) n

include S in
theorem Suite.fixity (b : L →ₐ[ℚ_[p]] RootA) (e : K →ₐ[ℚ_[p]] L) (σ : K ≃ₐ[ℚ_[p]] K)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x=y)
    (hσ : ∀ x, copyOp.{u} (Change.frobenius D) (C (Shared.LocalScalars.natural B b e he x)) =
      C (Shared.LocalScalars.natural B b e he (σ x))) :
    ∀ x, σ x=x → ∃ a : ℚ_[p], x=algebraMap ℚ_[p] K a := by
  apply fixed_q T S.agreement (intoUnramifiedField b e he)
  intro a
  apply inj_inc.{u}
  rw [←phi_inc]
  exact hσ a



end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

-- IPair
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]

open BUFM.Periods.FilteredDescent
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
open Shared.LocalScalars AtCoefficient.PrimitiveDescent
namespace At
variable (T : At P W) {K V L N : Type u} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    [Field N] [Algebra ℚ_[p] N] [FiniteDimensional ℚ_[p] N]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[ℚ_[p]] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
set_option maxHeartbeats 7800000
set_option maxRecDepth 12000

variable {T} (S : Suite T)
variable {X : Type u} [Field X] [Algebra ℚ_[p] X] [FiniteDimensional ℚ_[p] X]

include S in
theorem Suite.prolong_pair (b : L →ₐ[ℚ_[p]] RootA) (e : K →ₐ[ℚ_[p]] L) (σ : K ≃ₐ[ℚ_[p]] K)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x=y)
    (hσ : ∀ x, copyOp.{u} (Change.frobenius D) (C (Shared.LocalScalars.natural B b e he x)) =
      C (Shared.LocalScalars.natural B b e he (σ x)))
    [Normal ℚ_[p] M] (m : M →ₐ[ℚ_[p]] RootA) (dL : L →ₐ[ℚ_[p]] M)
    (hd : ∀ a, m (dL a)=b a) :
    ∃ (X : Type u) (_ : Field X) (_ : Algebra ℚ_[p] X) (_ : FiniteDimensional ℚ_[p] X)
      (r : X →ₐ[ℚ_[p]] M) (j : K →ₐ[ℚ_[p]] X) (τ : X ≃ₐ[ℚ_[p]] X)
      (hr : ∀ y, m y ∈ maximalUnramified p ↔ ∃ x, r x=y),
      (∀ a, r (j a)=dL (e a)) ∧
      (∀ x, copyOp.{u} (Change.frobenius D) (C (Shared.LocalScalars.natural B m r hr x)) =
        C (Shared.LocalScalars.natural B m r hr (τ x))) ∧ (∀ a, τ (j a) = j (σ a)) ∧
      (∀ a, Shared.LocalScalars.natural B m r hr (j a) = Shared.LocalScalars.natural.{u} B b e he a) := by
  obtain ⟨X,hX,iX,fX,r,j,hr,hj⟩ := Enlargement.middle (maximalUnramified p) b e he m dL hd
  let ι := intoUnramifiedField m r hr
  obtain ⟨φ,hφ⟩ := unramified_image S.agreement S.ratios
  obtain ⟨τ,hτ⟩ := Enlargement.right_action (maximalUnramified p) m r hr ι (fun _ ↦ rfl) φ
  have hτ' (x) : copyOp.{u} (Change.frobenius D) (C (Shared.LocalScalars.natural B m r hr x)) =
      C (Shared.LocalScalars.natural B m r hr (τ x)) := by
    change copyOp (Change.frobenius D) (inc B (B.j (ι x))) = inc B (B.j (ι (τ x)))
    rw [phi_inc,hφ,hτ]
  have hj' (a) : Shared.LocalScalars.natural B m r hr (j a) = Shared.LocalScalars.natural.{u} B b e he a := by
    have hx : ι (j a) = intoUnramifiedField b e he a := by
      apply Subtype.ext
      change m (r (j a))=b (e a)
      rw [hj,hd]
    exact congrArg ((copy ℚ_[p] B.R).symm ∘ B.j) hx
  refine ⟨X,hX,iX,fX,r,j,τ,hr,hj,hτ',?_,hj'⟩
  intro a
  apply (Shared.LocalScalars.natural.{u} B m r hr).injective
  apply Polynomial.C_injective
  change C (Shared.LocalScalars.natural.{u} B m r hr (τ (j a))) =
    C (Shared.LocalScalars.natural.{u} B m r hr (j (σ a)))
  rw [←hτ',hj',hj',hσ]

theorem overlap (b : L →ₐ[ℚ_[p]] RootA) (e : K →ₐ[ℚ_[p]] L)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x=y)
    (m : M →ₐ[ℚ_[p]] RootA) (dL : L →ₐ[ℚ_[p]] M)
    (hd : ∀ a, m (dL a)=b a)
    (r : X →ₐ[ℚ_[p]] M) (j : K →ₐ[ℚ_[p]] X)
    (hr : ∀ y, m y ∈ maximalUnramified p ↔ ∃ x, r x=y)
    (hj : ∀ a, r (j a)=dL (e a)) :
    ∀ x, (∃ y, dL y = r x) → ∃ a, x=j a := by
  rintro x ⟨y,hy⟩
  have h : b y ∈ maximalUnramified p := by rw [←hd,hy];exact (hr _).mpr ⟨x,rfl⟩
  obtain ⟨a,rfl⟩ := (he y).mp h
  exact ⟨a,r.injective (hy.symm.trans (hj a).symm)⟩



end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

-- ISeedAt
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]

open BUFM.Periods.FilteredDescent
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
open Shared.LocalScalars AtCoefficient.PrimitiveDescent
namespace At
variable (T : At P W) {K V L N : Type u} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    [Field N] [Algebra ℚ_[p] N] [FiniteDimensional ℚ_[p] N]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[ℚ_[p]] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
set_option maxHeartbeats 7800000
set_option maxRecDepth 12000

include T in
theorem seed_at [Nontrivial V] [FiniteDimensional K V]
    (j : K →ₐ[ℚ_[p]] ULift.{u} B.R)
    (hσ : ∀ x, copyOp.{u} (Change.frobenius D) (C (j x)) = C (j (σ x)))
    [Algebra K P.Y] [Algebra K M] [IsScalarTower ℚ_[p] K M]
    (m : M →ₐ[K] P.Y) (hk : ∀ a : K, algebraMap K P.Y a ∈ W.O)
    (a : SemiLinear.Model ψ N)
    (z : (N →ₐ[ℚ_[p]] RootA) → N →ₐ[ℚ_[p]] M) (hz : ∀ s x, m (z s x)=P.ι (s x))
    (hψ : Function.Bijective ψ) {d : ℤ} (hp : preserved ψ (⊤ : Submodule K V))
    (hd : Trivialization.newton (AtCoefficient.PrimitiveDescent.degree p) ψ ⊤ hp = (d:ℚ)) :
    letI := (C.comp j.toRingHom).toAlgebra
    ∀ (i : rawRing.{u} B →ₐ[K] P.Y), (∀ x, i x = P.j x) →
    ∃ g : ℤ → Submodule M (M ⊗[K] V), Good g ∧ hodge g (⊤ : Submodule K V) = (d:ℚ) ∧
      ∃ x : rawRing.{u} B ⊗[K] V, x ≠ 0 ∧ frob (Shared.compatibility j σ hσ) ψ x=x ∧
      mono (Shared.compatibility j σ hσ) (0 : V →ₗ[K] V) x=0 ∧
      BUFM.Periods.FilteredDescent.Filtered m W.t W.O.toSubring g (BUFM.Periods.FilteredDescent.push i x) := by
  letI := (C.comp j.toRingHom).toAlgebra
  intro i hi
  let j₀ := (copy ℚ_[p] B.R).toAlgHom.comp j
  have he (a) : D.φ (j₀ a) = j₀ (σ a) := by
    apply inj_inc.{u}
    rw [←phi_inc]
    exact hσ a
  have hx (y : B.R) : i (inc B y) = inField P y := hi _
  have ha (a : K) : inField P (j₀ a) ∈ W.O := by
    rw [←hx]
    change i (algebraMap K _ a) ∈ W.O
    rw [i.commutes]
    exact hk _
  obtain ⟨b,hb⟩ := top_newton_basis (AtCoefficient.PrimitiveDescent.degree p) ψ hp
  let q : N →ₐ[ℚ_[p]] RootA := IsAlgClosed.lift
  obtain ⟨y,hy,hy',hy''⟩ := T.fixed_vector (d:=d) q a he ha b hψ.1 (hb.symm.trans hd)
  haveI : IsScalarTower ℚ_[p] K (rawRing.{u} B) := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    change _ = inc B (j₀ (algebraMap ℚ_[p] K c))
    rw [j₀.commutes,(inc B).commutes]
  have hk' (x) : (-Monodromy.derivation ℚ_[p] (ULift.{u} B.R)) (inc B x) = 0 := by
    change -derivative (C (ULift.up x : ULift.{u} B.R)) = 0
    rw [derivative_C,neg_zero]
  exact a.constant_solution (P:=T.window N) (q:=q) (t:=W.t) (H:=W.O.toSubring) (inc:=inc B) (j:=j₀) (d:=d)
    (Shared.compatibility j σ hσ) (fun _ ↦ rfl) (phi_inc D) hk' hx z hz hy hy' hy''


end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

-- IEnlarged
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]

open BUFM.Periods.FilteredDescent
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
open Shared.LocalScalars AtCoefficient.PrimitiveDescent
namespace At
variable (T : At P W) {K V L N : Type u} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    [Field N] [Algebra ℚ_[p] N] [FiniteDimensional ℚ_[p] N]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[ℚ_[p]] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
set_option maxHeartbeats 7800000
set_option maxRecDepth 12000

variable {T} (S : Suite T)
variable {X : Type u} [Field X] [Algebra ℚ_[p] X] [FiniteDimensional ℚ_[p] X]

include S in
theorem Suite.enlarged [Nontrivial V] [FiniteDimensional K V]
    {n : ℕ} (ih : smaller P W n)
    (b : L →ₐ[ℚ_[p]] RootA) (e : K →ₐ[ℚ_[p]] L) (σ : K ≃ₐ[ℚ_[p]] K)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x=y)
    (hσ : ∀ x, copyOp.{u} (Change.frobenius D) (C (Shared.LocalScalars.natural B b e he x)) =
      C (Shared.LocalScalars.natural B b e he (σ x)))
    [Normal ℚ_[p] M] (m : M →ₐ[ℚ_[p]] RootA) (dL : L →ₐ[ℚ_[p]] M)
    (hd : ∀ a, m (dL a)=b a)
    (r : X →ₐ[ℚ_[p]] M) (j : K →ₐ[ℚ_[p]] X) (τ : X ≃ₐ[ℚ_[p]] X)
    (hr : ∀ y, m y ∈ maximalUnramified p ↔ ∃ x, r x=y)
    (hj : ∀ a, r (j a)=dL (e a))
    (hτ : ∀ x, copyOp.{u} (Change.frobenius D) (C (Shared.LocalScalars.natural B m r hr x)) =
      C (Shared.LocalScalars.natural B m r hr (τ x)))
    (hcomm : ∀ a, τ (j a) = j (σ a))
    (hj' : ∀ a, Shared.LocalScalars.natural B m r hr (j a) = Shared.LocalScalars.natural.{u} B b e he a)
    (z : (N →ₐ[ℚ_[p]] RootA) → N →ₐ[ℚ_[p]] M) (hz : ∀ s x, m (z s x)=s x) :
    letI := e.toRingHom.toAlgebra
    letI := (C.comp (Shared.LocalScalars.natural.{u} B b e he).toRingHom).toAlgebra
    ∀ [Algebra K P.Y] (i : rawRing.{u} B →ₐ[K] P.Y) (l : L →ₐ[K] P.Y),
      (∀ x, i x=P.j x) → (∀ y, l y=P.ι (b y)) →
      ∀ (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (f : ℤ → Submodule L (L ⊗[K] V)),
      finrank K V ≤ n → Function.Bijective ψ → SemiLinear.Simple ψ → Good f →
      Balanced (AtCoefficient.PrimitiveDescent.degree p) ψ (0 : V →ₗ[K] V) f ⊤ →
      SemiLinear.Model ψ N →
      Cover (Shared.compatibility (Shared.LocalScalars.natural B b e he) σ hσ) ψ 0 i l W.t W.O.toSubring f ⊤ := by
  let j₀ := Shared.LocalScalars.natural.{u} B b e he
  let j₁ := Shared.LocalScalars.natural.{u} B m r hr
  letI := e.toRingHom.toAlgebra
  letI := (C.comp j₀.toRingHom).toAlgebra
  intro _ i l hi hl ψ f hn hψ hs hf hb a
  letI := r.toRingHom.toAlgebra
  letI := dL.toRingHom.toAlgebra
  letI := (dL.comp e).toRingHom.toAlgebra
  letI := j.toRingHom.toAlgebra
  letI := (C.comp j₁.toRingHom).toAlgebra
  letI := (P.ι.comp (m.comp r)).toRingHom.toAlgebra
  haveI : IsDomain (rawRing.{u} B) := P.inclusion.isDomain P.j
  haveI : CharZero X := charZero_of_injective_algebraMap (algebraMap ℚ_[p] X).injective
  haveI : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  haveI : IsScalarTower ℚ_[p] K X := IsScalarTower.of_algebraMap_eq fun c ↦ (j.commutes c).symm
  haveI : IsScalarTower ℚ_[p] K M :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((dL.comp e).commutes c).symm
  haveI : IsScalarTower ℚ_[p] L M := IsScalarTower.of_algebraMap_eq fun c ↦ (dL.commutes c).symm
  haveI : IsScalarTower ℚ_[p] X M := IsScalarTower.of_algebraMap_eq fun c ↦ (r.commutes c).symm
  haveI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower K X M := IsScalarTower.of_algebraMap_eq fun c ↦ (hj c).symm
  haveI : IsScalarTower K X (rawRing.{u} B) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ congrArg C (hj' c).symm
  have hy (c : K) : algebraMap K P.Y c=P.ι (b (e c)) :=
    (l.commutes c).symm.trans (hl (e c))
  haveI : IsScalarTower K X P.Y := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change algebraMap K P.Y x=P.ι (m (r (j x)))
    rw [hy,hj,hd]
  haveI : FiniteDimensional L M := FiniteDimensional.right ℚ_[p] L M
  let i' : rawRing.{u} B →ₐ[X] P.Y :=
    ⟨P.j,fun x ↦ S.agreement (intoUnramifiedField m r hr x)⟩
  let u : M →ₐ[X] P.Y := ⟨(P.ι.comp m).toRingHom,fun _ ↦ rfl⟩
  let w : M →ₐ[K] P.Y := ⟨(P.ι.comp m).toRingHom,fun c ↦
    (congrArg P.ι (hd (e c))).trans (hy c).symm⟩
  have hs₀ := ready S.difference T S.ratios S.eigenlog m r τ hr j₁ hτ i' u
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have ht : Transfer (Shared.compatibility j₁ τ hτ) i' u W.t W.O.toSubring (AtCoefficient.PrimitiveDescent.degree p) (p:X) := adjacent_transfer T S.ratios S.eigenlog S.graph m r τ hr j₁ hτ i' u
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hsc : SimpleCover (Shared.compatibility j₁ τ hτ) i' u W.t W.O.toSubring (AtCoefficient.PrimitiveDescent.degree p) := S.simple_cover m r τ hr j₁ hτ i' u (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hi₁ : Smaller (Shared.compatibility j₁ τ hτ) i' u W.t W.O.toSubring (AtCoefficient.PrimitiveDescent.degree p) (p:X) n := ih m r τ hr hτ i' u (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨ρ,hρ,hc,hh⟩ := Enlargement.action (K:=K) (B:=X) (C:=M) (L:=L)
    τ (S.fixity m r τ hr hτ) (overlap b e he m dL hd r j hr hj)
  have hk (x : K) : algebraMap K P.Y x ∈ W.O := by rw [hy];exact algebraic_integral W _
  obtain ⟨d,hd'⟩ := total_int ((⊤ : Submodule K V).baseChange L) hf.decreasing hf.first hf.last
  rw [←hodge_degree hf.decreasing] at hd'
  obtain ⟨_,hp,heq,_⟩ := id hb
  obtain ⟨g,hg,hdeg,hx⟩ := T.seed_at j₀ hσ w hk a z
    (fun s x ↦ congrArg P.ι (hz s x)) hψ hp (heq.symm.trans hd') i hi
  have hl' (x) : w (algebraMap L M x)=l x := (congrArg P.ι (hd x)).trans (hl x).symm
  have hw (y) : w y ∈ W.O := algebraic_integral W _
  have hX (x) : algebraMap X P.Y x ∈ W.O := algebraic_integral W _
  exact Enlargement.sufficient (ψ:=ψ) (f:=f) (g:=g) (h:=Shared.compatibility j₀ σ hσ)
    hs₀ ht hsc hi₁ (fun x ↦ (hi x).symm) (fun _ ↦ rfl) hl' hw hX hcomm
    (degree_tower (M:=X)) hρ hc (fun γ ↦ degree_fixed ((ρ γ).restrictScalars ℚ_[p]))
    hh hn hψ hs hf hb hg (hdeg.trans hd'.symm) hx


end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

-- ICriterion
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
open Constants Fundamental
attribute [local instance] perAlg cpBase wint aint Unram.alg perfect_residue
set_option maxRecDepth 8400
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]

open BUFM.Periods.FilteredDescent
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
open Shared.LocalScalars AtCoefficient.PrimitiveDescent
namespace At
variable (T : At P W) {K V L N : Type u} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    [Field N] [Algebra ℚ_[p] N] [FiniteDimensional ℚ_[p] N]
    [AddCommGroup V] [Module K V] {σ : K ≃ₐ[ℚ_[p]] K}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
set_option maxHeartbeats 7800000
set_option maxRecDepth 12000

variable {T} (S : Suite T)
variable {X : Type u} [Field X] [Algebra ℚ_[p] X] [FiniteDimensional ℚ_[p] X]

include S in
theorem Suite.simple [Nontrivial V] [FiniteDimensional K V]
    {n : ℕ} (ih : smaller P W n)
    (b : L →ₐ[ℚ_[p]] RootA) (e : K →ₐ[ℚ_[p]] L) (σ : K ≃ₐ[ℚ_[p]] K)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x=y)
    (hσ : ∀ x, copyOp.{u} (Change.frobenius D) (C (Shared.LocalScalars.natural B b e he x)) =
      C (Shared.LocalScalars.natural B b e he (σ x))) :
    letI := e.toRingHom.toAlgebra
    letI := (C.comp (Shared.LocalScalars.natural.{u} B b e he).toRingHom).toAlgebra
    ∀ [Algebra K P.Y] (i : rawRing.{u} B →ₐ[K] P.Y) (l : L →ₐ[K] P.Y),
      (∀ x, i x=P.j x) → (∀ y, l y=P.ι (b y)) →
      ∀ (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (f : ℤ → Submodule L (L ⊗[K] V)),
      finrank K V ≤ n → Function.Bijective ψ → SemiLinear.Simple ψ → Good f →
      Balanced (AtCoefficient.PrimitiveDescent.degree p) ψ (0 : V →ₗ[K] V) f ⊤ →
      Cover (Shared.compatibility (Shared.LocalScalars.natural B b e he) σ hσ) ψ 0 i l W.t W.O.toSubring f ⊤ := by
  letI := e.toRingHom.toAlgebra
  letI := (C.comp (Shared.LocalScalars.natural.{u} B b e he).toRingHom).toAlgebra
  intro _ i l hi hl ψ f hn hψ hs hf hb
  obtain ⟨N,hN,iN,fN,⟨a⟩⟩ := SemiLinear.realizes hψ hs (S.fixity b e σ he hσ)
  obtain ⟨M,hM,iM,fM,nM,m,dL,z,hd,hz⟩ := Enlargement.large b N
  obtain ⟨X,hX,iX,fX,r,j,τ,hr,hj,hτ,hcomm,hj'⟩ := S.prolong_pair b e σ he hσ m dL hd
  exact S.enlarged ih b e σ he hσ m dL hd r j τ hr hj hτ hcomm hj' z hz i l hi hl
    ψ f hn hψ hs hf hb a

include S in
theorem Suite.induction : ∀ n, smaller P W n := by
  intro n
  induction n with
  | zero =>
    intro L K _ _ _ _ _ _ b e σ he j hσ
    letI := e.toRingHom.toAlgebra
    letI := (C.comp j.toRingHom).toAlgebra
    intro _ i l hi hl V _ _ _ ψ A f o hf hb hn
    exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    intro L K _ _ _ _ _ _ b e σ he j hσ
    letI := e.toRingHom.toAlgebra
    letI := (C.comp j.toRingHom).toAlgebra
    intro _ i l hi hl
    haveI : IsDomain (rawRing.{u} B) := P.inclusion.isDomain P.j
    have st := ready S.difference T S.ratios S.eigenlog b e σ he j hσ i l hi hl
    have tr : Transfer (Shared.compatibility j σ hσ) i l W.t W.O.toSubring (AtCoefficient.PrimitiveDescent.degree p) (p:K) := adjacent_transfer T S.ratios S.eigenlog S.graph b e σ he j hσ i l hi hl
    apply st.reduce tr (ih b e σ he hσ i l hi hl)
    intro V _ _ _ _ ψ f hn hψ hs hf hb
    exact S.simple ih b e σ he hσ i l hi hl ψ f hn hψ hs hf hb

include S in
theorem Suite.all_lower
    (b : L →ₐ[ℚ_[p]] RootA) (e : K →ₐ[ℚ_[p]] L) (σ : K ≃ₐ[ℚ_[p]] K)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x=y)
    (hσ : ∀ x, copyOp.{u} (Change.frobenius D) (C (Shared.LocalScalars.natural B b e he x)) =
      C (Shared.LocalScalars.natural B b e he (σ x))) :
    let j := Shared.LocalScalars.natural.{u} B b e he
    letI := e.toRingHom.toAlgebra
    letI := (C.comp j.toRingHom).toAlgebra
    ∀ [Algebra K P.Y] (i : rawRing.{u} B →ₐ[K] P.Y) (l : L →ₐ[K] P.Y),
      (∀ x, i x=P.j x) → (∀ y, l y=P.ι (b y)) →
      lowerTest (Shared.compatibility j σ hσ) p i l (steps W.t W.O.toSubring)
        (AtCoefficient.PrimitiveDescent.degree p) := by
  intro j
  letI := e.toRingHom.toAlgebra
  letI := (C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl
  haveI : IsDomain (rawRing.{u} B) := P.inclusion.isDomain P.j
  have st := ready S.difference T S.ratios S.eigenlog b e σ he j hσ i l hi hl
  apply lower_from_cover T S.ratios S.eigenlog b e σ he j hσ i l hi hl
  intro V _ _ _ _ ψ A hψ hA hn
  exact st.from_smaller (fun n ↦ S.induction n b e σ he hσ i l hi hl) ⟨hψ,hA,hn⟩



end At
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

-- IClosed
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open Kummer
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 9000000
set_option maxRecDepth 9500
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] crystallineAlg cpBase perAlg
set_option maxHeartbeats 11000000
set_option maxRecDepth 13500

variable (F : FiniteReciprocity.{u}) (Z : Frobenii)
    (hs : RationalSen.tensorCriterion) (hs' : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p)
    (h : Tilt.input (packageOf.{u} Z))

theorem actual_suite (p : ℕ) [Fact p.Prime] :
    letI : IsDomain (((actual.{u} Z hs hf h).family.base.rings.periods.cris p).R) := inferInstanceAs (IsDomain (Bcris p))
    At.Suite (actualData.{u} Z hs hs' hf h p) := by
  let R := actual.{u} Z hs hf h
  let A := R.family.base.rings
  have hr : Shared.ResidueTests R.family :=
    ⟨Tilt.prime_residues (packageOf.{u} Z) hs hf h,R.same_period,hf⟩
  have ha := Shared.agrees_of_residue (hr.roots p)
  haveI : IsDomain (A.periods.cris p).R := inferInstanceAs (IsDomain (Bcris p))
  let T := actualData.{u} Z hs hs' hf h p
  exact ⟨ha,actual_ratios Z hs hs' hf h p,log_eigen A T.eigen,crystalline_diff (Z p),
    rational_alternative.{u,0} Z hs hs' hf h p,actual_exhaust Z hs hs' hf h p⟩

include hs' in
theorem actual_lower (p : ℕ) [Fact p.Prime] :
    lowerCriterion ((actual.{u} Z hs hf h).family.field p)
      ((actual.{u} Z hs hf h).family.order p) := by
  let R := actual.{u} Z hs hf h
  let A := R.family.base.rings
  haveI : IsDomain (A.periods.cris p).R := inferInstanceAs (IsDomain (Bcris p))
  intro M M₀ _ _ _ _ _ _ b e σ he _ j hσ
  letI := e.toRingHom.toAlgebra
  letI := (C.comp j.toRingHom).toAlgebra
  intro a i l hi hl
  letI : Algebra M₀ (actualP.{u} Z hs hs' hf h p).Y := a
  exact (actual_suite.{u} Z hs hs' hf h p).all_lower b e σ he hσ i l hi hl

include hs' in
theorem actual_unramified (p : ℕ) [Fact p.Prime] :
    Shared.UnramifiedCriterion ((actual.{u} Z hs hf h).family.field p)
      ((actual.{u} Z hs hf h).family.order p) := by
  let R := actual.{u} Z hs hf h
  let A := R.family.base.rings
  haveI : IsDomain (A.periods.cris p).R := inferInstanceAs (IsDomain (Bcris p))
  let T := actualData.{u} Z hs hs' hf h p
  rw [criterion_iff (R.family.field p) (R.family.order p) hs' (hf p) T (actual_ratios Z hs hs' hf h p)
    (log_eigen A T.eigen)]
  exact actual_lower Z hs hs' hf h p

include F in
theorem finite_symbol_periods :
    FiniteSymbolPeriods hs' hf (actual.{u} Z hs hf h) :=
  (finite_periods_iff F Z hs hs' hf h).mpr (actual_lower Z hs hs' hf h)





end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- PencilHodgeSingle
section


set_option autoImplicit false
set_option Elab.async false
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

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 17000000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

open Levels.Transport

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

open BUFM.PoleProof.HodgeColumn BUFM.PoleProof.Ordinary

def oddResidueStalk (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Hc : marked j₀ C₀ r₀) (c : T.Tower) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let η := Between.chosenPath w t ht
      letI := matrixOrder ι
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      let ρ := (c.stalk η).comp Q'.emb
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        residues O ρ (liftCompletion (standardCp p)) s (algebraMap H K t)) ∧
      (∀ (v : atPrime K p) (a : PlaceRing.O v.val), atField v.val (algebraMap H K t) = into (PlaceRing.O v.val) a →
        a ∉ maximalIdeal (PlaceRing.O v.val) → IsUnit (a^D.m-1) →
        ∃ (w : RootIdeal K) (hw : Above w v.val),
          let d := Rational.Completion.point v w hw
          ∃ z : Rational.Position d, crystalFrame (R₀.cris p) z.lift (localMatrix ρ d)) ∧
        IntegralStalk.pointSingle O ρ Ω R₀ H₀ h₀ P₀ Hc ht'

variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}

theorem oddResidueStalk.single (h₂ : 2 ≤ D.m) (hc : Fintype.card (Slots (labels D e)) = D.m)
    (hC : C₀ = BUFM.PoleProof.family h₂ hc N)
    (c : T.Tower)
    (h : oddResidueStalk Ω O Q T R₀ H₀ h₀ P₀ Hc c) :
    oddStalkSingle Ω O Q T R₀ H₀ h₀ P₀ Hc c := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  obtain ⟨hh,hsm,hp⟩ := h w Q' hH hK hs z hx
  refine ⟨?_,?_,hp⟩
  · intro j
    letI := j.toAlgebra
    let s := IsAlgClosed.lift (R:=K) (S:=AlgebraicClosure K) (M:=TateFixed.A p)
    have ht : (algebraMap H K z) ^ D.m ≠ 1 := by
      rw [← map_pow]
      exact fun h ↦ hx ((algebraMap H K).injective (h.trans (map_one _).symm))
    refine ⟨s.toRingHom,s.commutes,?_⟩
    exact point_hodge O _ ht _ _ h₂ hc _ hC
      (frame_of_residues O _ ht _ _ (hh s.toRingHom))
  intro v a ha hu hg
  obtain ⟨u,hw,d,hd⟩ := hsm v a ha hu hg
  exact ⟨u,hw,d,frame_basis d hd⟩


end CharacterPair
end BUFM.PositiveBG
end

end


-- PencilHodgeAssemble
section



/-! The odd pencil with the Hodge comparison expressed directly in terms
of homogeneous numerators on each smooth fibre. -/
set_option Elab.async false
set_option autoImplicit false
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

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 4400000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

inductive ResidueOddData (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves

    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U 2),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BUFM.PoleProof.Fermat.oddExplicit Q hz (oddOrigin hD D e)
          (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit :
      let hC := BUFM.PoleProof.origin (oddDegree D).le (slot_count (admissible D e).injective)
        hz (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective
      ∃ b : ℕ,
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U ℓ),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BUFM.PoleProof.Fermat.oddExplicit Q hz (oddOrigin hD D e)
          (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddResidueStalk Ω ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ ((hC.origin).marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def ResidueOdd (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      ResidueOddData T hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e



set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 920000

theorem ResidueOdd.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : ResidueOdd hF hD T H) :
    PencilCheckOddReduced hF hD T H := by
  apply ExplicitOdd.restore (hF:=hF) (hD:=hD)
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  refine .sheaves t ?_
  obtain ⟨b,hb⟩ := w
  refine ⟨b,?_⟩
  intro ℓ hℓ hb' h₁ h₂ h
  obtain ⟨Y₀,he,hu⟩ := hb ℓ hb' h₁ h₂ h
  refine ⟨Y₀,he,fun c' ↦ ⟨(hu c').1,?_⟩⟩
  exact oddResidueStalk.single (oddDegree D).le (slot_count (admissible D e).injective)
    rfl c' (hu c').2


end CharacterPair
end BUFM.PositiveBG
end

end


-- PencilHomogeneousOdd
section



set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open CommonFibre Weil.Splitting.CrystalInput Projected
open RationalDescent Trivialization
variable {W : Type u} [Fintype W] [DecidableEq W]
    (Z : Crystalline.RationalPeriods ℚ_[p] G)
    {B : PlaceData p E Z.F} {x₀ : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x₀) D.m}

    (u : symmetry (labels D e) E →* Matrix W W E)
    (V₁ : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
set_option maxHeartbeats 11000000

open Crystalline
set_option maxHeartbeats 16000000

variable {φ : Z.R →ₐ[ℚ_[p]] Z.R} {z : Z.Rˣ}
    (P : AtPlace Z B.L B.t B.σ φ z)
    (hφ : ∀ y, φ (Z.j y) = Z.j (B.σ y))
    (U : symmetry (labels D e) E →* Matrix W W ℚ_[p])

open Ground
namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E] {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} {hz : IsPrimitiveRoot ζ D.m} {hξ : IsPrimitiveRoot ξ₀ D.m}
    {t : K} {ht : t ^ D.m ≠ 1} {Y : Ground.Family (labels D e) N}
    {b : K →+* B.L} {hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m}
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) 
open Ground.Projective FermatRank.ScalarChange
variable [CharZero N] {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} {H : marked j₀ C₀ r₀}

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

open scoped TensorProduct

open BUFM.PoleProof.Section
set_option maxRecDepth 5500
set_option maxHeartbeats 21000000
set_option synthInstance.maxHeartbeats 1300000
def rawFirst {L : Type u} [Field L] [Algebra ℚ_[p] L]
    (e₀ : Z.F →ₐ[ℚ_[p]] L) (σ : Z.F ≃ₐ[ℚ_[p]] Z.F)
    (P : AtPlace Z L e₀ σ φ z) (hφ : ∀ y, φ (Z.j y) = Z.j (σ y))
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) (b₀ : K →+* L)
    (t : K) (hs : D.m ∣ p-1) : Prop :=
  let I := Characters (Slots (labels D e)) D.m
  let j := b₀.comp (algebraMap N K)
  let C : (Slots (labels D e) → rootsOfUnity D.m N) →* Matrix I I (PrimeField.{u} p) :=
    rep (BUFM.PoleProof.Section.character (via e₀) j hs)
  ∃ (u : I → ℤ_[p]ˣ) (U : mapsAt (labels D e) L I),
    lifted ((via e₀).mapMatrix.toMonoidHom.comp
      (C.comp (symmetry (labels D e) N).subtype)) j (b₀ t) U ∧
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := e₀.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  let F := FilteredField.data P hφ
  let f := fun j ↦ Copies.fromCoordinates Z.F (poleFiltration U j)
  let R := (down p).toRingHom.mapMatrix (diagonal fun i ↦ rationalValue.{u} (u i) (Ground.index i))
  ∃ b : (Z.R ⊗[Z.F] (I → Z.F)) ≃ₗ[Z.R] (Z.R ⊗[ℚ_[p]] (W → ℚ_[p])),
    (∀ g x, operate (Z.σ g).toAlgHom (V₁ g).mulVecLin (value b x) = value b x) ∧
    (F.wholeTest.comparison (degree_mul p) (degree_fixed σ)).single
      (fun x ↦ (algebraMap ℚ_[p] Z.F).mapMatrix R *ᵥ (σ ∘ x)) f b ∧
    ∀ a x, value b ((algebraMap ℚ_[p] Z.F).mapMatrix (((down p).toRingHom.mapMatrix) (C a.val)) *ᵥ x) =
      (U₀ a).mulVecLin.baseChange Z.R (value b x)

theorem rawFirst.restore {L : Type u} [Field L] [Algebra ℚ_[p] L]
    (e₀ : Z.F →ₐ[ℚ_[p]] L) (σ : Z.F ≃ₐ[ℚ_[p]] Z.F)
    (P : AtPlace Z L e₀ σ φ z) (hφ : ∀ y, φ (Z.j y) = Z.j (σ y))
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) {b₀ : K →+* L}
    (hs : D.m ∣ p-1) (h₂ : 2 ≤ D.m) (hc : Fintype.card (Slots (labels D e)) = D.m)
    (hΩ : Ω.base.rings.BaseLaws) (hu : BUFM.PoleProof.Ordinary.eigenUnits Ω p)
    (Hc : marked j₀ (BUFM.PoleProof.family h₂ hc N) (BUFM.PoleProof.action h₂ hc N))
    (hz : IsPrimitiveRoot ζ D.m) (ht : t ^ D.m ≠ 1)
    (h : rawFirst Z V₁ e₀ σ P hφ U₀ b₀ t hs) :
    ∃ X : SingleSection Ω (via e₀) hz ht Hc b₀, singleFirst Z V₁ e₀ σ P hφ U₀ X := by
  haveI : CharZero L := charZero_of_injective_ringHom b₀.injective
  obtain ⟨u,U,hU,b,hb,hf,ht'⟩ := h
  let C := crystal (via e₀) (b₀.comp (algebraMap N K)) hs hc h₂ hΩ hu u
  let R := FermatRank.family hz _ (Hc.complex.formula hz j₀ _)
  let A := ((via e₀).mapMatrix.toMonoidHom.comp C.a).comp (symmetry (labels D e) N).subtype
  obtain ⟨Q,hQ⟩ := deRham_raw hc h₂ A b₀ ht rfl U hU R.C rfl R.basis
  let X : SingleSection Ω (via e₀) hz ht Hc b₀ :=
    ⟨C,match_zero (via e₀) (b₀.comp (algebraMap N K)) hs hc h₂ hΩ hu u,Q⟩
  refine ⟨X,b,hb,?_,ht'⟩
  rw [← hQ] at hf
  exact hf



end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end

set_option Elab.async false
set_option autoImplicit false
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

open PlaceRing RealCohomology.LocalParameter

open PrimitiveDescent
set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)

open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)

variable (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open scoped TensorProduct
open Ground.Projective TateFixed.Inertial
variable (O₁ : Operators e hz) (ρ : GK K →* Matrix O₁.W O₁.W ℤ_[p])

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)


open SinglePlace.OrdinaryGrading

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

def pointRaw (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (x : K) (hs : D.m ∣ p-1) : Prop :=
  ∀ (v : atPrime K p) (a : O v.val), atField v.val x = into (O v.val) a →
    a ∈ maximalIdeal (O v.val) → IsUnit (1-a^D.m) →
    ∀ (w : RootIdeal K) (hw : Above w v.val),
      let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
      let d₀ := position w₀
      let Z := localPeriods (h₀ p) d₀
      letI : IsDomain (PlaceRing.O w₀.v) := (SinglePlace.OrdinaryGrading.integral w₀).domain
      letI : Field (localField w₀) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral w₀).domain
      letI := structureMap w₀
      let T := completionOver d₀ (h₀ p)
      let σ := constantOperator d₀ (h₀ p) (H₀.all.stable p)
      ReferenceLabel.rawFirst Z
          (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix).toMonoidHom.comp (ρ.comp (decomp w).subtype))
          T σ (P₀ w₀)
          (fun y ↦ (operator_identifies d₀ (h₀ p) (H₀.all.stable p) y).symm)
          (originalAction p O₁) (PlaceRing.atField w₀.v) x hs

variable {R₀ H₀ h₀ P₀ ht Hc}

theorem pointRaw.single (hs : D.m ∣ p-1)
    (h₂ : 2 ≤ D.m) (hc : Fintype.card (Slots (labels D e)) = D.m)
    (hΩ : Ω.base.rings.BaseLaws) (hu : BUFM.PoleProof.Ordinary.eigenUnits Ω p)
    (Hc : marked j₀ (BUFM.PoleProof.family h₂ hc N) (BUFM.PoleProof.action h₂ hc N))
    (h : pointRaw O₁ ρ R₀ H₀ h₀ P₀ x hs) :
    pointSingle O₁ ρ Ω R₀ H₀ h₀ P₀ Hc ht := by
  intro v a ha hm hu' w hw
  let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
  let d₀ := position w₀
  letI : IsDomain (PlaceRing.O w₀.v) := (SinglePlace.OrdinaryGrading.integral w₀).domain
  letI : Field (localField w₀) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral w₀).domain
  letI := structureMap w₀
  exact ReferenceLabel.rawFirst.restore _ _ _ _ (P₀ w₀)
    (fun y ↦ (operator_identifies d₀ (h₀ p) (H₀.all.stable p) y).symm)
    (originalAction p O₁) hs h₂ hc hΩ hu Hc hz ht (h v a ha hm hu' w hw)



end IntegralStalk
end CharacterPair
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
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

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 17000000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

open Levels.Transport

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

open BUFM.PoleProof.HodgeColumn BUFM.PoleProof.Ordinary

def oddRawStalk (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (hs : D.m ∣ p-1) (c : T.Tower) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let η := Between.chosenPath w t ht
      letI := matrixOrder ι
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      let ρ := (c.stalk η).comp Q'.emb
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        residues O ρ (liftCompletion (standardCp p)) s (algebraMap H K t)) ∧
      (∀ (v : atPrime K p) (a : PlaceRing.O v.val), atField v.val (algebraMap H K t) = into (PlaceRing.O v.val) a →
        a ∉ maximalIdeal (PlaceRing.O v.val) → IsUnit (a^D.m-1) →
        ∃ (w : RootIdeal K) (hw : Above w v.val),
          let d := Rational.Completion.point v w hw
          ∃ z : Rational.Position d, crystalFrame (R₀.cris p) z.lift (localMatrix ρ d)) ∧
        IntegralStalk.pointRaw O ρ R₀ H₀ h₀ P₀ (algebraMap H K t) hs

variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}


theorem oddRawStalk.single (h₂ : 2 ≤ D.m) (hc : Fintype.card (Slots (labels D e)) = D.m)
    (hΩ : Ω.base.rings.BaseLaws) (hu : eigenUnits Ω p)
    (Hc : marked j₀ (BUFM.PoleProof.family h₂ hc N) (BUFM.PoleProof.action h₂ hc N))
    (hs : D.m ∣ p-1) (c : T.Tower) (h : oddRawStalk O Q T R₀ H₀ h₀ P₀ hs c) :
    oddResidueStalk Ω O Q T R₀ H₀ h₀ P₀ Hc c := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hr z hx
  obtain ⟨hh,hsm,hp⟩ := h w Q' hH hK hr z hx
  exact ⟨hh,hsm,IntegralStalk.pointRaw.single O _ hs h₂ hc hΩ hu Hc hp⟩


end CharacterPair
end BUFM.PositiveBG
end

set_option Elab.async false
set_option autoImplicit false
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

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 4400000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

inductive HomogeneousOddData (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves

    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U 2),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BUFM.PoleProof.Fermat.oddExplicit Q hz (oddOrigin hD D e)
          (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit :
      ∃ b : ℕ,
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → ∀ hsplit : D.m ∣ ℓ-1,
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U ℓ),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BUFM.PoleProof.Fermat.oddExplicit Q hz (oddOrigin hD D e)
          (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddRawStalk ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ hsplit c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def HomogeneousOdd (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      HomogeneousOddData hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e



set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 920000

theorem HomogeneousOdd.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (hU : ∀ (p : ℕ) [Fact p.Prime], BUFM.PoleProof.Ordinary.eigenUnits T p)
    (X : HomogeneousOdd hF hD T H) :
    PencilCheckOddReduced hF hD T H := by
  apply ResidueOdd.restore (hF:=hF) (hD:=hD)
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  refine .sheaves t ?_
  obtain ⟨b,hb⟩ := w
  refine ⟨b,?_⟩
  intro ℓ hℓ hb' h₁ h₂ h
  obtain ⟨Y₀,he,hu⟩ := hb ℓ hb' h₁ h₂ h
  refine ⟨Y₀,he,fun c' ↦ ⟨(hu c').1,?_⟩⟩
  exact oddRawStalk.single (oddDegree D).le (slot_count (admissible D e).injective)
    H₀ (hU ℓ) _ h₂ c' (hu c').2

open SinglePlace.Hodge.TateFixed.Inertial LocalModel.ScalarPeriods.FieldData
open Crystalline.Rational.Logarithm.Change.Ground.Radicals
theorem HomogeneousOdd.tilt {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {C : Tilt.Package.{u}} {hs : RationalSen.tensorCriterion}
    {hf : ∀ p : ℕ, ∀ [Fact p.Prime], completedFixed p} {h : Tilt.input C}
    {H : SemistableComparisons (Tilt.full C hs hf h)}
    (X : HomogeneousOdd hF hD (Tilt.full C hs hf h) H) :
    PencilCheckOddReduced hF hD (Tilt.full C hs hf h) H :=
  HomogeneousOdd.restore (T:=Tilt.full C hs hf h)
    (fun p _ ↦ BUFM.PoleProof.Ordinary.tilt_eigen (p:=p) C hs hf h) X


end CharacterPair
end BUFM.PositiveBG
end


end
