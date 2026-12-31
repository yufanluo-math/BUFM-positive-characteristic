import CoreBatch10318
import CoreBatch10276
import CoreBatch00201
import CoreBatch00243
import CoreBatch00754


-- Positive.DyadicRestriction
section


/-! # Restriction of the projective isometry and its pairing to the automorphy field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}

include E₀ in
omit [NumberField H] [Algebra F H] [Algebra F K] [IsScalarTower F L H] in
theorem through_companions (hp : p = 2)
    (hi : (I.tower z).subfield.fieldRange ⊓ Y.prior.avoid = ⊥)
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hd : ∀ y, pr (d y) = w.emb y)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    (m : Lift D₀ (Y.want ((a.source hx he).pull pr) f) (d.comp Q'.emb) (d x'))
    (hz : IsPrimitiveRoot ζ₀ D'.m)
    (g : ∀ C : AlgebraicField K, FiniteDimensional K C → IsGalois K C →
      CMCompanions A₀ Y Q' x' f (D₀.mat ∘ d) e₀ (algebraMap N K ζ₀) C) :
    DyadicTraceFibre A₀ Y := by
  obtain ⟨C,hC,hg,hc⟩ := next_avoidance (I.tower z) Y.prior.finite
  cases g C hC hg with
  | @extend A B _ _ _ _ _ _ _ V₂ Z₂ Q₂ hr h₂ hQ hZ hfb =>
    letI : Algebra L A := ((algebraMap H A).comp (algebraMap L H)).toAlgebra
    letI : IsScalarTower L H A := IsScalarTower.of_algebraMap_eq' rfl
    letI : Algebra F A := ((algebraMap L A).comp (algebraMap F L)).toAlgebra
    letI : IsScalarTower F L A := IsScalarTower.of_algebraMap_eq' rfl
    letI : Algebra F B := ((algebraMap A B).comp (algebraMap F A)).toAlgebra
    letI : IsScalarTower F A B := IsScalarTower.of_algebraMap_eq' rfl
    letI : Algebra N B := ((algebraMap K B).comp (algebraMap N K)).toAlgebra
    letI : IsScalarTower N K B := IsScalarTower.of_algebraMap_eq' rfl
    letI : Algebra M B := ((algebraMap K B).comp (algebraMap M K)).toAlgebra
    letI : IsScalarTower M K B := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower M N B := IsScalarTower.of_algebraMap_eq fun t ↦ by
      rw [IsScalarTower.algebraMap_apply M K B,IsScalarTower.algebraMap_apply M N K]; rfl
    have hu : (I.tower (z.tower Z₂)).subfield.fieldRange ⊓ Y.prior.avoid = ⊥ :=
      (I.tower z).avoids_tower Z₂ hi hZ hc
    obtain ⟨φ,hφ⟩ := w.lifts_real (x := x') (by rwa [hx'])
    obtain ⟨y,φ₂,hφ₂,hy⟩ := V₂.choose_lift hφ hr
    have hw : (w.tower V₂).emb y = x := by rw [← w.tower_emb,hy,hx']
    have hsq (u : GK B) : Q.emb ((z.tower Z₂).emb u) = (w.tower V₂).emb (Q₂.emb u) := by
      rw [← z.tower_emb,← w.tower_emb,hq,hQ]
    have hpr (u : GK A) : pr ((d.comp V₂.emb) u) = (w.tower V₂).emb u :=
      (hd _).trans (w.tower_emb V₂ u)
    have hm : Lift D₀ (Y.want ((a.source hx he).pull pr) f)
        ((d.comp V₂.emb).comp Q₂.emb) (d.comp V₂.emb y) := by
      have hj : (d.comp V₂.emb).comp Q₂.emb = (d.comp Q'.emb).comp Z₂.emb := by
        ext u : 1
        simp only [MonoidHom.comp_apply,hQ]
      rw [hj,MonoidHom.comp_apply,hy]
      exact m.restrict Z₂.emb Z₂.continuous
    apply a.at_section A₀ E₀ hp hr h₂ hu hx he hw hsq hpr hm (e₀ := e₀) hz
    simp only [MonoidHom.comp_apply,hy,← hQ,IsScalarTower.algebraMap_apply N K B]
    exact hfb y φ₂ hφ₂ hy

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.BothRealizations
section



/-! # Actual cohomology at the point before imposing the residual image conditions -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}

open AuxiliaryPrime
variable {Λ : CoefficientTheory.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁]
    {t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {t₁ : GK K → GL (Rows (D.JAny × Fin n) O) k₁}

/-- The input at the arithmetic point. The behaviour of the two
cohomology theories on a CM extension is required only if the auxiliary
representation becomes automorphic over that extension. -/
inductive BothRealizations (Λ : CoefficientTheory.{u}) (A₀ : Spectra.{u})
    (Y : D.LaunchAny P J c 1 O) (Q' : FieldView H K) (x' : GK H)
    (f : ResidueField U.D.D →+* ResidueField k)
    (t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k))
    (e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r) (ζ : K)
    (ℓ : ℕ) [Fact ℓ.Prime] (t₁ : GK K → GL (Rows (D.JAny × Fin n) O) k₁) : Prop
  | fibre {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {E : Type u} [Field E]
    [CharZero E] [IsAlgClosed E] (κ : ℤ_[ℓ] →+* V₁.D) (j : FractionRing V₁.D →+* E)
    (r : GK K →* GL (Rows (D.JAny × Fin n) O) V₁.D)
    (a₁ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      Cohomology Λ Q' e₀ t₁ κ j r)
    (match_on : ∀ {A B : Type u} [Field A] [NumberField A] [Field B] [NumberField B]
      [Algebra H A] [Algebra K B] [Algebra A B]
      (V₂ : FieldView H A) (Z₂ : FieldView K B) (Q₂ : FieldView A B),
      RealBase A → Module.finrank A B = 2 → (∀ y, Q'.emb (Z₂.emb y) = V₂.emb (Q₂.emb y)) →
      (letI := matrixOrder (Rows (D.JAny × Fin n) O)
       Λ.automorphic κ j (r.comp Z₂.emb) ((D'.m : ℤ)-2)) →
      ∀ (y : GK A) (φ : A →+* ℂ), RealLift φ y → V₂.emb y = x' →
        CohomologyAt A₀ Y Q₂ y f (fun u ↦ t (Q'.emb (Z₂.emb u))) (t x') e₀ (algebraMap K B ζ))

omit [NumberField M] [Algebra F H] [Algebra F K] [IsScalarTower F L H]
    [Algebra M K] [IsScalarTower M N K] in
theorem BothRealizations.companions
    (D₁ : BothRealizations Λ A₀ Y Q' x' f t e₀ ζ ℓ t₁)
    (A : PotentialTheorem Λ)
    (hr : RealBase H) (hi : Nonreal K) (hd : Module.finrank H K = 2)
    (hp : 2*(D'.n + 1) < ℓ) (hs : D'.m ∣ ℓ-1)
    (hx : ∀ ξ : K, ¬ IsPrimitiveRoot ξ ℓ)
    (hb : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      CyclotomicSimple ℓ t₁)
    (C : AlgebraicField K) (hC : FiniteDimensional K C) (hg : IsGalois K C) :
    CMCompanions A₀ Y Q' x' f t e₀ ζ C := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  cases D₁ with
  | fibre κ j r a₁ h =>
    have he := a₁.eligible hr hi hd hp hs hx hb
    cases A he C hC hg with
    | extend V₂ Z₂ Q₂ hR hD hQ hZ ha =>
      exact .extend V₂ Z₂ Q₂ hR hD hQ hZ (h V₂ Z₂ Q₂ hR hD hQ ha)

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.DyadicSection
section


/-! # A field and a point on the finite comparison cover before change of prime -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}

open AuxiliaryPrime
variable {Λ : CoefficientTheory.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁]
    {t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {t₁ : GK K → GL (Rows (D.JAny × Fin n) O) k₁}

open Dwork.Binary
variable [TopologicalSpace Γ] [Finite k₁] [CharP k₁ ℓ] {a₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O}
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* (Two k₁)ˣ}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : EllipticTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

/-- Arithmetic specialization. The residual images and both
isomorphisms are conclusions of comparison, not inputs here. -/
inductive DyadicSection (Λ : CoefficientTheory.{u}) (A₀ : Spectra.{u})
    (Y : D.LaunchAny P J c 1 O) (Q : FieldView L N) (x : GK L)
    (f : ResidueField U.D.D →+* ResidueField k) (e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r)
    (ζ₀ : N) (ℓ : ℕ) [Fact ℓ.Prime] (B : AlgebraicField L)
    (C : (⟨D₀,Y.want (η.pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).Cover pr.ker) : Prop
  | find {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [Algebra N K] [Algebra H K] [Algebra M K] [IsScalarTower M N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K)
    (hr : RealBase H) (hd : Module.finrank H K = 2)
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (avoid : w.subfield.fieldRange ⊓ B = ⊥) (P₀ : C.Point w.emb)
    (g : ∀ (x' : GK H) (φ : H →+* ℂ), RealLift φ x' → w.emb x' = x →
      BothRealizations Λ A₀ Y Q' x' f (D₀.mat ∘ P₀.sectionMap) e₀ (algebraMap N K ζ₀) ℓ
        (D₁.mat ∘ (P₀.sectionMap.comp Q'.emb)))

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FromDyadicSection
section



/-! # Using the disjoint field of specialization to obtain both residual conditions -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}

open AuxiliaryPrime
variable {Λ : CoefficientTheory.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁]
    {t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {t₁ : GK K → GL (Rows (D.JAny × Fin n) O) k₁}

open Dwork.Binary
variable [TopologicalSpace Γ] [Finite k₁] [CharP k₁ ℓ] {a₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O}
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* (Two k₁)ˣ}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : EllipticTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

include E₀ in
theorem from_section (A : PotentialTheorem Λ) (hp : p = 2)
    (hx : RealLift ψ x) (he : W₀.emb x = c)
    (hℓ : 2*(D'.n+1) < ℓ) (hs : D'.m ∣ ℓ-1) (hz : IsPrimitiveRoot ζ₀ D'.m)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : EllipticTarget a₀ (component ((a.source hx he).pull pr)) (U₀.comp pr) hn}
    (C : (⟨D₀,Y.want ((a.source hx he).pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).Cover pr.ker)
    (lc : (⟨D₀,Y.want ((a.source hx he).pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).LocallyConstant)
    {B₀ : AlgebraicField N} (hB : FiniteDimensional N B₀)
    (shears : ∀ (K : Type u) [Field K] [NumberField K] [Algebra N K] (Z : FieldView N K),
      Z.subfield.fieldRange ⊓ B₀ = ⊥ → CyclotomicConditions ℓ ((U₀.comp Q.emb).comp Z.emb))
    (points : ∀ B : AlgebraicField L, FiniteDimensional L B → IsGalois L B →
      DyadicSection Λ A₀ Y Q x f e₀ ζ₀ ℓ B C) : DyadicTraceFibre A₀ Y := by
  obtain ⟨B,hf,hg,hb⟩ := I.both_avoid Q a.first Y.prior.finite hB a.degree a.nonreal
  obtain ⟨ht,h₀,_⟩ := a.signed hx he
  cases points B hf hg with
  | @find H K _ _ _ _ _ _ _ _ _ w z Q' hr hd hq hw P₀ g =>
    obtain ⟨x',φ,hφ,hx'⟩ := w.choose_lift hx hr
    obtain ⟨h₁,h₂⟩ := hb H K z w Q' hq hd (show RealLift ψ (w.emb x') by rwa [hx']) hw
    obtain ⟨⟨m⟩,_,hno,habs⟩ := Y.dyadic_specialize _ f pr P₀ lc hℓ ht h₀ hx' hq (shears K z h₁)
    exact a.through_companions A₀ E₀ hp h₂ hx he hx' hq P₀.square m hz
      ((g x' φ hφ hx').companions A₀ A hr a.nonreal.over hd hℓ hs hno habs)

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.DyadicFromGeometry
section



/-! # From the punctures and the zero section to the dyadic Frobenius comparison -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}

open AuxiliaryPrime
variable {Λ : CoefficientTheory.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁]
    {t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {t₁ : GK K → GL (Rows (D.JAny × Fin n) O) k₁}

open Dwork.Binary
variable [TopologicalSpace Γ] [Finite k₁] [CharP k₁ ℓ] {a₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O}
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* (Two k₁)ˣ}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : EllipticTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

variable [IsTopologicalGroup Γ] [Finite (ResidueField k)] [CharP (ResidueField k) 2]
    {s₀ : ℕ} [Algebra F N] [IsScalarTower F L N]
set_option maxHeartbeats 6500000

include E₀ in
theorem from_geometry (A : PotentialTheorem Λ) (hp : p = 2)
    (hx : RealLift ψ x) (he : W₀.emb x = c)
    (hℓ : 2*(D'.n+1) < ℓ) (hs : D'.m ∣ ℓ-1) (hz : IsPrimitiveRoot ζ₀ D'.m)
    (hF : Module.finrank F N + 1 < ℓ)
    (hL : Nat.card k₁ = ℓ) (U₁ : GK F →* (Two k₁)ˣ) (hu : IsLocallyConstant U₁)
    (hU : Function.Surjective U₁) (hdet : ∀ g, (U₁ g).val.det = 1 ↔ epsBar F ℓ g = 1)
    (h₂ : Nat.card (ResidueField U.D.D) = 2^s₀) (hpos : 0 < s₀)
    (hc : D'.n*(2^s₀-1) ∣ 2^D'.d-1) (hk : Nat.card (ResidueField k) = 2^(2*D'.d))
    (K₂ : Dwork.Kantor (Rows (D.JAny × Fin n) O) (ResidueField k))
    (Kp : Dwork.PrimeKantor (Rows (D.JAny × Fin n) O) k₁ ℓ)
    (hpr : Continuous pr)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    (Z : Comparison.FermatPair e₀ pr Q.emb (component (a.source hx he)) D₀ D₁)
    (points : ∀ (b₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O)
      (h₀ : 2*D'.r+4 < Nat.card k₁)
      (E : EllipticTarget b₀ (component ((a.source hx he).pull pr))
        ((U₁.comp W₀.emb).comp pr) h₀)
      (C : (⟨D₀,Y.want ((a.source hx he).pull pr) f,D₁,E.S⟩ :
        Dwork.Matching.Comparison _ _ _ _).Cover pr.ker),
      ∀ B : AlgebraicField L, FiniteDimensional L B → IsGalois L B →
        DyadicSection Λ A₀ Y Q x f e₀ ζ₀ ℓ B C) :
    DyadicTraceFibre A₀ Y := by
  obtain ⟨ha,hy⟩ := a.continuous hx he
  obtain ⟨_,hn,_⟩ := a.signed hx he
  obtain ⟨b₀,h₀,E,lc,⟨C⟩⟩ := Y.dyadic_cover _ f pr Z (U₁.comp W₀.emb)
    (hu.comp_continuous W₀.continuous) h₂ hpos hc hk hL hℓ K₂ Kp hpr ha hy hn hx.square
  obtain ⟨B,hB,_,hkeep⟩ := preserve_shears (W₀.tower Q) hL hF U₁ hU hu hdet
  apply a.from_section A₀ E₀ A hp hx he hℓ hs hz C lc hB _ (points b₀ h₀ E C)
  intro K _ _ _ Z' hZ'
  have hw : ((U₁.comp W₀.emb).comp Q.emb) = U₁.comp (W₀.tower Q).emb := by
    ext y : 1
    exact congrArg U₁ (W₀.tower_emb Q y)
  rw [hw]
  exact hkeep K Z' hZ'

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.ObservedFibre
section




/-! # Matching before the monodromy conditions on the automorphic representation -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}


open Specialization
variable {E : Type u} [Field E] [CharZero E] {ℓ r : ℕ}
    {T₁ : GK K →* GL (Rows (D.JAny × Fin n) O) E}
    {t : GK K → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {q₀ : GL (Rows (D.JAny × Fin n) O) (ResidueField k)} {C : FermatChoice e₀ ζ ξ}

inductive ObservedFibre (A₀ : Spectra.{u}) (Y : D.LaunchAny P J c 1 O) (Q' : FieldView H K)
    (σ' : GK K →* GK K)
    (t : GK K → GL (Rows (D.JAny × Fin n) O) (ResidueField k))
    (q₀ : GL (Rows (D.JAny × Fin n) O) (ResidueField k))
    (C : FermatChoice e₀ ζ ξ) (ℓ : ℕ)
    (T₁ : GK K →* GL (Rows (D.JAny × Fin n) O) E) : Prop
  | fibre {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {κ : ℤ_[p] →+* R.D} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ : GK K →* R.Dˣ}
    [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}
    [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}
    (hW : ∀ g, GeneralLinearGroup.map (residue R.D) (r₀ g) =
      GeneralLinearGroup.map i (t g))
    (hJ : GeneralLinearGroup.map (residue R.D) q = GeneralLinearGroup.map i q₀)
    (hJ' : q.valᵀ = q.val) (h : Equation σ' r₀ q ν)
    (mp : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      FermatComparison C e r₀ μ T ℓ T₁)
    (hT : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      RegularAt (mp.π.twisted (IdealValues C.ψ)) p →
      A₀.polarized.attached Q' (e.comp ((inc R).comp κ)) T)

omit [NumberField M] [Algebra F H] [Algebra M K] [Algebra F K] [IsAlgClosed Ω] in
include E₀ in
theorem ObservedFibre.identify (hp : p = 2) (hl : 2 < ℓ)
    {bad : Set ℕ} (hr : Further 2 ℓ D'.m bad r)
    (h₂ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      BlocksOver 2 T₁)
    (h₃ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      BlocksOver r T₁)
    (h : ObservedFibre A₀ Y Q' σ' t q₀ C ℓ T₁) (f : ResidueField U.D.D →+* ResidueField k) :
    FibreAtChoice A₀ Y Q' σ' f t q₀ C := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  cases h with
  | @fibre R _ κ i r₀ q ν μ _ B₀ _ e _ _ _ _ T hW hJ hJ' hs mp hT =>
    obtain ⟨hreg,⟨comp⟩⟩ :=
      mp.companion E₀ (hp ▸ h₂) h₃ (hp ▸ hl.ne) hr.prime (hp ▸ hr.away) hr.aux
    exact .fibre (κ := κ) (i := i) hW hJ hJ' hs comp (hT hreg)

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.ObservationsAt
section



/-! # Comparison over each compatible CM extension -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}


open Specialization
variable {E : Type u} [Field E] [CharZero E] {ℓ r : ℕ}
    {T₁ : GK K →* GL (Rows (D.JAny × Fin n) O) E}
    {t : GK K → GL (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {q₀ : GL (Rows (D.JAny × Fin n) O) (ResidueField k)} {C : FermatChoice e₀ ζ ξ}

def ObservationsAt (A₀ : Spectra.{u}) (Y : D.LaunchAny P J c 1 O) (Q' : FieldView H K)
    (x' : GK H)
    (t : GK K → GL (Rows (D.JAny × Fin n) O) (ResidueField k))
    (q₀ : GL (Rows (D.JAny × Fin n) O) (ResidueField k))
    (e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r) (ζ : K)
    (ℓ : ℕ) (T₁ : GK K →* GL (Rows (D.JAny × Fin n) O) E) : Prop :=
  ∃ (Ω : Type u) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (ξ : Ω),
    IsPrimitiveRoot ξ D'.m ∧ ∀ σ' : GK K →* GK K, (∀ y, Q'.emb (σ' y) * x' = x' * Q'.emb y) →
      ∀ C : FermatChoice e₀ ζ ξ, ObservedFibre A₀ Y Q' σ' t q₀ C ℓ T₁

omit [NumberField M] [Algebra F H] [Algebra M K] [Algebra F K] in
include E₀ in
theorem ObservationsAt.at_blocks (hp : p = 2) (hl : 2 < ℓ)
    {bad : Set ℕ} (hr : Further 2 ℓ D'.m bad r)
    (h₂ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      BlocksOver 2 T₁)
    (h₃ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      BlocksOver r T₁)
    (h : ObservationsAt A₀ Y Q' x' t q₀ e₀ ζ ℓ T₁)
    (f : ResidueField U.D.D →+* ResidueField k) :
    CohomologyAt A₀ Y Q' x' f t q₀ e₀ ζ := by
  obtain ⟨Ω,_,_,_,ξ,hξ,ha⟩ := h
  exact ⟨Ω,inferInstance,inferInstance,inferInstance,ξ,hξ,
    fun σ hσ C ↦ ObservedFibre.identify A₀ E₀ hp hl hr h₂ h₃ (ha σ hσ C) f⟩

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end
