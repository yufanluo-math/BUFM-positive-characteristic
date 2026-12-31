import CoreBatch10330
import CoreBatch00752
import CoreBatch00202
import CoreBatch00364
import CoreBatch00349
import CoreBatch10262


-- Positive.GeometricComparison
section



/-! # Signed specializations of the two realizations before comparison of monodromy -/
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

open Specialization

variable {Δ : Type u} [Group Δ] {u₁ u₂ : Δ}
  {G : Dwork.GeometricFibre D' (Rows (D.JAny × Fin n) O) k₁ u₁ u₂}
  {parameter : K} {bad : Set ℕ} {q₁ : ℕ}

inductive GeometricComparison (Λ : CoefficientTheory.{u}) (A₀ : Spectra.{u})
    (Y : D.LaunchAny P J c 1 O) (Q' : FieldView H K) (x' : GK H)
    (t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k))
    (e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r) (ζ : K)
    (ℓ : ℕ) [Fact ℓ.Prime] (t₁ : GK K → GL (Rows (D.JAny × Fin n) O) k₁)
    (G : Dwork.GeometricFibre D' (Rows (D.JAny × Fin n) O) k₁ u₁ u₂)
    (parameter : K) : Prop
  | fibre {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {E : Type u} [Field E]
    [CharZero E] [IsAlgClosed E] (κ : ℤ_[ℓ] →+* V₁.D) (j : FractionRing V₁.D →+* E)
    (r : GK K →* GL (Rows (D.JAny × Fin n) O) V₁.D)
    (a₁ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      Cohomology Λ Q' e₀ t₁ κ j r)
    (infinity : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      Boundary G ℓ parameter (scalarExtension j r))
    (match_on : ∀ {A B : Type u} [Field A] [NumberField A] [Field B] [NumberField B]
      [Algebra H A] [Algebra K B] [Algebra A B]
      (V₂ : FieldView H A) (Z₂ : FieldView K B) (Q₂ : FieldView A B),
      RealBase A → Module.finrank A B = 2 → (∀ y, Q'.emb (Z₂.emb y) = V₂.emb (Q₂.emb y)) →
      (letI := matrixOrder (Rows (D.JAny × Fin n) O)
       Λ.automorphic κ j (r.comp Z₂.emb) ((D'.m : ℤ)-2)) →
      ∀ (y : GK A) (φ : A →+* ℂ), RealLift φ y → V₂.emb y = x' →
        letI := matrixOrder (Rows (D.JAny × Fin n) O)
        ObservationsAt (E := E) A₀ Y Q₂ y (fun u ↦ t (Q'.emb (Z₂.emb u))) (t x') e₀ (algebraMap K B ζ) ℓ
          (scalarExtension j (r.comp Z₂.emb)))


end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FromGeometricComparison
section


/-! # Passing the two regular inertia operators to the automorphic extension -/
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

open Specialization

variable {Δ : Type u} [Group Δ] {u₁ u₂ : Δ}
  {G : Dwork.GeometricFibre D' (Rows (D.JAny × Fin n) O) k₁ u₁ u₂}
  {parameter : K} {bad : Set ℕ} {q₁ : ℕ}

omit [NumberField H] [NumberField M] [Algebra F H] [Algebra F K] [IsScalarTower F L H]
    [Algebra M K] [IsScalarTower M N K] in
include E₀ in
theorem GeometricComparison.both (hp : p = 2) (hl : 2 < ℓ)
    (hr : Further 2 ℓ D'.m bad q₁) (ht : Signs 2 ℓ q₁ parameter)
    (D₁ : GeometricComparison Λ A₀ Y Q' x' t e₀ ζ ℓ t₁ G parameter)
    (f : ResidueField U.D.D →+* ResidueField k) :
    BothRealizations Λ A₀ Y Q' x' f t e₀ ζ ℓ t₁ := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  cases D₁ with
  | fibre κ j r h₁ hi h =>
    obtain ⟨h₂,h₃⟩ := hi.pair hl hr ht
    refine .fibre κ j r h₁ ?_
    intro A B _ _ _ _ _ _ _ V₂ Z₂ Q₂ hA hd he ha y φ hy hy'
    have ho := h V₂ Z₂ Q₂ hA hd he ha y φ hy hy'
    exact ObservationsAt.at_blocks A₀ E₀ hp hl hr (h₂.restrict Z₂) (h₃.restrict Z₂) ho f

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.DyadicCurve
section





/-! # Arithmetic fibres on a geometric model of the dyadic comparison cover -/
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

variable {U₁ : GK F →* (Two k₁)ˣ}

open Specialization

/-- The comparison cover is used before making a global point.
The auxiliary ordinary place is the only prescribed sign on the fibre side. -/
inductive DyadicCurve (Λ : CoefficientTheory.{u}) (A₀ : Spectra.{u})
    (Y : D.LaunchAny P J c 1 O) (Q : FieldView L N) (x : GK L)
    (f : ResidueField U.D.D →+* ResidueField k) (e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r)
    (ζ₀ : N) (ℓ : ℕ) [Fact ℓ.Prime]
    (C : (⟨D₀,Y.want (η.pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).Cover pr.ker)
    (Z : Comparison.FermatPair e₀ pr Q.emb (component η) D₀ D₁) : Prop
  | curve (T : C.Scheme Z.atZero D'.m) (bad : Set ℕ) (hb : bad.Finite)
    (fibres : ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → Module.finrank H K = 2 →
    (∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y)) →
    ∀ P : T.X.A →ₐ[L] H, (∀ v : Place H, Primes.below v = ℓ → Small v (P T.X.t) 1) →
    ∀ (x' : GK H) (φ : H →+* ℂ), RealLift φ x' → w.emb x' = x →
      let P₀ := T.sectionAt w P
      GeometricComparison Λ A₀ Y Q' x' (D₀.mat ∘ P₀.sectionMap) e₀ (algebraMap N K ζ₀) ℓ
        (D₁.mat ∘ (P₀.sectionMap.comp Q'.emb)) Z.loops.E (algebraMap H K (P T.X.t)))

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.DyadicSectionChoice
section


/-! # A real point, its comparison section and the CM compositum -/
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

variable {U₁ : GK F →* (Two k₁)ˣ}

open Specialization
variable {Z : Comparison.FermatPair e₀ pr Q.emb (component η) D₀ D₁} {B : AlgebraicField L}
    {C : (⟨D₀,Y.want (η.pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).Cover pr.ker}

omit [NumberField M] [CharP k₁ ℓ] [IsTopologicalGroup Γ] [Finite (ResidueField k)]
    [CharP (ResidueField k) 2] [Algebra F N] [IsScalarTower F L N] in
include a E₀ in
theorem DyadicCurve.choose (MB : Approximation.{u}) (hp : p = 2) (hℓ : 2 < ℓ)
    (hx : RealLift ψ x)
    (hs : ∀ (φ : L →+* ℂ) (c₀ : GK L), RealLift φ c₀ →
      component (η.pull pr) (Z.atZero c₀) = -1)
    (d : DyadicCurve Λ A₀ Y Q x f e₀ ζ₀ ℓ C Z)
    (hf : FiniteDimensional L B) (hg : IsGalois L B) :
    DyadicSection Λ A₀ Y Q x f e₀ ζ₀ ℓ B C := by
  cases d with
  | curve T bad hb fibres =>
    obtain ⟨r,H,_,_,_,_,w,P,hH,hW,hr,ht⟩ :=
      T.specialize MB a.real (odd_rank e₀) hs Fact.out hℓ hf hg hb
    obtain ⟨_,_,hx',_⟩ := w.choose_lift hx hH
    obtain ⟨K,_,_,_,_,_,_,_,Q',z,hd,hq⟩ := Q.cm_join w a.degree a.nonreal hx'
    letI : Algebra M K := Algebra.compHom K (algebraMap M N)
    letI : IsScalarTower M N K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    refine .find w z Q' hH hd hq hW (T.sectionAt w P) ?_
    intro x' φ hx' hx''
    have hc := fibres w z Q' hH hd hq P ht.auxiliary x' φ hx' hx''
    exact GeometricComparison.both A₀ E₀ hp hℓ hr (ht.over K) hc f

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.ZeroNegative
section


/-! # Every real conjugation is negative on the zero section -/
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

variable {U₁ : GK F →* (Two k₁)ˣ}

open Specialization
variable {zero : GK L →* Γ} {B : AlgebraicField L}
    {C : (⟨D₀,Y.want (η.pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).Cover pr.ker}
omit [TopologicalSpace Γ] [NumberField M] [NumberField N] [CharP k₁ ℓ] [IsTopologicalGroup Γ] [Finite (ResidueField k)]
    [CharP (ResidueField k) 2] [Algebra F N] [IsScalarTower F L N] in
theorem zero_negative (hx : RealLift ψ x) (he : W₀.emb x = c)
    (hz : ∀ g, pr (zero g) = g) (φ : L →+* ℂ) (c₀ : GK L) (hc : RealLift φ c₀) :
    component ((a.source hx he).pull pr) (zero c₀) = -1 := by
  change (Q.quadratic a.degree (pr (zero c₀))).val = _
  rw [hz,FieldView.negative a.degree a.nonreal hc]
  rfl

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.DyadicGeometry
section






/-! # Two cohomology systems on a common arithmetic fundamental group -/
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

variable {U₁ : GK F →* (Two k₁)ˣ}

inductive GeometricFibre (Λ : CoefficientTheory.{u}) (A₀ : Spectra.{u})
    (hx : RealLift ψ x) (he : W₀.emb x = c)
    (e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r) (ζ₀ : N)
    (f : ResidueField U.D.D →+* ResidueField k) (ℓ : ℕ) [Fact ℓ.Prime]
    (U₁ : GK F →* (Two k₁)ˣ) : Prop
  | family {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      (pr : Γ →* GK L) (hpr : Continuous pr)
      (D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k))
      (D₁ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) k₁)
      (Z : Comparison.FermatPair e₀ pr Q.emb (component (a.source hx he)) D₀ D₁)
      (models : ∀ (b₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O)
      (h₀ : 2*D'.r+4 < Nat.card k₁)
      (E : EllipticTarget b₀ (component ((a.source hx he).pull pr))
        ((U₁.comp W₀.emb).comp pr) h₀)
      (C : (⟨D₀,Y.want ((a.source hx he).pull pr) f,D₁,E.S⟩ :
        Dwork.Matching.Comparison _ _ _ _).Cover pr.ker),
      DyadicCurve Λ A₀ Y Q x f e₀ ζ₀ ℓ C Z)

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.DyadicFamilies
section


/-! # Geometric inputs after adjoining the two sets of roots of unity -/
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

variable {U₁ : GK F →* (Two k₁)ˣ}

def Families (Λ : CoefficientTheory.{u}) (A₀ : Spectra.{u}) (Y : D.LaunchAny P J c 1 O) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra F L] [Algebra L N] [Algebra F N] [IsScalarTower F L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
    (a : Realization Y I Q W₀) {x : GK L} {ψ : L →+* ℂ}
    (hx : RealLift ψ x) (he : W₀.emb x = c)
    (D' : Dwork.Numbers) (e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r)
    (ζ₀ : N), IsPrimitiveRoot ζ₀ D'.m →
    ∀ s₀ : ℕ, 0 < s₀ → Nat.card (ResidueField U.D.D) = 2^s₀ →
      s₀ ∣ D'.d → D'.n*(2^s₀-1) ∣ 2^D'.d-1 →
    ∀ {k : Type u} [CommRing k] [IsLocalRing k] [Finite (ResidueField k)]
      [CharP (ResidueField k) 2] (f : ResidueField U.D.D →+* ResidueField k),
      Nat.card (ResidueField k) = 2^(2*D'.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D'.n+1) < ℓ → D'.m ∣ ℓ-1 →
      ∀ (U₁ : GK F →* (Two (ULift.{u} (ZMod ℓ)))ˣ),
        IsLocallyConstant U₁ → Function.Surjective U₁ →
        (∀ g, (U₁ g).val.det = 1 ↔ epsBar F ℓ g = 1) →
        a.GeometricFibre Λ A₀ hx he e₀ ζ₀ f ℓ U₁

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FromDyadicFamilies
section


/-! # Choice of the auxiliary coefficient prime and the two residue fields -/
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

variable {U₁ : GK F →* (Two k₁)ˣ}

include E₀ in
theorem Families.trace (A : PotentialTheorem Λ) (S : LargeEllipticImages.{u})
    (T : Dwork.TransvectionLaws.{u}) (MB : Specialization.Approximation.{u}) (hp : p = 2) (hF : Module.finrank ℚ F = 1)
    (G : Families Λ A₀ Y) (h : CyclotomicStart Y) : DyadicTraceFibre A₀ Y := by
  obtain ⟨b,hb⟩ := S F hF
  obtain @⟨L,N,_,_,_,_,_,_,_,_,_,I,Q,W₀,a,x,ψ,hx,he,D',e₀,ζ₀,hz,s₀,hpos,hs,hd,hc⟩ := h
  haveI : CharP (ResidueField U.D.D) 2 := hp ▸ (inferInstance : CharP (ResidueField U.D.D) p)
  obtain ⟨k,_,_,_,_,hk,⟨f⟩⟩ := Dwork.choose_residue _ hs hd D'.degree
  obtain ⟨b',hb'⟩ := G a hx he D' e₀ ζ₀ hz s₀ hpos hs hd hc f hk
  obtain ⟨ℓ,hpℓ,hbound,hℓ,hm⟩ := select_ell D' (max b (max b' (Module.finrank F N + 1)))
  letI : Fact ℓ.Prime := ⟨hpℓ⟩
  obtain ⟨U₁,hu,hU,hdet⟩ := hb ℓ (by omega)
  obtain ⟨pr,hpr,D₀,D₁,Z,models⟩ := hb' ℓ (by omega) hℓ hm U₁ hu hU hdet
  have hL : Nat.card (ULift.{u} (ZMod ℓ)) = ℓ := (Nat.card_ulift _).trans (Nat.card_zmod ℓ)
  refine a.from_geometry (f := f) A₀ E₀ A hp hx he hℓ hm hz (by omega) hL U₁ hu hU hdet hs hpos
    hc hk (T.dyadic _ _) (T.prime _ _ ℓ) hpr Z ?_
  intro b₀ h₀ E C B hf hg
  exact DyadicCurve.choose a A₀ E₀ MB hp (by omega) hx (a.zero_negative hx he Z.proj)
    (models b₀ h₀ E C) hf hg

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end
