import Mathlib.RingTheory.Localization.FractionRing
import CoreBatch10558
import CoreBatch10333
import CoreBatch10468
import CoreBatch10330
import CoreBatch00364
import CoreBatch00349
import CoreBatch10262
import CoreBatch10571
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Field
import CoreBatch10593
import CoreBatch10573
import Mathlib.FieldTheory.Galois.Infinite
import CoreBatch00134


-- RedQExtend
section


/-! # An inverse to a finite birational map on a principal open -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function
namespace Chart

variable {A B : Type u} {F : Type v} [CommRing A] [CommRing B] [Field F]


theorem extend (j : B →+* A) (hj : Injective j) (d : B)
    (h : ∀ a : A, ∃ b : B, j b = j d * a) (s : B →+* F) (hs : s d ≠ 0) :
    ∃ p : A →+* F, p.comp j = s := by
  choose v hv using h
  let f : A → F := fun a ↦ s (v a) / s d
  have e (b : B) : f (j b) = s b := by
    have z : v (j b) = b * d := hj (by rw [hv,map_mul,mul_comm])
    unfold f
    rw [z,map_mul,mul_div_cancel_right₀ _ hs]
  have a (x y : A) : f (x+y) = f x + f y := by
    have z : v (x+y) = v x + v y := hj (by rw [hv,map_add,hv,hv,mul_add])
    unfold f
    rw [z,map_add,add_div]
  have m (x y : A) : f (x*y) = f x * f y := by
    have z : v (x*y) * d = v x * v y := hj (by
      rw [map_mul,map_mul,hv,hv,hv]
      ac_rfl)
    apply mul_right_cancel₀ (mul_ne_zero hs hs)
    unfold f
    rw [← mul_assoc,div_mul_cancel₀ _ hs,mul_mul_mul_comm,div_mul_cancel₀ _ hs,div_mul_cancel₀ _ hs,
      ← map_mul,← map_mul,z]
  have o : f 1 = 1 := by rw [← map_one j,e,map_one]
  have z : f 0 = 0 := by rw [← map_zero j,e,map_zero]
  exact ⟨⟨⟨⟨f,o⟩,m⟩,z,a⟩,RingHom.ext e⟩

end Chart

end BUFM.PositiveBG.Specialization.Approx
end

end


-- SGChoice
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
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* GL (Rows (D.JAny × Fin n) O) k₁}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : SignedTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

variable [IsTopologicalGroup Γ] [Finite (ResidueField k)] [CharP (ResidueField k) 2]
    {s₀ : ℕ} [Algebra F N] [IsScalarTower F L N]
set_option maxHeartbeats 6500000

variable {U₁ : GK F →* GL (Rows (D.JAny × Fin n) O) k₁}

open Specialization
variable {Z : Comparison.FermatPair e₀ pr Q.emb (component η) D₀ D₁} {B : AlgebraicField L}
    {C : (⟨D₀,Y.want (η.pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).Cover pr.ker}

omit [NumberField M] [CharP k₁ ℓ] [IsTopologicalGroup Γ] [Finite (ResidueField k)]
    [CharP (ResidueField k) 2] [Algebra F N] [IsScalarTower F L N] in
include a E₀ in
theorem SignedCurve.choose (MB : Approximation.{u}) (hp : p = 2) (hℓ : 2 < ℓ)
    (hx : RealLift ψ x)
    (hs : ∀ (φ : L →+* ℂ) (c₀ : GK L), RealLift φ c₀ →
      component (η.pull pr) (Z.atZero c₀) = -1)
    (d : SignedCurve Λ A₀ Y Q x f e₀ ζ₀ ℓ C Z)
    (hf : FiniteDimensional L B) (hg : IsGalois L B) :
    SignedSection Λ A₀ Y Q x f e₀ ζ₀ ℓ B C := by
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


-- SGSimultaneous
section







/-! # Imposing an additional finite set of excluded primes in the same curve specialization -/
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
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* GL (Rows (D.JAny × Fin n) O) k₁}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : SignedTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}


open Specialization
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1250000
include E₀ in
theorem from_signed_marked_section [Unique O] (hf' : SinglePrime.FullInertia F p)
    (L₀ : Correspondence A₀) (avoid : Set ℕ) (havoid : avoid.Finite)
    (MB : Approximation.{u}) (A : PotentialTheorem Λ) (hp : p = 2)
    (hx : RealLift ψ x) (he : W₀.emb x = c)
    (hℓ : 2*(D'.n+1) < ℓ) (hs : D'.m ∣ ℓ-1) (hz : IsPrimitiveRoot ζ₀ D'.m)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : SignedTarget a₀ (component ((a.source hx he).pull pr)) (U₀.comp pr) hn}
    (C : (⟨D₀,Y.want ((a.source hx he).pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).Cover pr.ker)
    (lc : (⟨D₀,Y.want ((a.source hx he).pull pr) f,D₁,A₁.S⟩ :
      Dwork.Matching.Comparison _ _ _ _).LocallyConstant)
    {B₀ : AlgebraicField N} (hB : FiniteDimensional N B₀)
    (preserved : ∀ (K : Type u) [Field K] [NumberField K] [Algebra N K] (Z : FieldView N K),
      Z.subfield.fieldRange ⊓ B₀ = ⊥ → SignedAux.Conditions ℓ ((U₀.comp Q.emb).comp Z.emb))
    (Z : Comparison.FermatPair e₀ pr Q.emb (component (a.source hx he)) D₀ D₁)
    (d : SignedCurve Λ A₀ Y Q x f e₀ ζ₀ ℓ C Z) :
    ∃ q, (Nat.Prime q ∧ 2 < q ∧ q ≠ p ∧ q ∉ avoid) ∧ PointAt q A₀.polarized.models Y := by
  obtain ⟨B,hf,hg,hb⟩ := I.both_avoid Q a.first Y.prior.finite hB a.degree a.nonreal
  obtain ⟨ht,h₀,_⟩ := a.signed hx he
  cases d with
  | curve T bad hbad fibres =>
    have hl : 2 < ℓ := by omega
    obtain ⟨r,H,_,_,_,_,w,P',hr,hw,hq₁,hsigns⟩ :=
      T.specialize MB a.real (odd_rank e₀) (a.zero_negative hx he Z.proj)
        Fact.out hl hf hg (hbad.union havoid)
    refine ⟨r,⟨hq₁.prime,hq₁.odd,hp.symm ▸ hq₁.away,fun h ↦ hq₁.fresh (.inr h)⟩,?_⟩
    obtain ⟨x',φ,hφ,hx'⟩ := w.choose_lift hx hr
    obtain ⟨K,_,_,_,_,_,_,_,Q',z,hd,hq⟩ := Q.cm_join w a.degree a.nonreal hφ
    letI : Algebra M K := Algebra.compHom K (algebraMap M N)
    letI : IsScalarTower M N K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let P₀ := T.sectionAt w P'
    obtain ⟨h₁,h₂⟩ := hb H K z w Q' hq hd (show RealLift ψ (w.emb x') by rwa [hx']) hw
    obtain ⟨⟨m⟩,_,hno,habs⟩ := Y.signed_specialize _ f pr P₀ lc hℓ ht h₀ hx' hq (preserved K z h₁)
    have hc := fibres w z Q' hr hd hq P' hsigns.auxiliary x' φ hφ hx'
    exact a.through_observed_companions A₀ E₀ hp hf' L₀ hl hq₁ (hsigns.over K) h₂ hx he hx'
      hq P₀.square m hz hc A hr hd hℓ hs hno habs
end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny
end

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
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* GL (Rows (D.JAny × Fin n) O) k₁}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : SignedTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

variable [IsTopologicalGroup Γ] [Finite (ResidueField k)] [CharP (ResidueField k) 2]
    {s₀ : ℕ} [Algebra F N] [IsScalarTower F L N]
set_option maxHeartbeats 6500000


open Specialization
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1250000
include E₀ in
theorem from_signed_marked_geometry [Unique O] (hf' : SinglePrime.FullInertia F p)
    (L₀ : Correspondence A₀) (avoid : Set ℕ) (havoid : avoid.Finite)
    (MB : Approximation.{u}) (A : PotentialTheorem Λ) (hp : p = 2)
    (hx : RealLift ψ x) (he : W₀.emb x = c)
    (hℓ : 2*(D'.n+1) < ℓ) (hs : D'.m ∣ ℓ-1) (hz : IsPrimitiveRoot ζ₀ D'.m)
    (hF : Module.finrank F N + 1 < ℓ)
    (hL : Nat.card k₁ = ℓ) (U₁ : GK F →* GL (Rows (D.JAny × Fin n) O) k₁) (hu : IsLocallyConstant U₁)
    (hU : SignedAux.Orthogonal U₁)
    (hkeep' : ∃ A : AlgebraicField N, FiniteDimensional N A ∧ IsGalois N A ∧
      ∀ (K : Type u) [Field K] [NumberField K] [Algebra N K] (Z : FieldView N K),
      Z.subfield.fieldRange ⊓ A = ⊥ → SignedAux.Conditions ℓ ((U₁.comp (W₀.tower Q).emb).comp Z.emb))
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
      (E : SignedTarget b₀ (component ((a.source hx he).pull pr))
        ((U₁.comp W₀.emb).comp pr) h₀)
      (C : (⟨D₀,Y.want ((a.source hx he).pull pr) f,D₁,E.S⟩ :
        Dwork.Matching.Comparison _ _ _ _).Cover pr.ker),
      SignedCurve Λ A₀ Y Q x f e₀ ζ₀ ℓ C Z) :
    ∃ q, (Nat.Prime q ∧ 2 < q ∧ q ≠ p ∧ q ∉ avoid) ∧ PointAt q A₀.polarized.models Y := by
  obtain ⟨ha,hy⟩ := a.continuous hx he
  obtain ⟨_,hn,_⟩ := a.signed hx he
  obtain ⟨b₀,h₀,E,lc,⟨C⟩⟩ := Y.signed_cover _ f pr Z (U₁.comp W₀.emb)
    (hu.comp_continuous W₀.continuous) (fun _ ↦ hU _) h₂ hpos hc hk hL hℓ K₂ Kp hpr ha hy hn hx.square
  obtain ⟨B,hB,_,hkeep⟩ := hkeep'
  apply a.from_signed_marked_section A₀ E₀ hf' L₀ avoid havoid MB A hp hx he hℓ hs hz C lc hB _ Z (points b₀ h₀ E C)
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


-- SGFibre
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
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* GL (Rows (D.JAny × Fin n) O) k₁}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : SignedTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

variable [IsTopologicalGroup Γ] [Finite (ResidueField k)] [CharP (ResidueField k) 2]
    {s₀ : ℕ} [Algebra F N] [IsScalarTower F L N]
set_option maxHeartbeats 6500000

variable {U₁ : GK F →* GL (Rows (D.JAny × Fin n) O) k₁}

inductive SignedFibre (Λ : CoefficientTheory.{u}) (A₀ : Spectra.{u})
    (hx : RealLift ψ x) (he : W₀.emb x = c)
    (e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r) (ζ₀ : N)
    (f : ResidueField U.D.D →+* ResidueField k) (ℓ : ℕ) [Fact ℓ.Prime]
    (U₁ : GK F →* GL (Rows (D.JAny × Fin n) O) k₁) : Prop
  | family {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      (pr : Γ →* GK L) (hpr : Continuous pr)
      (D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k))
      (D₁ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) k₁)
      (Z : Comparison.FermatPair e₀ pr Q.emb (component (a.source hx he)) D₀ D₁)
      (models : ∀ (b₀ : Fin (2*D'.r+4+1) ≃ Rows (D.JAny × Fin n) O)
      (h₀ : 2*D'.r+4 < Nat.card k₁)
      (E : SignedTarget b₀ (component ((a.source hx he).pull pr))
        ((U₁.comp W₀.emb).comp pr) h₀)
      (C : (⟨D₀,Y.want ((a.source hx he).pull pr) f,D₁,E.S⟩ :
        Dwork.Matching.Comparison _ _ _ _).Cover pr.ker),
      SignedCurve Λ A₀ Y Q x f e₀ ζ₀ ℓ C Z)

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- SGFamilies
section



/-! # Geometric inputs after adjoining the two sets of roots of unity -/
set_option autoImplicit false
noncomputable section
namespace BUFM.SignedAux
def Split.{a} : Prop :=
  ∀ (F : Type a) [Field F] [NumberField F], Primes.IntegralLevels.InfiniteFrobenius F

theorem Split.pass.{a} (s : Split.{a}) : Split.{a} := s

theorem Split.both.{a} (_ : Split.{a})
    (s : ∀ (F : Type a) [Field F] [NumberField F], Primes.IntegralLevels.InfiniteFrobenius F) :
    Split.{a} := s

end BUFM.SignedAux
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
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* GL (Rows (D.JAny × Fin n) O) k₁}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : SignedTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

variable [IsTopologicalGroup Γ] [Finite (ResidueField k)] [CharP (ResidueField k) 2]
    {s₀ : ℕ} [Algebra F N] [IsScalarTower F L N]
set_option maxHeartbeats 6500000

variable {U₁ : GK F →* GL (Rows (D.JAny × Fin n) O) k₁}

def SignedFamilies (Λ : CoefficientTheory.{u}) (A₀ : Spectra.{u}) (Y : D.LaunchAny P J c 1 O) : Prop :=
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
      ∀ (U₁ : GK F →* GL (Rows (D.JAny × Fin n) O) (ULift.{u} (ZMod ℓ))),
        IsLocallyConstant U₁ → SignedAux.Orthogonal U₁ →
        a.SignedFibre Λ A₀ hx he e₀ ζ₀ f ℓ U₁

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- SGMarked
section





/-! # Choosing the comparison characteristic and the further prime in the given order -/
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
    {hn : 2*D'.r+4 < Nat.card k₁} {U₀ : GK L →* GL (Rows (D.JAny × Fin n) O) k₁}
    {η : SignedSource (GK L) (D.conjugate c)}
    {D₀ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    {D₁ : System (component (η.pull pr)) (Rows (D.JAny × Fin n) O) k₁}
    {A₁ : SignedTarget a₀ (component (η.pull pr)) (U₀.comp pr) hn}

variable [IsTopologicalGroup Γ] [Finite (ResidueField k)] [CharP (ResidueField k) 2]
    {s₀ : ℕ} [Algebra F N] [IsScalarTower F L N]
set_option maxHeartbeats 6500000

variable {U₁ : GK F →* GL (Rows (D.JAny × Fin n) O) k₁}


open Specialization
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1250000
include E₀ in
theorem SignedFamilies.marked [Unique O] (hf' : SinglePrime.FullInertia F p)
    (L₀ : Correspondence A₀) (avoid : Set ℕ) (havoid : avoid.Finite) (A : PotentialTheorem Λ) (S : SignedAux.Split.{u})
    (T : Dwork.TransvectionLaws.{u}) (MB : Specialization.Approximation.{u}) (hp : p = 2) (hF : Module.finrank ℚ F = 1)
    (G : SignedFamilies Λ A₀ Y) (h : CyclotomicStart Y) :
    ∃ q, (Nat.Prime q ∧ 2 < q ∧ q ≠ p ∧ q ∉ avoid) ∧ PointAt q A₀.polarized.models Y := by
  obtain @⟨L,N,_,_,_,_,_,_,_,_,_,I,Q,W₀,a,x,ψ,hx,he,D',e₀,ζ₀,hz,s₀,hpos,hs,hd,hc⟩ := h
  haveI : CharP (ResidueField U.D.D) 2 := hp ▸ (inferInstance : CharP (ResidueField U.D.D) p)
  obtain ⟨k,_,_,_,_,hk,⟨f⟩⟩ := Dwork.choose_residue _ hs hd D'.degree
  obtain ⟨b',hb'⟩ := G a hx he D' e₀ ζ₀ hz s₀ hpos hs hd hc f hk
  obtain ⟨ℓ,hpℓ,hbound,hℓ,hm⟩ := select_ell D' (max b' (Module.finrank F N + 1))
  letI : Fact ℓ.Prime := ⟨hpℓ⟩
  have htwo : (2 : ULift.{u} (ZMod ℓ)) ≠ 0 := by
    intro he'
    have hd' := (CharP.cast_eq_zero_iff (ULift.{u} (ZMod ℓ)) ℓ 2).mp (by simpa using he')
    have := Nat.le_of_dvd (by decide : 0 < 2) hd'
    omega
  let i := e₀.symm (Sum.inl 0 : Dwork.Index D'.r)
  obtain ⟨U₁,hu,hU,havoidance⟩ := SignedAux.acquire (W₀.tower Q) hF
    (p := ℓ) (by omega) (S F) i htwo
  obtain ⟨pr,hpr,D₀,D₁,Z,models⟩ := hb' ℓ (by omega) hℓ hm U₁ hu hU
  have hL : Nat.card (ULift.{u} (ZMod ℓ)) = ℓ := (Nat.card_ulift _).trans (Nat.card_zmod ℓ)
  exact a.from_signed_marked_geometry (f := f) A₀ E₀ hf' L₀ avoid havoid MB A hp hx he hℓ hm hz (by omega) hL U₁ hu hU havoidance hs hpos
    hc hk (T.dyadic _ _) (T.prime _ _ ℓ) hpr Z models
end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- RedGFirstCorrection
section

/-! # Finite rank approximation up to the coefficient uniformizer -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing K] [Algebra O K] {n m : ℕ} {t d : O}
variable [IsAdicComplete (maximalIdeal O) O] [IsDomain K] [IsNoetherianRing K]
    [IsLocalRing K] [Finite (ResidueField K)] [IsLocalHom (algebraMap O K)]

omit [IsLocalHom (algebraMap O K)] in
theorem first_correction (h : Module.Flat O K) (ht : Irreducible t) (n : ℕ) :
    ∃ c : Correction O K, ∀ x : K, ∃ y : K, c.err x - t • y ∈ maximalIdeal K ^ n := by
  let J := Ideal.map (algebraMap O K) (maximalIdeal O)
  let I := maximalIdeal K ^ n ⊔ J
  let B := K ⧸ I
  haveI : Finite (K ⧸ maximalIdeal K) := ‹Finite (ResidueField K)›
  haveI : Finite (K ⧸ maximalIdeal K ^ n) := Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n
  haveI : Finite B := Finite.of_surjective _ (Ideal.Quotient.factor_surjective
    (show maximalIdeal K ^ n ≤ I from le_sup_left))
  let q := Ideal.Quotient.mkₐ O I
  let j : ResidueField O →+* B := Ideal.Quotient.lift (maximalIdeal O)
    (algebraMap O B) (by
      intro a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((show J ≤ I from le_sup_right) (Ideal.mem_map_of_mem _ ha)))
  letI : Algebra (ResidueField O) B := j.toAlgebra
  haveI : IsScalarTower O (ResidueField O) B :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : Module.Finite (ResidueField O) B := Module.Finite.of_finite
  let b := Module.Free.chooseBasis (ResidueField O) B
  choose v hv using fun i ↦ Ideal.Quotient.mkₐ_surjective O I (b i)
  let w := fun i ↦ ((b.coord i).restrictScalars O).comp q.toLinearMap
  have hw (i) : ContinuousFunctional (w i) := by
    refine ⟨n,fun x hx ↦ ?_⟩
    change (b.coord i) (q x) = 0
    rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show maximalIdeal K ^ n ≤ I from le_sup_left) hx),map_zero]
  choose f hf using fun i ↦ lift_residual h (w i) (hw i)
  let c : Correction O K := {ι := Module.Free.ChooseBasisIndex (ResidueField O) B, f := f, v := v}
  refine ⟨c,fun x ↦ ?_⟩
  have hh : c.err x ∈ I := by
    apply (Ideal.Quotient.eq (I:=I)).mp
    change q x = q (∑ i, (f i).val x • v i)
    rw [map_sum]
    refine (b.sum_repr (q x)).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have eq : algebraMap O (ResidueField O) ((f i).val x) = b.repr (q x) i := hf i x
    rw [map_smul,show q (v i) = b i from hv i,←eq,IsScalarTower.algebraMap_smul]
  obtain ⟨a,ha,z,hz,he⟩ := Submodule.mem_sup.mp hh
  change z ∈ Ideal.map (algebraMap O K) (maximalIdeal O) at hz
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht,Ideal.map_span,
    Set.image_singleton,Ideal.mem_span_singleton] at hz
  obtain ⟨y,hy⟩ := hz
  refine ⟨y,?_⟩
  rwa [←he,hy,Algebra.smul_def,add_sub_cancel_right]

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGDVRApproximation
section

/-! # Successive corrections produce arbitrary finite precision -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing K] [Algebra O K] {n m : ℕ} {t d : O}
variable [IsAdicComplete (maximalIdeal O) O] [IsDomain K] [IsNoetherianRing K]
    [IsLocalRing K] [Finite (ResidueField K)] [IsLocalHom (algebraMap O K)]

theorem next_correction (h : Module.Flat O K) (ht : Irreducible t) (n d : ℕ) :
    ∃ c : Correction O K, ∀ x : K, ∃ y : K, c.err x - (t^d) • y ∈ maximalIdeal K ^ n := by
  induction d with
  | zero =>
    obtain ⟨c,_⟩ := first_correction h ht n
    exact ⟨c,fun x ↦ ⟨c.err x,by simp⟩⟩
  | succ d ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨m,hm⟩ := c.small n
    obtain ⟨p,hp⟩ := first_correction h ht m
    refine ⟨c.repair p,fun x ↦ ?_⟩
    obtain ⟨y,hy⟩ := hp x
    obtain ⟨z,hz⟩ := hc y
    have he := hm _ hy
    rw [map_sub,map_smul] at he
    have hf : t • (c.err y - t^d • z) ∈ maximalIdeal K ^ n := by
      rw [Algebra.smul_def]
      exact (maximalIdeal K ^ n).mul_mem_left _ hz
    rw [smul_sub,←mul_smul,←pow_succ'] at hf
    have hh := (maximalIdeal K ^ n).add_mem he hf
    rw [sub_add_sub_cancel] at hh
    exact ⟨z,by rwa [Correction.repair_apply]⟩

theorem dvr_approximation (h : Module.Flat O K) : Approximable O K := by
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible O
  have ht' : t ∈ maximalIdeal O := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht,Ideal.mem_span_singleton]
  intro n
  obtain ⟨c,hc⟩ := next_correction h ht n n
  refine ⟨c.ι,c.ft,c.f,c.v,fun x ↦ ?_⟩
  obtain ⟨y,hy⟩ := hc x
  suffices hs : t ^ n • y ∈ maximalIdeal K ^ n by
    have he := (maximalIdeal K ^ n).add_mem hy hs
    rw [sub_add_cancel] at he
    exact he
  rw [Algebra.smul_def]
  exact (maximalIdeal K ^ n).mul_mem_right _ (local_power (Ideal.pow_mem_pow ht' n))

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedPMonic
section




/-! # A monogenic integral model embeds into its generic fibre -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Constants

theorem generic {f : R[X]} (hm : f.Monic) (s : R →+* K) (hs : Injective s) :
    ∃ j : AdjoinRoot f →+* AdjoinRoot (f.map s), Injective j ∧
      j.comp (AdjoinRoot.of f) = (AdjoinRoot.of (f.map s)).comp s := by
  let g := f.map s
  let a := (AdjoinRoot.of g).comp s
  have hz : f.eval₂ a (AdjoinRoot.root g) = 0 := by
    rw [← eval₂_map]
    exact AdjoinRoot.eval₂_root g
  let j := AdjoinRoot.lift a _ hz
  refine ⟨j,?_,AdjoinRoot.lift_comp_of hz⟩
  rw [injective_iff_map_eq_zero]
  intro z h
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
  change AdjoinRoot.lift a _ hz (AdjoinRoot.mk f p) = 0 at h
  rw [AdjoinRoot.lift_mk] at h
  change p.eval₂ ((AdjoinRoot.of g).comp s) (AdjoinRoot.root g) = 0 at h
  rw [← eval₂_map] at h
  change aeval (AdjoinRoot.root g) (p.map s) = 0 at h
  rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero] at h
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.map_dvd_map s hs hm).mp h)

theorem prolong {f : R[X]} (s : R →+* K) (j : AdjoinRoot f →+* AdjoinRoot (f.map s))
    (hj : j.comp (AdjoinRoot.of f) = (AdjoinRoot.of (f.map s)).comp s)
    (φ : AdjoinRoot f →+* AdjoinRoot f) (hφ : φ.comp (AdjoinRoot.of f) = AdjoinRoot.of f) :
    ∃ a : AdjoinRoot (f.map s) →ₐ[K] AdjoinRoot (f.map s),
      a (AdjoinRoot.root (f.map s)) = j (φ (AdjoinRoot.root f)) := by
  have h : aeval (j (φ (AdjoinRoot.root f))) (f.map s) = 0 := by
    rw [aeval_def,eval₂_map]
    change f.eval₂ ((AdjoinRoot.of (f.map s)).comp s) (j (φ (AdjoinRoot.root f))) = 0
    rw [← hj,← hom_eval₂,← hφ,← hom_eval₂,AdjoinRoot.eval₂_root,map_zero,map_zero]
  exact ⟨AdjoinRoot.liftHom _ _ h, AdjoinRoot.liftHom_root _ _⟩

end Constants

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPGalCard
section



/-! # Degree criterion for the generic field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Constants
variable {k L : Type u} [Field k] [Field L]
    [Finite k] [Finite F] [Algebra k F] [Algebra K L] [FiniteDimensional K L]

theorem galois_of_lifts (h : finrank K L = finrank k F)
    (e : (F ≃ₐ[k] F) → (L →ₐ[K] L)) (he : Injective e) : IsGalois K L := by
  haveI : FiniteDimensional k F := Module.Finite.of_finite
  refine IsGalois.of_card_aut_eq_finrank K L ?_
  rw [← Nat.card_eq_fintype_card,Nat.card_congr (Algebra.IsAlgebraic.algEquivEquivAlgHom K L).toEquiv]
  refine (card_algHom_le_finrank K L L).antisymm ?_
  rw [h,← IsGalois.card_aut_eq_finrank k F,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective e he

end Constants

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTWeight
section




/-! # Separating two absolute values by rational functions -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Filter Topology
namespace Approximation
variable {k : Type u} [Field k] {I : Type v} {F : I → Type u}
    [∀ i, NontriviallyNormedField (F i)] {s : ∀ i, k →+* F i}

def Independent (s : ∀ i, k →+* F i) : Prop :=
  ∀ i j, i ≠ j → ∃ x, 1 < ‖s i x‖ ∧ ‖s j x‖ < 1

def weight (x : k) (n : ℕ) := x^n / (1 + x^n)

theorem small (i : I) {x : k} (h : ‖s i x‖ < 1) :
    Tendsto (fun n ↦ s i (weight x n)) atTop (𝓝 0) := by
  have c := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
  simpa only [weight,map_div₀,map_add,map_one,map_pow,add_zero,zero_div]
    using c.div (tendsto_const_nhds (x:=(1:F i)) |>.add c) (by simp)

theorem big (i : I) {x : k} (h : 1 < ‖s i x‖) :
    Tendsto (fun n ↦ s i (weight x n)) atTop (𝓝 1) := by
  have z : s i x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans h).ne'
  have hi : ‖(s i x)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  have c := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hi
  have v : Tendsto (fun n : ℕ ↦ ((s i x)⁻¹ ^ n + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (c.add (tendsto_const_nhds (x:=(1:F i)))).inv₀ (by simp)
  refine v.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [weight,map_div₀,map_pow,map_add,map_one,map_pow,inv_pow]
  have r : ((s i x ^ n)⁻¹ + 1) = (1 + s i x ^ n) / s i x ^ n := by
    rw [add_div,one_div,div_self (pow_ne_zero n z)]
  rw [r,inv_div]

end Approximation

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTPeak
section


/-! # Isolating one absolute value in a finite set -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Filter Topology
namespace Approximation
variable {k : Type u} [Field k] {I : Type v} {F : I → Type u}
    [∀ i, NontriviallyNormedField (F i)] {s : ∀ i, k →+* F i}

theorem Independent.peak (h : Independent s) (d : ∀ i, DenseRange (s i)) (i : I)
    (A : Finset I) (hi : i ∉ A) :
    ∃ x, 1 < ‖s i x‖ ∧ ∀ j ∈ A, ‖s j x‖ < 1 := by
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨y,hy⟩ := NormedField.exists_one_lt_norm (F i)
    obtain ⟨x,hx⟩ := (d i).mem_nhds (show {z | 1 < ‖z‖} ∈ 𝓝 y from
      continuous_norm.continuousAt.preimage_mem_nhds (lt_mem_nhds hy))
    exact ⟨x,hx,by simp⟩
  | insert j A _ ih =>
    obtain ⟨x,hx,kx⟩ := ih (fun v ↦ hi (mem_insert_of_mem v))
    obtain ⟨y,hy,ky⟩ := h i j (fun e ↦ hi (e.symm ▸ mem_insert_self j A))
    rcases le_or_gt ‖s j x‖ 1 with hj | hj
    · have hp : ∀ᶠ n : ℕ in atTop, ∀ k ∈ A, ‖s k (y * x ^ n)‖ < 1 := by
        apply (eventually_all_finset A).mpr
        intro k hk
        have e : Tendsto (fun n : ℕ ↦ s k (y * x ^ n)) atTop (𝓝 0) := by
          simpa only [map_mul,map_pow,mul_zero] using
            (tendsto_const_nhds (x:=s k y)).mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (kx k hk))
        exact e.norm.eventually (gt_mem_nhds (by simp))
      obtain ⟨n,hn⟩ := hp.exists
      refine ⟨y * x^n,?_,fun k hk ↦ ?_⟩
      · rw [map_mul,map_pow,norm_mul,norm_pow]
        exact hy.trans_le (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hx.le))
      rcases mem_insert.mp hk with rfl|hk
      · rw [map_mul,map_pow,norm_mul,norm_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hj)) ky
      · exact hn _ hk
    · let a (n : ℕ) := y * weight x n
      have good (k : I) (hk : 1 < ‖s k x‖) : Tendsto (fun n ↦ s k (a n)) atTop (𝓝 (s k y)) := by
        simpa only [a,map_mul,mul_one] using (tendsto_const_nhds (x:=s k y)).mul (big k hk)
      have hp : ∀ᶠ n in atTop, ∀ k ∈ A, ‖s k (a n)‖ < 1 := by
        apply (eventually_all_finset A).mpr
        intro k hk
        have e : Tendsto (fun n ↦ s k (a n)) atTop (𝓝 0) := by
          simpa only [a,map_mul,mul_zero] using (tendsto_const_nhds (x:=s k y)).mul (small k (kx k hk))
        exact e.norm.eventually (gt_mem_nhds (by simp))
      obtain ⟨n,hn,hn',hn''⟩ := (hp.and (((good i hx).norm.eventually
        (lt_mem_nhds hy)).and ((good j hj).norm.eventually (gt_mem_nhds ky)))).exists
      exact ⟨a n,hn',(Finset.forall_mem_insert j A _).mpr ⟨hn'',hn⟩⟩

end Approximation

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTWeak
section


/-! # Simultaneous approximation at finitely many independent absolute values -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Filter Topology
namespace Approximation
variable {k : Type u} [Field k] {I : Type v} {F : I → Type u}
    [∀ i, NontriviallyNormedField (F i)] {s : ∀ i, k →+* F i}

variable [Fintype I] {σ : Type w}

theorem Independent.weights (h : Independent s) (d : ∀ i, DenseRange (s i)) :
    ∃ e : I → ℕ → k, ∀ i j, Tendsto (fun n ↦ s j (e i n)) atTop
      (𝓝 (if i = j then (1 : F j) else 0)) := by
  choose x hx hy using fun i ↦ h.peak d i (univ.erase i) (by simp)
  refine ⟨fun i ↦ weight (x i),fun i j ↦ ?_⟩
  split
  · subst j
    exact big _ (hx _)
  · rename_i ne
    exact small _ (hy _ _ (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩))

theorem Independent.weak (h : Independent s) (d : ∀ i, DenseRange (s i))
    (U : ∀ i, Set (σ → F i)) (hU : ∀ i, IsOpen (U i)) (hp : ∀ i, (U i).Nonempty) :
    ∃ x : σ → k, ∀ i, s i ∘ x ∈ U i := by
  have D (i : I) : DenseRange (fun x : σ → k ↦ s i ∘ x) :=
    DenseRange.piMap (f:=fun _ : σ ↦ (s i : k → F i)) fun _ ↦ d i
  choose b hb using fun i ↦ (D i).exists_mem_open (hU i) (hp i)
  obtain ⟨e,he⟩ := h.weights d
  let a (n : ℕ) (r : σ) := ∑ i, e i n * b i r
  have lim (j : I) : Tendsto (fun n ↦ s j ∘ a n) atTop (𝓝 (s j ∘ b j)) := by
    apply tendsto_pi_nhds.mpr
    intro r
    have u := tendsto_finset_sum (f:=fun i n ↦ s j (e i n) * s j (b i r))
      (a:=fun i ↦ (if i = j then (1 : F j) else 0) * s j (b i r)) univ
      (fun i _ ↦ (he i j).mul_const (s j (b i r)))
    simpa [Function.comp,a,map_sum,map_mul,ite_mul] using u
  have good : ∀ᶠ n in atTop, ∀ j, s j ∘ a n ∈ U j :=
    eventually_all.mpr fun j ↦ (lim j).eventually ((hU j).mem_nhds (hb j))
  obtain ⟨n,hn⟩ := good.exists
  exact ⟨a n,hn⟩

end Approximation

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTAvoid
section



/-! # Simultaneous approximation outside a prescribed hypersurface -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Filter Topology
namespace Approximation
variable {k : Type u} [Field k] {I : Type v} {F : I → Type u}
    [∀ i, NontriviallyNormedField (F i)] {s : ∀ i, k →+* F i}

variable [Fintype I] [Nonempty I] [∀ i, CompleteSpace (F i)] {σ : Type u} [Fintype σ]

open MvPolynomial

theorem Independent.avoid (h : Independent s) (d : ∀ i, DenseRange (s i))
    (W : ∀ i, (σ → F i) → Prop) (near : ∀ i, ∃ z, ∀ᶠ a in 𝓝 z, W i a)
    {p : MvPolynomial σ k} (hp : p ≠ 0) :
    ∃ x : σ → k, eval x p ≠ 0 ∧ ∀ i, W i (s i ∘ x) := by
  let q (i : I) := MvPolynomial.map (s i) p
  let G (i : I) := interior {a | W i a}
  let U (i : I) := G i ∩ {a | Newton.value (q i) a ≠ 0}
  have o (i : I) : IsOpen (U i) :=
    isOpen_interior.inter (isOpen_ne_fun (Newton.value_cont (q i)) continuous_const)
  have ne (i : I) : (U i).Nonempty := by
    obtain ⟨z,hz⟩ := near i
    have hq : q i ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ (s i).injective)).mpr hp
    haveI : Algebra.Smooth (F i) (MvPolynomial σ (F i)) := {}
    have v : G i ∈ 𝓝 (aeval (R:=F i) z ∘ X) := by
      rw [show (aeval (R:=F i) z ∘ X) = z by ext a; simp]
      exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hz)
    obtain ⟨P,hP,b⟩ := Newton.density X (aeval z) (G i) v hq
    have e : aeval (P ∘ X) = P := algHom_ext fun a ↦ by rw [aeval_X]; rfl
    refine ⟨P ∘ X,hP,?_⟩
    change (aeval (R:=F i) (P ∘ X)) (q i) ≠ 0
    rwa [e]
  obtain ⟨x,hx⟩ := h.weak d U o ne
  refine ⟨x,?_,fun i ↦ interior_subset (hx i).1⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  have hi : eval (s i ∘ x) (MvPolynomial.map (s i) p) ≠ 0 := (hx i).2
  rwa [eval_map,← eval₂_comp,map_ne_zero_iff _ (s i).injective] at hi

end Approximation

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPPower
section



/-! # Degree powers in a Galois completion -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module
variable {F D R C : Type u} [Field F] [Field D] [Field R] [Field C]
    [Algebra F D] [FiniteDimensional F D] [IsGalois F D] [Algebra R C]

theorem power_fixed (M : IntermediateField R C) (α : C ≃ₐ[R] C) (j : F ≃+* R) (e : D ≃+* M)
    (h : ∀ x, e (algebraMap F D x) = algebraMap R M (j x)) :
    α ^ (finrank F D) ∈ M.fixingSubgroup := by
  letI := Algebra.compHom C j.toRingHom
  let ψ : C ≃ₐ[F] C := { α.toRingEquiv with commutes' := fun x ↦ α.commutes (j x) }
  let i : D →ₐ[F] C :=
    { M.val.toRingHom.comp e.toRingHom with
      commutes' := fun x ↦ congrArg Subtype.val (h x) }
  obtain ⟨σ,hσ⟩ := transport_normal i (ψ.toAlgHom.comp i)
  have key (n : ℕ) (x : D) : i ((σ^n) x) = (α^n) (i x) := by
    induction n with
    | zero => rw [pow_zero,pow_zero];rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      exact (hσ _).trans (congrArg α ih)
  have u : σ ^ finrank F D = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
  have t : i x = y := congrArg Subtype.val hx
  rw [← t,← key,u]
  rfl

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPResAuto
section




/-! # Automorphisms of a finite residue field lift across a monogenic étale extension -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

open BUFM.Geometry.EtaleConstruction Reduction.FiniteDVR

namespace Constants
variable [IsLocalRing R] [Finite (ResidueField R)] [Finite F] [Algebra (ResidueField R) F]

theorem ring_residue [IsLocalRing T] (q : T →+* F) (hq : Surjective q) :
    ∃ e : ResidueField T ≃+* F, ∀ t, e (residue T t) = q t := by
  haveI : Finite (ResidueField F) := Finite.of_surjective (residue F) residue_surjective
  haveI := BUFM.Series.toward_finite q
  let f := ResidueField.lift q
  have hf : Surjective f := by
    intro x
    obtain ⟨y,rfl⟩ := hq x
    exact ⟨residue T y,ResidueField.lift_residue_apply q y⟩
  exact ⟨RingEquiv.ofBijective f ⟨f.injective,hf⟩,ResidueField.lift_residue_apply q⟩

theorem aut [IsLocalRing T] [IsNoetherianRing T]
    [IsAdicComplete (maximalIdeal T) T] [Finite (ResidueField T)]
    (a : R →+* T) (e : BUFM.Geometry.LiftConstants a)
    (q : T →+* F) (hq : Surjective q)
    (he : q.comp a = (algebraMap (ResidueField R) F).comp (residue R))
    (σ : F ≃ₐ[ResidueField R] F) :
    ∃ φ : T →+* T, φ.comp a = a ∧ ∀ t, q (φ t) = σ (q t) := by
  obtain ⟨u,hu⟩ := ring_residue q hq
  let w := u.symm.toRingHom.comp (σ.toAlgHom.toRingHom.comp q)
  have hw : w.comp a = (residue T).comp a := by
    apply RingHom.ext
    intro x
    change u.symm (σ (q (a x))) = residue T (a x)
    apply u.injective
    rw [RingEquiv.apply_symm_apply,hu]
    change σ (q.comp a x) = q.comp a x
    rw [he,RingHom.comp_apply,σ.commutes]
  obtain ⟨φ,hφ,h⟩ := e a w hw
  refine ⟨φ,hφ,fun t ↦ ?_⟩
  have h' : residue T (φ t) = u.symm (σ (q t)) := DFunLike.congr_fun h t
  rw [← hu,h',RingEquiv.apply_symm_apply]

theorem present :
    ∃ f : R[X], f.Monic ∧ Irreducible (f.map (residue R)) ∧
    (f.map (residue R)).Separable ∧ f.natDegree = finrank (ResidueField R) F ∧
    ∃ q : AdjoinRoot f →+* F, Surjective q ∧
      q.comp (AdjoinRoot.of f) = (algebraMap (ResidueField R) F).comp (residue R) := by
  haveI : Module.Finite (ResidueField R) F := Module.Finite.of_finite
  let pb := Field.powerBasisOfFiniteOfSeparable (ResidueField R) F
  have hl : minpoly (ResidueField R) pb.gen ∈ lifts (residue R) :=
    (mem_lifts _).mpr (map_surjective (residue R) residue_surjective _)
  obtain ⟨f,hf,hd,hm⟩ := lifts_and_natDegree_eq_and_monic hl (minpoly.monic pb.isIntegral_gen)
  obtain ⟨q,hq,he,_⟩ := primitive_quotient pb residue_surjective hf
  refine ⟨f,hm,?_,?_,?_,q,hq,he⟩
  · rw [hf]
    exact minpoly.irreducible pb.isIntegral_gen
  · rw [hf]
    exact Algebra.IsSeparable.isSeparable _ pb.gen
  · rw [hd,pb.natDegree_minpoly,pb.finrank]

end Constants

end BUFM.PositiveBG.Specialization.Approx
end

end
