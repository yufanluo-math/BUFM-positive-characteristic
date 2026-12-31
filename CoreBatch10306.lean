import CoreBatch10299
import CoreBatch10301
import CoreBatch10278
import CoreBatch10295
import CoreBatch10296
import CoreBatch00752
import CoreBatch10270
import CoreBatch10281
import BUFM.SameRealization
import CoreBatch00118
import CoreBatch00726


-- Positive.AlgebraicCoefficientPoint
section




/-! # The algebraic coefficient field of a complete integral lattice -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

def AlgebraicAt (i : ℤ_[p] →+* E) : Prop :=
  letI := i.toAlgebra
  Algebra.IsAlgebraic ℤ_[p] E

theorem closed_point (κ : ℤ_[p] →+* V.D) :
    AlgebraicAt ((base V).comp ((inc V).comp κ)) := by
  letI := ((base V).comp ((inc V).comp κ)).toAlgebra
  letI := κ.toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq (R := ℤ_[p]) (S := V.D) (A := Closure V.D)
    fun x ↦ base_eval V (κ x)
  haveI : Module.Finite ℤ_[p] V.D := finite_scalar_map κ
  haveI := closure_algebraic V.D
  exact Algebra.IsAlgebraic.trans ℤ_[p] V.D (Closure V.D)

variable [TopologicalSpace E] [T2Space E]

theorem AlgebraicComparison.complex (h : AlgebraicComparison i j) : Nonempty (Ω ≃+* ℂ) := by
  cases h with
  | localField V κ c j => exact ⟨j.symm.trans c.j.symm⟩

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.IdentifyCoefficientFields
section


/-! # A comparison with the fixed complex field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

namespace Form.Catalogue
variable (B : Form.Catalogue.{u})

omit [CharZero E] in
theorem exists_complex (hb : AlgebraicAt (b.comp ((inc V).comp κ))) :
    Nonempty (E ≃+* B.C) := by
  letI := (b.comp ((inc V).comp κ)).toAlgebra
  letI := ((inc V).comp κ).toAlgebra
  letI := b.toAlgebra
  haveI : IsScalarTower ℤ_[p] (FractionRing V.D) E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.IsAlgebraic ℤ_[p] E := hb
  haveI : Algebra.IsAlgebraic (FractionRing V.D) E :=
    Algebra.IsAlgebraic.extendScalars (R := ℤ_[p])
      ((IsFractionRing.injective V.D (FractionRing V.D)).comp (Coefficient.injective κ))
  haveI : IsAlgClosure (FractionRing V.D) E := ⟨inferInstance,inferInstance⟩
  let e := IsAlgClosure.equiv (FractionRing V.D) E (Closure V.D)
  obtain ⟨c⟩ := comparison_exists V.D
  exact ⟨e.toRingEquiv.trans (c.j.symm.trans B.complex.symm)⟩

end Form.Catalogue
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.WeightZeroOrdinarity
section




/-! # Ordinary flags in weight zero on a totally real field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

/-- In the convention HT(epsilon) = -1, a basis vector with index a has
weight a. In BLGGT, pp. 528--529, it contributes to gr^(n-a), with exponent
b = -a on units. Fil^j is spanned by the vectors with a ≤ n-j. In increasing
weight order the matrices on column vectors are upper triangular. -/
def OrdinaryAtZero (i : ℤ_[p] →+* E) (T : GK K →* GL ι E) : Prop :=
  ∀ v : PointAt K p, ∃ (X : GL ι E) (a : ι ≃ Fin (Fintype.card ι)),
    (∀ g : decomp v.w, ∀ s t, a t < a s → (X.inv * (T g.val).val * X.val) s t = 0) ∧
    ∀ g : decomp v.w, InertiaAt v.w g.val → ∀ s,
      (X.inv * (T g.val).val * X.val) s s = i (((epsilon K p g.val)⁻¹ ^ (a s).val).val)

omit [NumberField K] [CharZero E] [IsAlgClosed E] in
theorem ordinary_split {T : GK K →* GL ι ℤ_[p]}
    (h : ∀ v : PointAt K p, SplitCharacters p T v.w) (i : ℤ_[p] →+* E) :
    OrdinaryAtZero i ((GeneralLinearGroup.map i).comp T) := by
  intro v
  obtain ⟨a,ξ,hξ,ht⟩ := h v
  refine ⟨1,a,?_,?_⟩
  · intro g s t hs
    have hn : s ≠ t := fun e ↦ (ne_of_lt hs) (congrArg _ e.symm)
    change (1 * i.mapMatrix (T g.val).val * 1 : Matrix ι ι E) s t = 0
    rw [one_mul,mul_one,ht,RingHom.mapMatrix_apply,Matrix.map_apply,diagonal_apply_ne _ hn,map_zero]
  intro g hg s
  change (1 * i.mapMatrix (T g.val).val * 1 : Matrix ι ι E) s s = _
  rw [one_mul,mul_one,ht,RingHom.mapMatrix_apply,Matrix.map_apply,diagonal_apply_eq,hξ s _ hg,one_mul]

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.RealComplexParameters
section



/-! # Transport of the weight-zero parameters of a totally real field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

namespace Form.Catalogue
variable (B : Form.Catalogue.{u})

def realCusp (π : ParameterData K ι Ω) : Prop :=
  ∃ (f : B.C ≃+* Ω) (P : ParameterData K ι B.C), B.real P ∧ P.move f = π

def realData (D : InductionSpectrum.{u}) : RealParameters.{u} where
  ordinary i j T := AlgebraicAt i ∧ Function.Bijective j ∧ OrdinaryAtZero i T
  residual := fun {ℓ} [_] ↦ D.congruent ℓ
  cusp := B.realCusp

def RealGalois (A : Spectra.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K ι E : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] [Field E] [CharZero E] [IsAlgClosed E]
    [TopologicalSpace E] [T2Space E] {π : ParameterData K ι B.C}
    {κ : ℤ_[p] →+* E} {i : E →+* B.C},
    RealBase K → AlgebraicComparison κ i → B.real π → RegularAt π p →
    ∃ T : GK K →* GL ι E, AutomorphicAt π p i T ∧ A.real κ T

theorem real_galois {A : Spectra.{u}} (D : InductionSpectrum.{u}) (h : B.RealGalois A) :
    (B.realData D).galois B.parameters A := by
  intro p _ K ι E Ω _ _ _ _ _ _ _ _ _ _ _ _ π κ i hr hi hπ hreg
  obtain ⟨f,P,hP,rfl⟩ := hπ
  obtain ⟨T,ht,ha⟩ := h hr (AlgebraicComparison.move f.symm hi) hP
    (ParameterData.regular f hreg)
  exact ⟨T,ht.move f (fun x ↦ f.apply_symm_apply (i x)),ha⟩

end Form.Catalogue
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.TotallyRealLifting
section


/-! # The ordinary lifting theorem with a single complex target -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

namespace Form.Catalogue
variable (B : Form.Catalogue.{u})

open SingleBlock AtCoefficient CutAt Reduction.Avoidance

def Lift (D : InductionSpectrum.{u}) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K E : Type u} [Field K] [NumberField K]
    [Field E] [CharZero E] [IsAlgClosed E]
    {ι : Type u} [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {r : GK K →* GL ι V.D} {J : GL ι V.D} {κ : ℤ_[ℓ] →+* V.D}
    {b : FractionRing V.D →+* E},
    RealBase K → 0 < Fintype.card ι → 2*(Fintype.card ι+1) ≤ ℓ →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ ℓ) →
    IntegralSimilitude κ r J → J.valᵀ = -J.val →
    (∀ m, IsLocallyConstant (modLevel r m)) → FiniteRamification r →
    AlgebraicAt (b.comp ((inc V).comp κ)) →
    OrdinaryAtZero (b.comp ((inc V).comp κ)) (scalarExtension b r) →
    CyclotomicSimple ℓ (latticeBar r) → D.congruent ℓ (latticeBar r) →
    ∃ (j : E ≃+* B.C) (π : ParameterData K ι B.C),
      B.real π ∧ CompatibleAt π ℓ j.toRingHom (scalarExtension b r)

theorem lift {D : InductionSpectrum.{u}} (h : B.Lift D) :
    (D.ordinary (B.realData D)).lifting := by
  intro ℓ _ K E Ω _ _ _ _ _ _ _ _ ι _ _ V _ r J κ b i hr hn _ hz hb hp ha h₁ h₂ ho _ hs hT
  have hl : 2*(Fintype.card ι+1) ≤ ℓ := by
    simpa only [finrank_top,Module.finrank_pi] using hb E ⊤
  obtain ⟨hc,hj,hu⟩ := ho
  obtain ⟨j,P,hP,hc⟩ := h hr hn hl hz hp ha h₁ h₂ hc hu hs hT
  let f := j.symm.trans (RingEquiv.ofBijective i hj)
  exact ⟨_,⟨f,P,hP,rfl⟩,hc.move f (fun x ↦ congrArg i (j.symm_apply_apply x))⟩

end Form.Catalogue
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.InducedMultiplierNorm
section



/-! # The normalization factor in the ordinary residual witness -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

theorem norm_eval (z : Frobenius K) (h : Primes.below z.v ≠ ℓ) (hn : 0 < n) :
    (normPower ℓ n K z.φ⁻¹).val = (Primes.norm z.v : ℤ_[ℓ]) ^ (n-1) := by
  have he : (1:ℤ) - n = -((n-1 : ℕ) : ℤ) := by omega
  change ((epsilon K ℓ z.φ⁻¹ ^ ((1:ℤ)-n)).val) = _
  rw [map_inv,he,zpow_neg,inv_zpow,inv_inv,zpow_natCast,
      Units.val_pow_eq_pow_val,Primes.frobenius_law K ℓ z h]

theorem dual_eval (h : D.OrdinaryWitness t) (z : Frobenius K) (hz : Primes.below z.v ≠ ℓ)
    (m : ℕ) :
    ((t z.φ⁻¹).val ^ m).trace = (Primes.norm z.v : ℤ_[ℓ])^((Fintype.card ι - 1)*m) *
      ((t z.φ).val ^ m).trace := by
  have he := h.dual z.φ⁻¹ m
  rwa [inv_inv,norm_eval z hz h.positive,← pow_mul] at he

end Seed

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.NormalizedInducedTraces
section



/-! # Exact power sums of the normalized contragredient -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

def Realized (f : ℤ_[ℓ] →+* B.C) (τ : GK K → ℤ_[ℓ]) (F : Place K → ℕ → B.C) :=
  AtGood fun z : Frobenius K ↦ ∀ m, 0 < m → F z.v m = f (τ (z.φ⁻¹ ^ m))

def SelfDual (ι : Type u) [Fintype ι] [LinearOrder ι] (F : Place K → ℕ → B.C) :=
  AtGood fun z : Frobenius K ↦ ∃ M : GL ι B.C, ∀ m, 0 < m →
    F z.v m = (M.val ^ m).trace ∧ F z.v m =
      (Primes.norm z.v : B.C)^((Fintype.card ι - 1)*m) * ((M⁻¹).val ^ m).trace

theorem through_map (f : ℤ_[ℓ] →+* B.C) (X : Matrix ι ι ℤ_[ℓ]) :
    (f.mapMatrix X).trace = f X.trace := by
  simp only [Matrix.trace,map_sum]
  rfl

theorem reciprocal (h : D.OrdinaryWitness t) (f : ℤ_[ℓ] →+* B.C)
    (hp : Realized f (fun g ↦ (t g).val.trace) F) : SelfDual ι F := by
  obtain ⟨S,hS,hs⟩ := hp
  have hu := RationalSet.finite K (Set.finite_singleton ℓ)
  refine ⟨_,hS.union hu,fun z hz ↦ ?_⟩
  have hn : Primes.below z.v ≠ ℓ := fun hw ↦ hz (.inr hw)
  refine ⟨GeneralLinearGroup.map f (t z.φ⁻¹),fun m hm ↦ ?_⟩
  have he : F z.v m = f (((t z.φ⁻¹).val ^ m).trace) := by
    rw [hs z (fun ha ↦ hz (.inl ha)) m hm]
    dsimp only
    rw [map_pow,Units.val_pow_eq_pow_val]
  rw [he]
  constructor
  · change _ = ((f.mapMatrix (t z.φ⁻¹).val)^m).trace
    rw [← map_pow,through_map]
  rw [dual_eval h z hn,map_mul,map_pow,map_natCast,← map_inv,← map_inv,inv_inv]
  change _ = _ * ((f.mapMatrix (t z.φ).val)^m).trace
  rw [← map_pow,through_map]

end Seed

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.OrdinarySeedSpectrum
section


/-! # The unramified ordinary seed and the multiplicity-one test -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

/-- The first predicate describes regular algebraic cuspidal forms of
weight zero unramified above the coefficient prime, in normalized
power-sum coordinates. The second is the level condition on a
self-dual cuspidal parameter. -/
structure Space (B : Form.Catalogue.{u}) where
  regular : ∀ {K : Type u} [Field K] [NumberField K], ℕ → ℕ → (Place K → ℕ → B.C) → Prop
  level : ∀ {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ℕ → ParameterData K ι B.C → Prop

variable (S : Space B)

def Space.Top (D : InductionSpectrum.{u}) : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] {ℓ n : ℕ} [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    (κ : ℤ_[ℓ] →+* V.D) (e : Closure V.D ≃+* B.C) (τ : GK K → ℤ_[ℓ]),
    RealBase K → 0 < n → 2 < ℓ →
    D.cusp ℓ n ⊤ τ (fun _ _ ↦ Set.univ) →
    ∃ F, S.regular ℓ n (K := K) F ∧ Realized
      (e.toRingHom.comp ((base V).comp ((inc V).comp κ))) τ F

/-- Strong multiplicity one applied to a normalized contragredient. -/
def Space.Multiplicity : Prop :=
  ∀ {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {F : Place K → ℕ → B.C},
    RealBase K → 0 < Fintype.card ι → S.regular ℓ (Fintype.card ι) F → SelfDual ι F →
    ∃ π : ParameterData K ι B.C, B.real π ∧ S.level ℓ π ∧
      AtGood fun z : Frobenius K ↦ π.value z.v = F z.v 1

def Attached (π : ParameterData K ι B.C) (e : ℤ_[ℓ] →+* B.C) (t : GK K →* GL ι ℤ_[ℓ]) :=
  AtGood fun z : Frobenius K ↦ π.value z.v = e (t z.φ⁻¹).val.trace

theorem cusp (hd : S.Top D) (hm : S.Multiplicity) (h : D.OrdinaryWitness t)
    (hr : RealBase K) (hl : 2 < ℓ) (κ : ℤ_[ℓ] →+* V₁.D) (e : Closure V₁.D ≃+* B.C) :
    ∃ π : ParameterData K ι B.C, B.real π ∧ S.level ℓ π ∧
      Attached π (e.toRingHom.comp ((base V₁).comp ((inc V₁).comp κ))) t := by
  obtain ⟨F,hF,he⟩ := hd κ e _ hr h.positive hl h.cusp
  obtain ⟨P,hP,hu,hf⟩ := hm hr h.positive hF (reciprocal h _ he)
  obtain ⟨X,hX,hx⟩ := AtGood.pair hf he
  refine ⟨P,hP,hu,X,hX,fun z hz ↦ ?_⟩
  obtain ⟨a,b⟩ := hx z hz
  exact a.trans (by simpa only [pow_one] using b 1 (by decide))

end Seed

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ComplexHeckeCharacters
section



/-! # Changing the coefficient field of an algebraic Hecke character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

namespace Form.Catalogue
variable (B : Form.Catalogue.{u})

def Hecke : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K E : Type u} [Field K] [NumberField K]
    [Field E] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {b : FractionRing V.D →+* E} {j : E →+* B.C}
    {q : ℕ} {a : (K →ₐ[ℚ] B.C) → ℤ} {ψ : Ideals K →* B.Cˣ},
    AlgebraicComparison (b.comp ((inc V).comp κ)) j → AdicMap b →
    q ≠ 0 → InfinityType q a ψ → Nonempty (Avatar b j ψ)

theorem characters (h : B.Hecke) : B.parameters.characters := by
  intro p _ K E Ω _ _ _ _ _ _ _ _ _ _ V _ κ b j q a ψ hj hb hq ha
  obtain ⟨e⟩ := AlgebraicComparison.complex hj
  let f := e.trans B.complex.symm
  obtain ⟨T⟩ := h (AlgebraicComparison.move f hj) hb hq (Form.infinity f ha)
  obtain ⟨S,hS,hs⟩ := T.good
  refine ⟨T.B,T.f,T.b₁,T.commute,T.adic,T.μ,T.integral,S,hS,fun z hz ↦ ?_⟩
  exact Units.ext (f.injective (congrArg Units.val (hs z hz)))

end Form.Catalogue
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ComparisonBalls
section



/-! # Integral power neighbourhoods after a change of coefficient field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open Avoidance IsDiscreteValuationRing
namespace RayAvatar
variable {W : Curves.Valuation.{u} p} [CharZero W.D] {d : FractionRing W.D →+* E}

variable [TopologicalSpace E] [T2Space E]

def SmallBalls (C : AdicField i) : Prop :=
  ∀ (U : Set E), IsOpen U → ∀ x ∈ U, ∃ n : ℕ,
    ∀ y : E, C.A.valuation (y - x) ≤ C.A.valuation ((p : E)^n) → y ∈ U

theorem practical (h : AlgebraicComparison i j) :
    Function.Bijective j ∧ ∃ C : AdicField i, SmallBalls C := by
  cases h with
  | localField V κ c j =>
    letI := Valued.mk' c.A.valuation
    refine ⟨j.bijective, ⟨closed_point κ, c.j, c.A, ?_, ?_⟩, ?_⟩
    · intro a
      change base V (inc V (κ a)) ∈ c.A
      rw [base_eval]
      exact c.bounded _
    · exact fun x _ ↦ Valued.isOpen_ball _ (c.A.valuation x)
    · intro U hu x hx
      obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp (hu.mem_nhds hx)
      obtain ⟨π,hπ⟩ := exists_irreducible V.D
      haveI := closure_algebraic V.D
      obtain ⟨n,hn⟩ := power_bound hπ c.loc γ
      have hd : π ∣ (p : V.D) := by
        rw [← Ideal.mem_span_singleton,← (irreducible_iff_uniformizer _).mp hπ,
          ← residue_eq_zero_iff,map_natCast,CharP.cast_eq_zero]
      have ht := hn _ (pow_dvd_pow_of_dvd hd n)
      rw [map_pow,map_natCast] at ht
      exact ⟨n,fun y hy ↦ hγ (lt_of_le_of_lt hy ht)⟩

end RayAvatar
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.OrdinaryScalarLevels
section



/-! # Putting the integral comparison form on the chosen coefficient ring -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

open PadicInt
omit [CharZero V₁.D] in
theorem same_digit {x y : ℤ_[ℓ]} {r : ℕ} (h : toZModPow r x = toZModPow r y) :
    truncate V₁.D r (α x) = truncate V₁.D r (α y) := by
  have hd : x-y ∈ RingHom.ker (toZModPow r (p:=ℓ)) := by
    rw [RingHom.mem_ker,map_sub,h,sub_self]
  rw [ker_toZModPow,Ideal.mem_span_singleton] at hd
  obtain ⟨u,hu⟩ := hd
  rw [truncate,Ideal.Quotient.eq,← map_sub,hu,map_mul,map_pow,map_natCast]
  have hm : (ℓ : V₁.D) ∈ maximalIdeal V₁.D := by
    rw [← residue_eq_zero_iff,map_natCast,CharP.cast_eq_zero]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm r)

abbrev integral (α : ℤ_[ℓ] →+* V₁.D) (t : GK K →* GL ι ℤ_[ℓ]) :=
  (GeneralLinearGroup.map α).comp t

omit [CharZero V₁.D] in
theorem levels (h : D.OrdinaryWitness t) (α : ℤ_[ℓ] →+* V₁.D) :
    ∀ n, IsLocallyConstant (modLevel (integral α t) n) := by
  intro n
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(h.continuous n).eventually_eq g] with y hy
  ext i j
  exact same_digit (α := α) (congrArg (fun M ↦ M i j) hy)

end Seed

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.InducedTraceIdentification
section




/-! # Identification of the unramified cuspidal representation with the integral lift -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 820000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

abbrev fieldInc (α : ℤ_[ℓ] →+* V₁.D) := (base V₁).comp ((inc V₁).comp α)

abbrev extended (α : ℤ_[ℓ] →+* V₁.D) (t : GK K →* GL ι ℤ_[ℓ]) :=
  (GeneralLinearGroup.map (fieldInc α)).comp t

variable {e : Closure V₁.D ≃+* B.C} {r : GK K →* GL ι (Closure V₁.D)}

omit [NumberField K] [CharZero V₁.D] in
theorem equal_good (h : Attached π (e.toRingHom.comp (fieldInc α)) t)
    (a : CompatibleAt π ℓ e.toRingHom r) :
    AtGood fun z : Frobenius K ↦ (r z.φ⁻¹).val.trace = (extended α t z.φ⁻¹).val.trace := by
  obtain ⟨S,hS,hs⟩ := AtGood.pair h a.good
  refine ⟨S,hS,fun z hz ↦ ?_⟩
  obtain ⟨hx,hy⟩ := hs z hz
  have he : ((fieldInc α).mapMatrix (t z.φ⁻¹).val).trace = fieldInc α (t z.φ⁻¹).val.trace := by
    simp only [Matrix.trace,map_sum]
    rfl
  exact (e.injective (hy.trans hx)).trans he.symm

theorem identify (C : Chebotarev K) (h : D.OrdinaryWitness t)
    (c : Coefficient.Comparison V₁.D) (a : Attached π (e.toRingHom.comp (fieldInc α)) t)
    (b : letI := Valued.mk' c.A.valuation
         AutomorphicAt π ℓ e.toRingHom r) :
    ∃ P : GL ι (Closure V₁.D), ∀ g, P * r g * P⁻¹ = extended α t g := by
  letI := Valued.mk' c.A.valuation
  haveI : Nonempty ι := Fintype.card_pos_iff.mp h.positive
  obtain ⟨S,hS,hg⟩ := equal_good a b.toCompatibleAt
  have hi : Function.Injective (fieldInc α) :=
    (base V₁).injective.comp ((IsFractionRing.injective V₁.D (FractionRing V₁.D)).comp (Coefficient.injective α))
  have hs : Simple (extended α t).range := h.simple (Closure V₁.D) _ hi
  have hc := (Coefficient.adic (V := V₁) c).continuous (r₁ := integral α t) (levels h α)
  have he : scalarExtension (base V₁) (integral α t) = extended α t := by
    ext g i j
    rfl
  rw [he] at hc
  refine same_realization (r := r) (s := extended α t) Density.image_spanning hs ?_
  exact dense_equality C b.cont hc hS hg

end Seed

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SatakePacketComparison
section



/-! # Building the packet association from good local polynomials -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes Dwork.Hecke
    Specialization AuxiliaryPrime Completions
namespace SinglePlace
variable {K H C E Ω ι : Type u} [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra H K] [Field C] [Field E] [Field Ω] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {T : GK K →* GL ι E} {z : Frobenius K}
    {π : ParameterData K ι C} {i : E →+* C} {j : E →+* Ω}
    {N : Matrix ι ι C} {M : Module.End E (ι → E)}
    (f : C ≃+* Ω)
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 3800000

open OrderedFlag Coefficient BaseChange
namespace Form
namespace Normalized
variable [IsAlgClosed C] {U : Place K → Matrix ι ι C}
    {κ : ℤ_[p] →+* E} {P : Packet K (Fintype.card ι)}

variable [CharZero C] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
    {e : C ≃+* ℂ} {a : (K →ₐ[ℚ] C) → ι → ℤ}


theorem topological (h : AlgebraicComparison κ i) : IsTopologicalRing E := by
  cases h with
  | localField V κ c j =>
    letI := Valued.mk' c.A.valuation
    infer_instance

omit [NumberField K] in
theorem Coefficients.association (h : Coefficients i T U) (hi : AlgebraicComparison κ i)
    (hc : Continuous fun g ↦ (T g).val) (hp : PowerSums e U P) :
    ∃ D : AdicField κ, Association D P T := by
  obtain ⟨hj,D,_⟩ := RayAvatar.practical hi
  let j := RingEquiv.ofBijective i hj
  let D' : AdicField κ := { D with fromC := e.symm.trans j.symm }
  obtain ⟨S,hS,hs⟩ := AtGood.pair h hp
  refine ⟨D',hc,S,hS,fun z hz ↦ ?_⟩
  obtain ⟨⟨hu,hf⟩,ht⟩ := hs z hz
  refine ⟨hu,fun m hm ↦ ?_⟩
  rw [ht m hm,map_pow,Units.val_pow_eq_pow_val]
  change _ = j.symm (e.symm (e _))
  rw [e.symm_apply_apply]
  apply j.injective
  rw [j.apply_symm_apply]
  exact hf.powers m

end Normalized

end Form

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.GaloisAtEveryRealLevel
section



/-! # Galois representations at arbitrary level and at a Steinberg place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary
namespace Seed
variable {D : InductionSpectrum.{u}} {B : Form.Catalogue.{u}}
    {n : ℕ} {t : GK K →* GL ι ℤ_[ℓ]} {F : Place K → ℕ → B.C}
    {V₁ : Curves.Valuation.{u} ℓ} [CharZero V₁.D] {α : ℤ_[ℓ] →+* V₁.D}
    {π : ParameterData K ι B.C}

/-- The Galois representation at any level. When monodromy is regular
    at the coefficient places the same representation also realizes
    the Steinberg component in the base change formulation. -/
def RealComparison (B : Form.Catalogue.{u}) (A : Spectra.{u}) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K ι E : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] [Field E] [CharZero E] [IsAlgClosed E]
    [TopologicalSpace E] [T2Space E] {π : ParameterData K ι B.C}
    {κ : ℤ_[p] →+* E} {i : E →+* B.C},
    RealBase K → AlgebraicComparison κ i → B.real π →
    ∃ T : GK K →* GL ι E, AutomorphicAt π p i T ∧ (RegularAt π p → A.real κ T)

variable {A : Spectra.{u}}

theorem RealComparison.at_regular (h : RealComparison B A) : B.RealGalois A := by
  intro p _ K ι E _ _ _ _ _ _ _ _ _ π κ i hr hi hπ hu
  obtain ⟨T,ht,he⟩ := h hr hi hπ
  exact ⟨T,ht,he hu⟩

end Seed

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.GoodPolynomialSystem
section



/-! # Central characters and good primes of a compatible system -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Dwork.Correction Primes Dwork.Hecke
    Specialization AuxiliaryPrime Completions
namespace SinglePlace
variable {K H C E Ω ι : Type u} [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra H K] [Field C] [Field E] [Field Ω] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {T : GK K →* GL ι E} {z : Frobenius K}
    {π : ParameterData K ι C} {i : E →+* C} {j : E →+* Ω}
    {N : Matrix ι ι C} {M : Module.End E (ι → E)}
    (f : C ≃+* Ω)
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 3800000

open OrderedFlag Coefficient BaseChange
namespace Form
namespace Normalized
variable [IsAlgClosed C] {U : Place K → Matrix ι ι C}
    {κ : ℤ_[p] →+* E} {P : Packet K (Fintype.card ι)}

variable [CharZero C] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
    {e : C ≃+* ℂ} {a : (K →ₐ[ℚ] C) → ι → ℤ}

/-- The algebraic central character, including the shift of the Satake normalization. -/
def Central (U : Place K → Matrix ι ι C) (a : (K →ₐ[ℚ] C) → ι → ℤ) : Prop :=
  ∃ d : ℕ, d ≠ 0 ∧ ∃ δ : Ideals K →* Cˣ, InfinityType d (totalWeight a) δ ∧
    AtGood fun z : Frobenius K ↦ (U z.v).det = IdealValues δ z.v

omit [IsAlgClosed C] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E] in
theorem Coefficients.central (h : Coefficients i T U) (hδ : Central U a) : CentralAt i T a := by
  obtain ⟨d,hd,δ,hδ,hg⟩ := hδ
  obtain ⟨S,hS,hs⟩ := AtGood.pair h hg
  refine ⟨d,hd,δ,hδ,S,hS,fun z hz ↦ ?_⟩
  obtain ⟨⟨_,hc⟩,ht⟩ := hs z hz
  exact hc.det.trans ht

omit [IsAlgClosed C] [CharZero C] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E] in
theorem Coefficients.finite (h : Coefficients i T U) (A : Arithmetic.{u}) :
    CutAt.FiniteRamification T := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,fun v hv ↦ ?_⟩
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨g,hg⟩ := A.fields.frobenius K v w hw
  exact (hs ⟨v,w,g,hg⟩ hv).1

/-- The input at a coefficient prime only involves polynomials outside a finite
set and monodromy away from the coefficient prime. -/
structure System (π : ParameterData K ι C) (U : Place K → Matrix ι ι C)
    (p : ℕ) (i : E →+* C) (T : GK K →* GL ι E) : Prop where
  semi : Semisimple T.range
  cont : Continuous fun g ↦ (T g).val
  good : Coefficients i T U
  away : ∀ z : Frobenius K, Primes.below z.v ≠ p →
    Nonempty (SinglePlace.LocalComparison i T z (π.N z.v))

theorem System.automorphic (h : System π U p i T) (hi : AlgebraicComparison κ i)
    (hπ : Values U π) (A : Arithmetic.{u}) : AutomorphicAt π p i T := by
  haveI := topological hi
  exact ⟨⟨h.good.traces hπ,h.away⟩,h.semi,h.cont.matrix_trace,h.good.finite A⟩

end Normalized

end Form

end SinglePlace
end BUFM.PositiveBG

end
end
