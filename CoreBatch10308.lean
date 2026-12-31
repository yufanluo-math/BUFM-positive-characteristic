import CoreBatch10306
import CoreBatch10270
import CoreBatch10302
import CoreBatch00738
import CoreBatch00204
import CoreBatch10297
import BUFM.ViewConjugates
import CoreBatch00198
import CoreBatch00295
import CoreBatch10276
import Mathlib.Algebra.Field.ULift
import CoreBatch10280
import CoreBatch10288


-- Positive.CompatibleSatakeSystems
section



/-! # Complex Satake parameters independent of the choice of coefficient prime -/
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

open OrderedFlag Coefficient BaseChange Ordinary

namespace Form
namespace Catalogue
open Normalized
variable (B : Catalogue.{u}) (Y : OtherSpectra.{u})

/-- Any algebraically closed coefficient field with the specified comparison. -/
def Companions (π : ParameterData K ι B.C) (U : Place K → Matrix ι ι B.C) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
    [TopologicalSpace E] [T2Space E] {κ : ℤ_[p] →+* E} {i : E →+* B.C},
    AlgebraicComparison κ i → ∃ T, Normalized.System π U p i T

/-- For a weight-zero regular algebraic polarized cusp form, the normalized
complex Satake data at good places work for every coefficient prime.
The monodromy test only restricts the complex spectrum. -/
def CmSystems : Prop :=
  ∀ {H K ι : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra H K] [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K} {π : ParameterData K ι B.C} {a : (K →ₐ[ℚ] B.C) → ι → ℤ},
    B.cm Q π a → weightZero a →
    ∃ U, Values U π ∧ Central U a ∧ B.Companions π U ∧
      ∀ (p : ℕ) [Fact p.Prime], RegularAt π p →
        ∃ P, Y.polarized Q p P ∧ PowerSums B.complex U P

def RealSystems : Prop :=
  ∀ {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {π : ParameterData K ι B.C}, RealBase K → B.real π →
    0 < Fintype.card ι ∧ ∃ U, Values U π ∧ B.Companions π U ∧
      ∀ (p : ℕ) [Fact p.Prime], RegularAt π p →
        ∃ P, Y.real p P ∧ PowerSums B.complex U P

variable (Ψ : Packets.{u})

theorem CmSystems.galois (A : Arithmetic.{u}) (h : B.CmSystems Y) :
    B.Galois (Ψ.projections (Y.spectra Ψ)) := by
  intro p _ H K ι E _ _ _ _ _ _ _ _ _ _ _ _ Q π a κ i hi hπ ha
  obtain ⟨U,hu,hδ,hs,hp⟩ := h hπ ha
  obtain ⟨T,ht⟩ := hs hi
  refine ⟨T,ht.automorphic hi hu A,ht.good.central hδ,fun hr ↦ ?_⟩
  obtain ⟨P,hP,hv⟩ := hp p hr
  obtain ⟨D,hd⟩ := ht.good.association hi ht.cont hv
  exact ⟨topological hi,ht.semi,D,P,hP,hd⟩

theorem RealSystems.galois (A : Arithmetic.{u}) (h : B.RealSystems Y) :
    Seed.RealComparison B (Ψ.projections (Y.spectra Ψ)) := by
  intro p _ K ι E _ _ _ _ _ _ _ _ _ π κ i hr hi hπ
  obtain ⟨hn,U,hu,hs,hp⟩ := h hr hπ
  obtain ⟨T,ht⟩ := hs hi
  refine ⟨T,ht.automorphic hi hu A,fun ha ↦ ?_⟩
  obtain ⟨P,hP,hv⟩ := hp p ha
  obtain ⟨D,hd⟩ := ht.good.association hi ht.cont hv
  exact ⟨hn,topological hi,ht.semi,D,P,hP,hd⟩

end Catalogue

end Form

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.RealSeedPolynomials
section



/-! # Self-duality of a regular cuspidal seed by its unramified polynomials -/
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

open GoodMatrices

/-- The reciprocal condition is checked on the full unramified polynomial.
The returned self-dual representation has the original level at ℓ. -/
def Space.realCriterion (S : Space B) : Prop :=
  ∀ {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {F : Place K → ℕ → B.C},
    RealBase K → 0 < Fintype.card ι → S.regular ℓ (Fintype.card ι) F →
    ∃ U : Place K → GL ι B.C, Presents F U ∧
      (Duality U id → ∃ π : ParameterData K ι B.C, B.real π ∧ S.level ℓ π ∧
        AtGood fun z : Frobenius K ↦ π.value z.v = (U z.v).val.trace)

theorem Space.realCriterion.multiplicity {S : Space B} (h : S.realCriterion) :
    S.Multiplicity := by
  intro K ι _ _ _ _ ℓ _ F hK hi hf he
  have : Nonempty ι := Fintype.card_pos_iff.mp hi
  obtain ⟨U,hU,ht⟩ := h hK hi hf
  obtain ⟨π,hπ,hl,T,hT,ht'⟩ := ht (duality hU Function.injective_id he)
  obtain ⟨R,hR,hr⟩ := hU
  refine ⟨π,hπ,hl,_,hT.union hR,fun z hz ↦ ?_⟩
  change π.value z.v = F z.v 1
  rw [ht' z (fun e ↦ hz (.inl e)),hr z.v (fun e ↦ hz (.inr e)) 1 (by decide),pow_one]

end Seed

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ComplexCyclicTower
section



/-! # Unitary cuspidal data over the intermediate fields -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


open Specialization OrderedFlag Coefficient Dwork.Hecke
namespace CyclicTransfer
open scoped Classical
variable {B : Form.Catalogue.{u}}

/-- At the original base field there is no dependence on a chosen
prolongation of a good prime. Values at exceptional places are immaterial. -/
structure Values (B : Form.Catalogue.{u}) (H : Subgroup (GK K)) where
  atPrime : Frobenius K → ℕ → B.C
  original : H = ⊤ → ∃ F : Place K → ℕ → B.C,
    AtGood fun z : Frobenius K ↦ ∀ m, 0 < m → F z.v m = atPrime z m

/-- A comparison used to read algebraic Frobenius eigenvalues in the
complex field and to label the infinite places. -/
def ComparisonAt (j : ℤ_[ℓ] →+* B.C) : Prop :=
  ∃ (V : Curves.Valuation.{u} ℓ) (_ : CharZero V.D) (κ : ℤ_[ℓ] →+* V.D)
    (e : Closure V.D ≃+* B.C), j = e.toRingHom.comp ((base V).comp ((inc V).comp κ))

/-- In the fixed normalization with shift (n-1)/2, the coefficients
here are complex local power sums. There is no global Galois trace
in the predicate for the intermediate cusp forms. -/
structure Catalogue (B : Form.Catalogue.{u}) where
  cusp : ∀ {K : Type u} [Field K] [NumberField K] {ℓ n : ℕ} [Fact ℓ.Prime],
    (ℤ_[ℓ] →+* B.C) → (H : Subgroup (GK K)) → Labelling K ℓ n → Values B H → Prop
  level : ∀ {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ℕ → ParameterData K ι B.C → Prop

namespace Catalogue
variable (D : Catalogue B)

def spectrum : InductionSpectrum.{u} where
  cusp := fun {_} _ _ ℓ _ _ H f a ↦ Supported H f ∧
    ∀ j : ℤ_[ℓ] →+* B.C, ComparisonAt j →
      ∃ A : Values B H, D.cusp j H a A ∧ AtH H j f A.atPrime

def space : Seed.Space B where
  regular := fun {K} _ _ ℓ n F ↦ ∃ (_ : Fact ℓ.Prime) (j : ℤ_[ℓ] →+* B.C)
    (A : Values B (⊤ : Subgroup (GK K))), ComparisonAt j ∧
      D.cusp (n := n) j ⊤ (fun _ _ ↦ Set.univ) A ∧
      AtGood fun z : Frobenius K ↦ ∀ m, 0 < m → F z.v m = A.atPrime z m
  level := D.level

theorem top : D.space.Top D.spectrum := by
  intro K _ _ ℓ n _ V _ κ e τ _ _ _ h
  let j := e.toRingHom.comp ((base V).comp ((inc V).comp κ))
  have hj : ComparisonAt (B := B) j := ⟨V,inferInstance,κ,e,rfl⟩
  obtain ⟨A,hA,ha⟩ := h.2 j hj
  obtain ⟨F,hF⟩ := A.original rfl
  obtain ⟨S,hS,hs⟩ := hF.pair ha
  refine ⟨F,⟨inferInstance,j,A,hj,hA,hF⟩,S,hS,fun z hz m hm ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := hs z hz
  exact (h₁ m hm).trans (h₂ m hm (Subgroup.mem_top _))

end Catalogue

end CyclicTransfer

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CyclicHeckeCharacter
section


/-! # The complex character at the bottom of the tower -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


open Specialization OrderedFlag Coefficient Dwork.Hecke
namespace CyclicTransfer
open scoped Classical
variable {B : Form.Catalogue.{u}}

namespace Catalogue
variable (D : Catalogue B)

/-- The Hecke character attached by global reciprocity to a locally
algebraic character of the CM field, with its prescribed infinity type.
The equality of good local values involves only elements in H. -/
def hecke : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] {ℓ n : ℕ} [Fact ℓ.Prime]
    (H : Subgroup (GK K)) [H.Normal] (c : GK K) (ξ : H →* ℤ_[ℓ]ˣ)
    (a : PointAt K ℓ → GK K → Fin n),
    RealBase K → 2 < ℓ → IsOpen (H : Set (GK K)) → c ∉ H → (∃ φ, RealLift φ c) →
    (∀ (φ : K →+* ℂ) (x : GK K), RealLift φ x → c⁻¹ * x ∈ H) →
    Continuous ((Units.coeHom ℤ_[ℓ]).comp ξ) →
    (∃ B : Set ℕ, B.Finite ∧ ∀ v : Place K, Primes.below v ∉ B →
      ∀ l, Above l v → ∀ x : H, InertiaAt l x.val → ξ x = 1) →
    (∀ x y : H, y.val = c⁻¹ * x.val * c → ξ x * ξ y = normPower ℓ n K x.val) →
    (∀ v : PointAt K ℓ, decomp v.w ≤ H) →
    (∀ v g (x : H), InertiaAt v.w x.val →
      ∀ y : H, y.val = g⁻¹ * x.val * g → ξ y = (epsilon K ℓ x.val)⁻¹ ^ (a v g).val) →
    ∀ j : ℤ_[ℓ] →+* B.C, ComparisonAt j →
      ∃ A : Values B H, D.cusp j H (fun v g ↦ {a v g}) A ∧
        AtGood fun z : Frobenius K ↦ ∀ m, 0 < m → ∀ h : z.φ⁻¹ ^ m ∈ H,
          A.atPrime z m = j (ξ ⟨z.φ⁻¹ ^ m,h⟩).val

theorem rankOne (h : D.hecke) : D.spectrum.rankOne := by
  intro K _ _ ℓ n _ H _ c ξ a hK hℓ ho hx hr he hc hb ht hs ha
  refine ⟨extend ho hc,fun j hj ↦ ?_⟩
  obtain ⟨A,hA,S,hS,hu⟩ := h H c ξ a hK hℓ ho hx hr he hc hb ht hs ha j hj
  refine ⟨A,hA,S,hS,fun z hz m hm hg ↦ ?_⟩
  rw [InductionSpectrum.byZero,dif_pos hg]
  exact hu z hz m hm hg

end Catalogue

end CyclicTransfer

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.UniquenessOfInertiaPower
section





/-! # Uniqueness of the cyclotomic exponent on inertia -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

open Primes Reduction
namespace SinglePlace.Induction

open Dwork.Binary AuxiliaryPrime Completions
variable {ℓ n : ℕ} [Fact ℓ.Prime] {K L : Type u} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] {V : FieldView K L} {H : Subgroup (GK K)}
    {c : GK K} {ξ : H →* ℤ_[ℓ]ˣ} {a : PointAt K ℓ → GK K → Fin n}
    {μ : GK L →* ℤ_[ℓ]ˣ} {v : Place L} {w : RootIdeal L}
set_option synthInstance.maxHeartbeats 330000

def HasExponent (μ : GK L →* ℤ_[ℓ]ˣ) (w : RootIdeal L) (a : ℕ) :=
  ∀ x : GK L, InertiaAt w x → μ x = (epsilon L ℓ x)⁻¹ ^ a

theorem exponent_unique (hv : (ℓ : OK L) ∈ v.val) (hw : Above w v)
    {i j : ℕ} (hi : HasExponent μ w i) (hj : HasExponent μ w j) :
    i = j := by
  let F : IntermediateField ℚ L := ⊥
  haveI := NumberField.of_module_finite ℚ F
  have hF : Module.finrank ℚ F = 1 := IntermediateField.finrank_bot
  obtain ⟨g,hg⟩ := infinite_inertia (FieldView.choose F L)
    (Primes.Rational.rational_inertia F hF ℓ) hv hw
  exact AtCoefficient.powers_inj (not_congr isOfFinOrder_inv_iff |>.mpr hg)
    ((hi g.val g.property).symm.trans (hj g.val g.property))

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.InertiaPowersAtEmbeddings
section



/-! # Transporting a cyclotomic power to the inducing field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

open Primes Reduction
namespace SinglePlace.Induction

open Dwork.Binary AuxiliaryPrime Completions
variable {ℓ n : ℕ} [Fact ℓ.Prime] {K L : Type u} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] {V : FieldView K L} {H : Subgroup (GK K)}
    {c : GK K} {ξ : H →* ℤ_[ℓ]ˣ} {a : PointAt K ℓ → GK K → Fin n}
    {μ : GK L →* ℤ_[ℓ]ˣ} {v : Place L} {w : RootIdeal L}
set_option synthInstance.maxHeartbeats 330000

def onField (V : FieldView K L) (he : V.emb.range = H) (ξ : H →* ℤ_[ℓ]ˣ) :=
  ξ.comp (V.emb.codRestrict H (fun g ↦ he ▸ (show V.emb g ∈ V.emb.range from ⟨g,rfl⟩)))

def LocalPowers (ξ : H →* ℤ_[ℓ]ˣ) (a : PointAt K ℓ → GK K → Fin n) :=
  ∀ v g (x : H), InertiaAt v.w x.val →
      ∀ y : H, y.val = g⁻¹ * x.val * g → ξ y = (epsilon K ℓ x.val)⁻¹ ^ (a v g).val

theorem transported_at (he : V.emb.range = H)
    (hs : ∀ v : PointAt K ℓ, decomp v.w ≤ H) (ha : LocalPowers ξ a)
    (v : PointAt K ℓ) (g : GK K) :
    HasExponent (onField V he ξ) (V.transfer (v.w.comap (ringAt g))) (a v g).val := by
  intro x hx
  have hm : InertiaAt v.w ((g⁻¹)⁻¹ * V.emb x * g⁻¹) := by
    apply move_inertia (w := v.w.comap (ringAt g)) _ (V.inert.mpr hx)
    intro t
    change applyInt g (applyInt g⁻¹ t) ∈ v.w ↔ _
    rw [← Primes.apply_mul,mul_inv_cancel,Primes.apply_one]
  rw [inv_inv] at hm
  let y : H := ⟨g * V.emb x * g⁻¹,hs v (inertia_le v.w hm)⟩
  have hy : epsilon K ℓ y.val = epsilon L ℓ x := by
    change epsilon K ℓ (g * V.emb x * g⁻¹) = _
    rw [map_mul,map_mul,map_inv,mul_comm (epsilon K ℓ g),mul_inv_cancel_right,V.cyclotomic]
  rw [← hy]
  apply ha v g y hm
  change V.emb x = g⁻¹ * (g * V.emb x * g⁻¹) * g
  group

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.TypeOnTheInducingField
section



/-! # Locally algebraic characters on all primes of the inducing field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

open Primes Reduction
namespace SinglePlace.Induction

open Dwork.Binary AuxiliaryPrime Completions
variable {ℓ n : ℕ} [Fact ℓ.Prime] {K L : Type u} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] {V : FieldView K L} {H : Subgroup (GK K)}
    {c : GK K} {ξ : H →* ℤ_[ℓ]ˣ} {a : PointAt K ℓ → GK K → Fin n}
    {μ : GK L →* ℤ_[ℓ]ˣ} {v : Place L} {w : RootIdeal L}
set_option synthInstance.maxHeartbeats 330000

omit [NumberField L] in
theorem all_above (T : TransitivePrimes L) (hw : Above w v) {i : ℕ}
    (hi : HasExponent μ w i) {l : RootIdeal L} (hl : Above l v) : HasExponent μ l i := by
  obtain ⟨s,hs⟩ := T v w l hw hl
  intro x hx
  have h := hi _ (move_inertia hs hx)
  simp only [map_mul,map_inv,mul_comm (μ s)⁻¹,mul_comm ((epsilon L ℓ) s)⁻¹,
    inv_mul_cancel_right] at h
  exact h

theorem type_exists (T : TransitivePrimes L) (he : V.emb.range = H)
    (hs : ∀ v : PointAt K ℓ, decomp v.w ≤ H) (ha : LocalPowers ξ a) :
    ∃ b : Place L → ℕ, ∀ v : Place L, (ℓ : OK L) ∈ v.val →
      ∀ w, Above w v → HasExponent (onField V he ξ) w (b v) := by
  classical
  have h (v : Place L) : ∃ i : ℕ, (ℓ : OK L) ∈ v.val →
      ∀ w, Above w v → HasExponent (onField V he ξ) w i := by
    by_cases hv : (ℓ : OK L) ∈ v.val
    · obtain ⟨w,hw⟩ := prime_above v
      have hp : Primes.below (Reduction.below K v) = ℓ :=
        not_ne_iff.mp fun h ↦ (Primes.below_ne.mp h) ((FieldView.residue_below v ℓ).mpr hv)
      let x : PointAt K ℓ := ⟨_,_,hp,V.above_below hw⟩
      have hx := transported_at he hs ha x 1
      have hu : x.w.comap (ringAt 1) = V.pullPrime w := by
        ext a
        change applyInt 1 a ∈ V.pullPrime w ↔ _
        rw [Primes.apply_one]
      rw [hu,V.transfer_back] at hx
      exact ⟨_,fun _ l hl ↦ all_above T hw hx hl⟩
    · exact ⟨0,fun hv' ↦ (hv hv').elim⟩
  exact Classical.axiomOfChoice h

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CharacterOnTheInducingField
section


/-! # The inducing field is totally imaginary and the character has finite ramification -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

open Primes Reduction
namespace SinglePlace.Induction

open Dwork.Binary AuxiliaryPrime Completions
variable {ℓ n : ℕ} [Fact ℓ.Prime] {K L : Type u} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] {V : FieldView K L} {H : Subgroup (GK K)}
    {c : GK K} {ξ : H →* ℤ_[ℓ]ˣ} {a : PointAt K ℓ → GK K → Fin n}
    {μ : GK L →* ℤ_[ℓ]ˣ} {v : Place L} {w : RootIdeal L}
set_option synthInstance.maxHeartbeats 330000

def UnramAt (μ : GK L →* ℤ_[ℓ]ˣ) (v : Place L) :=
  ∀ w, Above w v → ∀ x, InertiaAt w x → μ x = 1

def FiniteRamification (μ : GK L →* ℤ_[ℓ]ˣ) :=
  ∃ Z : Set (Place L), Z.Finite ∧ ∀ v, v ∉ Z → UnramAt μ v

omit [NumberField L] in
theorem no_real (he : V.emb.range = H) (hK : RealBase K) (hx : c ∉ H)
    (hc : ∀ (φ : K →+* ℂ) (x : GK K), RealLift φ x → c⁻¹ * x ∈ H) : Nonreal L := by
  intro φ
  by_contra! hr
  obtain ⟨j,hj⟩ := lift_embedding V φ
  let ρ := j.comp (algebraMap K _)
  obtain ⟨g,hg⟩ := real_origin j ρ (hK ρ) rfl
  have hm := hc ρ g ⟨j,fun _ ↦ rfl,hg⟩
  have h : g ∈ H := he ▸ (V.mem_range g).mpr fun t ↦ j.injective
    ((hg (V.subfield t)).trans (by rw [hj,hr]))
  apply hx
  simpa only [_root_.mul_inv_rev,inv_inv,mul_inv_cancel_left] using H.mul_mem h (H.inv_mem hm)

omit [NumberField L] [NumberField K] in
theorem onField_continuous (he : V.emb.range = H)
    (hc : Continuous ((Units.coeHom ℤ_[ℓ]).comp ξ)) :
    Continuous ((Units.coeHom ℤ_[ℓ]).comp (onField V he ξ)) :=
  hc.comp (V.continuous.subtype_mk fun g ↦ he ▸ (show V.emb g ∈ V.emb.range from ⟨g,rfl⟩))

theorem onField_finite (he : V.emb.range = H)
    (hb : ∃ B : Set ℕ, B.Finite ∧ ∀ v : Place K, Primes.below v ∉ B →
      ∀ l, Above l v → ∀ x : H, InertiaAt l x.val → ξ x = 1) :
    FiniteRamification (onField V he ξ) := by
  obtain ⟨B,hB,hs⟩ := hb
  refine ⟨_,RationalSet.finite L hB,fun v hv w hw x hx ↦ ?_⟩
  exact hs _ (fun h ↦ hv ((RationalSet.down K v).mp h)) _ (V.above_below hw) _
    (V.inert_down hx)

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.RankOneAtRelativeFrobenius
section



/-! # Reading a character at powers of a lower Frobenius -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

open Primes Reduction
namespace SinglePlace.Induction

open Dwork.Binary AuxiliaryPrime Completions
variable {ℓ n : ℕ} [Fact ℓ.Prime] {K L : Type u} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] {V : FieldView K L} {H : Subgroup (GK K)}
    {c : GK K} {ξ : H →* ℤ_[ℓ]ˣ} {a : PointAt K ℓ → GK K → Fin n}
    {μ : GK L →* ℤ_[ℓ]ˣ} {v : Place L} {w : RootIdeal L}
set_option synthInstance.maxHeartbeats 330000

open RelativeFrobenius

omit [NumberField K] [NumberField L] in
theorem relative_value {z : Frobenius K} {g : GK L} {m d : ℕ} {φ : GK L}
    (hg : V.emb g = z.φ⁻¹ ^ m) (hw : Above (V.transfer z.w) v)
    (hf : IsFrobenius (V.transfer z.w) v φ) (hn : Primes.norm v ^ d = Primes.norm z.v ^ m)
    (hu : UnramAt μ v) : μ g = μ φ⁻¹ ^ d := by
  have ha : Action (V.transfer z.w) g⁻¹ (Primes.norm v ^ d) := by
    apply action_up
    rw [map_inv,hg,inv_pow,inv_inv,hn]
    exact iterate z.frob m
  have h := hu _ hw _ (coincident ha (iterate hf d))
  rw [map_mul,map_inv,map_inv,map_pow,inv_mul_eq_one] at h
  rwa [map_inv,inv_pow]

theorem one_block {j : ℕ} (h : j = 1) (T : Matrix (Fin j) (Fin j) ℂ) (m : ℕ) :
    (T^m).trace = T.trace ^ m := by
  subst j
  simp only [trace_fin_one]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,pow_succ,mul_apply,Fin.sum_univ_one,ih]

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.AlgebraicAtComparison
section



/-! # The complex comparison is algebraic over the coefficient prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

open Primes Reduction
namespace SinglePlace.Induction

open Dwork.Binary AuxiliaryPrime Completions
variable {ℓ n : ℕ} [Fact ℓ.Prime] {K L : Type u} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] {V : FieldView K L} {H : Subgroup (GK K)}
    {c : GK K} {ξ : H →* ℤ_[ℓ]ˣ} {a : PointAt K ℓ → GK K → Fin n}
    {μ : GK L →* ℤ_[ℓ]ˣ} {v : Place L} {w : RootIdeal L}
set_option synthInstance.maxHeartbeats 330000

open CyclicTransfer

theorem comparison_algebraic {B : Form.Catalogue.{u}} {j : ℤ_[ℓ] →+* B.C}
    (h : ComparisonAt (B:=B) j) : AlgebraicAt j := by
  obtain ⟨V,_,κ,e,rfl⟩ := h
  letI := ((Coefficient.base V).comp ((OrderedFlag.inc V).comp κ)).toAlgebra
  letI := (e.toRingHom.comp ((Coefficient.base V).comp ((OrderedFlag.inc V).comp κ))).toAlgebra
  haveI : Algebra.IsAlgebraic ℤ_[ℓ] (Coefficient.Closure V.D) := closed_point κ
  let f : B.C →ₐ[ℤ_[ℓ]] Coefficient.Closure V.D :=
    { e.symm.toRingHom with commutes' := fun x ↦ e.symm_apply_apply _ }
  exact Algebra.IsAlgebraic.of_injective f f.injective

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CyclicAutomorphicStep
section


/-! # Cyclic induction on complex cuspidal local parameters -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open Completions Dwork.Binary AuxiliaryPrime PadicInt
variable {ℓ : ℕ} [Fact ℓ.Prime]
    {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k ℓ]
    {o : ι} {σ : GK K →* Equiv.Perm ι} {c : GK K} {θ : σ.ker →* ℤ_[ℓ]ˣ}
    {V : FieldView K L} {d : GK L}


open Specialization OrderedFlag Coefficient Dwork.Hecke
namespace CyclicTransfer
open scoped Classical
variable {B : Form.Catalogue.{u}}

namespace Catalogue
variable (D : Catalogue B)

/-- Prime cyclic automorphic induction in the regular case. Disjoint
sets of infinity labels for distinct cosets imply cuspidality. All
comparisons take place in one complex realization. -/
def induction : Prop :=
  ∀ {K X : Type u} [Field K] [NumberField K] [Group X] [Fintype X] [IsCyclic X]
    {ℓ n : ℕ} [Fact ℓ.Prime] (q : GK K →* X) (t : X → GK K)
    (U W : Subgroup X) {P : Type u} [CommGroup P] (d : U →* P)
    (j : ℤ_[ℓ] →+* B.C) (a b : Labelling K ℓ n) (A : Values B (W.comap q)),
    ComparisonAt j →
    RealBase K → 2 < ℓ → IsLocallyConstant q → (∀ x, q (t x) = x) →
    (∀ v : PointAt K ℓ, decomp v.w ≤ q.ker) →
    (Nat.card P).Prime → d ≠ 1 → W = d.ker.map U.subtype →
    D.cusp j (W.comap q) a A →
    (∀ v g, Nat.card ↥(a v g) = Nat.card W) →
    (∀ v g, Nat.card ↥(b v g) = Nat.card U) →
    (∀ v g (x y : U), x.val⁻¹ * y.val ∉ W →
      Disjoint (a v (g * t x.val)) (a v (g * t y.val))) →
    (∀ v g j, j ∈ b v g → Nat.card {x : U // j ∈ a v (g * t x.val)} = Nat.card W) →
    (∀ v g j, j ∈ b v g ↔ ∃ x : U, j ∈ a v (g * t x.val)) →
    ∃ T : Values B (U.comap q), D.cusp j (U.comap q) b T ∧
      Transfers q t W d A.atPrime T.atPrime

theorem prime (h : D.induction) : D.spectrum.prime := by
  intro K X _ _ _ _ _ ℓ n _ q t U W P _ d f F a b hK hℓ hq hs hd hp hn hW hf ha hb
    hdis hm hu ht
  refine ⟨supported_step hW hf.1 ht,fun j hj ↦ ?_⟩
  obtain ⟨A,hA,he⟩ := hf.2 j hj
  obtain ⟨T,hT,hh⟩ := h q t U W d j a b A hj hK hℓ hq hs hd hp hn hW hA ha hb hdis hm hu
  exact ⟨T,hT,descend hW hf.1 ht he hh⟩

theorem laws (h : D.hecke) (g : D.induction) : D.spectrum.CyclicLaws :=
  ⟨D.rankOne h,D.prime g⟩

end Catalogue

end CyclicTransfer

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.TransportCompletedCoefficients
section



/-! # Changing the algebraic closure without changing the complete field of periods -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
namespace Hodge
namespace Transport
variable {K E L Ω ι : Type u} [Field K] [Field E] [Field L] [Field Ω] [CharZero Ω]
    [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {κ : ℤ_[p] →+* E} {β : ℤ_[p] →+* L}
    {i : E →+* Ω} {j : L →+* Ω}
    {r s : GK K →* GL ι E} {D : CompletionData κ}
    {b : ι → ℤ} {τ : AlgebraicClosure K →+* E}
    (q : E ≃+* L) (hq : ∀ x, q (κ x) = β x)
    (hβ : AlgebraicAt β)
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 220000


include hq in
theorem inverse_on_base (x : ℤ_[p]) : q.symm (β x) = κ x := by
  rw [← hq,q.symm_apply_apply]

include hq hβ in
def completion (D : CompletionData κ) : CompletionData β where
  C := D.C
  field := D.field
  complete := D.complete
  i := D.i.comp q.symm.toRingHom
  norm x := by
    change ‖D.i (q.symm (β x))‖ = _
    rw [inverse_on_base q hq,D.norm]
  dense := by
    intro x
    apply closure_mono _ (D.dense x)
    rintro _ ⟨y,rfl⟩
    exact ⟨q y,congrArg D.i (q.symm_apply_apply y)⟩
  algebraic := hβ

end Transport
end Hodge
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.OnePadicClosure
section






/-! # One fixed algebraic closure for the local Tate theorem -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge
open Matrix Module
universe u v
set_option synthInstance.maxHeartbeats 330000
set_option maxHeartbeats 4400000
variable {p : ℕ} [Fact p.Prime]
namespace TateFixed

abbrev A (p : ℕ) [Fact p.Prime] := AlgebraicClosure ℚ_[p]

/-- The universe lift merely permits comparison with a coefficient
field in any universe. The Galois group acts on the original closure. -/
abbrev Bar (p : ℕ) [Fact p.Prime] := ULift.{u} (A p)

abbrev base (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* A p :=
  (algebraMap ℚ_[p] (A p)).comp (algebraMap ℤ_[p] ℚ_[p])

abbrev inc (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* Bar.{u} p :=
  ULift.ringEquiv.symm.toRingHom.comp (base p)

abbrev Cp (p : ℕ) [Fact p.Prime] := CompletionData (p:=p) (E:=Bar.{u} p) (TateFixed.inc p)

abbrev G (p : ℕ) [Fact p.Prime] := A p ≃ₐ[ℚ_[p]] A p

def upAction (g : G p) : Bar.{u} p ≃+* Bar.{u} p :=
  (ULift.ringEquiv.trans g.toRingEquiv).trans ULift.ringEquiv.symm

theorem fixed (g : G p) (z : ℤ_[p]) : upAction.{u} g (inc p z) = inc p z :=
  congrArg ULift.up (g.commutes (algebraMap ℤ_[p] ℚ_[p] z))

def emb (D : Cp.{u} p) : A p →+* D.C :=
  D.i.comp ULift.ringEquiv.symm.toRingHom

theorem dense (D : Cp.{u} p) : DenseRange (emb D) := by
  intro x
  apply closure_mono _ (D.dense x)
  rintro _ ⟨y,rfl⟩
  exact ⟨y.down,rfl⟩

end TateFixed
end BUFM.PositiveBG.SinglePlace.Hodge

end
end


-- Positive.ActionOnTheFixedCompletion
section


/-! # Continuous Galois action on the fixed completed closure -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge
open Matrix Module
universe u v
set_option synthInstance.maxHeartbeats 330000
set_option maxHeartbeats 4400000
variable {p : ℕ} [Fact p.Prime]
namespace TateFixed


theorem lift_exists (D : Cp.{u} p) (g : G p) :
    ∃ f : D.C ≃+* D.C, Continuous f ∧ ∀ z, f (emb D z) = emb D (g z) := by
  let h := Transport.inverse_on_base (upAction.{u} g) (fixed g)
  let D' : Cp.{u} p := Transport.completion (upAction g).symm h D.algebraic D
  obtain ⟨f,hf,_,he⟩ := D.ring_change D'
  exact ⟨f,hf,fun z ↦ he (ULift.up z)⟩

def action (D : Cp.{u} p) (g : G p) : D.C ≃+* D.C := (lift_exists D g).choose

theorem action_cont (D : Cp.{u} p) (g : G p) : Continuous (action D g) :=
  (lift_exists D g).choose_spec.1

theorem on_base (D : Cp.{u} p) (g : G p) (z : A p) :
    action D g (emb D z) = emb D (g z) := (lift_exists D g).choose_spec.2 z

theorem ext (D : Cp.{u} p) {f g : D.C ≃+* D.C} (hf : Continuous f) (hg : Continuous g)
    (e : ∀ z, f (emb D z) = g (emb D z)) : f = g := by
  apply RingEquiv.ext
  exact fun x ↦ (dense D).induction_on x (isClosed_eq hf hg) e

def operation (D : Cp.{u} p) : G p →* (D.C ≃+* D.C) where
  toFun := action D
  map_one' := ext D (action_cont D _) continuous_id fun z ↦ on_base D 1 z
  map_mul' g h := by
    refine ext D (action_cont D _) ?_ ?_
    · exact (action_cont D g).comp (action_cont D h)
    intro z
    change action D (g*h) (emb D z) = action D g (action D h (emb D z))
    rw [on_base,on_base,on_base]
    rfl

end TateFixed
end BUFM.PositiveBG.SinglePlace.Hodge

end
end


-- Positive.TwistsOnTheFixedCompletion
section


/-! # Galois invariants of nonzero cyclotomic twists -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge
open Matrix Module
universe u v
set_option synthInstance.maxHeartbeats 330000
set_option maxHeartbeats 4400000
variable {p : ℕ} [Fact p.Prime]
namespace TateFixed


abbrev χ (g : G p) := CyclotomicCharacter (A p) p g.toRingEquiv

/-- The local Tate theorem for one completed algebraic closure of
the rational p-adic field. The intermediate field is finite and the
action is the continuous extension of the actual Galois action. -/
def InvariantVanishing (D : Cp.{u} p) : Prop :=
  ∀ (K : IntermediateField ℚ_[p] (A p)), FiniteDimensional ℚ_[p] K →
    ∀ n : ℤ, n ≠ 0 → ∀ x : D.C,
      (∀ g : G p, (∀ z : K, g z = z) →
        operation D g x = emb D (base p ((χ g ^ n).val)) * x) → x = 0

def LocalTate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ D : Cp.{u} p, InvariantVanishing D

theorem character (D : Cp.{u} p) (g : G p) (c : ℤ_[p]ˣ)
    (h : ∀ (d : ℕ) (z : Bar.{u} p), z^(p^d) = 1 →
      action D g (D.i z) = D.i z ^ (PadicInt.toZModPow d c.val).val) : χ g = c := by
  haveI (d : ℕ) : NeZero (p^d) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  haveI (d : ℕ) : HasEnoughRootsOfUnity (A p) (p^d) :=
    IsAlgClosed.hasEnoughRootsOfUnity _ _
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro d
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (A p) (p^d)
  have he := h d (ULift.up z) (congrArg ULift.up hz.pow_eq_one)
  change action D g (emb D z) = emb D z ^ _ at he
  have hg : g z = z ^ (PadicInt.toZModPow d (χ g).val).val :=
    CyclotomicCharacter.spec p g.toRingEquiv z (n:=d) hz.pow_eq_one
  rw [on_base,hg,← map_pow] at he
  exact ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    ((emb D).injective he))

end TateFixed
end BUFM.PositiveBG.SinglePlace.Hodge

end
end


-- Positive.NoPeriodsOnTheFixedField
section


/-! # Passage from fixed fields to arbitrary finite collections of coefficients -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge
open Matrix Module
universe u v
set_option synthInstance.maxHeartbeats 330000
set_option maxHeartbeats 4400000
variable {p : ℕ} [Fact p.Prime]
namespace TateFixed


theorem on_finite_set (D : Cp.{u} p) (h : InvariantVanishing D) :
    D.NoPeriods := by
  classical
  intro S n x hx hinv
  let U := S.image ULift.down
  let K := IntermediateField.adjoin ℚ_[p] (U : Set (A p))
  have hd : FiniteDimensional ℚ_[p] K := IntermediateField.finiteDimensional_adjoin
    fun z _ ↦ (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  by_contra hn
  apply hx
  apply h K hd n hn x
  intro g hg
  have hb : ∀ z, action D g (D.i (inc p z)) = D.i (inc p z) := by
    intro z
    change action D g (emb D (base p z)) = emb D (base p z)
    rw [on_base,show g (base p z) = base p z from g.commutes _]
  have hs : ∀ z ∈ S, action D g (D.i z) = D.i z := by
    intro z hz
    have hu : z.down ∈ U := Finset.mem_image.mpr ⟨z,hz,rfl⟩
    have hz' : z.down ∈ K := IntermediateField.subset_adjoin _ _ hu
    change action D g (emb D z.down) = emb D z.down
    rw [on_base,show g z.down = z.down from hg ⟨_,hz'⟩]
  obtain ⟨c,hc,he⟩ := hinv (action D g) (action_cont D g) hb hs
  rw [character D g c hc]
  exact he

end TateFixed
end BUFM.PositiveBG.SinglePlace.Hodge

end
end
