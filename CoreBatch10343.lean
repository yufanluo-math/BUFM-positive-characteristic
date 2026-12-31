import CoreBatch10340
import CoreBatch10308
import BUFM.ChosenView
import CoreBatch10297


-- Positive.CharacterWeightsFromInertia
section



/-! # Reading every rank-one infinity label from the corresponding inertia group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}

variable {D : Type u} [Field D] [NumberField D] [Algebra K D]
    {z : Frobenius K} {m : ℕ} {A : Values Y.forms H}
set_option maxHeartbeats 3400000



variable {V₁ : FieldView K D} {ξ : H →* ℤ_[ℓ]ˣ}
    {r : PointAt K ℓ → GK K → Fin n} {b : Place D → ℕ} {μ : GK D →* ℤ_[ℓ]ˣ}
    {j : ℤ_[ℓ] →+* Y.C}

variable [Algebra ℤ_[ℓ] Y.C] (P : AdicPlace ℓ Y.C)

def infinityWeights (b : Place D → ℕ) (τ : D →ₐ[ℚ] Y.C)
    (_ : PUnit.{u+1}) : ℤ := b (P.atField τ.toRingHom)

theorem induced_labels (he : V₁.emb.range = H) (hs : ∀ v : PointAt K ℓ, decomp v.w ≤ H)
    (ha : LocalPowers ξ r) (hb : ∀ v : Place D, (ℓ : OK D) ∈ v.val →
      ∀ w, Above w v → HasExponent (onField V₁ he ξ) w (b v)) :
    Y.labelled V₁ (fun v g ↦ {r v g}) (Y.infinityWeights P b) := by
  intro f
  refine ⟨P.point f,fun g ↦ ?_⟩
  have h₁ := Y.conjugate_place P V₁ f g
  have h₂ := hb _ (P.contains _) _ h₁
  have h₃ := transported_at he hs ha (P.point f) g
  have e := exponent_unique (P.contains _) h₁ h₂ h₃
  let U := r (P.point f) g
  let E : PUnit.{u+1} ≃ ↥({U} : Set (Fin n)) :=
    { toFun := fun _ ↦ ⟨U,rfl⟩
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext ((Set.mem_singleton_iff.mp x.property).symm) }
  exact ⟨E,fun _ ↦ congrArg (Nat.cast : ℕ → ℤ) e⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ReadAllCharacterPowers
section



/-! # From one-dimensional unramified reciprocity to all lower return powers -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}

variable {D : Type u} [Field D] [NumberField D] [Algebra K D]
    {z : Frobenius K} {m : ℕ} {A : Values Y.forms H}
set_option maxHeartbeats 3400000



variable {V₁ : FieldView K D} {ξ : H →* ℤ_[ℓ]ˣ}
    {r : PointAt K ℓ → GK K → Fin n} {b : Place D → ℕ} {μ : GK D →* ℤ_[ℓ]ˣ}
    {j : ℤ_[ℓ] →+* Y.C}

def RankOneValues (j : ℤ_[ℓ] →+* Y.C) (μ : GK D →* ℤ_[ℓ]ˣ)
    (R : Data D n) :=
  AtGood fun z : Frobenius D ↦ (R.good z.v).val.trace = Y.complex (j (μ z.φ⁻¹).val)

theorem recover_character (E : Arithmetic.{u}) (he : V₁.emb.range = H)
    (hf : FiniteRamification (onField V₁ he ξ))
    {R : Data D n} (hn : n = 1) (hu : Y.RankOneValues j (onField V₁ he ξ) R)
    (ha : Y.readsOver V₁ R A) :
    AtGood fun z : Frobenius K ↦ ∀ m, 0 < m → ∀ h : z.φ⁻¹ ^ m ∈ H,
      A.atPrime z m = j (ξ ⟨z.φ⁻¹ ^ m,h⟩).val := by
  obtain ⟨S,hS,hs⟩ := hf
  obtain ⟨T,hT,ht⟩ := hu
  obtain ⟨U,hU,hv⟩ := ha
  refine ⟨_,hU.union ((hS.union hT).image (Reduction.below K)),fun z hz m hm hw ↦ ?_⟩
  obtain ⟨v,d,hv,_,hd,hr⟩ := hv z (fun h ↦ hz (.inl h)) m hm hw
  have h : v ∉ S ∪ T := fun h ↦ hz (.inr ⟨_,h,V₁.below_eq z.frob.1 hv⟩)
  obtain ⟨φ,hφ⟩ := E.fields.frobenius D v _ hv
  obtain ⟨g,hg⟩ : z.φ⁻¹ ^ m ∈ V₁.emb.range := he.symm ▸ hw
  have hμ := relative_value hg hv hφ hd (hs v (fun a ↦ h (.inl a)))
  have heq : ξ ⟨z.φ⁻¹ ^ m,hw⟩ = onField V₁ he ξ g := congrArg ξ (Subtype.ext hg.symm)
  apply Y.complex.injective
  rw [hr,heq,hμ,Units.val_pow_eq_pow_val,map_pow,map_pow]
  exact (one_block hn (R.good v).val d).trans
    (congrArg (fun x : ℂ ↦ x ^ d) (ht ⟨v,_,φ,hφ⟩ (fun a ↦ h (.inr a))))

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.LocallyAlgebraicClass
section



/-! # Class field theory for a locally algebraic one-dimensional character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}

variable {D : Type u} [Field D] [NumberField D] [Algebra K D]
    {z : Frobenius K} {m : ℕ} {A : Values Y.forms H}
set_option maxHeartbeats 3400000



variable {V₁ : FieldView K D} {ξ : H →* ℤ_[ℓ]ˣ}
    {r : PointAt K ℓ → GK K → Fin n} {b : Place D → ℕ} {μ : GK D →* ℤ_[ℓ]ˣ}
    {j : ℤ_[ℓ] →+* Y.C}

/-- The rank-one Artin correspondence for an everywhere locally
algebraic character at ℓ. On inertia the entire character, including
its finite part, is a power of the inverse cyclotomic character. -/
def RankOneReciprocity : Prop :=
  ∀ {D : Type u} [Field D] [NumberField D] {ℓ : ℕ} [Fact ℓ.Prime]
    (j : ℤ_[ℓ] →+* Y.C) (μ : GK D →* ℤ_[ℓ]ˣ) (b : Place D → ℕ),
    Nonreal D → ComparisonAt (B:=Y.forms) j →
    Continuous ((Units.coeHom ℤ_[ℓ]).comp μ) → FiniteRamification μ →
    (∀ v : Place D, (ℓ : OK D) ∈ v.val → ∀ w, Above w v → HasExponent μ w (b v)) →
    letI := j.toAlgebra
    ∀ P : AdicPlace ℓ Y.C,
    ∃ π : (Y.classes D (Fintype.card PUnit.{u+1})).Rep,
      (Y.classes D _).unramifiedAt ℓ π ∧ Y.labels π (Y.infinityWeights P b) ∧
        Y.RankOneValues j μ ((Y.classes D _).parameter π)

theorem hecke_class (E : Arithmetic.{u}) (h : Y.RankOneReciprocity) :
    Y.tower.hecke := by
  intro K _ _ ℓ n _ H _ c ξ a hK _ ho hx _ he hc hf _ hs ha j hj
  obtain ⟨F⟩ := realization ho
  have hF := no_real F.image hK hx he
  have h₀ := onField_continuous F.image hc
  have h₁ := onField_finite (ξ:=ξ) F.image hf
  obtain ⟨b,hb⟩ := type_exists (E.fields.conjugate F.E) F.image hs (ξ:=ξ) (a:=a) ha
  letI : Algebra ℤ_[ℓ] Y.C := j.toAlgebra
  obtain ⟨P⟩ := AdicPlace.exists_place ℓ Y.C
  obtain ⟨π,hl,hπ,hv⟩ := h j (onField F.view F.image ξ) b hF hj h₀ h₁ hb P
  have hn : H ≠ ⊤ := fun he ↦ hx (he.symm ▸ Subgroup.mem_top _)
  obtain ⟨A,hA⟩ := Y.values_proper hn F.image ((Y.classes F.E _).parameter π)
  exact ⟨A,(Y.proper hn A).mpr ⟨F.E,_,_,_,F.view,PUnit.{u+1},_,_,π,_,F.image,hl,hπ,
    Y.induced_labels P F.image hs ha hb,hA⟩,Y.recover_character E F.image h₁
      Fintype.card_unique hv hA⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ArtinCoordinatesAtUnits
section




/-! # Finite ideles with geometric reciprocity and coefficient embeddings -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

open Primes Reduction
namespace SinglePlace.Induction

open Dwork.Hecke AuxiliaryPrime Completions
open scoped Classical
variable {ℓ : ℕ} [Fact ℓ.Prime] {D C : Type u} [Field D] [NumberField D]
    [Field C] [CharZero C] [Algebra ℤ_[ℓ] C] {P : AdicPlace ℓ C}
    {μ : GK D →* ℤ_[ℓ]ˣ} {b : Place D → ℕ}
set_option synthInstance.maxHeartbeats 350000

structure IdeleCoordinates (D : Type u) [Field D] [NumberField D] where
  unit : Place D → Subgroup (Ideles D)
  uniform : Place D → Ideles D

/-- The character identity uses the inverse of arithmetic reciprocity.
The value on a local unit equals the local norm for the cyclotomic
character. On uniformizers away from ℓ the correction is trivial. -/
structure ArtinCoordinates (D : Type u) [Field D] [NumberField D]
    (P : AdicPlace ℓ C) extends IdeleCoordinates D where
  art : Ideles D → GK D → Prop
  principal : ∀ x, art (diagonal D x) 1
  /-- A fixed uniformizer determines a geometric Frobenius only modulo inertia. -/
  geometric : ∀ z : Frobenius D, ∃ g, InertiaAt z.w g ∧ art (uniform z.v) (g * z.φ⁻¹)
  inertia : ∀ v : Place D, ∀ u ∈ unit v, ∃ w, Above w v ∧ ∃ g, InertiaAt w g ∧ art u g
  eval : (D →ₐ[ℚ] C) → Ideles D →* Cˣ
  global : ∀ τ x, eval τ (diagonal D x) = Units.map τ.toRingHom.toMonoidHom x
  atUnit : ∀ v : Place D, ∀ u ∈ unit v, ∀ τ, P.atField τ.toRingHom ≠ v → eval τ u = 1
  away : ∀ v : Place D, Primes.below v ≠ ℓ → ∀ τ, eval τ (uniform v) = 1
  norm : ∀ v : Place D, (ℓ : OK D) ∈ v.val → ∀ u ∈ unit v, ∀ g, art u g →
    ∏ τ, eval τ u = Units.map (algebraMap ℤ_[ℓ] C).toMonoidHom (epsilon D ℓ g)

end SinglePlace.Induction
end BUFM.PositiveBG

end
end
