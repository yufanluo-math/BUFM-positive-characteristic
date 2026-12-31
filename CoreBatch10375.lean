import CoreBatch10341
import CoreBatch00306
import CoreBatch10348
import CoreBatch10353
import CoreBatch00464
import CoreBatch10351
import CoreBatch10357
import CoreBatch10369
import CoreBatch10291


-- Positive.UnmarkedDefiniteGroup
section


/-! # Removing the chosen set of split places from the standard definite group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open Primes.Marking.Ambient.Projection.LocalIndices

def plain (B : Infinity K) : Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K)) where
  primes := Equiv.refl _
  w x := False.elim x.prop
  above x := False.elim x.prop
  real := B

omit [NumberField L] [IsGalois K L] in
theorem emptyData (A : Admissible J S ℓ) : Admissible J ∅ ℓ :=
  ⟨A.real,A.complex,A.degree,A.four,A.clean,A.prime,A.odd,Set.finite_empty,
   fun _ hv ↦ False.elim hv,fun v he ↦ ⟨by simp,(A.extra v he).2⟩⟩

structure Identification {σ : L ≃+* L} (M N : Factor σ ι) where
  e : M.G ≃ₜ* N.G
  agrees : ∀ g, e (M.δ g) = N.δ g

namespace Identification
variable {σ : L ≃+* L} {M N : Factor σ ι}

def idAt (M : Factor σ ι) : Identification M M :=
  ⟨ContinuousMulEquiv.refl _,fun _ ↦ rfl⟩

variable {P : Panel.Place.{u}} {D : PanelTopology P} {a : L →+* P.F}
    {U V : Subgroup (GL ι P.F)}
    (x : Coordinate M D a U) (y : Coordinate N D a V)

def viaChart : Identification M N :=
  letI := D.top
  { e := { x.e.trans y.e.symm with
      continuous_toFun := y.bwd.comp x.fwd
      continuous_invFun := x.bwd.comp y.fwd }
    agrees := by
      intro g
      change y.e.symm (x.e (M.δ g)) = N.δ g
      rw [x.compatible,← y.compatible,MulEquiv.symm_apply_apply] }

omit [NumberField L] in
theorem chart (g : M.G) : y.e ((viaChart x y).e g) = x.e g :=
  y.e.apply_symm_apply _

end Identification
end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.DefiniteChartComparison
section


/-! # The two integral structures and all split charts -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open Primes.Marking.Ambient.Projection.LocalIndices

/-- A single unmarked presentation for each field view.  The choice depends
only on the view, since all proofs of nonemptiness are equal. -/
structure Setup (J : FieldView K L) where
  real : Infinity K
  l : ℕ
  valid : Admissible J ∅ l

omit [NumberField L] [IsGalois K L] in
theorem setupExists (C : Catalogue S T) (A : Admissible J S ℓ) :
    Nonempty (Setup J) :=
  ⟨C.real,ℓ,emptyData A⟩

def basis (C : Catalogue S T) (A : Admissible J S ℓ) := (setupExists C A).some

abbrev unmarked (E : Arithmetic.{u}) (C : Catalogue S T) (A : Admissible J S ℓ)
    (ι : Type u) [Fintype ι] [LinearOrder ι] :=
  canonical E (plain (basis C A).real) (basis C A).valid ι

def Fits (M : LocalData E C A (involution A) ι v)
    (N : LocalData E (plain (basis C A).real) (basis C A).valid (involution A) ι v)
    (f : Identification M.M N.M) : Prop :=
  (∀ hv : v ∈ S, ∀ g, (N.away (by simp) (A.split v hv) (above C v hv)).e
    (f.e g) = (M.atS hv).e g) ∧
  (∀ hv : v ∉ S, (∀ g, f.e g ∈ N.M.U ↔ g ∈ M.M.U) ∧
    ∀ hs : SplitAt J v, ∀ {w : RootIdeal K} (hw : Above w v), ∀ g,
      (N.away (by simp) hs hw).e (f.e g) = (M.away hv hs hw).e g)

theorem exists_fit (E : Arithmetic.{u}) (C : Catalogue S T) (A : Admissible J S ℓ)
    (ι : Type u) [Fintype ι] [LinearOrder ι] (v : Place K) :
    ∃ f, Fits (canonical E C A ι v) (unmarked E C A ι v) f := by
  classical
  by_cases hv : v ∈ S
  · let x := (canonical E C A ι v).atS hv
    let y := (unmarked E C A ι v).away (by simp) (A.split v hv) (above C v hv)
    exact ⟨Identification.viaChart x y,fun _ g ↦ Identification.chart x y g,
      fun h ↦ (h hv).elim⟩
  · have hx : v ∉ (∅ : Set (Place K)) := by simp
    unfold unmarked canonical factors
    rw [dif_neg hv,dif_neg hx]
    by_cases h : SplitAt J v
    · rw [dif_pos h,dif_pos h]
      exact ⟨Identification.idAt _, fun h' ↦ (hv h').elim,fun _ ↦
        ⟨fun _ ↦ Iff.rfl,fun _ _ _ _ ↦ rfl⟩⟩
    · rw [dif_neg h,dif_neg h]
      exact ⟨Identification.idAt _, fun h' ↦ (hv h').elim,fun _ ↦
        ⟨fun _ ↦ Iff.rfl,fun hs ↦ (h hs).elim⟩⟩

def identify (E : Arithmetic.{u}) (C : Catalogue S T) (A : Admissible J S ℓ)
    (ι : Type u) [Fintype ι] [LinearOrder ι] (v : Place K) := (exists_fit E C A ι v).choose

theorem fits_identify (E : Arithmetic.{u}) (C : Catalogue S T) (A : Admissible J S ℓ)
    (ι : Type u) [Fintype ι] [LinearOrder ι] (v : Place K) :
    Fits (canonical E C A ι v) (unmarked E C A ι v) (identify E C A ι v) :=
  (exists_fit E C A ι v).choose_spec

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.FiniteAdelesOfTheStandardForm
section



/-! # The finite adelic group is independent of the Iwahori places -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open Primes.Marking.Ambient.Projection.LocalIndices

open Adeles

def transition (E : Arithmetic.{u}) (C : Catalogue S T) (A : Admissible J S ℓ)
    (ι : Type u) [Fintype ι] [LinearOrder ι] :
    Bundle.Transition (canonical E C A ι).bundle (unmarked E C A ι).bundle where
  e v := (identify E C A ι v).e
  good := by
    filter_upwards [A.finite.eventually_cofinite_nmem] with v hv
    exact ((fits_identify E C A ι v).2 hv).1

theorem transition_diagonal (E : Arithmetic.{u}) (C : Catalogue S T) (A : Admissible J S ℓ)
    (ι : Type u) [Fintype ι] [LinearOrder ι] (g) :
    (transition E C A ι).change ((canonical E C A ι).diagonal g) =
      (unmarked E C A ι).diagonal g :=
  (unmarked E C A ι).bundle.eq fun v ↦ (identify E C A ι v).agrees g

theorem transition_Γ (E : Arithmetic.{u}) (C : Catalogue S T) (A : Admissible J S ℓ)
    (ι : Type u) [Fintype ι] [LinearOrder ι] (g : (canonical E C A ι).bundle.H) :
    (transition E C A ι).change g ∈ (unmarked E C A ι).Γ ↔ g ∈ (canonical E C A ι).Γ := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(transition E C A ι).change.injective
      ((transition_diagonal E C A ι a).trans ha)⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,(transition_diagonal E C A ι a).symm⟩

theorem marked_class_number (E : Arithmetic.{u}) (C : Catalogue S T) (A : Admissible J S ℓ)
    (ι : Type u) [Fintype ι] [LinearOrder ι] (h : (unmarked E C A ι).classNumber) :
    (canonical E C A ι).classNumber := by
  obtain ⟨U,hU,s,hs,hf⟩ := h
  let e := (transition E C A ι).change
  refine ⟨U.map e.symm.toMonoidHom,hU.image e.symm.continuous, e.symm '' s,
    hs.image e.symm,fun g ↦ ?_⟩
  obtain ⟨t,ht,k,hk,a,ha,he⟩ := hf (e g)
  refine ⟨_,⟨t,ht,rfl⟩,e.symm k,⟨k,hk,rfl⟩,e.symm a,?_,?_⟩
  · apply (transition_Γ E C A ι _).mp
    change e (e.symm a) ∈ _
    rwa [e.apply_symm_apply]
  · apply e.injective
    rw [map_mul,map_mul,e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply,he]

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.ClassNumberOfOneDefiniteGroup
section


/-! # One class number input per CM pair and index type -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open Primes.Marking.Ambient.Projection.LocalIndices

def ReferenceClassNumber (E : Arithmetic.{u}) : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] (J : FieldView K L) (b : Nonempty (Setup J))
    (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι],
      (canonical E (plain b.some.real) b.some.valid ι).classNumber

theorem ReferenceClassNumber.borel (h : ReferenceClassNumber E) : BorelTheorem E := by
  intro K L _ _ _ _ _ _ J S T _ ℓ C A ι _ _ _
  exact marked_class_number E C A ι (h J (setupExists C A) ι)

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.HeckeValuesFromArtin
section


/-! # The infinity type, conductor and Frobenius values of the corresponding character -/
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

namespace ArtinCoordinates
variable {A : ArtinCoordinates D P} {a : (D →ₐ[ℚ] C) → ℤ}
    {χ : Ideles D →* Cˣ} (h : A.Formula μ a χ)
include h

theorem Formula.infinity (x : Dˣ) : χ (diagonal D x) = monomial a x := by
  rw [h _ _ (A.principal x),map_one,map_one,one_mul,A.on_diagonal]

theorem Formula.level (hu : A.CompatibleUnits μ a) (v : Place D)
    (hv : (ℓ : OK D) ∈ v.val) (u : Ideles D) (ht : u ∈ A.unit v) :
    χ u = 1 := by
  obtain ⟨w,hw,g,hg,he⟩ := A.inertia v u ht
  exact (h u g he).trans (hu v hv u ht w hw g hg he)

theorem Formula.value (z : Frobenius D) (hz : Primes.below z.v ≠ ℓ)
    (hu : UnramAt μ z.v) :
    χ (A.uniform z.v) = Units.map (algebraMap ℤ_[ℓ] C).toMonoidHom (μ z.φ⁻¹) := by
  obtain ⟨g,hg,ht⟩ := A.geometric z
  rw [h _ _ ht,map_mul μ,hu z.w z.frob.1 g hg,one_mul,A.on_prime a z.v hz,mul_one]
end ArtinCoordinates

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.SeparateLocalFactors
section



/-! # The corrected character on the product of the local unit groups -/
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

namespace ArtinCoordinates
variable {A : ArtinCoordinates D P} {ν : Ideles D →* ℤ_[ℓ]ˣ}
    {a : (D →ₐ[ℚ] C) → ℤ}

open UnitProduct
open scoped QuadraticData
namespace UnitGroup
variable (U : A.UnitGroup)
set_option maxHeartbeats 3200000

theorem away_adjust (x : ∀ v, A.unit v) : A.adjust a (U.awayPart x) = 1 := by
  rw [adjust,MonoidHom.finset_prod_apply]
  apply Finset.prod_eq_one
  intro τ _
  change A.eval τ (U.awayPart x) ^ a τ = 1
  rw [awayPart,MonoidHom.comp_apply,U.coord _ τ,one_zpow]
  change (if P.atField τ.toRingHom ∈ aboveEll D ℓ then 1 else x (P.atField τ.toRingHom)) = _
  exact if_pos ((above_iff _).mpr (P.over_l _))

theorem remove_near {χ : Ideles D →* Cˣ} (he : A.Formula μ a χ)
    (hu : A.CompatibleUnits μ a) (x : ∀ v, A.unit v) :
    χ (U.put x) = χ (U.awayPart x) := by
  have hn : χ (U.put (UnitProduct.part x (aboveEll D ℓ))) = 1 := by
    rw [UnitProduct.part,map_prod,map_prod]
    apply Finset.prod_eq_one
    intro v hv
    rw [U.single v (x v)]
    exact he.level hu v ((not_iff_not.mp below_ne).mp ((above_iff _).mp hv)) _ (x v).prop
  have h := congrArg (fun y ↦ χ (U.put y)) (delete_part x (aboveEll D ℓ))
  simp only [map_mul,hn,mul_one] at h
  exact h.symm

end UnitGroup

end ArtinCoordinates

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.LinesInCuspidalClasses
section


/-! # GL(1) as smooth characters on the finite ideles of a totally imaginary field -/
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

/-- The one-dimensional classes in the chosen spectrum. The left
member of the label equation uses the finite part of the character.
No Galois representation occurs in the definition. -/
def Lines (U : IdeleCoordinates D) : Prop :=
  ∀ (χ : Ideles D →* Y.Cˣ) (a : (D →ₐ[ℚ] Y.C) → ℤ),
    IsLocallyConstant χ → (∀ x, χ (Induction.diagonal D x) = monomial a x) →
    ∃ π : (Y.classes D (Fintype.card PUnit.{u+1})).Rep,
      Y.labels π (fun τ _ ↦ a τ) ∧
      (∀ p : ℕ, p.Prime → ((Y.classes D _).unramifiedAt p π ↔
        ∀ v : Place D, (p : OK D) ∈ v.val → ∀ u ∈ U.unit v, χ u = 1)) ∧
      AtGood fun z : Frobenius D ↦ (((Y.classes D _).parameter π).good z.v).val.trace =
        Y.complex (χ (U.uniform z.v)).val

def IdelicCorrespondence : Prop :=
  ∀ {D : Type u} [Field D] [NumberField D] {ℓ : ℕ} [Fact ℓ.Prime]
    [Algebra ℤ_[ℓ] Y.C] [Algebra.IsAlgebraic ℤ_[ℓ] Y.C], Nonreal D →
      ∀ P : AdicPlace ℓ Y.C, ∃ A : ArtinCoordinates D P,
        Y.Lines A.toIdeleCoordinates ∧ A.AlgebraicCharacters

theorem rank_one_reciprocity (hc : Y.IdelicCorrespondence) : Y.RankOneReciprocity := by
  intro D _ _ ℓ _ j μ b hn hj hμ hf hb
  letI := j.toAlgebra
  haveI : Algebra.IsAlgebraic ℤ_[ℓ] Y.C := comparison_algebraic (B:=Y.forms) hj
  intro P
  obtain ⟨A,hL,hA⟩ := hc (ℓ:=ℓ) hn P
  have ht := A.units_of_exponents hb
  obtain ⟨χ,hχ,he⟩ := hA μ _ hμ hf ht
  obtain ⟨π,hπ,hl,S,hS,hs⟩ := hL χ _ hχ he.infinity
  obtain ⟨T,hT,hu⟩ := hf
  refine ⟨π,(hl _ (Fact.out : ℓ.Prime)).mpr (he.level ht),hπ,_,(hS.union hT).union
    (RationalSet.finite D (Set.finite_singleton ℓ)),?_⟩
  intro z hz
  have hv : Primes.below z.v ≠ ℓ := fun e ↦ hz (.inr e)
  have ht' := hu z.v (fun e ↦ hz (.inl (.inr e)))
  rw [hs z (fun e ↦ hz (.inl (.inl e))),he.value z hv ht']
  rfl

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SmoothnessOfCorrectedCharacter
section


/-! # Construction of the smooth character from the Artin map -/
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

namespace ArtinCoordinates
variable {A : ArtinCoordinates D P} {ν : Ideles D →* ℤ_[ℓ]ˣ}
    {a : (D →ₐ[ℚ] C) → ℤ}

open UnitProduct
open scoped QuadraticData
namespace UnitGroup
variable (U : A.UnitGroup)
set_option maxHeartbeats 3200000

include U in
theorem smooth_character (hρ : A.Reciprocity) (hr : A.LocalRoots) :
    A.AlgebraicCharacters := by
  intro μ a hc hf hu
  obtain ⟨ν,hν,h⟩ := hρ.pullback hc
  let j := Units.map (algebraMap ℤ_[ℓ] C).toMonoidHom
  let χ := (j.comp ν) * A.adjust a
  have hf' : A.Formula μ a χ := by
    intro t g hg
    change j (ν t) * _ = _
    rw [h _ _ hg]
  refine ⟨χ,?_,hf'⟩
  letI := top_ideles D
  apply locally_constant
  have ho := U.opened.image_mem_nhds (U.away_kernel h hr hf hν)
  rw [map_one] at ho
  apply Filter.mem_of_superset ho
  rintro _ ⟨x,hx,rfl⟩
  apply MonoidHom.mem_ker.mpr
  rw [U.remove_near hf' hu]
  change j (ν (U.awayPart x)) * A.adjust a (U.awayPart x) = 1
  rw [show ν (U.awayPart x) = 1 from hx,U.away_adjust,map_one,one_mul]

end UnitGroup

end ArtinCoordinates

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.GlobalArtinData
section



/-! # One-dimensional forms, local unit groups, and the Artin map -/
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

def GlobalReciprocity : Prop :=
  ∀ {D : Type u} [Field D] [NumberField D] {ℓ : ℕ} [Fact ℓ.Prime]
    [Algebra ℤ_[ℓ] Y.C] [Algebra.IsAlgebraic ℤ_[ℓ] Y.C], Nonreal D →
      ∀ P : AdicPlace ℓ Y.C, ∃ A : ArtinCoordinates D P,
        Y.Lines A.toIdeleCoordinates ∧ A.Reciprocity ∧ A.LocalRoots ∧ Nonempty A.UnitGroup

theorem idelic_correspondence (h : Y.GlobalReciprocity) : Y.IdelicCorrespondence := by
  intro D _ _ ℓ _ _ _ hn P
  obtain ⟨A,hL,hρ,hr,⟨U⟩⟩ := h hn P
  exact ⟨A,hL,U.smooth_character hρ hr⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.GeometricReciprocityOnFields
section



/-! # Geometric Artin reciprocity on the finite ideles of number fields -/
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

def GeometricArtin : Prop :=
  ∀ {D : Type u} [Field D] [NumberField D] {ℓ : ℕ} [Fact ℓ.Prime]
    [Algebra ℤ_[ℓ] Y.C] [Algebra.IsAlgebraic ℤ_[ℓ] Y.C], Nonreal D →
      ∀ P : AdicPlace ℓ Y.C, ∃ A : ArtinCoordinates D P,
        Y.Lines A.toIdeleCoordinates ∧ A.Reciprocity ∧ A.StandardUnits

theorem global_reciprocity (h : Y.GeometricArtin)
    (hf : ∀ (D : Type u) [Field D] [NumberField D], FiniteUnits.CompletionLaws D) :
    Y.GlobalReciprocity := by
  intro D _ _ ℓ _ _ _ hn P
  obtain ⟨A,hL,hρ,hU⟩ := h hn P
  exact ⟨A,hL,hρ,hU.local_roots (hf D),hU.unit_group⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.FieldwiseIdelicLines
section



/-! # The one-dimensional automorphic classes for the fieldwise Artin map -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.Classes
open Induction Primes Reduction Completions
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 620000

variable (Y : Classes.{u})

def IdelicLines (R : FieldSymbols.{u}) : Prop :=
  ∀ {D : Type u} [Field D] [NumberField D] (hn : Nonreal D),
    Y.Lines (standardIdeles (R D hn))

def NormComparisons (R : FieldSymbols.{u}) : Prop :=
  ∀ {D : Type u} [Field D] [NumberField D] {ℓ : ℕ} [Fact ℓ.Prime]
    [Algebra ℤ_[ℓ] Y.C] [Algebra.IsAlgebraic ℤ_[ℓ] Y.C] (hn : Nonreal D)
    (P : AdicPlace ℓ Y.C), ∃ B : LocalEmbeddings D P, B.LocalNorm (R D hn)

variable {Y}

theorem IdelicLines.geometric {R : FieldSymbols.{u}} (h : Y.IdelicLines R)
    (h' : Y.NormComparisons R) : Y.GeometricArtin := by
  intro D _ _ ℓ _ _ _ hn P
  obtain ⟨B,hB⟩ := h' hn P
  exact ⟨B.coordinates _ hB,h hn,B.standards _ hB⟩

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.Classes

end
end


-- Positive.TheSpecializationDiagramOverTheGivenConstants
section



/-! # The integral section diagram over the specified constant field -/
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

def chartsOnConstants (hn : Nonreal N) (P : LinePaths pr D.m) (p : ℕ)
    (M : IntegralModel (quadraticSign Q d) pr) (ha : A.w (A.a^D.m) = 1) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let J := sectionAt P Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      M.charts A D.m p ha J (algebraMap H K t)

namespace IntegralStalk

def modelOnConstants {X : Betti A e hz} (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) (ha : A.w (A.a^D.m) = 1) : Prop :=
  ∃ M : IntegralModel (quadraticSign Q d) pr, Nonempty (T.OnModel M) ∧
    chartsOnConstants hn P p M ha

omit [NumberField N] in
theorem modelOnConstants.all {X : Betti A e hz} {T : IntegralStalk X (quadraticSign Q d) p}
    {ha : A.w (A.a^D.m) = 1} (h : T.modelOnConstants hn P ha) : T.AtInfinity hn P ha := by
  obtain ⟨M,hM,hs⟩ := h
  refine ⟨M,hM,?_⟩
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hd h₀ t ht
  exact hs w Q' hr hd (FieldView.Rigidity.constants_of_square h₀) t ht

end IntegralStalk

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.InvariantSatakeTests
section


/-! # Invariance of both cyclic tests under matching positive power sums -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

namespace TracePairing
open Polynomial
variable {n m : ℕ} {R : GL (Fin n) ℂ} {S : GL (Fin m) ℂ}

theorem transport_twist (hn : 0 < n) (x : ℂ)
    (h : ∀ r : ℕ, 0 < r → (R.val ^ r).trace = (S.val ^ r).trace)
    (ht : R.val.charpoly = (x • R.val).charpoly) :
    S.val.charpoly = (x • S.val).charpoly := by
  obtain rfl := positive_rank h
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply charpoly
  intro r hr
  rw [scalar_trace,← h r hr]
  exact (powers_of_characteristic ht r).trans (scalar_trace x R.val r)

theorem transport_sum {G : Type u} [Fintype G] [DecidableEq G]
    [Nonempty G] (hn : 0 < n) (k : ℕ)
    (h : ∀ r : ℕ, 0 < r → (R.val ^ r).trace = (S.val ^ r).trace)
    {r t : G → ℕ} (hr : ∀ i, 0 < r i)
    (U : ∀ i, GL (Fin (r i)) ℂ) (V : ∀ i, GL (Fin (t i)) ℂ)
    (hu : ∀ i (a : ℕ), 0 < a → ((U i).val ^ a).trace = ((V i).val ^ a).trace)
    (hs : (R.val ^ k).charpoly = (blockDiagonal' (fun i ↦ (U i).val)).charpoly) :
    (S.val ^ k).charpoly = (blockDiagonal' (fun i ↦ (V i).val)).charpoly := by
  obtain rfl := positive_rank h
  have e : r = t := funext fun i ↦ positive_rank (hu i)
  subst t
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let i₀ := Classical.arbitrary G
  letI : Nonempty (Σ i, Fin (r i)) := ⟨⟨i₀,⟨0,hr i₀⟩⟩⟩
  rw [← Patch.spectral_powers (charpoly h) k,hs]
  apply charpoly
  intro a ha
  rw [← blockDiagonal'_pow,← blockDiagonal'_pow,trace_blockDiagonal',trace_blockDiagonal']
  exact Finset.sum_congr rfl fun i _ ↦ hu i a ha

end TracePairing
end BUFM.PositiveBG

end
end


-- Positive.TameLogarithmLaw
section


/-! # The tame coordinate is a continuous crossed homomorphism -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil
open scoped Classical
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 330000

namespace TameCoordinate
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {z f : Frobenius K}
    {p q : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {σ τ : G}


open Tame
namespace Logarithm
variable (A : Logarithm p q σ τ)

def unit (g : G) := A.value (g * τ) - A.value g

theorem cont_unit : Continuous A.unit := (A.cont.comp (continuous_id.mul continuous_const)).sub A.cont

omit [IsTopologicalGroup G] in
theorem unit_words (a : ℕ × ℕ) : A.unit (word σ τ a) = (q : ℤ_[p]) ^ a.2 := by
  have ht : τ = word σ τ (1,0) := by simp [word]
  unfold unit
  rw [show word σ τ a * τ = word σ τ (combine q a (1,0)) by
    rw [word_mul A.data.action,← ht],A.words,A.words]
  simp [combine]

theorem law (x y : G) : A.value (x*y) = A.value x + A.unit x * A.value y := by
  let L := fun g : G × G ↦ A.value (g.1*g.2)
  let R := fun g : G × G ↦ A.value g.1 + A.unit g.1 * A.value g.2
  have hl : Continuous L := A.cont.comp (continuous_fst.mul continuous_snd)
  have hr : Continuous R := (A.cont.comp continuous_fst).add
    ((A.cont_unit.comp continuous_fst).mul (A.cont.comp continuous_snd))
  have eq : L = R := by
    apply (A.data.dense.prodMap A.data.dense).equalizer hl hr
    funext ⟨a,b⟩
    change A.value (word σ τ a * word σ τ b) = A.value (word σ τ a) +
      A.unit (word σ τ a) * A.value (word σ τ b)
    rw [← word_mul A.data.action,A.words,A.words,A.words,A.unit_words]
    simp [combine]
  exact congrFun eq (x,y)

theorem unit_mul (x y : G) : A.unit (x*y) = A.unit x * A.unit y := by
  change A.value (x*y*τ) - A.value (x*y) = _ * (A.value (y*τ) - A.value y)
  rw [mul_assoc,A.law x,A.law x y,mul_sub]
  abel

def action : G →* ℤ_[p] where
  toFun := A.unit
  map_one' := by simpa [word] using A.unit_words (0,0)
  map_mul' := A.unit_mul

omit [IsTopologicalGroup G] in
theorem on_generator : A.value τ = 1 := by simpa [word] using A.words (1,0)
omit [IsTopologicalGroup G] in
theorem on_frob : A.value σ = 0 := by simpa [word] using A.words (0,1)
theorem action_generator : A.action τ = 1 := by
  change A.unit τ = 1
  simpa [word] using A.unit_words (1,0)

theorem action_frob : A.action σ = q := by
  change A.unit σ = _
  simpa [word] using A.unit_words (0,1)

end Logarithm
end TameCoordinate
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.FrobeniusExtensionOfTameCoordinate
section


/-! # Extending a tame character by a chosen Frobenius lift -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil
open scoped Classical
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 330000

namespace TameCoordinate
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {z f : Frobenius K}
    {p q : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {σ τ : G}


open Tame
namespace Logarithm
variable (A : Logarithm p q σ τ)

theorem on_closure {x : G} (hx : x ∈ closure (Subgroup.zpowers τ : Set G)) :
    A.action x = 1 := by
  have hc : IsClosed (A.action.ker : Set G) := isClosed_eq A.cont_unit continuous_const
  exact MonoidHom.mem_ker.mp (closure_minimal
    (show (Subgroup.zpowers τ : Set G) ⊆ A.action.ker from
      Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr A.action_generator)) hc hx)

theorem value_conj (g x : G) (hx : A.action x = 1) :
    A.value (g * x * g⁻¹) = A.action g * A.value x := by
  have ho : A.value 1 = 0 := by simpa [word] using A.words (0,0)
  have he := A.law g g⁻¹
  rw [mul_inv_cancel,ho] at he
  rw [A.law,A.law g x]
  change _ + A.action (g*x) * A.value g⁻¹ = _
  rw [map_mul,hx,mul_one,add_comm (A.value g),add_assoc]
  change _ + (A.value g + A.unit g * A.value g⁻¹) = _
  rw [← he,add_zero]
  rfl

variable (e : ℤ_[p] →+* ℂ)

def ratio (x : G) := e (A.action x⁻¹)
def coordinate (x : G) := A.ratio e x * e (A.value x)

theorem ratio_mul (x y : G) : A.ratio e (x*y) = A.ratio e x * A.ratio e y := by
  rw [ratio,ratio,ratio,_root_.mul_inv_rev,map_mul,map_mul,mul_comm]

theorem reciprocal (x : G) : A.ratio e x * e (A.action x) = 1 := by
  rw [ratio,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one]

/-- The convention is r(g) = w(g) exp(t(g) N), with the exponential
on the right. -/
theorem coordinate_mul (x y : G) :
    A.coordinate e (x*y) = A.ratio e y * A.coordinate e x + A.coordinate e y := by
  unfold coordinate
  rw [ratio_mul,A.law,map_add,map_mul]
  change _ * (_ + e (A.action x) * _) = _
  rw [mul_add,mul_comm (A.ratio e x),mul_assoc,mul_assoc,← mul_assoc
    (A.ratio e x) (e (A.action x)),A.reciprocal,one_mul]

end Logarithm
end TameCoordinate
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.SteinbergOnOneComponent
section


/-! # The single component of a filtered module at a Steinberg place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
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

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}


open Periods Jacquet Periods.Weil.Splitting.Spectral
namespace Steinberg
variable {E : Type u} [Field E] [TopologicalSpace E] {s : GK N →* GL ι E}
    {j : ℤ_[p] →+* E} {v : Place N} {w : RootIdeal N}


/-- The semisimplified Weil parameter gives the scalar inertia
character and the Frobenius eigenvalues. The matrix M is the actual
monodromy of the filtered module. It can have arbitrary rank. -/
structure AtComponent (j : ℤ_[p] →+* E) (s : GK N →* GL ι E) (v : Place N) (w : RootIdeal N) where
  x : Eˣ
  δ : inertia w →* Eˣ
  finite : IsLocallyConstant δ
  ν : Slope E (Primes.norm v)
  Φ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) E
  comm : Commute Φ (diag (Fintype.card ι) (Weil.progression (Primes.norm v) x.val))
  nil : IsNilpotent (Φ - diag (Fintype.card ι) (Weil.progression (Primes.norm v) x.val))
  object : FilteredComponent j (localMatrix w s) (Subgroup.inclusion (inertia_le w))
    (inertial j w) ν Φ (fun _ t ↦ (δ t).val)

def AtComponent.prime (C : AtComponent j s v w) : AtPrime j s v w where
  x := C.x
  δ := C.δ
  finite := C.finite
  ν := C.ν
  Φ := C.Φ
  M := C.object.M
  comm := C.comm
  nil := C.nil
  monodromy := C.object.C.relation
  S := C.object.S
  B := C.object.B
  Y := C.object.C.ambient C.object.weak
  inBasis := C.object.C.aligned
  L := C.object.L
  realize := C.object.realize
  laws := C.object.laws

end Steinberg
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end
