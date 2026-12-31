import CoreBatch10297
import CoreBatch10289
import CoreBatch00252
import CoreBatch00198


-- Positive.IdeleValueField
section


/-! # A single coefficient field for the finite Hecke character and all its conjugate weights -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

namespace QuadraticData
variable (D : QuadraticData F J) {q : ℕ} {φ : Ideles L →* ℂˣ}

variable {D}

theorem Agrees.value_field (h : D.Agrees a n q φ) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ normalClosure ℚ L ℂ ≤ E ∧
      ∀ t, (φ t).val ∈ E := by
  obtain ⟨R,hR⟩ := h.representatives
  let S : Set ℂ := Set.range fun r : R ↦ (φ r.val).val
  haveI : Finite S := (Set.finite_range _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨r,rfl⟩
    exact h.value_integral _
  let E := normalClosure ℚ L ℂ ⊔ IntermediateField.adjoin ℚ S
  refine ⟨E,IntermediateField.finiteDimensional_sup _ _,le_sup_left,fun t ↦ ?_⟩
  obtain ⟨r,x,hr⟩ := hR t
  rw [hr,Units.val_mul]
  exact E.mul_mem (show (φ r.val).val ∈ E from
    (show IntermediateField.adjoin ℚ S ≤ E from le_sup_right)
      (IntermediateField.subset_adjoin ℚ S ⟨r,rfl⟩))
    ((show normalClosure ℚ L ℂ ≤ E from le_sup_left) (value_normal a x))

theorem exists_algebraic (D : QuadraticData F J) (h : RealPart F J)
    (ha : ∀ τ, a τ + a (conjugates J ℂ τ) = n) (hn : Odd n) :
    ∃ (φ : Ideles L →* ℂˣ) (E : IntermediateField ℚ ℂ), FiniteDimensional ℚ E ∧
      normalClosure ℚ L ℂ ≤ E ∧ (∀ t, (φ t).val ∈ E) ∧ IsLocallyConstant φ ∧
      (∀ x, φ (diagonal L x) = infinityValue a x) ∧
      (∀ t, φ t * φ (D.action t) = rationalUnits ℂ (D.upstairs t)⁻¹ ^ n) := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (roots L + 1)
  obtain ⟨ψ,hψ⟩ := D.extension h ha hn hp hq
  obtain ⟨E,he,hl,hv⟩ := hψ.value_field
  exact ⟨ψ,E,he,hl,hv,hψ.locally,hψ.principal,hψ.norms⟩

end QuadraticData

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CommonHeckeField
section


/-! # Lifting the entire finite Hecke character to one number field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open QuadraticData
variable {E : IntermediateField ℚ ℂ} {D : QuadraticData F J}
    {ℓ : ℕ} [Fact ℓ.Prime]

abbrev unitMap {A : Type v} {B : Type w} [Field A] [Field B] [CharZero A] [CharZero B]
    (f : A →ₐ[ℚ] B) : Aˣ →* Bˣ := Units.map f.toRingHom.toMonoidHom

theorem unit_rational {A : Type v} {B : Type w} [Field A] [Field B] [CharZero A] [CharZero B]
    (f : A →ₐ[ℚ] B) (z : ℚˣ) :
    unitMap f (rationalUnits A z) = rationalUnits B z :=
  Units.ext (f.commutes z.val)

theorem unitMap_injective {A : Type v} {B : Type w} [Field A] [Field B]
    [CharZero A] [CharZero B] (f : A →ₐ[ℚ] B) : Function.Injective (unitMap f) :=
  Units.map_injective (f := f.toRingHom.toMonoidHom) f.injective

variable {I : Type u} [Group I] [TopologicalSpace I]

theorem valued_character (φ : I →* ℂˣ) (hc : IsLocallyConstant φ)
    (h : ∀ t, (φ t).val ∈ E) :
    ∃ χ : I →* Eˣ, IsLocallyConstant χ ∧ ∀ x, unitMap E.val (χ x) = φ x := by
  let z : I → E := fun t ↦ ⟨_,h t⟩
  have hn (t : I) : z t ≠ 0 :=
    fun he ↦ (φ t).ne_zero (congrArg (fun x : E ↦ x.val) he)
  let g := fun t ↦ Units.mk0 (z t) (hn t)
  have he (x : I) : unitMap E.val (g x) = φ x := Units.ext rfl
  have hm (x y : I) : g (x*y) = g x * g y := by
    apply unitMap_injective E.val
    rw [he,map_mul,map_mul,he,he]
  refine ⟨MonoidHom.mk' g hm,?_,he⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hc x] with y hy
  exact unitMap_injective E.val ((he y).trans (hy.trans (he x).symm))

abbrev into_field (he : normalClosure ℚ L ℂ ≤ E) (τ : L →ₐ[ℚ] ℂ) : L →ₐ[ℚ] E :=
  τ.codRestrict E.toSubalgebra (fun x ↦ he (τ.fieldRange_le_normalClosure ⟨x,rfl⟩))

theorem into_field_eval (he : normalClosure ℚ L ℂ ≤ E) (τ : L →ₐ[ℚ] ℂ) (x : Lˣ) :
    unitMap E.val (unitMap (into_field he τ) x) = unitMap τ x := Units.ext rfl

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.HeckeIdentities
section


/-! # The two Hecke identities over the common coefficient field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open QuadraticData
variable {E : IntermediateField ℚ ℂ} {D : QuadraticData F J}
    {ℓ : ℕ} [Fact ℓ.Prime]

structure RegularHecke (D : QuadraticData F J) (E : IntermediateField ℚ ℂ)
    (a : (L →ₐ[ℚ] ℂ) → ℕ) (n : ℕ) where
  closure_le : normalClosure ℚ L ℂ ≤ E
  χ : Ideles L →* Eˣ
  smooth : IsLocallyConstant χ
  infinity : ∀ x, χ (diagonal L x) = ∏ τ, unitMap (into_field closure_le τ) x ^ a τ
  product : ∀ t, χ t * χ (D.action t) = rationalUnits E (D.upstairs t)⁻¹ ^ n

theorem RegularHecke.choose (D : QuadraticData F J) (h : RealPart F J)
    (ha : ∀ τ, a τ + a (conjugates J ℂ τ) = n) (hn : Odd n) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ Nonempty (RegularHecke D E a n) := by
  obtain ⟨φ,E,he,hl,hv,hc,h₁,h₂⟩ := exists_algebraic D h ha hn
  obtain ⟨χ,hχ,hφ⟩ := valued_character _ hc hv
  refine ⟨E,he,⟨hl,χ,hχ,?_,?_⟩⟩
  · intro x
    apply unitMap_injective E.val
    rw [hφ,h₁,map_prod,infinityValue,monomial,MonoidHom.finset_prod_apply]
    refine Finset.prod_congr rfl (fun τ _ ↦ ?_)
    rw [map_pow,into_field_eval,zpow_natCast,MonoidHom.pow_apply]
  intro x
  apply unitMap_injective E.val
  rw [map_mul,hφ,hφ,h₂,map_pow,unit_rational]

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.ReciprocityQuotient
section


/-! # Descent of continuous characters through the global reciprocity relation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction


open Completions PadicInt
variable {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ} [Fact ℓ.Prime]

variable {L : Type u} [Field L] [NumberField L]
    {A : Type v} [Group A] [TopologicalSpace A] [T2Space A]

/-- In an imaginary field the fibres of global reciprocity are cosets
of the closure of the principal ideles. The variable in G represents
an element before passing to the profinite abelianization. -/
structure Reciprocity (L : Type u) [Field L] [NumberField L]
    (G : Type u) [Group G] [TopologicalSpace G] where
  art : Ideles L → G → Prop
  onto : ∀ x, ∃ t, art t x
  mul : ∀ t u x y, art t x → art u y → art (t*u) (x*y)
  kernel : ∀ t u x, art t x → art u x → t / u ∈ closure (Set.range (diagonal L))
  opened : ∀ S : Set (Ideles L), IsOpen S → IsOpen {x | ∃ t ∈ S, art t x}

theorem Reciprocity.descend (D : Reciprocity L G) (f : Ideles L →* A)
    (hf : Continuous f) (h : ∀ x, f (diagonal L x) = 1) :
    ∃ g : G →* A, Continuous g ∧ ∀ t x, D.art t x → g x = f t := by
  have he : closure (Set.range (diagonal L)) ⊆ {t | f t = 1} :=
    closure_minimal (by rintro _ ⟨x,rfl⟩; exact h x) (isClosed_eq hf continuous_const)
  choose b hb using D.onto
  have hv (t : Ideles L) (x : G) (hx : D.art t x) : f (b x) = f t := by
    exact div_eq_one.mp ((map_div f (b x) t).symm.trans (he (D.kernel _ _ _ (hb x) hx)))
  let g := MonoidHom.mk' (fun x ↦ f (b x)) (fun x y ↦
    (hv _ _ (D.mul _ _ _ _ (hb x) (hb y))).trans (map_mul f _ _))
  refine ⟨g,continuous_def.mpr (fun S hS ↦ ?_),hv⟩
  have hpre : (g ⁻¹' S) = {x | ∃ t ∈ (f ⁻¹' S), D.art t x} := by
    ext x
    constructor
    · exact fun hs ↦ ⟨b x,hs,hb _⟩
    rintro ⟨t,ht,hx⟩
    change f (b x) ∈ S
    rw [hv _ _ hx]
    exact ht
  rw [hpre]
  exact D.opened _ (hS.preimage hf)

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CompactPadicCharacter
section


/-! # A continuous character of a compact group takes values in the adic units -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction


open Completions PadicInt
variable {G : Type u} [Group G] [TopologicalSpace G] {ℓ : ℕ} [Fact ℓ.Prime]

abbrev incUnits (ℓ : ℕ) [Fact ℓ.Prime] : ℤ_[ℓ]ˣ →* ℚ_[ℓ]ˣ :=
  Units.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]).toMonoidHom

theorem incUnits_injective : Function.Injective (incUnits ℓ) :=
  Units.map_injective (f := (algebraMap ℤ_[ℓ] ℚ_[ℓ]).toMonoidHom)
    (IsFractionRing.injective _ _)

variable [CompactSpace G] (χ : G →* ℚ_[ℓ]ˣ) (hc : Continuous χ)
include hc

theorem bounded_character (x : G) : ‖(χ x).val‖ ≤ 1 := by
  have h : Continuous (fun z ↦ ‖(χ z).val‖) := (Units.continuous_val.comp hc).norm
  obtain ⟨b,hb⟩ := isCompact_univ.bddAbove_image h.continuousOn
  by_contra! he
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt b he
  have ht : ‖(χ (x^n)).val‖ ≤ b := hb ⟨x^n,Set.mem_univ _,rfl⟩
  rw [map_pow,Units.val_pow_eq_pow_val,norm_pow] at ht
  exact (not_le.mpr hn) ht

theorem integral_character :
    ∃ ψ : G →* ℤ_[ℓ]ˣ, Continuous ((Units.coeHom _).comp ψ) ∧
      ∀ x, incUnits ℓ (ψ x) = χ x := by
  let a : G → ℤ_[ℓ] := fun x ↦ (⟨(χ x).val,bounded_character χ hc x⟩ : ℤ_[ℓ])
  have hu (x : G) : a x * a x⁻¹ = 1 := by
    apply Subtype.ext
    change (χ x).val * (χ x⁻¹).val = 1
    rw [map_inv,Units.mul_inv]
  let f := fun x ↦ (⟨a x,a x⁻¹,hu x,by rw [mul_comm,hu]⟩ : ℤ_[ℓ]ˣ)
  have hf (x : G) : incUnits ℓ (f x) = χ x := Units.ext rfl
  have hm (x y : G) : f (x*y) = f x * f y :=
    incUnits_injective (by rw [hf,map_mul,map_mul,hf,hf])
  refine ⟨MonoidHom.mk' f hm,?_,hf⟩
  exact (Units.continuous_val.comp hc).subtype_mk (bounded_character χ hc)

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.PadicCoordinates
section



/-! # The local coordinates of finite ideles at a completely split prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open QuadraticData
variable {E : IntermediateField ℚ ℂ} {D : QuadraticData F J}
    {ℓ : ℕ} [Fact ℓ.Prime]

variable {W : RegularHecke D E a n}

/-- Evaluation of the components of an idele using the chosen
embedding of the normal closure into the split completion. -/
structure SplitCoordinates (D : QuadraticData F J) (E : IntermediateField ℚ ℂ)
    (ℓ : ℕ) [Fact ℓ.Prime] where
  e : E →ₐ[ℚ] ℚ_[ℓ]
  value : (L →ₐ[ℚ] ℂ) → Ideles L →* ℚ_[ℓ]ˣ
  continuous : ∀ τ, Continuous (value τ)
  on_diagonal : ∀ (he : normalClosure ℚ L ℂ ≤ E) τ x,
    value τ (diagonal L x) = unitMap e (unitMap (into_field he τ) x)
  action : ∀ τ t, value τ (D.action t) = value (conjugates J ℂ τ) t

namespace SplitCoordinates
variable (P : SplitCoordinates D E ℓ)

def weight (a : (L →ₐ[ℚ] ℂ) → ℕ) : Ideles L →* ℚ_[ℓ]ˣ := ∏ τ, P.value τ ^ a τ

theorem weight_value (t : Ideles L) :
    P.weight a t = ∏ τ, P.value τ t ^ a τ := by
  simp only [weight,MonoidHom.finset_prod_apply,MonoidHom.pow_apply]

theorem continuous_weight : Continuous (P.weight a) := by
  have hf : (P.weight a : Ideles L → ℚ_[ℓ]ˣ) = fun t ↦ ∏ τ, P.value τ t ^ a τ :=
    funext P.weight_value
  rw [hf]
  exact continuous_finset_prod _ fun τ _ ↦ (P.continuous τ).pow _

def adic (W : RegularHecke D E a n) : Ideles L →* ℚ_[ℓ]ˣ :=
  ((unitMap P.e).comp W.χ) / P.weight a

theorem adic_value (W : RegularHecke D E a n) (t : Ideles L) :
    P.adic W t = unitMap P.e (W.χ t) / P.weight a t := rfl

theorem adic_continuous (W : RegularHecke D E a n) : Continuous (P.adic W) :=
  (W.smooth.comp (unitMap P.e)).continuous.div' P.continuous_weight

theorem adic_trivial (W : RegularHecke D E a n) (x : Lˣ) :
    P.adic W (diagonal L x) = 1 := by
  rw [adic_value,div_eq_one,W.infinity,map_prod,weight_value]
  exact Finset.prod_congr rfl fun τ _ ↦ by rw [map_pow,P.on_diagonal W.closure_le]

end SplitCoordinates

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.PairedCoordinates
section


/-! # The polarized product of the adic characters in geometric normalization -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open QuadraticData
variable {E : IntermediateField ℚ ℂ} {D : QuadraticData F J}
    {ℓ : ℕ} [Fact ℓ.Prime]

variable {W : RegularHecke D E a n}

namespace SplitCoordinates
variable (P : SplitCoordinates D E ℓ)

theorem weight_pair (ha : ∀ τ, a τ + a (conjugates J ℂ τ) = n) (t : Ideles L) :
    P.weight a t * P.weight a (D.action t) = (∏ τ, P.value τ t) ^ n := by
  rw [weight_value,weight_value,
    ← Equiv.prod_comp (conjugates J ℂ) (fun τ ↦ P.value τ t ^ a τ),
    ← Equiv.prod_comp (conjugates J ℂ) (fun τ ↦ P.value τ t),
    ← Finset.prod_mul_distrib,← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun τ _ ↦ ?_)
  rw [P.action,← pow_add,add_comm,ha]

theorem adic_pair (W : RegularHecke D E a n) (ha : ∀ τ, a τ + a (conjugates J ℂ τ) = n)
    (t : Ideles L) :
    P.adic W t * P.adic W (D.action t) =
      ((rationalUnits ℚ_[ℓ] (D.upstairs t) * ∏ τ, P.value τ t)⁻¹) ^ n := by
  rw [adic_value,adic_value,div_mul_div_comm,← map_mul,W.product,
    P.weight_pair ha,map_pow,unit_rational,map_inv,← div_pow,div_eq_mul_inv,
    mul_inv]

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]

theorem descend (W : RegularHecke D E a n) (A : Reciprocity L G) :
    ∃ ψ : G →* ℤ_[ℓ]ˣ, Continuous ((Units.coeHom _).comp ψ) ∧
      ∀ t x, A.art t x → incUnits ℓ (ψ x) = P.adic W t := by
  obtain ⟨g,hg,h⟩ := A.descend _ (P.adic_continuous W) (P.adic_trivial W)
  obtain ⟨ψ,hψ,he⟩ := integral_character g hg
  exact ⟨ψ,hψ,fun t x hx ↦ (he x).trans (h t x hx)⟩

end SplitCoordinates

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CMClassField
section




/-! # Class field theory at a finite place and at a completely split prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open QuadraticData
variable {E : IntermediateField ℚ ℂ} {D : QuadraticData F J}
    {ℓ : ℕ} [Fact ℓ.Prime]

variable {W : RegularHecke D E a n}

variable {K : Type u} [Field K] [NumberField K] [Algebra K L] {V : FieldView K L}
    {H : Subgroup (GK K)} {c : GK K} {v : Place K} {l : RootIdeal K}

/-- Here H is the image of G_L in G_K. The local subgroup at l
is the unit group at the prime of L below l. -/
structure CMReciprocity (D : QuadraticData F J) (H : Subgroup (GK K)) (c : GK K)
    extends Reciprocity L H where
  natural : ∀ t x, art t x → ∀ y : H, y.val = c⁻¹*x.val*c → art (D.action t) y
  localUnits : RootIdeal K → Subgroup (Ideles L)
  unitModulus : ∀ v : Place K, ∀ l, Above l v → ∀ u ∈ localUnits l, D.upstairs u = 1
  inertia : ∀ v : Place K, ∀ l, Above l v → ∀ x : H, InertiaAt l x.val →
    ∃ u ∈ localUnits l, art u x
  restricted : ∀ U : Set (Ideles L), IsOpen U → 1 ∈ U →
    ∃ B : Set ℕ, B.Finite ∧ ∀ v : Place K, Primes.below v ∉ B →
      ∀ l, Above l v → (localUnits l : Set (Ideles L)) ⊆ U

/-- The standard coordinate maps when the rational prime splits
completely. The cyclotomic identity is in the geometric convention. -/
structure SplitReciprocity (V : FieldView K L) (A : CMReciprocity D H c)
    (E : IntermediateField ℚ ℂ) (ℓ : ℕ) [Fact ℓ.Prime] extends SplitCoordinates D E ℓ where
  splits : ∀ v : Place K, Primes.below v = ℓ → ∀ l, Above l v → decomp l ≤ H
  cyclotomic : ∀ t x, A.art t x → incUnits ℓ (epsilon K ℓ x.val) =
    rationalUnits ℚ_[ℓ] (D.upstairs t) * ∏ τ, value τ t
  outside : ∀ v : Place K, Primes.below v ≠ ℓ → ∀ l, Above l v →
    ∀ u ∈ A.localUnits l, ∀ τ, value τ u = 1
  support : ∀ v : Place K, Primes.below v = ℓ → ∀ l, Above l v →
    ∃ j : AlgebraicClosure K →+* ℂ, ∀ g : GK K,
      ∀ u ∈ A.localUnits (l.comap (ringAt g)), ∀ τ, τ ≠ above_embedding V j g → value τ u = 1

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.AvatarConductor
section


/-! # The finite set of ramified primes of the integral avatar -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open QuadraticData
variable {E : IntermediateField ℚ ℂ} {D : QuadraticData F J}
    {ℓ : ℕ} [Fact ℓ.Prime]

variable {W : RegularHecke D E a n}

variable {K : Type u} [Field K] [NumberField K] [Algebra K L] {V : FieldView K L}
    {H : Subgroup (GK K)} {c : GK K} {v : Place K} {l : RootIdeal K}

namespace SplitReciprocity
variable {A : CMReciprocity D H c} {P : SplitReciprocity V A E ℓ}
    {B : Set ℕ} {ψ : H →* ℤ_[ℓ]ˣ}

def NoConductor (A : CMReciprocity D H c) (W : RegularHecke D E a n) (B : Set ℕ) : Prop :=
  ∀ v : Place K, Primes.below v ∉ B → ∀ l, Above l v → ∀ u ∈ A.localUnits l, W.χ u = 1

def Realizes (P : SplitReciprocity V A E ℓ) (W : RegularHecke D E a n)
    (ψ : H →* ℤ_[ℓ]ˣ) : Prop :=
  ∀ t x, A.art t x → incUnits ℓ (ψ x) = P.toSplitCoordinates.adic W t

omit [NumberField K] [Algebra K L] in
theorem finite_support (A : CMReciprocity D H c) (W : RegularHecke D E a n) :
    ∃ B, B.Finite ∧ NoConductor A W B := by
  obtain ⟨B,hB,h⟩ := A.restricted _ (W.smooth.isOpen_fiber 1) (map_one W.χ)
  exact ⟨B,hB,fun v hv l hl _ hu ↦ h v hv l hl hu⟩

omit [NumberField K] in
theorem Realizes.outside (h : P.Realizes W ψ) (hc : NoConductor A W B) (hv : Primes.below v ∉ insert ℓ B)
    (hl : Above l v) (x : H) (hx : InertiaAt l x.val) : ψ x = 1 := by
  obtain ⟨u,hu,ht⟩ := A.inertia v l hl x hx
  rw [Set.mem_insert_iff,not_or] at hv
  apply incUnits_injective
  rw [h u x ht,SplitCoordinates.adic_value,hc v hv.2 l hl u hu,map_one,map_one,
    SplitCoordinates.weight_value]
  have ho := P.outside v hv.1 l hl u hu
  simp only [ho,one_pow,Finset.prod_const_one,div_one]

end SplitReciprocity

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.AvatarLocalPower
section


/-! # Cyclotomic powers on all conjugate inertia groups of the split prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open QuadraticData
variable {E : IntermediateField ℚ ℂ} {D : QuadraticData F J}
    {ℓ : ℕ} [Fact ℓ.Prime]

variable {W : RegularHecke D E a n}

variable {K : Type u} [Field K] [NumberField K] [Algebra K L] {V : FieldView K L}
    {H : Subgroup (GK K)} {c : GK K} {v : Place K} {l : RootIdeal K}

namespace SplitReciprocity
variable {A : CMReciprocity D H c} {P : SplitReciprocity V A E ℓ}
    {B : Set ℕ} {ψ : H →* ℤ_[ℓ]ˣ}

omit [NumberField K]

theorem Realizes.polarized (h : P.Realizes W ψ) (ha : ∀ τ, a τ + a (conjugates J ℂ τ) = n)
    {N : ℕ} (hN : n+1 = N) (x y : H) (hy : y.val = c⁻¹*x.val*c) :
    ψ x * ψ y = normPower ℓ N K x.val := by
  obtain ⟨t,ht⟩ := A.onto x
  apply incUnits_injective
  have hv : (1:ℤ) - N = -(n : ℤ) := by omega
  change incUnits ℓ _ = incUnits ℓ ((epsilon K ℓ x.val) ^ ((1:ℤ)-N))
  rw [map_mul,h _ _ ht,h _ _ (A.natural _ _ ht _ hy),
    SplitCoordinates.adic_pair _ W ha,← P.cyclotomic _ _ ht,hv,zpow_neg,zpow_natCast,
    map_inv,map_pow,inv_pow]

theorem Realizes.local_value (h : P.Realizes W ψ) (hc : NoConductor A W B)
    (hv : Primes.below v ∉ B) (hl : Above l v)
    (x : H) (hx : InertiaAt l x.val) (s : L →ₐ[ℚ] ℂ)
    (hs : ∀ u ∈ A.localUnits l, ∀ τ, τ ≠ s → P.value τ u = 1) :
    ψ x = (epsilon K ℓ x.val)⁻¹ ^ a s := by
  obtain ⟨u,hu,ht⟩ := A.inertia _ _ hl x hx
  have hm : incUnits ℓ (epsilon K ℓ x.val) = P.value s u := by
    rw [P.cyclotomic _ _ ht,A.unitModulus _ _ hl _ hu,map_one,one_mul]
    exact Finset.prod_eq_single_of_mem s (Finset.mem_univ _) fun τ _ ↦ hs u hu τ
  have hw : P.toSplitCoordinates.weight a u = P.value s u ^ a s := by
    rw [SplitCoordinates.weight_value]
    exact Finset.prod_eq_single_of_mem s (Finset.mem_univ _) fun τ _ ht ↦ by
      rw [hs u hu τ ht,one_pow]
  apply incUnits_injective
  rw [h u x ht,SplitCoordinates.adic_value,hc _ hv _ hl _ hu,map_one,hw,map_pow,
    map_inv,hm,one_div,inv_pow]

theorem Realizes.local_labels (h : P.Realizes W ψ) (hc : NoConductor A W B)
    (hb : ℓ ∉ B) (hv : Primes.below v = ℓ) (hl : Above l v) :
    ∃ j : AlgebraicClosure K →+* ℂ, ∀ (g : GK K) (x : H), InertiaAt l x.val →
      ∀ y : H, y.val = g⁻¹ * x.val * g →
        ψ y = (epsilon K ℓ x.val)⁻¹ ^ a (above_embedding V j g) := by
  obtain ⟨j,hj⟩ := P.support _ hv _ hl
  refine ⟨j,fun g x hx y hy ↦ ?_⟩
  have hi : InertiaAt (l.comap (ringAt g)) y.val := by
    rw [hy]
    exact move_inertia (s := g) (fun _ ↦ Iff.rfl) hx
  have he : epsilon K ℓ y.val = epsilon K ℓ x.val := by
    rw [hy,map_mul,map_mul,map_inv,mul_comm _ (epsilon K ℓ g),← mul_assoc,
      mul_inv_cancel,one_mul]
  rw [h.local_value hc (hv.symm ▸ hb) (moved_above hl g) y hi _ (hj g),he]

end SplitReciprocity

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CMOrientation
section




/-! # One choice of CM type and its signed exponents -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open scoped QuadraticData
open Dwork.Hecke.RelativeIdeles


namespace CMOrientation

theorem paired (h : RealPart F J) (τ : L →ₐ[ℚ] ℂ) (x : L) :
    conjugates J ℂ τ x = starRingEnd ℂ (τ x) :=
  h.conjugate τ.toRingHom x

theorem twice (h : RealPart F J) (τ : L →ₐ[ℚ] ℂ) :
    conjugates J ℂ (conjugates J ℂ τ) = τ := by
  ext x
  rw [paired h, paired h]
  exact star_star _

theorem distinct (h : RealPart F J) (τ : L →ₐ[ℚ] ℂ) :
    conjugates J ℂ τ ≠ τ := by
  obtain ⟨x,hx⟩ := h.imaginary τ.toRingHom
  exact fun e ↦ hx ((paired h τ x).symm.trans (DFunLike.congr_fun e x))

def Orientation (J : L ≃ₐ[ℚ] L) (a : (L →ₐ[ℚ] ℂ) → ℕ) :=
  ∀ τ, a τ + a (conjugates J ℂ τ) = 1

theorem exists_type (h : RealPart F J) : ∃ a, Orientation J a := by
  let i := Fintype.equivFin (L →ₐ[ℚ] ℂ)
  refine ⟨fun τ ↦ if i τ < i (conjugates J ℂ τ) then 1 else 0,fun τ ↦ ?_⟩
  dsimp only
  rw [twice h]
  rcases lt_or_gt_of_ne (i.injective.ne (distinct h τ)) with hl | hl
  · rw [if_neg (not_lt.mpr (le_of_lt hl)), if_pos hl]
  rw [if_pos hl, if_neg (not_lt.mpr (le_of_lt hl))]

def sign (J : L ≃ₐ[ℚ] L) (a : (L →ₐ[ℚ] ℂ) → ℕ) (τ : L →ₐ[ℚ] ℂ) : ℤ :=
  (a τ : ℤ) - a (conjugates J ℂ τ)

theorem unit_sign (ha : Orientation J a) (τ : L →ₐ[ℚ] ℂ) :
    sign J a τ = 1 ∨ sign J a τ = -1 := by
  unfold sign
  have := ha τ
  omega

theorem opposite (h : RealPart F J) (a : (L →ₐ[ℚ] ℂ) → ℕ) (τ : L →ₐ[ℚ] ℂ) :
    sign J a (conjugates J ℂ τ) = -sign J a τ := by
  rw [sign, sign, twice h, neg_sub]

end CMOrientation

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.PhaseOfMonomial
section


/-! # Angular factors and their squares on principal ideles -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open scoped QuadraticData
open Dwork.Hecke.RelativeIdeles


namespace CMOrientation

def phase (a : (L →ₐ[ℚ] ℂ) → ℕ) := angular.comp (infinityValue a)

theorem rational_phase (r : ℚˣ) : angular (rationalUnits ℂ r) = rationalUnits ℂ (normSign r) := by
  apply Units.ext
  rw [show ∀ z, angular z = z / radius z from fun _ ↦ rfl,Units.val_div_eq_div_val]
  change algebraMap ℚ ℂ r.val / (‖algebraMap ℚ ℂ r.val‖ : ℂ) = algebraMap ℚ ℂ (normSign r).val
  simp only [eq_ratCast, Complex.norm_ratCast, normSign]
  have h0 : (r.val:ℂ) ≠ 0 := by exact_mod_cast r.ne_zero
  split
  next h =>
    rw [abs_of_neg (show (r.val:ℝ)<0 by exact_mod_cast h),
      Complex.ofReal_neg,Complex.ofReal_ratCast,div_neg,div_self h0]
    simp
  next h =>
    rw [abs_of_nonneg (show 0 ≤ (r.val:ℝ) by exact_mod_cast le_of_not_gt h),
      Complex.ofReal_ratCast,div_self h0]
    simp

theorem angular_squared (z : ℂˣ) :
    ((angular z)^2).val = z.val / (starRingEnd ℂ z.val) := by
  change ((z / radius z)^2).val = _
  rw [Units.val_pow_eq_pow_val,Units.val_div_eq_div_val,div_pow]
  change z.val ^ 2 / (‖z.val‖:ℂ)^2 = _
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    sq, mul_div_mul_left _ _ z.ne_zero]

theorem phase_square (h : RealPart F J) (a : (L →ₐ[ℚ] ℂ) → ℕ) (x : Lˣ) :
    phase a x ^ 2 = monomial (sign J a) x := by
  apply Units.ext
  rw [phase, MonoidHom.comp_apply, angular_squared, infinityValue,monomial_eval,
    monomial_eval, map_prod]
  have hc : (∏ τ, starRingEnd ℂ (τ x.val ^ (a τ : ℤ))) =
      ∏ τ, τ x.val ^ (a (conjugates J ℂ τ) : ℤ) := by
    rw [← Equiv.prod_comp (conjugates J ℂ)
      (fun τ ↦ starRingEnd ℂ (τ x.val ^ (a τ : ℤ)))]
    apply Finset.prod_congr rfl
    intro τ _
    rw [map_zpow₀, ← paired h, twice h]
  rw [hc, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro τ _
  rw [sign, zpow_sub₀ ((map_ne_zero _).mpr x.ne_zero)]

end CMOrientation

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.DiagonalInCMIdeles
section



/-! # The finite diagonal and the prescribed character on the real subfield -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open scoped QuadraticData
open Dwork.Hecke.RelativeIdeles


namespace CMOrientation

theorem principal_inj (L : Type u) [Field L] [NumberField L] :
    Function.Injective (diagonal L) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨v,_⟩ := RationalSet.exists_place L 2
  let w : HeightOneSpectrum (𝓞 L) := ⟨v.val,v.prop.1,v.prop.2⟩
  haveI : Nontrivial (FiniteAdeleRing (𝓞 L) L) := by
    refine ⟨0,1,fun h ↦ ?_⟩
    exact (zero_ne_one : (0 : w.adicCompletion L) ≠ 1)
      (congrArg (fun z : FiniteAdeleRing (𝓞 L) L ↦ z w) h)
  exact Units.map_injective (algebraMap L (FiniteAdeleRing (𝓞 L) L)).injective

def omegaCM (D : QuadraticData F J) := (rationalUnits ℂ).comp D.delta

theorem squares (D : QuadraticData F J) (hi : Function.Injective D.base)
    (y : Ideles F) : omegaCM D y ^ 2 = 1 := by
  obtain ⟨b,hb,hd,-⟩ := D.norms (D.base y)
  rw [D.fixed,← map_mul] at hb
  rw [omegaCM,MonoidHom.comp_apply,sq,← map_mul,← map_mul,← hi hb,hd,map_one]

theorem downstairs (h : RealPart F J) (ha : Orientation J a) (D : QuadraticData F J)
    (x : Lˣ) (hx : x = Dwork.Hecke.conjugate J x) :
    ∃ y, D.base y = diagonal L x ∧ omegaCM D y = (phase a x)⁻¹ := by
  obtain ⟨y,rfl⟩ := h.descent hx
  refine ⟨diagonal F y,D.embedded y,?_⟩
  rw [phase, omegaCM,MonoidHom.comp_apply,MonoidHom.comp_apply,D.quadratic,
    h.real_value ha, pow_one, rational_phase, ← map_inv]
  congr 1
  unfold normSign
  split <;> simp

end CMOrientation

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.CMRelativeIdeles
section


/-! # Relative characters at an auxiliary prime on the actual finite ideles -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open scoped QuadraticData
open Dwork.Hecke.RelativeIdeles


namespace CMOrientation

variable (D : QuadraticData F J)

def congruence (q : ℕ) := if q.Prime then D.ray q else ⊥

theorem congruence_le (q : ℕ) : congruence D q ≤ D.ray q := by
  unfold congruence
  split
  · exact le_rfl
  · exact bot_le

theorem invariant (q : ℕ) (u : Ideles L) (hu : u ∈ congruence D q) :
    D.action u ∈ congruence D q := by
  by_cases hp : q.Prime
  · rw [congruence,if_pos hp] at hu ⊢
    exact D.stable q u hu
  rw [congruence,if_neg hp, Subgroup.mem_bot] at hu ⊢
  rw [hu, map_one]

theorem divisibility (q : ℕ) (x : Lˣ) (hx : diagonal L x ∈ congruence D q) :
    ∃ u : (𝓞 L)ˣ, asUnit L u = x ∧ (q : 𝓞 L) ∣ u.val - 1 := by
  unfold congruence at hx
  split at hx
  next hp => exact D.integral q hp x hx
  rw [Subgroup.mem_bot, ← (diagonal L).map_one] at hx
  rw [principal_inj L hx]
  exact ⟨1, map_one _,by simp⟩

def relative (h : RealPart F J) (ha : Orientation J a) :
    RelativeIdeles (Ideles L) J (omegaCM D) (phase a) where
  principal := diagonal L
  base := D.base
  σ := D.action
  equiv := D.equiv
  fixed := D.fixed
  real := downstairs h ha D
  norms := fun t ↦ by
    obtain ⟨b,hb,hd,-⟩ := D.norms t
    exact ⟨b,hb,by rw [omegaCM,MonoidHom.comp_apply,hd,map_one]⟩
  units := congruence D
  stable := invariant D
  integral := divisibility D
  unramified := fun q y hy ↦ by
    rw [omegaCM, MonoidHom.comp_apply,(D.conductor q y (congruence_le D q hy)).1,map_one]

end CMOrientation

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.AngularCMData
section


/-! # One CM field for the angular character and the automorphic factors -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes
namespace SinglePlace.Induction

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {n : ℕ} {a : (L →ₐ[ℚ] ℂ) → ℕ}

open scoped NumberField
open IsDedekindDomain
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 3000000

open scoped QuadraticData
open Dwork.Hecke.RelativeIdeles


namespace CMOrientation

structure Coordinates (F L : Type u) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] where
  c : L ≃ₐ[ℚ] L
  real : RealPart F c
  fieldData : QuadraticData F c
  injective : Function.Injective fieldData.base
  U : Place F → Subgroup (Ideles L)
  away : ∀ q, Nat.Prime q → ∀ v, Primes.below v ≠ q → U v ≤ fieldData.ray q

namespace Coordinates

variable (C : Coordinates F L)

theorem quadratic (y : Ideles F) : ‖(omegaCM C.fieldData y).val‖ = 1 := by
  have h := congrArg Units.val (squares C.fieldData C.injective y)
  rw [Units.val_pow_eq_pow_val,Units.val_one] at h
  rcases sq_eq_one_iff.mp h with he|he <;> simp [he]

def model (ha : Orientation C.c a) : AngularData F where
  K := L
  c := C.c
  cm := C.real.conjugate
  I := Ideles L
  J := Ideles F
  tg := top_ideles L
  ω := omegaCM C.fieldData
  ζ := phase a
  quadratic := C.quadratic
  phase := fun _ ↦ argument_norm _
  relative := relative C.fieldData C.real ha
  U := C.U
  atPlaces := by
    constructor
    · intro q hp
      change IsOpen (congruence C.fieldData q : Set (Ideles L))
      rw [congruence, if_pos hp]
      exact C.fieldData.opened q
    · intro q hp v hv
      change C.U v ≤ congruence C.fieldData q
      rw [congruence, if_pos hp]
      exact C.away q hp v hv

theorem principal_square (ha : Orientation C.c a) {q : ℕ} (f : (C.model ha).Choice q)
    (x : Lˣ) : (f.f (diagonal L x))^2 = (monomial (sign C.c a) x)⁻¹ := by
  have ht : f.f (diagonal L x) = (phase a x)⁻¹ := f.infinity x
  rw [ht,inv_pow,phase_square C.real]

end Coordinates

end CMOrientation

end SinglePlace.Induction
end BUFM.PositiveBG

end
end
