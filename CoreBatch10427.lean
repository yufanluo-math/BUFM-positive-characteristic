import CoreBatch10422
import CoreBatch00751
import CoreBatch10412
import CoreBatch10405
import CoreBatch10004
import CoreBatch10310
import BUFM.QuadraticSign
import CoreBatch10406


-- Positive.OrderOfRelativeNorm
section


/-! # The single-place valuation of an idelic norm from its positive rational content -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open Dwork.Hecke IdeleBase
variable {F : Type u} [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {b : 𝓞 F} {z : 𝓞 L}
    {u₀ : Place F} {ℓ : ℕ}

theorem slot_content (v : Place L) (x : (panel v).Fˣ) :
    content L (slot v x) = CMNorm.q v ^ (panelVal v).order x := by
  change (∏ᶠ w, CMNorm.weight (slot v x) w) = _
  rw [finprod_eq_single _ v,CMNorm.weight,at_slot]
  intro w hw
  have he : values (slot v x) w = 0 := (ord_zero w _).mpr ⟨1,slot_off v w hw x⟩
  rw [CMNorm.weight,he,zpow_zero]

omit [Algebra F L] in
theorem read_degree (v : Place L) (w : Place F) {n : ℕ}
    (hn : Primes.norm v = Primes.norm w ^ n) {m : ℤ}
    (he : CMNorm.q w ^ m = CMNorm.q v) : m = n := by
  have hp : 1 < (CMNorm.q w).val := by
    change 1 < (Primes.norm w : ℚ)
    exact_mod_cast Completions.positive_norm w
  apply (zpow_right_strictMono₀ hp).injective
  change (CMNorm.q w).val^m = (CMNorm.q w).val^(n:ℤ)
  rw [← Units.val_zpow_eq_zpow_val,he,zpow_natCast]
  change (Primes.norm v : ℚ) = (Primes.norm w : ℚ)^n
  rw [hn,Nat.cast_pow]

theorem norm_degree (X : Symbol W L) (h : RealPart F J) (v : Place L) {n : ℕ}
    (hn : Primes.norm v = Primes.norm (Reduction.below F v) ^ n)
    {x : (panel v).Fˣ} (hx : (panelVal v).order x = 1) :
    ∃ y : (panel (Reduction.below F v)).Fˣ, relNorm h (slot v x) = slot (Reduction.below F v) y ∧
      (panelVal (Reduction.below F v)).order y = n := by
  obtain ⟨y,he⟩ := norm_at_one h v x
  refine ⟨y,he,read_degree v _ hn ?_⟩
  have ht := relative_content (X.imaginary h.imaginary).toGlobalSymbol h (slot v x)
  rwa [he,slot_content,slot_content,hx,zpow_one] at ht

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.SignOnFourthRoots
section


/-! # The sign at infinity detected on a fourth root of unity -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

namespace Radical
variable (r : Radical (-1:L))

theorem fourth : r.root^(2^2 : ℕ) = 1 := by
  change r.root^(2*2:ℕ) = 1
  rw [pow_mul,r.square,map_neg,map_one,neg_sq,one_pow]

theorem minus_one (X : Symbol W L) (D : Chebotarev L) (x : Lˣ) :
    r.symbol X (diagonal L x) = normSign (signedNorm L x) := by
  obtain ⟨g,hg⟩ := lifts X (diagonal L x)
  rw [r.image _ _ _ hg]
  apply r.detect
  let f := MulSemiringAction.toRingAut (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
    (AlgebraicClosure L) g
  have e : r.applied g = r.root ^ (PadicInt.toZModPow 2 (epsilon L 2 g).val).val :=
    CyclotomicCharacter.spec 2 f r.root (n:=2) r.fourth
  haveI : Fact (1 < 2^2 : Prop) := ⟨by decide⟩
  rw [e,dyadic_principal X D x g hg,normSign]
  split
  · rw [map_neg,map_one,ZMod.val_neg_of_ne_zero,ZMod.val_one]
    change r.root^3 = _
    rw [pow_succ,r.square,map_neg,map_one,Units.val_neg,Units.val_one,Rat.cast_neg,Rat.cast_one]
  · rw [map_one,ZMod.val_one,pow_one,Units.val_one,Rat.cast_one,one_mul]

end Radical

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.SquareRootInResidueExtension
section



/-! # A square root in the upper residue field and parity of the residue degree -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open Dwork.Hecke IdeleBase
variable {F : Type u} [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {b : 𝓞 F} {z : 𝓞 L}
    {u₀ : Place F} {ℓ : ℕ}

theorem odd_descent {k E : Type u} [Field k] [Field E] [Algebra k E]
    {a : k} {u : E} (hs : u^2 = algebraMap k E a)
    (ho : Odd (finrank k E)) : ∃ y : k, y^2 = a := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨m,hm⟩ := ho
  have he : (Algebra.norm k u)^2 = a ^ (2*m+1) := by
    rw [← map_pow,hs,Algebra.norm_algebraMap,hm]
  refine ⟨Algebra.norm k u / a^m,?_⟩
  rw [div_pow,he,pow_succ,mul_comm 2 m,pow_mul,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ ha)),
    mul_comm]

theorem degree_or_square (v : Place L) (he : z^2 = algebraMap (𝓞 F) (𝓞 L) b) :
    ∃ n : ℕ, Primes.norm v = Primes.norm (Reduction.below F v) ^ n ∧
      (Even n ∨ ∃ y : residueAt (Reduction.below F v),
        y^2 = Ideal.Quotient.mk (Reduction.below F v).val b) := by
  let w := Reduction.below F v
  haveI := res_max v
  haveI := res_max w
  letI := Ideal.Quotient.field v.val
  letI := Ideal.Quotient.field w.val
  letI : Algebra (residueAt w) (residueAt v) :=
    Ideal.Quotient.algebraQuotientOfLEComap (R := 𝓞 F) (A := 𝓞 L) (p:=w.val) (P:=v.val) le_rfl
  haveI := res_finite v
  let n := finrank (residueAt w) (residueAt v)
  refine ⟨n,Module.natCard_eq_pow_finrank (K:=residueAt w),?_⟩
  rcases Nat.even_or_odd n with h|h
  · exact .inl h
  right
  apply odd_descent (u:=Ideal.Quotient.mk v.val z) _ h
  rw [← map_pow]
  exact congrArg (Ideal.Quotient.mk v.val) he

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.RelativeNormAtGoodPrimes
section




/-! # Triviality on norms of uniformizers by residue degree and splitting -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open Dwork.Hecke IdeleBase
variable {F : Type u} [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {b : 𝓞 F} {z : 𝓞 L}
    {u₀ : Place F} {ℓ : ℕ}

namespace Radical
variable (r : Radical (b:F)) (X : Symbol W F) (Y : Symbol W L)

theorem one_of_degree (hq : ℓ ≠ 0) (hf : rayBase F ℓ ≤ (r.symbol X).ker)
    (v : Place F) (hv : v ∉ atPrime F ℓ) (h₂ : (2 : 𝓞 F) ∉ v.val) (hb : b ∉ v.val)
    (x : (panel v).Fˣ) {n : ℕ} (hx : (panelVal v).order x = n)
    (hd : Even n ∨ ∃ y : residueAt v, y^2 = Ideal.Quotient.mk v.val b) :
    r.symbol X (slot v x) = 1 := by
  have ht := CMOrientation.Slots.uniform_zpow v (n:ℤ)
  refine (slot_compare hq hf hv x _ (hx.trans ht.symm)).trans ?_
  rw [map_zpow,map_zpow,zpow_natCast]
  rcases hd with ⟨m,hm⟩|hs
  · rw [hm,← two_mul,pow_mul,r.square_one,one_pow]
  rw [r.split_slot X hq hf hv h₂ hb hs,one_pow]

theorem one_of_root (Y : Symbol W L) (h : RealPart F J) (he : z^2 = algebraMap (𝓞 F) (𝓞 L) b)
    (hq : ℓ ≠ 0) (hf : rayBase F ℓ ≤ (r.symbol X).ker)
    (v : Place L) (hv : Reduction.below F v ∉ atPrime F ℓ)
    (h₂ : (2 : 𝓞 F) ∉ (Reduction.below F v).val) (hb : b ∉ (Reduction.below F v).val)
    (x : (panel v).Fˣ) (hx : (panelVal v).order x = 1) :
    r.symbol X (relNorm h (slot v x)) = 1 := by
  obtain ⟨n,hn,hs⟩ := degree_or_square v he
  obtain ⟨y,hy,ho⟩ := norm_degree Y h v hn hx
  rw [hy]
  exact r.one_of_degree X hq hf _ hv h₂ hb y ho hs

end Radical

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.TotallyPositiveRadical
section




/-! # Total positivity of the radicand forces triviality on all principal ideles -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open RationalModulus Dwork.Hecke
variable {q : ℕ} {b : 𝓞 L} {φ : Ideles L →* ℚˣ}

namespace Radical
variable (r : Radical (b:L))

theorem positive_principal (X : Symbol W L) (hb : ∀ τ : L →+* ℝ, 0 < τ (b:L))
    (x : Lˣ) : r.symbol X (diagonal L x) = 1 := by
  by_cases hr : Nonempty (L →+* ℝ)
  · obtain ⟨q,hq,h⟩ := RationalModulus.small ((r.smooth X).isOpen_fiber 1)
      (show r.symbol X 1 = 1 from map_one _)
    have hu : rayBase L q ≤ (r.symbol X).ker := h
    obtain ⟨u,t,hs⟩ := signs_of_fraction hq hb x
    let y := testElement (q : 𝓞 L) b u t
    have hy : y ≠ 0 := by
      obtain ⟨τ⟩ := hr
      have h' : 0 < τ (y:L) / τ x.val := hs τ
      intro h₀
      rw [h₀] at h'
      change 0 < τ 0 / τ x.val at h'
      rw [map_zero,zero_div] at h'
      exact lt_irrefl _ h'
    have he : r.symbol X (diagonal L (asUnit hy)) = r.symbol X (diagonal L x) := by
      apply r.same_sign
      intro τ
      rw [Units.val_div_eq_div_val,map_div₀]
      exact hs τ
    rw [← he]
    apply factor_value hq hu hy (congruent _ _ _ _)
    intro v hv
    obtain ⟨hv',h₂,hb',he'⟩ := split_test v hv
    exact r.split_slot X hq hu hv' h₂ hb' he'
  exact r.narrow_one X _ ⟨x,fun τ ↦ (hr ⟨τ⟩).elim,rfl⟩

end Radical

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.SignOfNegativeRadical
section



/-! # The principal formula for a totally negative integral radicand -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open RationalModulus Dwork.Hecke
variable {q : ℕ} {b : 𝓞 L} {φ : Ideles L →* ℚˣ}

namespace Radical
variable (r : Radical (b:L)) (i : Radical (-1:L))

def opposite : Radical ((-b : 𝓞 L):L) where
  root := r.root * i.root
  square := by
    change (r.root*i.root)^2 = algebraMap L _ (-(b:L))
    rw [mul_pow,r.square,i.square,map_neg,map_one,mul_neg,mul_one,map_neg]
  nz := mul_ne_zero r.nz i.nz

theorem opposite_value (g : GK L) :
    (r.opposite i).character g = r.character g * i.character g := by
  apply (r.opposite i).detect
  change (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from g) (r.root*i.root) = _
  rw [map_mul]
  change r.applied g * i.applied g =
    ((↑(r.sign g * i.sign g).val : AlgebraicClosure L)) * (r.root * i.root)
  rw [r.formula,i.formula,Units.val_mul,Rat.cast_mul]
  ring

theorem negative_principal (X : Symbol W L) (D : Chebotarev L)
    (hb : ∀ τ : L →+* ℝ, τ (b:L) < 0) (x : Lˣ) :
    r.symbol X (diagonal L x) = normSign (signedNorm L x) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L (AlgebraicClosure L) (-1))
    (n:=2) (by decide)
  have h₀ : z ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0),map_neg,map_one] at hz
    exact (neg_ne_zero.mpr one_ne_zero) hz.symm
  let i : Radical (-1:L) := ⟨z,hz,h₀⟩
  have hp (τ : L →+* ℝ) : 0 < τ ((-b : 𝓞 L):L) := by
    change 0 < τ (-(b:L))
    rw [map_neg,neg_pos]
    exact hb τ
  have he := (r.opposite i).positive_principal X hp x
  obtain ⟨g,hg⟩ := lifts X (diagonal L x)
  rw [← i.minus_one X D x]
  apply mul_right_cancel (b:=i.symbol X (diagonal L x))
  rw [← sq,i.square_one]
  rwa [(r.opposite i).image X _ _ hg,r.opposite_value,← r.image X _ _ hg,← i.image X _ _ hg] at he

end Radical

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.IdeleCharacterByLocalValues
section



/-! # Testing a finite idele character on elements of order one off a finite set -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open Dwork.Hecke IdeleBase
variable {F : Type u} [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {b : 𝓞 F} {z : 𝓞 L}
    {u₀ : Place F} {ℓ : ℕ}

theorem one_by_primes (X : Symbol W L) (D : Chebotarev L) {T : Set (Place L)} (ht : T.Finite)
    (f : Ideles L →* ℚˣ) (hf : IsLocallyConstant f) (hd : ∀ x : Lˣ, f (diagonal L x) = 1)
    (hs : ∀ v : Place L, v ∉ T → ∀ y : (panel v).Fˣ,
      (panelVal v).order y = 1 → f (slot v y) = 1) (t : Ideles L) :
    f t = 1 := by
  obtain ⟨φ,hφ,he⟩ := X.pull _ hf.continuous (by rintro _ ⟨x,_,rfl⟩; exact hd x)
  have ht' : ⇑φ = fun _ ↦ (1:ℚˣ) := by
    apply Continuous.ext_on (D.dense_outside ht) hφ continuous_const
    rintro _ ⟨p,hp,rfl⟩
    refine (he _ _ (X.local_map p (LocalWeil.frob p)⁻¹)).trans (hs _ hp _ ?_)
    rw [map_inv,(panelVal p.v).inverse,(W.atFrob p).valuation,neg_neg]
  obtain ⟨g,hg⟩ := Radical.lifts X t
  exact (he t g hg).symm.trans (congrFun ht' g)

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ArtinCharacterOfRelativeNorms
section





/-! # The quadratic Artin character of a totally negative radicand annihilates the relative norm -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open Dwork.Hecke IdeleBase
variable {F : Type u} [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {b : 𝓞 F} {z : 𝓞 L}
    {u₀ : Place F} {ℓ : ℕ}

namespace Radical
variable (r : Radical (b:F)) (X : Symbol W F) (Y : Symbol W L)

include r in
omit [NumberField F] in
theorem nonzero_integer : b ≠ 0 := by
  apply RingOfIntegers.coe_ne_zero_iff.mp
  apply (map_ne_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mp
  rw [← r.square]
  exact pow_ne_zero 2 r.nz

include Y in
theorem norms (D : Chebotarev F) (D' : Chebotarev L)
    (h : RealPart F J) (he : z^2 = algebraMap (𝓞 F) (𝓞 L) b)
    (hb : ∀ τ : F →+* ℝ, τ (b:F) < 0) (t : Ideles L) :
    r.symbol X (relNorm h t) = 1 := by
  obtain ⟨q,hq,hk⟩ := RationalModulus.small ((r.smooth X).isOpen_fiber 1)
    (show r.symbol X 1 = 1 from map_one _)
  have h₂ := PlaceRing.finite_support (K:=F) (show (2:𝓞 F) ≠ 0 from by norm_num)
  have hf := above_finite (L:=L) ((finite_modulus hq F).union (h₂.union
    (PlaceRing.finite_support r.nonzero_integer)))
  have hs : IsLocallyConstant ((r.symbol X).comp (relNorm h)) :=
    (r.smooth X).comp_continuous (continuous_relative h)
  apply one_by_primes Y D' hf _ hs _ _ t
  · intro x
    obtain ⟨y,hy,hn⟩ := principal_relative h x
    have hpos : 0 ≤ (signedNorm L x).val := norm_nonnegative J h.conjugate h.imaginary x.val
    rw [MonoidHom.comp_apply,hy,r.negative_principal X D hb,hn,normSign,
      if_neg (not_lt.mpr hpos)]
  intro v hv y hy
  exact r.one_of_root X Y h he hq hk v (fun hu ↦ hv (.inl hu))
    (fun h₂ ↦ hv (.inr (.inl h₂))) (fun hh ↦ hv (.inr (.inr hh))) y hy

end Radical

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.RadicandOfCMField
section



/-! # A totally negative integral radicand for the specified CM extension -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open Dwork.Hecke IdeleBase
variable {F : Type u} [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {b : 𝓞 F} {z : 𝓞 L}
    {u₀ : Place F} {ℓ : ℕ}

theorem imaginary_element (h : RealPart F J) : ∃ u : Lˣ, J u.val = -u.val := by
  let j := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨x,hx⟩ := h.imaginary j
  have hn : x - J x ≠ 0 := sub_ne_zero.mpr fun he ↦ hx
    ((h.conjugate j x).symm.trans (congrArg j he.symm))
  have hi : J (J x) = x := j.injective (by
    rw [h.conjugate,h.conjugate]
    exact star_star _)
  refine ⟨Units.mk0 _ hn,?_⟩
  change J (x - J x) = -(x - J x)
  rw [map_sub,hi,neg_sub]

theorem sign_square (h : RealPart F J) {u : L} (hu : u ≠ 0) (hi : J u = -u)
    {a : F} (ha : algebraMap F L a = u^2) (τ : F →+* ℝ) : τ a < 0 := by
  let j := ComplexEmbedding.lift L (Complex.ofRealHom.comp τ)
  have hn := Complex.normSq_pos.mpr ((map_ne_zero_iff _ j.injective).mpr hu)
  have he : j (algebraMap F L a) = (τ a : ℂ) :=
    ComplexEmbedding.lift_algebraMap_apply (Complex.ofRealHom.comp τ) a
  have hh : -τ a = Complex.normSq (j u) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_neg,← he,ha,map_pow,← Complex.mul_conj,← h.conjugate,hi,map_neg,mul_neg,sq]
  exact neg_pos.mp (hh.symm ▸ hn)

theorem integral_radicand (h : RealPart F J) :
    ∃ (b : 𝓞 F) (z : 𝓞 L), z^2 = algebraMap (𝓞 F) (𝓞 L) b ∧
      ∀ τ : F →+* ℝ, τ (b:F) < 0 := by
  obtain ⟨u,hu⟩ := imaginary_element h
  have hi : u^2 = Dwork.Hecke.conjugate J (u^2) := by
    apply Units.ext
    change (u^2).val = J (u^2).val
    rw [Units.val_pow_eq_pow_val,map_pow,hu,neg_sq]
  obtain ⟨a,ha⟩ := h.descent hi
  have he : algebraMap F L a.val = u.val^2 :=
    (congrArg Units.val ha).trans (Units.val_pow_eq_pow_val _ _)
  obtain ⟨c,d,hc,hd,hcd⟩ := as_fraction a
  let b := c*d
  have e : (b:F) = a.val * (d:F)^2 := by
    rw [hcd,Units.val_div_eq_div_val]
    change (c:F)*(d:F) = (c:F)/(d:F) * (d:F)^2
    have hn := RingOfIntegers.coe_ne_zero_iff.mpr hd
    field_simp
    ring
  let z := u.val * algebraMap F L (d:F)
  have hz : z^2 = algebraMap F L (b:F) := by rw [e,map_mul,map_pow,he,mul_pow]
  have ht : IsIntegral ℤ z := by
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [hz]
    exact (algebraMap (𝓞 F) (𝓞 L) b).property
  refine ⟨b,⟨z,ht⟩,Subtype.ext hz,fun τ ↦ ?_⟩
  rw [e,map_mul,map_pow]
  exact mul_neg_of_neg_of_pos (sign_square h u.ne_zero hu he τ)
    (sq_pos_of_ne_zero ((map_ne_zero_iff _ τ.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hd)))

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CMCharacterFromGlobalArtin
section



/-! # Quadratic reciprocity for every CM pair from the common finite idele Artin maps -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open Dwork.Hecke IdeleBase
variable {F : Type u} [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {b : 𝓞 F} {z : 𝓞 L}
    {u₀ : Place F} {ℓ : ℕ}

theorem reciprocity (G : System W)
    (D : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) :
    CMNorm.QuadraticReciprocity.{u} := by
  intro F L _ _ _ _ _ J h
  obtain ⟨b,z,he,hb⟩ := integral_radicand h
  by_cases hn : (b:F) = 0
  · let φ := (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom
    have hr : ComplexEmbedding.IsReal φ := by
      ext x
      exact h.real φ x
    have hh := hb hr.embedding
    rw [hn,map_zero] at hh
    exact (lt_irrefl _ hh).elim
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap F (AlgebraicClosure F) (b:F)) (n:=2) (by decide)
  have hz : a ≠ 0 := by
    intro hx
    apply (map_ne_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr hn
    rw [← ha,hx,zero_pow (by decide : 2 ≠ 0)]
  let r : Radical (b:F) := ⟨a,ha,hz⟩
  exact ⟨_,r.smooth (G.symbol F),r.negative_principal (G.symbol F) (D F) hb,
    r.norms (G.symbol F) (G.symbol L) (D F) (D L) h he hb⟩

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.TheStabilizerOfAGeneratorInAQuadraticExtension
section



/-! # The stabilizer of an element outside the base field in a quadratic extension -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open Dwork.Hecke IdeleBase
variable {F : Type u} [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {b : 𝓞 F} {z : 𝓞 L}
    {u₀ : Place F} {ℓ : ℕ}


theorem generator (Q : FieldView F L) (h : finrank F L = 2)
    {y : L} (hy : y ∉ Set.range (algebraMap F L)) (g : GK F) :
    actOn g (Q.subfield y) = Q.subfield y ↔ g ∈ Q.emb.range := by
  rw [Q.mem_range]
  refine ⟨fun he ↦ ?_,fun he ↦ he y⟩
  let S : Subalgebra F L :=
    AlgHom.equalizer ((actOn g).toAlgHom.comp Q.subfield) Q.subfield
  have ht : S.toSubmodule = ⊤ := by
    by_contra hn
    have hl := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
    rw [finrank_top,h] at hl
    change finrank F S < 2 at hl
    have hp : 0 < finrank F S := finrank_pos
    have hb : S = ⊥ := Subalgebra.eq_bot_of_finrank_one (by omega)
    have hs : y ∈ S := he
    rw [hb,Algebra.mem_bot] at hs
    exact hy hs
  intro u
  change u ∈ S.toSubmodule
  rw [ht]
  exact Submodule.mem_top

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ATotallyNegativeRadicandAndItsChosenRootInTheCMField
section


/-! # The square root used by the idele character lies in the specified CM extension -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open Dwork.Hecke IdeleBase
variable {F : Type u} [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {b : 𝓞 F} {z : 𝓞 L}
    {u₀ : Place F} {ℓ : ℕ}


variable (Q : FieldView F L)

omit [NumberField L] [NumberField F] in
theorem root_equation (he : z^2 = algebraMap (𝓞 F) (𝓞 L) b) :
    (z:L)^2 = algebraMap F L (b:F) := by
  have hh := congrArg (fun t : 𝓞 L ↦ (t:L)) he
  exact hh

omit [NumberField L] [NumberField F] in
theorem nontrivial (he : z^2 = algebraMap (𝓞 F) (𝓞 L) b)
    (τ : F →+* ℝ) (hn : τ (b:F) < 0) :
    (z:L) ∉ Set.range (algebraMap F L) := by
  rintro ⟨a,ha⟩
  have ha' : a ^ 2 = (b:F) := (algebraMap F L).injective
    ((map_pow (algebraMap F L) a 2).trans (by rw [ha,root_equation he]))
  have : 0 ≤ τ (b:F) := by rw [← ha',map_pow]; exact sq_nonneg _
  exact not_le_of_gt hn this

def generatorRoot (he : z^2 = algebraMap (𝓞 F) (𝓞 L) b)
    (hy : (z:L) ∉ Set.range (algebraMap F L)) : Radical (b:F) where
  root := Q.subfield (z:L)
  square := by rw [← map_pow,root_equation he,AlgHom.commutes]
  nz := (map_ne_zero_iff _ Q.subfield.injective).mpr (fun h ↦ hy ⟨0,(map_zero _).trans h.symm⟩)

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.TheArtinCharacterOfTheCMExtensionInTheChosenClosure
section


/-! # The quadratic Galois character from the radical is the character of the given field view -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open Dwork.Hecke IdeleBase
variable {F : Type u} [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {b : 𝓞 F} {z : 𝓞 L}
    {u₀ : Place F} {ℓ : ℕ}


variable (Q : FieldView F L) (h : finrank F L = 2)
  (he : z^2 = algebraMap (𝓞 F) (𝓞 L) b) (hy : (z:L) ∉ Set.range (algebraMap F L))

theorem root_character (g : GK F) :
    (generatorRoot Q he hy).character g =
    Units.map (Int.castRingHom ℚ).toMonoidHom (Q.quadratic h g) := by
  have hs := generator Q h hy g
  change (if actOn g (Q.subfield (z:L)) = Q.subfield (z:L) then (1:ℚˣ) else -1) =
    Units.map (Int.castRingHom ℚ).toMonoidHom (if g ∈ Q.emb.range then (1:ℤˣ) else -1)
  by_cases hg : g ∈ Q.emb.range
  · rw [if_pos hg,if_pos (hs.mpr hg),map_one]
  · rw [if_neg hg,if_neg (mt hs.mp hg)]
    apply Units.ext
    change (-1 : ℚˣ).val = (Int.castRingHom ℚ) (-1 : ℤˣ).val
    simp

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.TheRelativeNormAndTheGaloisValueOfOneQuadraticSymbol
section


/-! # The same finite character has the required principal, norm and reciprocity laws -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace Quadratic
open CMNorm
variable {x : Lˣ} {d : L} {a : AlgebraicClosure L} {X : Symbol W L}

open Dwork.Hecke IdeleBase
variable {F : Type u} [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {b : 𝓞 F} {z : 𝓞 L}
    {u₀ : Place F} {ℓ : ℕ}


theorem cm_symbol (G : System W) (D : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K)
    (Q : FieldView F L) (h : RealPart F J) :
    ∃ δ : Ideles F →* ℚˣ, IsLocallyConstant δ ∧
      (∀ x : Fˣ, δ (diagonal F x) = normSign (signedNorm F x)) ∧
      (∀ t : Ideles L, δ (relNorm h t) = 1) ∧
      (∀ t, δ t ^ 2 = 1) ∧
      ∀ t (g : GK F), (G.symbol F).ρ t = NormSymbol.projection _ g →
        δ t = Units.map (Int.castRingHom ℚ).toMonoidHom (Q.quadratic h.degree g) := by
  obtain ⟨b,z,he,hb⟩ := integral_radicand h
  let φ := (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom
  have hr : ComplexEmbedding.IsReal φ := by
    ext x
    exact h.real φ x
  have hy := nontrivial he hr.embedding (hb hr.embedding)
  let r := generatorRoot Q he hy
  refine ⟨r.symbol (G.symbol F),r.smooth _,r.negative_principal _ (D F) hb,
    r.norms _ (G.symbol L) (D F) (D L) h he hb,r.square_one _,?_⟩
  intro t g ht
  exact (r.image _ t g ht).trans (root_character Q h.degree he hy g)

end Quadratic
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.TheTateCharacterOnSymbolsWithRationalCoefficients
section


/-! # The Tate character on symbols of rational tensors -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {Λ : ℤ → Set D} {n : ℤ} [FiniteDimensional k W]

theorem symbol_character (τ : D →ₗ[k] B)
    (σ : D →ₐ[k] D) (γ : B →ₐ[k] B) (c : B)
    (h : ∀ a ∈ Λ n, γ (τ a) = c * τ (σ a))
    (b : W →ₗ[k] W) {x : D ⊗[k] W} (hx : step Λ n x) :
    TensorProduct.map γ.toLinearMap b (symbol τ x) = c • symbol τ (operate σ b x) := by
  refine on_step (P:=fun x ↦ TensorProduct.map γ.toLinearMap b (symbol τ x) =
    c • symbol τ (operate σ b x)) hx ?_ ?_ ?_
  · simp
  · intro y z hy hz
    simp only [map_add,hy,hz,smul_add]
  · intro a ha w
    rw [symbol_tmul,TensorProduct.map_tmul,AlgHom.toLinearMap_apply,h a ha,operate_tmul,
      symbol_tmul,TensorProduct.smul_tmul',smul_eq_mul]

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.RationalDescentAndTheFixedDeRhamTensor
section



/-! # The de Rham tensor over the splitting field is fixed by its absolute Galois group -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

theorem position (σ : D →ₐ[k] D) (s : R →ₐ[k] R)
    (hσ : ∀ a, σ (j a) = j (s a)) (b : W →ₗ[k] W) (z : R ⊗[k] W) :
    operate σ b (push j z) = push j (operate s b z) := by
  unfold push
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    rw [TensorProduct.map_tmul,operate_tmul,operate_tmul,TensorProduct.map_tmul,
      LinearMap.id_apply,LinearMap.id_apply,AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,hσ]
  | add y z h₁ h₂ => simp only [map_add,h₁,h₂]

theorem fixed (σ : D →ₐ[k] D) (s : R →ₐ[k] R)
    (hσ : ∀ a, σ (j a) = j (s a)) (hl : ∀ a, σ (l a) = l a) (b : W →ₗ[k] W)
    (he : ∀ z, d (push i z) = push j (e z)) (hb : ∀ v, operate s b (value e v) = value e v)
    (y : L ⊗[K] V) :
    operate σ b (d (push l y)) = d (push l y) := by
  have ht (v : V) : operate σ b (d ((1:D) ⊗ₜ[K] v)) = d ((1:D) ⊗ₜ[K] v) := by
    rw [← push_one i,he,position σ s hσ]
    exact congrArg (push j) (hb v)
  induction y using TensorProduct.induction_on with
  | zero => simp [push]
  | tmul a v =>
    have hy : a ⊗ₜ[K] v = a • ((1:L) ⊗ₜ[K] v) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [hy,Canonical.push_smul,push_one,map_smul,operate_semi,hl,ht]
  | add y z h₁ h₂ =>
    have ha : push l (y+z) = push l y + push l z := by unfold push; rw [map_add]
    rw [ha,map_add,map_add,h₁,h₂]

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
