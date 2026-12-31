import CoreBatch10409
import CoreBatch10405
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import CoreBatch00200
import Mathlib.RingTheory.WittVector.Teichmuller
import CoreBatch10402
import Mathlib.RingTheory.OrzechProperty
import CoreBatch10301
import CoreBatch10384
import CoreBatch00312


-- Positive.TotalRealityFromOneEmbeddingAboveEachPlace
section


/-! # One real prolongation per real place in a normal extension -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

open SinglePlace.Induction.FiniteUnits Topology Filter
namespace CompletedPoints

variable [Algebra K L] [Normal K L]

omit [NumberField K] [NumberField L] in
theorem conjugate (f g : L →+* ℂ)
    (h : f.comp (algebraMap K L) = g.comp (algebraMap K L)) :
    ∀ x, ∃ y, g y = f x := by
  letI : Algebra L ℂ := g.toAlgebra
  letI : Algebra K ℂ := (g.comp (algebraMap K L)).toAlgebra
  letI : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq' rfl
  let a : L →ₐ[K] ℂ := { f with commutes' := DFunLike.congr_fun h }
  intro x
  refine ⟨a.restrictNormal L x,?_⟩
  exact a.restrictNormal_commutes L x

omit [NumberField K] [NumberField L] in
theorem totally_real (hK : RealBase K)
    (hs : ∀ σ : K →+* ℝ, ∃ τ : L →+* ℝ, τ.comp (algebraMap K L) = σ) :
    RealBase L := by
  intro f x
  let s := f.comp (algebraMap K L)
  obtain ⟨τ,hτ⟩ := hs (realPoint s (hK s))
  have eq : s = (Complex.ofRealHom.comp τ).comp (algebraMap K L) := by
    rw [RingHom.comp_assoc,hτ]
    exact RingHom.ext fun x ↦ (realPoint_comp s (hK s) x).symm
  obtain ⟨y,hy⟩ := conjugate (K:=K) f _ eq x
  rw [← hy]
  exact Complex.conj_ofReal (τ y)

end CompletedPoints
end BUFM.PositiveBG.Specialization

end
end


-- Positive.TheCompletedUnramifiedScalarsInsideTheCrystallineRing
section



/-! # The field of inertia invariants in the rational crystalline ring -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
namespace OverUnramified

open scoped TensorProduct
open Module
variable {B : Model p}

scoped instance residueCharacteristic : CharP (residueClosure p) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast (residue (Inertial.O p)),residue_eq_zero_iff]
    exact p_mem p)

theorem perfect_residue : PerfectRing (residueClosure p) p := by
  apply PerfectRing.ofSurjective
  intro x
  by_cases hx : x = 0
  · exact ⟨0,(map_zero _).trans hx.symm⟩
  obtain ⟨n,hn,hc,he⟩ := residue_exponent hx
  have hp : p.Coprime n := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (fun h ↦ hc ((CharP.cast_eq_zero_iff _ p n).mpr h))
  have hm : p ^ n.totient ≡ 1 [MOD orderOf x] :=
    Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one he) (Nat.ModEq.pow_totient hp)
  refine ⟨x ^ (p^(n.totient-1)),?_⟩
  rw [frobenius_def,← pow_mul,← pow_succ,Nat.sub_add_cancel (Nat.totient_pos.mpr hn),
    ← pow_mod_orderOf x (p^n.totient),show p ^ n.totient % orderOf x = 1 % orderOf x from hm,
    pow_mod_orderOf,pow_one]

def completed (B : Model p) : Subalgebra ℚ_[p] B.R where
  carrier := {x | ∀ g : G p, Inertia g → B.σ g x = x}
  zero_mem' := fun _ _ ↦ map_zero _
  one_mem' := fun _ _ ↦ map_one _
  add_mem' := fun ha hb g hg ↦ by rw [map_add,ha g hg,hb g hg]
  mul_mem' := fun ha hb g hg ↦ by rw [map_mul,ha g hg,hb g hg]
  algebraMap_mem' := fun a g _ ↦ AlgEquiv.commutes (B.σ g) a

theorem integral_representative (h : wittFormula B) :
    ∃ j : WittVector p (residueClosure p) →+* B.R, ∀ x : completed B,
      ∃ (n : ℕ) (b : WittVector p (residueClosure p)), (p:B.R)^n * x.val = j b := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j,fun x ↦ ?_⟩
  obtain ⟨n,b,hb⟩ := (hj ⊥ inferInstance x.val).mp
    (fun g hg ↦ x.property g (fixing_inertia ⊥ hg))
  exact ⟨n,_,hb⟩

theorem unit_of_ne (h : wittFormula B) {x : completed B} (hx : x ≠ 0) : IsUnit x.val := by
  obtain ⟨j,hj⟩ := integral_representative h
  obtain ⟨n,b,hb⟩ := hj x
  have hu : IsUnit (p:B.R) := by
    have hv : IsUnit (p:ℚ_[p]) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    simpa only [map_natCast] using hv.map (algebraMap ℚ_[p] B.R)
  have hn : b ≠ 0 := by
    intro he
    rw [he,map_zero] at hb
    exact hx (Subtype.ext ((hu.pow n).mul_right_eq_zero.mp hb))
  haveI := perfect_residue (p:=p)
  obtain ⟨m,v,hv⟩ := WittVector.exists_eq_pow_p_mul' b hn
  apply isUnit_of_mul_isUnit_right (x:=(p:B.R)^n)
  rw [hb,hv,map_mul,map_pow,map_natCast]
  exact (hu.pow m).mul (v.isUnit.map j)

theorem completed_field (h : wittFormula B) : IsField (completed B) := by
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
  intro x hx
  have hu := unit_of_ne h hx
  obtain ⟨y,hy⟩ := hu.exists_right_inv
  refine ⟨⟨y,fun g hg ↦ ?_⟩,Subtype.ext hy⟩
  apply hu.mul_right_injective
  calc
    x.val * B.σ g y = B.σ g (x.val * y) := by rw [map_mul,x.property g hg]
    _ = x.val * y := by rw [hy,map_one]

end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.TheWittMapAndItsLocalizationOnTheInertiaInvariants
section


/-! # Localizing the Witt map in the crystalline inertia invariants -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
namespace OverUnramified

open scoped TensorProduct
open Module
variable {B : Model p}

abbrev W₀ (p : ℕ) [Fact p.Prime] := WittVector p (residueClosure p)

def clears (j : W₀ p →+* completed B) : Prop :=
  ∀ x : completed B, ∃ (n : ℕ) (b : W₀ p), (p:completed B)^n * x = j b

theorem localization (h : wittFormula B) :
    ∃ j : W₀ p →+* completed B, clears j := by
  obtain ⟨j,hj⟩ := h
  have hi (x : W₀ p) : j x ∈ completed B := by
    obtain ⟨a,ha⟩ := (wittEquiv ⊥).surjective x
    have hf : invariant B ⊥ (j x) := (hj ⊥ inferInstance _).mpr
      ⟨0,a,by rw [pow_zero,one_mul];exact congrArg j ha.symm⟩
    exact fun g hg ↦ hf g (inertia_fixing hg)
  refine ⟨j.codRestrict _ hi,fun x ↦ ?_⟩
  obtain ⟨n,b,hb⟩ := (hj ⊥ inferInstance x.val).mp
    (fun g hg ↦ x.property g (fixing_inertia ⊥ hg))
  refine ⟨n,WittVector.map (reduction ⊥) b,?_⟩
  apply (show Function.Injective (completed B).val from Subtype.val_injective)
  rw [map_mul,map_pow,map_natCast]
  exact hb

theorem prime_ne (B : Model p) : (p:completed B) ≠ 0 := by
  have he : IsUnit (p:ℚ_[p]) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  simpa only [map_natCast] using (he.map (algebraMap ℚ_[p] (completed B))).ne_zero

theorem witt_injective {L : Type v} [Field L] (j : W₀ p →+* L) (hp : (p:L) ≠ 0) :
    Function.Injective j := by
  haveI := perfect_residue (p:=p)
  apply (injective_iff_map_eq_zero j).mpr
  intro x hx
  by_contra hn
  obtain ⟨m,u,rfl⟩ := WittVector.exists_eq_pow_p_mul' x hn
  rw [map_mul,map_pow,map_natCast] at hx
  exact mul_ne_zero (pow_ne_zero _ hp) (u.isUnit.map j).ne_zero hx

end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.DeterminationOfTheExponentOfARationalWittVector
section


/-! # The intrinsic integer order of a nonzero rational Witt vector -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
namespace OverUnramified

open scoped TensorProduct
open Module
variable {B : Model p}

variable {L : Type v} [Field L] {j : W₀ p →+* L}

theorem order_exists (hp : (p:L) ≠ 0)
    (hd : ∀ x : L, ∃ (n : ℕ) (b : W₀ p), (p:L)^n * x = j b)
    {x : L} (hx : x ≠ 0) : ∃ (m : ℤ) (u : (W₀ p)ˣ), x = (p:L)^m * j u.val := by
  haveI := perfect_residue (p:=p)
  obtain ⟨n,b,hb⟩ := hd x
  have hn : b ≠ 0 := by
    intro e
    rw [e,map_zero] at hb
    exact mul_ne_zero (pow_ne_zero _ hp) hx hb
  obtain ⟨m,u,rfl⟩ := WittVector.exists_eq_pow_p_mul' b hn
  rw [map_mul,map_pow,map_natCast] at hb
  refine ⟨(m:ℤ)-n,u,?_⟩
  rw [zpow_sub₀ hp,zpow_natCast,zpow_natCast,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hp),
    mul_comm x]
  exact hb

theorem order_not_smaller (hp : (p:L) ≠ 0)
    {m n : ℤ} {u v : (W₀ p)ˣ} (h : (p:L)^m * j u.val = (p:L)^n * j v.val) : n ≤ m := by
  by_contra! he
  obtain ⟨d,hd⟩ : ∃ d : ℕ, n = m + ((d:ℤ)+1) := ⟨(n-m-1).toNat,by omega⟩
  rw [hd,zpow_add₀ hp,mul_assoc] at h
  have hv := mul_left_cancel₀ (zpow_ne_zero m hp) h
  have heq : u.val = (p:W₀ p)^(d+1) * v.val := by
    apply witt_injective j hp
    rw [map_mul,map_pow,map_natCast,hv,zpow_add₀ hp,zpow_natCast,zpow_one,pow_succ]
  have hunit := u.isUnit
  rw [heq,pow_succ',mul_assoc] at hunit
  exact (WittVector.irreducible (k:=residueClosure p) p).not_isUnit
    (isUnit_of_mul_isUnit_left hunit)

theorem order_unique (hp : (p:L) ≠ 0)
    {m n : ℤ} {u v : (W₀ p)ˣ} (h : (p:L)^m * j u.val = (p:L)^n * j v.val) : m = n :=
  le_antisymm (order_not_smaller hp h.symm) (order_not_smaller hp h)

end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.DivisiblePowersOfUnitsInTheUnramifiedWittRing
section



/-! # Large roots of a fixed power of every Witt unit -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
namespace OverUnramified

open scoped TensorProduct
open Module
variable {B : Model p}

open WittVector

theorem many_roots (x : (W₀ p)ˣ) : ∃ n : ℕ, 0 < n ∧
    ∀ d : ℕ, ∃ (m : ℕ) (y : (W₀ p)ˣ), d < m ∧ y^m = x^n := by
  haveI := perfect_residue (p:=p)
  letI : IsDiscreteValuationRing (W₀ p) := WittVector.isDiscreteValuationRing
  have hp : maximalIdeal (W₀ p) = Ideal.span {(p:W₀ p)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible p)
  haveI : HenselianRing (W₀ p) (maximalIdeal (W₀ p)) := by
    rw [hp]
    infer_instance
  let f : W₀ p →+* residueClosure p := WittVector.constantCoeff
  obtain ⟨n,hn,_,he⟩ := residue_exponent (x.isUnit.map f).ne_zero
  refine ⟨n,hn,fun d ↦ ?_⟩
  have hv : residue _ (x^n).val = 1 := by
    rw [← sub_eq_zero,← map_one (residue (W₀ p)),← map_sub,residue_eq_zero_iff,hp,
      WittVector.mem_span_p_iff_coeff_zero_eq_zero]
    change f ((x^n).val - 1) = 0
    rw [map_sub,map_one,Units.val_pow_eq_pow_val,map_pow,he,sub_self]
  have hz : (p : ResidueField (W₀ p)) = 0 := by
    rw [← map_natCast (residue (W₀ p)),residue_eq_zero_iff,hp]
    exact Ideal.subset_span (Set.mem_singleton _)
  have ht : ((p*d+1:ℕ) : ResidueField (W₀ p)) ≠ 0 := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,hz,zero_mul,zero_add]
    exact one_ne_zero
  obtain ⟨y,hy⟩ := SinglePlace.Induction.principal_power ht (x^n) hv
  exact ⟨_,y,Nat.lt_succ_of_le (Nat.le_mul_of_pos_left d (Fact.out : p.Prime).pos),hy⟩

end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.AutomaticIntegralityForMapsFromTheWittRing
section



/-! # Integrality of every map into the field of fractions -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
namespace OverUnramified

open scoped TensorProduct
open Module
variable {B : Model p}

variable {L : Type v} [Field L] {j : W₀ p →+* L}

theorem divisible_order_zero (hp : (p:L) ≠ 0)
    (hd : ∀ x : L, ∃ (n : ℕ) (b : W₀ p), (p:L)^n * x = j b)
    {x : L} {e : ℤ} {u : (W₀ p)ˣ} (he : x = (p:L)^e * j u.val)
    (h : ∀ d : ℕ, ∃ (m : ℕ) (y : L), d < m ∧ y ≠ 0 ∧ y^m = x) :
    e = 0 := by
  obtain ⟨m,y,hm,hy,rfl⟩ := h e.natAbs
  obtain ⟨r,v,hr⟩ := order_exists hp hd hy
  have he' : (p:L)^(r*(m:ℤ)) * j (v^m).val = (p:L)^e * j u.val := by
    rw [zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val,map_pow,← mul_pow,← hr,he]
  have eq := order_unique hp he'
  rw [← eq,Int.natAbs_mul,Int.natAbs_natCast] at hm
  by_cases hz : r = 0
  · rw [← eq,hz,zero_mul]
  · exact False.elim ((not_lt.mpr (Nat.le_mul_of_pos_left m (Int.natAbs_pos.mpr hz))) hm)

theorem unit_automatic (hp : (p:L) ≠ 0)
    (hd : ∀ x : L, ∃ (n : ℕ) (b : W₀ p), (p:L)^n * x = j b)
    (f : W₀ p →+* L) (x : (W₀ p)ˣ) : ∃ u : (W₀ p)ˣ, f x.val = j u.val := by
  obtain ⟨e,u,he⟩ := order_exists hp hd (x.isUnit.map f).ne_zero
  obtain ⟨n,hn,h⟩ := many_roots x
  have hx : (f x.val)^n = (p:L)^(e*(n:ℤ)) * j (u^n).val := by
    rw [he,zpow_mul,zpow_natCast,mul_pow,Units.val_pow_eq_pow_val,map_pow]
  have hv : e * (n:ℤ) = 0 := by
    apply divisible_order_zero hp hd hx
    intro d
    obtain ⟨m,y,hm,hy⟩ := h d
    refine ⟨m,f y.val,hm,(y.isUnit.map f).ne_zero,?_⟩
    rw [← map_pow,← map_pow,← Units.val_pow_eq_pow_val,hy,Units.val_pow_eq_pow_val]
  have hz := (mul_eq_zero.mp hv).resolve_right (Int.ofNat_ne_zero.mpr hn.ne')
  rw [hz,zpow_zero,one_mul] at he
  exact ⟨u,he⟩

theorem integral_automatic (hp : (p:L) ≠ 0)
    (hd : ∀ x : L, ∃ (n : ℕ) (b : W₀ p), (p:L)^n * x = j b)
    (f : W₀ p →+* L) (x : W₀ p) : ∃ b : W₀ p, f x = j b := by
  by_cases hx : x = 0
  · exact ⟨0,by rw [hx,map_zero,map_zero]⟩
  haveI := perfect_residue (p:=p)
  obtain ⟨m,u,rfl⟩ := WittVector.exists_eq_pow_p_mul' x hx
  obtain ⟨v,hv⟩ := unit_automatic hp hd f u
  exact ⟨(p:W₀ p)^m * v.val,by rw [map_mul,map_pow,map_natCast,hv,map_mul,map_pow,map_natCast]⟩

end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.EndomorphismsOfTheWittFieldAgreeIfTheyAgreeOnPrimeToPUnityRoots
section



/-! # The rational Witt field is determined by the action on roots of unity -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
namespace OverUnramified

open scoped TensorProduct
open Module
variable {B : Model p}

variable {L : Type v} [Field L] {j : W₀ p →+* L}

open WittVector

theorem split_witt (x : W₀ p) :
    ∃ b : W₀ p, x = teichmuller p (x.coeff 0) + (p:W₀ p)*b := by
  haveI := perfect_residue (p:=p)
  have h : x - teichmuller p (x.coeff 0) ∈ Ideal.span {(p:W₀ p)} := by
    rw [mem_span_p_iff_coeff_zero_eq_zero,← constantCoeff_apply,map_sub,constantCoeff_apply,
      constantCoeff_apply,teichmuller_coeff_zero,sub_self]
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp h
  exact ⟨b,by rw [← hb,add_sub_cancel]⟩

variable (hp : (p:L) ≠ 0)
    (hd : ∀ x : L, ∃ (n : ℕ) (b : W₀ p), (p:L)^n * x = j b)
    (f g : L →+* L)
    (h : ∀ (n : ℕ), 0 < n → (n : residueClosure p) ≠ 0 →
      ∀ y : L, y^n = 1 → f y = g y)

include hp hd h in
theorem on_digits (n : ℕ) (x : W₀ p) :
    ∃ b : W₀ p, f (j x) - g (j x) = (p:L)^n * j b := by
  induction n generalizing x with
  | zero =>
    obtain ⟨a,ha⟩ := integral_automatic hp hd (f.comp j) x
    obtain ⟨b,hb⟩ := integral_automatic hp hd (g.comp j) x
    exact ⟨a-b,by rw [map_sub,pow_zero,one_mul,← ha,← hb];rfl⟩
  | succ n ih =>
    have he : ∀ z : residueClosure p, f (j (teichmuller p z)) = g (j (teichmuller p z)) := by
      intro z
      by_cases hz : z = 0
      · rw [hz,teichmuller_zero,map_zero,map_zero,map_zero]
      obtain ⟨m,hm,hc,ht⟩ := residue_exponent hz
      exact h m hm hc _ (by rw [← map_pow,← map_pow,ht,map_one,map_one])
    obtain ⟨y,hy⟩ := split_witt x
    obtain ⟨b,hb⟩ := ih y
    refine ⟨b,?_⟩
    conv_lhs =>
      rw [hy,map_add,map_mul,map_natCast,map_add,map_mul,map_natCast,map_add,map_mul,
        map_natCast,he,add_sub_add_left_eq_sub,← mul_sub,hb]
    rw [pow_succ',mul_assoc]

include hp hd h in
theorem rigid (x : L) : f x = g x := by
  haveI := perfect_residue (p:=p)
  have hon (a : W₀ p) : f (j a) = g (j a) := by
    obtain ⟨b,hb⟩ := on_digits hp hd f g h 0 a
    rw [pow_zero,one_mul] at hb
    have he : b = 0 := by
      apply WittVector.ext
      intro n
      obtain ⟨c,hc⟩ := on_digits hp hd f g h (n+1) a
      have hm : b ∈ Ideal.span {(p:W₀ p)^(n+1)} := by
        apply Ideal.mem_span_singleton.mpr
        exact ⟨c,witt_injective j hp (by rw [map_mul,map_pow,map_natCast,← hc,hb])⟩
      rw [zero_coeff]
      exact (mem_span_p_pow_iff_le_coeff_eq_zero b _).mp hm n (Nat.lt_succ_self n)
    rw [he,map_zero] at hb
    exact sub_eq_zero.mp hb
  obtain ⟨n,b,hb⟩ := hd x
  have he := hon b
  rw [← hb,map_mul,map_pow,map_natCast,map_mul,map_pow,map_natCast] at he
  exact mul_left_cancel₀ (pow_ne_zero _ hp) he

end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.TheTwoSemistableFramesAreEquivalentToCanonicalAdmissibility
section



/-! # Equivalence of the semistable frame condition and the canonical maps -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy

variable {δ : R →ₗ[k] R} {N : (R ⊗[K] V) → (R ⊗[K] V)}
    {u : (R ⊗[k] Y) →ₗ[R] (R ⊗[K] V)} {w : (D ⊗[k] Y) →ₗ[D] (D ⊗[K] V)}

open Canonical
attribute [local instance] Canonical.restricted Canonical.tower

theorem framed_iff [Nontrivial R] (h : ∀ z, j z = i z) (hb : constants δ φ j Λ)
    (ha : ∀ x y, T (x+y) = T x + T y) (hf : ∀ (a : R) x, T (a • x) = φ a • T x)
    (hm : ∀ x y, N (x+y) = N x + N y) (hn : ∀ (a : R) x, N (a • x) = δ a • x + a • N x) :
    framed δ φ j i Λ T P N ⊤ ↔ canonical T N i j h Λ P := by
  constructor
  · rintro ⟨Y,_,_,_,u,w,B,hN⟩
    exact canonical_of_basis h hb B hN
  · rintro ⟨S,hs,hfS,hc,hd,hfil⟩
    exact ⟨S,inferInstance,inferInstance,hfS,beta S,betaD i j h S,
      ⟨hc.1,hd.1,(LinearMap.range_eq_top.mpr hc.2).trans (Submodule.baseChange_top R).symm,
       (LinearMap.range_eq_top.mpr hd.2).trans (Submodule.baseChange_top D).symm,
       extend h S,frobenius_map hs ha hf,hfil⟩,derivative_map hs hm hn⟩

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.EqualRanksForceEqualityForAnIncludedSummand
section



/-! # Equal ranks and a retraction give equality over the period ring -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy
open Induced Canonical
attribute [local instance] Canonical.restricted Canonical.tower
theorem split_range {A B M : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    [Module R A] [Module R B] [Module R M] [Module.Finite R B]
    (iso : A ≃ₗ[R] B) (f : A →ₗ[R] M) (g : B →ₗ[R] M) (q : M →ₗ[R] B)
    (h : LinearMap.range g ≤ LinearMap.range f) (hs : ∀ x, q (g x) = x) :
    LinearMap.range f = LinearMap.range g := by
  have onto : Function.Surjective (q.comp f) := by
    intro x
    obtain ⟨y,hy⟩ := h (show g x ∈ LinearMap.range g from ⟨x,rfl⟩)
    exact ⟨y,(congrArg q hy).trans (hs x)⟩
  have inj := OrzechProperty.injective_of_surjective_of_injective
    iso.toLinearMap (q.comp f) iso.injective onto
  refine le_antisymm ?_ h
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := h (show g (q (f x)) ∈ LinearMap.range g from ⟨_,rfl⟩)
  have he : y = x := inj ((congrArg q hy).trans (hs _))
  exact ⟨_,by rw [← hy,he]⟩

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ComparisonByDimensionOverACommutativePeriodRing
section



/-! # Comparing the rational and the filtered rank without a fraction field -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy
open Induced Canonical
attribute [local instance] Canonical.restricted Canonical.tower

variable [Nontrivial R] [FiniteDimensional K V] [FiniteDimensional k W]

theorem match_of_rank (hh : U.baseChange R ≤ (C.baseChange R).map e.toLinearMap)
    (hd : finrank K C = finrank k U) : Matched e C U := by
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective U.subtype
    (LinearMap.ker_eq_bot.mpr U.injective_subtype)
  let b : (R ⊗[K] C) ≃ₗ[R] (R ⊗[k] U) := LinearEquiv.ofFinrankEq _ _
    (by rw [Module.finrank_baseChange,Module.finrank_baseChange,hd])
  have hi : ∀ x, q.baseChange R (U.subtype.baseChange R x) = x := by
    intro x
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,hq,LinearMap.baseChange_id]
    rfl
  have hf : LinearMap.range (e.toLinearMap.comp (C.subtype.baseChange R)) =
      (C.baseChange R).map e.toLinearMap := by
    rw [LinearMap.range_comp,ComparisonMaps.rangeChange,Submodule.range_subtype]
  have hg : LinearMap.range (U.subtype.baseChange R) = U.baseChange R := by
    rw [ComparisonMaps.rangeChange,Submodule.range_subtype]
  unfold Matched
  rw [← hf,← hg]
  apply split_range b _ _ _ _ hi
  rwa [hf,hg]

theorem rank_of_match (h : Matched e C U) : finrank K C = finrank k U := by
  simpa only [Module.finrank_baseChange] using (Integral.restriction e h).finrank_eq

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.RecoveringTheRationalPartByItsExactDimension
section


/-! # The rational points of a comparison image recover it exactly at full dimension -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy
open Induced Canonical
attribute [local instance] Canonical.restricted Canonical.tower

def points (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (C : Submodule K V) : Submodule k W :=
  ((C.baseChange R).restrictScalars k).comap (column e.symm.toLinearMap)

theorem in_points (w : W) :
    w ∈ points e C ↔ (1:R) ⊗ₜ[k] w ∈ (C.baseChange R).map e.toLinearMap := by
  change e.symm ((1:R) ⊗ₜ[k] w) ∈ C.baseChange R ↔ _
  constructor
  · intro h
    exact ⟨_,h,e.apply_symm_apply _⟩
  · rintro ⟨x,h,hx⟩
    change e x = _ at hx
    rwa [← hx,e.symm_apply_apply]

theorem below (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (C : Submodule K V) :
    (points e C).baseChange R ≤ (C.baseChange R).map e.toLinearMap := by
  rw [generators,Submodule.span_le]
  rintro x ⟨w,hw,rfl⟩
  exact (in_points w).mp hw

theorem unique_points [Nontrivial R] (h : Matched e C U) : points e C = U := by
  ext w
  rw [in_points,show (C.baseChange R).map e.toLinearMap = _ from h,base_change_mem]

theorem dimension_test [Nontrivial R] [FiniteDimensional K V] [FiniteDimensional k W]
    (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (C : Submodule K V) :
    finrank k (points e C) = finrank K C ↔ ∃ U, Matched e C U := by
  constructor
  · exact fun h ↦ ⟨_,match_of_rank (below e C) h.symm⟩
  · rintro ⟨U,h⟩
    rw [unique_points h,rank_of_match h]

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.PuttingEachRationalPointOnTheIntrinsicTensorSubspace
section


/-! # An injection from rational points to the intrinsic tensor space -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy
open Induced Canonical
attribute [local instance] Canonical.restricted Canonical.tower

def enter (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (C : Submodule K V)
    (w : points e C) : R ⊗[K] C :=
  (Integral.inclusionIso R C).symm ⟨column e.symm.toLinearMap w.val,w.property⟩

theorem enter_val (w : points e C) :
    C.subtype.baseChange R (enter e C w) = column e.symm.toLinearMap w.val :=
  Integral.inclusionIso_back C _

def realize (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (C : Submodule K V) :
    points e C →ₗ[k] (R ⊗[K] C) where
  toFun := enter e C
  map_add' x y := by
    apply Integral.inject R C
    rw [enter_val,map_add,enter_val,enter_val]
    exact (column e.symm.toLinearMap).map_add _ _
  map_smul' a x := by
    apply Integral.inject R C
    rw [enter_val,RingHom.id_apply,Canonical.scalar,map_smul,enter_val,← Canonical.scalar]
    exact (column e.symm.toLinearMap).map_smul _ _

theorem realize_injective [Nontrivial R] (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))
    (C : Submodule K V) : Function.Injective (realize e C) := by
  intro x y h
  have he := congrArg (C.subtype.baseChange R) h
  change C.subtype.baseChange R (enter e C x) = C.subtype.baseChange R (enter e C y) at he
  rw [enter_val,enter_val] at he
  exact Subtype.ext (column_injective e.symm.injective he)

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheRankOfTheRationalPartOfAFilteredSubobject
section


/-! # The intrinsic rational part has full dimension exactly for matched subspaces -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy
open Induced Canonical
attribute [local instance] Canonical.restricted Canonical.tower

def rationalPart (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (C : Submodule K V) :=
  LinearMap.range (realize e C)

theorem in_part (x : R ⊗[K] C) :
    x ∈ rationalPart e C ↔ ∃ w : W, (1:R) ⊗ₜ[k] w = e (C.subtype.baseChange R x) := by
  have back (w : points e C) :
      C.subtype.baseChange R (realize e C w) = e.symm ((1:R) ⊗ₜ[k] w.val) :=
    enter_val w
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w,by rw [back,e.apply_symm_apply]⟩
  · rintro ⟨w,hw⟩
    have hin : w ∈ points e C := (in_points _).mpr
      ⟨_,(Integral.inclusionIso R C x).property,hw.symm⟩
    refine ⟨⟨w,hin⟩,Integral.inject R C ?_⟩
    rw [back,Subtype.coe_mk,hw,e.symm_apply_apply]

theorem part_rank [Nontrivial R] [FiniteDimensional K V] [FiniteDimensional k W]
    (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (C : Submodule K V) :
    finrank k (rationalPart e C) = finrank K C ↔ ∃ U, Matched e C U := by
  have he := (LinearEquiv.ofInjective _ (realize_injective e C)).finrank_eq
  rw [rationalPart,← he,dimension_test]

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.BoundingTheMaximumOnAnArbitrarySubgroup
section


/-! # The maximum dimension of an irreducible constituent on an arbitrary subgroup -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.LargeResidual
open Matrix Module SingleBlock
universe u v
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000
variable {ι F : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {H N : Subgroup (GL ι F)} {U V W Z : Submodule F (ι → F)}
    {ℓ : ℕ}


theorem section_maximum (N : Subgroup (GL ι F)) (hn : 0 < Fintype.card ι) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card ι ∧ IsGreatest (sectionSizes N) m := by
  obtain ⟨Z,t⟩ := irreducible_below N hn
  have hz : finrank F Z ∈ sectionSizes N := submodule_is_section _ ⟨Z,t,rfl⟩
  have hb : Fintype.card ι ∈ upperBounds (sectionSizes N) := by
    rintro d ⟨X,Y,_,rfl⟩
    have hy : finrank F Y ≤ Fintype.card ι := by simpa using Y.finrank_le
    have h := Submodule.finrank_quotient_add_finrank (X.submoduleOf Y)
    omega
  have hb' : BddAbove (sectionSizes N) := ⟨_,hb⟩
  have he := Nat.sSup_mem ⟨_,hz⟩ hb'
  exact ⟨_,lt_of_lt_of_le (by simpa using Submodule.finrank_lt_finrank_of_lt t.below :
    0 < finrank F Z) (le_csSup hb' hz),hb he,he,fun _ h ↦ le_csSup hb' h⟩
end BUFM.PositiveBG.SinglePlace.LargeResidual

end
end


-- Positive.MovingPolynomialCoordinatesToTheRationalPeriodRing
section



/-! # Separate the algebraic coefficients from a polynomial in the logarithm -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Constants
open Module Polynomial BUFM.PositiveBG.Crystalline.ScalarExtension
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 310000
variable {k : Type v} [Field k] (E : Type u) [Field E] [Algebra k E]
    {R : Type u} [CommRing R] [Algebra k R]


def separate : (E ⊗[k] R)[X] →+* E ⊗[k] R[X] :=
  eval₂RingHom (extend E (CAlgHom (R:=k) (A:=R))).toRingHom (1 ⊗ₜ[k] X)

theorem separate_constant (x : E) (r : R) :
    separate (k:=k) E (C (x ⊗ₜ[k] r)) = x ⊗ₜ[k] C r := by
  rw [separate,coe_eval₂RingHom,eval₂_C]
  rfl

theorem separate_X : separate (k:=k) (R:=R) E X = 1 ⊗ₜ[k] X := by
  rw [separate,coe_eval₂RingHom,eval₂_X]

def combine : E ⊗[k] R[X] →ₐ[k] (E ⊗[k] R)[X] :=
  Algebra.TensorProduct.lift (extendCoefficient E k R) (extendRing E)
    (fun _ _ ↦ Commute.all _ _)

theorem combine_tensor (x : E) (P : R[X]) :
    combine (k:=k) E (x ⊗ₜ[k] P) = C (x ⊗ₜ[k] 1) * extendRing E P := by
  rw [combine,Algebra.TensorProduct.lift_tmul]
  rfl

theorem restore (P : (E ⊗[k] R)[X]) : combine E (separate E P) = P := by
  have ht : combine E (separate (k:=k) (R:=R) E X) = X := by
    rw [separate_X,combine_tensor,on_X]
    change C (1 : E ⊗[k] R) * X = _
    rw [map_one,one_mul]
  induction P using Polynomial.induction_on with
  | C a =>
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    | tmul x r =>
      rw [separate_constant,combine_tensor,on_constant,← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul,ih,ht]

theorem separate_injective : Function.Injective (separate (k:=k) (R:=R) E) :=
  Function.LeftInverse.injective (restore E)

end BUFM.Periods.Weil.RationalDescent.Constants

end
end
