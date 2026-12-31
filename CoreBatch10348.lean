import Positive.CyclotomicAtLocalUnits
import CoreBatch00308
import CoreBatch00198
import CoreBatch10297
import CoreBatch00200
import CoreBatch00327


-- Positive.IdelicAlgebraicCharacter
section


/-! # The character identity on finite ideles in the convention of geometric Frobenius -/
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
variable (A : ArtinCoordinates D P)

def CompatibleUnits (μ : GK D →* ℤ_[ℓ]ˣ) (a : (D →ₐ[ℚ] C) → ℤ) : Prop :=
  ∀ v : Place D, (ℓ : OK D) ∈ v.val → ∀ u ∈ A.unit v, ∀ w, Above w v →
    ∀ g, InertiaAt w g → A.art u g →
      Units.map (algebraMap ℤ_[ℓ] C).toMonoidHom (μ g) * A.adjust a u = 1

theorem units_of_exponents (hb : ∀ v : Place D, (ℓ : OK D) ∈ v.val → ∀ w, Above w v →
    HasExponent μ w (b v)) : A.CompatibleUnits μ (weight P b) := by
  intro v hv u hu w hw g hi hg
  rw [hb v hv w hw g hi,A.on_unit v hv hu hg,map_pow,map_inv,inv_pow,inv_mul_cancel]

def Formula (μ : GK D →* ℤ_[ℓ]ˣ) (a : (D →ₐ[ℚ] C) → ℤ)
    (χ : Ideles D →* Cˣ) :=
  ∀ t g, A.art t g → χ t = Units.map (algebraMap ℤ_[ℓ] C).toMonoidHom (μ g) * A.adjust a t

/-- The finite-idele formula in BLGGT, Appendix A.2, p. 600.
Only characters algebraic on the entire group of local units at ℓ
are needed. -/
def AlgebraicCharacters : Prop :=
  ∀ (μ : GK D →* ℤ_[ℓ]ˣ) (a : (D →ₐ[ℚ] C) → ℤ),
    Continuous ((Units.coeHom ℤ_[ℓ]).comp μ) → FiniteRamification μ →
      A.CompatibleUnits μ a → ∃ χ : Ideles D →* Cˣ, IsLocallyConstant χ ∧ A.Formula μ a χ
end ArtinCoordinates

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.ContinuousArtinQuotient
section



/-! # Passage of a continuous character through the closed commutator quotient -/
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

def Reciprocity (A : ArtinCoordinates D P) : Prop :=
  ∃ ρ : Ideles D →* TopologicalAbelianization (GK D), Continuous ρ ∧
    ∀ t g, A.art t g ↔ ρ t = NormSymbol.projection (GK D) g

def Corresponds (A : ArtinCoordinates D P) (μ : GK D →* ℤ_[ℓ]ˣ)
    (ν : Ideles D →* ℤ_[ℓ]ˣ) :=
  ∀ t g, A.art t g → ν t = μ g

theorem Reciprocity.pullback (h : A.Reciprocity)
    (hc : Continuous ((Units.coeHom ℤ_[ℓ]).comp μ)) :
    ∃ ν : Ideles D →* ℤ_[ℓ]ˣ, Continuous ((Units.coeHom ℤ_[ℓ]).comp ν) ∧ A.Corresponds μ ν := by
  obtain ⟨ρ,hρ,he⟩ := h
  let N := (commutator (GK D)).topologicalClosure
  have hk : IsClosed (μ.ker : Set (GK D)) := by
    convert isClosed_eq hc (continuous_const (y:=(1:ℤ_[ℓ]))) using 1
    ext g
    exact Units.ext_iff
  have hn : N ≤ μ.ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker μ) hk
  let φ := QuotientGroup.lift N μ hn
  have hφ : Continuous ((Units.coeHom ℤ_[ℓ]).comp φ) :=
    (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr hc
  refine ⟨φ.comp ρ,hφ.comp hρ,?_⟩
  intro t g hg
  rw [MonoidHom.comp_apply,(he _ _).mp hg]
  rfl

end ArtinCoordinates

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.SingletonProducts
section


/-! # Approximation in products of topological groups -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

namespace SinglePlace.Induction.UnitProduct
open Filter Topology
open scoped Classical
variable {I : Type v} [DecidableEq I] {U : I → Type u} [∀ i, CommGroup (U i)] [∀ i, TopologicalSpace (U i)]

def part (x : ∀ i, U i) (s : Finset I) : ∀ i, U i :=
  ∏ i ∈ s, Pi.mulSingle i (x i)

omit [∀ i, TopologicalSpace (U i)] in
theorem part_apply (x : ∀ i, U i) (s : Finset I) (i : I) :
    part x s i = if i ∈ s then x i else 1 := by
  rw [part,Finset.prod_apply]
  split
  next h =>
    rw [Finset.prod_eq_single_of_mem i h,Pi.mulSingle_eq_same]
    exact fun j _ hji ↦ Pi.mulSingle_eq_of_ne (Ne.symm hji) _
  next h =>
    exact Finset.prod_eq_one fun j hj ↦ Pi.mulSingle_eq_of_ne
      (show i ≠ j from fun e ↦ h (e.symm ▸ hj)) _

theorem limit (x : ∀ i, U i) : Tendsto (part x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop ({i} : Finset I)] with s hs
  exact (part_apply x s i).trans (if_pos (hs (Finset.mem_singleton_self _)))

theorem product_order {ℓ : ℕ} [Fact ℓ.Prime] (ν : (∀ i, U i) →* ℤ_[ℓ]ˣ)
    (hc : Continuous ((Units.coeHom ℤ_[ℓ]).comp ν)) {e : ℕ}
    (he : ∀ i (x : U i), ν (Pi.mulSingle i x) ^ e = 1) (x : ∀ i, U i) : ν x ^ e = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  apply (isClosed_eq (hc.pow e) (continuous_const (y:=(1 : ℤ_[ℓ])))).mem_of_tendsto
    (limit x)
  filter_upwards with s
  change (ν (part x s)).val ^ e = 1
  rw [← Units.val_pow_eq_pow_val,part,map_prod,← Finset.prod_pow]
  simp only [he,Finset.prod_const_one,Units.val_one]

end SinglePlace.Induction.UnitProduct
end BUFM.PositiveBG

end
end


-- Positive.DivisibilityAwayFromEll
section


/-! # Divisible powers of local units and torsion in the coefficient ring -/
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

omit [NumberField D] in
theorem bounded_power {G : Type v} [Group G] (f : G →* ℤ_[ℓ]ˣ) (x : G) (m : ℕ)
    (hx : ∀ n : ℕ, ∃ y : G, y ^ (ℓ ^ n) = x ^ m) :
    f x ^ (m * (ℓ - 1)) = 1 := by
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  cases n with
  | zero =>
    haveI : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ n =>
    obtain ⟨y,hy⟩ := hx n
    let t := (PadicInt.toZModPow (p:=ℓ) (n+1)).toMonoidHom
    have ht := ZMod.pow_totient (Units.map t (f y))
    rw [Nat.totient_prime_pow_succ (Fact.out : ℓ.Prime) n,pow_mul,← map_pow,← map_pow f,
      hy,map_pow f,← map_pow,← pow_mul] at ht
    rw [← map_one (Units.map t)] at ht
    exact congrArg Units.val ht

end ArtinCoordinates

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.DeleteFiniteCoordinates
section


/-! # Projection away from a finite family of factors -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

namespace SinglePlace.Induction.UnitProduct
open Filter Topology
open scoped Classical
variable {I : Type v} [DecidableEq I] {U : I → Type u} [∀ i, CommGroup (U i)] [∀ i, TopologicalSpace (U i)]

def delete (U : I → Type u) [∀ i, CommGroup (U i)] (s : Finset I) :
    (∀ i, U i) →* (∀ i, U i) where
  toFun x i := if i ∈ s then 1 else x i
  map_one' := by ext i; simp
  map_mul' := by intro x y; ext i; by_cases h : i ∈ s <;> simp [h]

omit [∀ i, TopologicalSpace (U i)] in
theorem delete_part (x : ∀ i, U i) (s : Finset I) : delete U s x * part x s = x := by
  funext i
  rw [Pi.mul_apply,part_apply]
  change (if i ∈ s then 1 else x i) * _ = _
  split <;> simp

omit [∀ i, TopologicalSpace (U i)] in
theorem delete_single (s : Finset I) (i : I) (x : U i) :
    delete U s (Pi.mulSingle i x) = if i ∈ s then 1 else Pi.mulSingle i x := by
  funext j
  change (if j ∈ s then 1 else Pi.mulSingle i x j) = _
  by_cases h : j = i
  · subst j
    split <;> simp
  by_cases hi : i ∈ s <;> simp [hi,Pi.mulSingle_eq_of_ne h]

theorem continuous_delete (s : Finset I) : Continuous (delete U s) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : ∀ i, U i ↦ if i ∈ s then 1 else x i)
  by_cases hi : i ∈ s
  · simp only [if_pos hi]
    exact continuous_const
  simp only [if_neg hi]
  exact continuous_apply i

end SinglePlace.Induction.UnitProduct
end BUFM.PositiveBG

end
end


-- Positive.OpenKernelFromFiniteOrder
section


/-! # Local constancy from bounded exponent on a product of units -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

namespace SinglePlace.Induction.UnitProduct
open Filter Topology
open scoped Classical
variable {I : Type v} {U : I → Type u} [∀ i, CommGroup (U i)] [∀ i, TopologicalSpace (U i)]

variable {ℓ : ℕ} [Fact ℓ.Prime]

open Polynomial

theorem open_kernel {X : Type v} [Group X] [TopologicalSpace X] (ν : X →* ℤ_[ℓ]ˣ)
    (hc : Continuous ((Units.coeHom ℤ_[ℓ]).comp ν))
    {N : ℕ} (hN : 0 < N) (ht : ∀ x, ν x ^ N = 1) :
    (ν.ker : Set X) ∈ 𝓝 (1 : X) := by
  have hfin := finite_setOf_isRoot (X_pow_sub_C_ne_zero hN (1 : ℤ_[ℓ]))
  have hop := (hfin.diff (t:={1})).isClosed.isOpen_compl.preimage hc
  have ho := hop.mem_nhds (x:=(1:X)) (by simp)
  apply Filter.mem_of_superset ho
  intro y hy
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  by_contra h
  exact hy ⟨by
    change IsRoot _ (ν y).val
    simp [IsRoot,← Units.val_pow_eq_pow_val,ht],h⟩

theorem locally_constant {X : Type v} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    {B : Type w} [Group B] (χ : X →* B) (hχ : (χ.ker : Set X) ∈ 𝓝 (1 : X)) :
    IsLocallyConstant χ := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ht : ContinuousAt (fun y ↦ y / x) x := by
    simp only [div_eq_mul_inv]
    exact (continuous_id.mul continuous_const).continuousAt
  filter_upwards [ht.preimage_mem_nhds (by simpa using hχ : (χ.ker : Set X) ∈ 𝓝 (x/x))]
    with y hy
  exact div_eq_one.mp ((map_div χ y x).symm.trans hy)

end SinglePlace.Induction.UnitProduct
end BUFM.PositiveBG

end
end


-- Positive.UniformOrderOnLocalFactors
section



/-! # A common exponent off the coefficient prime -/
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

def LocalRoots (A : ArtinCoordinates D P) : Prop :=
  ∀ v : Place D, Primes.below v ≠ ℓ → ∀ x ∈ A.unit v, ∀ n : ℕ,
    ∃ y : Ideles D, y ^ (ℓ ^ n) = x ^ (Primes.norm v - 1)

theorem Corresponds.uniform_order (h : A.Corresponds μ ν)
    (hr : A.LocalRoots) (hf : FiniteRamification μ) :
    ∃ N : ℕ, 0 < N ∧ ∀ v : Place D, Primes.below v ≠ ℓ →
      ∀ x ∈ A.unit v, ν x ^ N = 1 := by
  obtain ⟨Z,hZ,hμ⟩ := hf
  let t := fun v : Place D ↦ (Primes.norm v - 1) * (ℓ - 1)
  refine ⟨∏ v ∈ hZ.toFinset, t v,Finset.prod_pos (fun v _ ↦ ?_),?_⟩
  · exact Nat.mul_pos (Nat.sub_pos_of_lt (positive_norm v))
      (Nat.sub_pos_of_lt (Fact.out : ℓ.Prime).one_lt)
  intro v hv u hu
  by_cases hm : v ∈ Z
  · obtain ⟨r,e⟩ := Finset.dvd_prod_of_mem t (hZ.mem_toFinset.mpr hm)
    rw [e,pow_mul,show ν u ^ t v = 1 from bounded_power ν _ _ (hr v hv u hu),one_pow]
  obtain ⟨w,hw,g,hg,he⟩ := A.inertia v u hu
  rw [h u g he,hμ v hm w hw g hg,one_pow]

end ArtinCoordinates

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.FullLocalUnitGroup
section






/-! # The open product of local unit groups and its factors away from the comparison prime -/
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

structure UnitGroup (A : ArtinCoordinates D P) where
  put : (∀ v, A.unit v) →* Ideles D
  cont : Continuous put
  opened : IsOpenMap put
  single : ∀ v (x : A.unit v), put (Pi.mulSingle v x) = x.val
  coord : ∀ x : ∀ v, A.unit v, ∀ τ : D →ₐ[ℚ] C,
    x (P.atField τ.toRingHom) = 1 → A.eval τ (put x) = 1

def aboveEll (D : Type u) [Field D] [NumberField D] (ℓ : ℕ) :=
  (RationalSet.finite D (Set.finite_singleton ℓ)).toFinset

omit [Fact ℓ.Prime] in
theorem above_iff (v : Place D) : v ∈ aboveEll D ℓ ↔ Primes.below v = ℓ := by
  rw [aboveEll,Set.Finite.mem_toFinset]
  rfl

namespace UnitGroup
open Topology
variable (U : A.UnitGroup)

def awayPart :=
  U.put.comp (UnitProduct.delete (fun v ↦ A.unit v) (aboveEll D ℓ))

theorem away_kernel (h : A.Corresponds μ ν) (hr : A.LocalRoots)
    (hf : FiniteRamification μ) (hc : Continuous ((Units.coeHom ℤ_[ℓ]).comp ν)) :
    ((ν.comp U.awayPart).ker : Set (∀ v, A.unit v)) ∈ 𝓝 (1 : ∀ v, A.unit v) := by
  obtain ⟨N,hN,ho⟩ := h.uniform_order hr hf
  have hc' : Continuous ((Units.coeHom ℤ_[ℓ]).comp (ν.comp U.awayPart)) :=
    hc.comp (U.cont.comp (continuous_delete _))
  apply open_kernel _ hc' hN
  apply product_order _ hc'
  intro v x
  rw [MonoidHom.comp_apply,awayPart,MonoidHom.comp_apply,delete_single]
  split
  · rw [map_one,map_one,one_pow]
  next hv =>
    refine (congrArg (fun t ↦ ν t ^ N) (U.single v x)).trans ?_
    exact ho v (mt (above_iff _).mpr hv) x.val x.prop

end UnitGroup

end ArtinCoordinates

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.UnitsOnAnOpenProduct
section


/-! # Products of units inside the units of an ambient monoid -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

namespace SinglePlace.Induction.UnitProduct
open Topology
open scoped Classical
variable {I : Type v} {R : I → Type u} [∀ i, CommMonoid (R i)] [∀ i, TopologicalSpace (R i)]
  {B : Type w} [CommMonoid B] [TopologicalSpace B] (f : (∀ i, R i) →* B)

def liftUnits : (∀ i, (R i)ˣ) →* Bˣ where
  toFun x := Units.mkOfMulEqOne (f (fun i ↦ (x i).val)) (f (fun i ↦ ↑(x i)⁻¹))
    (by rw [← map_mul,show (fun i ↦ (x i).val) * (fun i ↦ ↑(x i)⁻¹) = 1 by
          funext i; exact (x i).val_inv,map_one])
  map_one' := Units.ext (map_one f)
  map_mul' _ _ := Units.ext (map_mul f _ _)

omit [∀ i, TopologicalSpace (R i)] [TopologicalSpace B] in
theorem injective_lift (hf : Function.Injective f) : Function.Injective (liftUnits f) := by
  intro x y h
  have e : (fun i ↦ (x i).val) = (fun i ↦ (y i).val) := hf (congrArg Units.val h)
  exact funext fun i ↦ Units.ext (congrFun e i)

omit [∀ i, TopologicalSpace (R i)] [TopologicalSpace B] in
theorem range_lift (hf : Function.Injective f) : Set.range (liftUnits f) =
    Units.val ⁻¹' (Set.range f) ∩ (fun t : Bˣ ↦ (t⁻¹).val) ⁻¹' (Set.range f) := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  have huv : u*v = 1 := hf (by rw [map_mul,hu,hv,map_one]; exact x.val_inv)
  exact ⟨fun i ↦ Units.mkOfMulEqOne (u i) (v i) (congrFun huv i),Units.ext hu⟩

theorem continuous_lift (hf : Continuous f) : Continuous (liftUnits f) := by
  apply Units.continuous_iff.mpr
  exact ⟨hf.comp (continuous_pi fun i ↦ Units.continuous_val.comp (continuous_apply i)),
    hf.comp (continuous_pi fun i ↦ Units.continuous_coe_inv.comp (continuous_apply i))⟩

end SinglePlace.Induction.UnitProduct
end BUFM.PositiveBG

end
end


-- Positive.IntegralUnitsAreOpen
section


/-! # The product of integral unit groups embeds as an open subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

namespace SinglePlace.Induction.UnitProduct
open Topology
open scoped Classical
variable {I : Type v} {R : I → Type u} [∀ i, CommMonoid (R i)] [∀ i, TopologicalSpace (R i)]
  {B : Type w} [CommMonoid B] [TopologicalSpace B] (f : (∀ i, R i) →* B)

theorem through_lift {X : Type*} [TopologicalSpace X] {g : X → ∀ i, (R i)ˣ}
    (hf : IsEmbedding f) (h : Continuous (liftUnits f ∘ g)) : Continuous g := by
  obtain ⟨h₁,h₂⟩ := Units.continuous_iff.mp h
  have hv : Continuous (fun x i ↦ (g x i).val) := hf.continuous_iff.mpr h₁
  have hw : Continuous (fun x i ↦ ((g x i)⁻¹).val) := hf.continuous_iff.mpr h₂
  apply continuous_pi
  intro i
  exact Units.continuous_iff.mpr ⟨(continuous_apply i).comp hv,(continuous_apply i).comp hw⟩

theorem open_embedding_lift (hf : IsOpenEmbedding f) : IsOpenEmbedding (liftUnits f) := by
  let e := Equiv.ofInjective _ (injective_lift f hf.injective)
  have hg : Continuous e.symm := by
    apply through_lift f hf.isEmbedding
    have h : liftUnits f ∘ e.symm = Subtype.val := by
      funext x
      exact congrArg Subtype.val (e.apply_symm_apply x)
    rw [h]
    exact continuous_subtype_val
  let E : (∀ i, (R i)ˣ) ≃ₜ Set.range (liftUnits f) :=
    { toEquiv := e
      continuous_toFun := (continuous_lift f hf.continuous).subtype_mk _
      continuous_invFun := hg }
  constructor
  · exact IsEmbedding.subtypeVal.comp E.isEmbedding
  rw [range_lift f hf.injective]
  exact (hf.isOpen_range.preimage Units.continuous_val).inter
    (hf.isOpen_range.preimage Units.continuous_coe_inv)

end SinglePlace.Induction.UnitProduct
end BUFM.PositiveBG

end
end


-- Positive.RecognizeLocalFactors
section


/-! # Local subgroups recovered from an open embedding of a product -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

namespace SinglePlace.Induction.UnitProduct
open Topology
variable {I : Type v} [DecidableEq I] {U : I → Type u} [∀ i, CommGroup (U i)]
  [∀ i, TopologicalSpace (U i)] {G : Type w} [CommGroup G] [TopologicalSpace G]
  {F : (∀ i, U i) →* G} {W : I → Subgroup G}

structure Presents (F : (∀ i, U i) →* G) (W : I → Subgroup G) : Prop where
  opened : IsOpenEmbedding F
  image : ∀ i (x : G), x ∈ W i ↔ ∃ u : U i, F (Pi.mulSingle i u) = x

theorem continuous_single (i : I) : Continuous (Pi.mulSingle (f:=U) i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [Pi.mulSingle_eq_same]
    exact continuous_id
  simp only [Pi.mulSingle_eq_of_ne h]
  exact continuous_const

namespace Presents
variable (h : Presents F W)

include h in
theorem factor (i : I) :
    ∃ e : U i ≃* W i, (∀ u, (e u).val = F (Pi.mulSingle i u)) ∧
      Continuous e ∧ Continuous e.symm := by
  let f : U i →* G :=
    { toFun := fun u ↦ F (Pi.mulSingle i u)
      map_one' := by rw [Pi.mulSingle_one,map_one]
      map_mul' := by intro x y; rw [Pi.mulSingle_mul,map_mul] }
  let g := f.codRestrict (W i) (fun u ↦ (h.image i _).mpr ⟨u,rfl⟩)
  have hg : Function.Bijective g := by
    constructor
    · exact fun _ _ he ↦ Pi.mulSingle_injective U i
        (h.opened.injective (congrArg Subtype.val he))
    intro x
    obtain ⟨u,hu⟩ := (h.image i x).mp x.prop
    exact ⟨u,Subtype.ext hu⟩
  let e := MulEquiv.ofBijective g hg
  refine ⟨e,fun _ ↦ rfl,(h.opened.continuous.comp (continuous_single i)).subtype_mk _,?_⟩
  have hc : Continuous (Pi.mulSingle (f:=U) i ∘ e.symm) := by
    apply h.opened.isEmbedding.continuous_iff.mpr
    have ht : F ∘ (Pi.mulSingle (f:=U) i ∘ e.symm) = Subtype.val := by
      funext u
      exact congrArg Subtype.val (e.apply_symm_apply u)
    rw [ht]
    exact continuous_subtype_val
  simpa only [Function.comp_def,Pi.mulSingle_eq_same] using (continuous_apply i).comp hc
end Presents

end SinglePlace.Induction.UnitProduct
end BUFM.PositiveBG

end
end


-- Positive.AssembleUnitFactors
section


/-! # Assembling the local subgroups into their product -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

namespace SinglePlace.Induction.UnitProduct
open Topology
variable {I : Type v} [DecidableEq I] {U : I → Type u} [∀ i, CommGroup (U i)]
  [∀ i, TopologicalSpace (U i)] {G : Type w} [CommGroup G] [TopologicalSpace G]
  {F : (∀ i, U i) →* G} {W : I → Subgroup G}

namespace Presents
theorem assembled (h : Presents F W) :
    ∃ b : (∀ i, W i) →* ∀ i, U i, Continuous b ∧ IsOpenMap b ∧
      (∀ i (x : W i), F (b (Pi.mulSingle i x)) = x.val) ∧
      (∀ x i, x i = 1 → b x i = 1) := by
  choose e he hc hd using h.factor
  let b := (MulEquiv.piCongrRight fun i ↦ (e i).symm).toMonoidHom
  let t := Homeomorph.piCongrRight fun i ↦
    (⟨(e i).symm.toEquiv,hd i,hc i⟩ : W i ≃ₜ U i)
  refine ⟨b,t.continuous,t.isOpenMap,?_,?_⟩
  · intro i x
    have ht : b (Pi.mulSingle i x) = Pi.mulSingle i ((e i).symm x) := by
      funext j
      change (e j).symm (Pi.mulSingle (f:=fun v ↦ ↥(W v)) i x j) = Pi.mulSingle (f:=U) i ((e i).symm x) j
      by_cases hji : j = i
      · subst j
        rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
      rw [Pi.mulSingle_eq_of_ne hji,Pi.mulSingle_eq_of_ne hji,map_one]
    rw [ht,← he,(e i).apply_symm_apply]
  intro x i hi
  exact (congrArg (e i).symm hi).trans (map_one _)
end Presents

end SinglePlace.Induction.UnitProduct
end BUFM.PositiveBG

end
end


-- Positive.IntegralFiniteAdeles
section


/-! # Integral finite adeles indexed by the nonzero primes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

namespace SinglePlace.Induction
open NumberField IsDedekindDomain Topology
open scoped NumberField Classical QuadraticData
namespace FiniteUnits
variable {D : Type u} [Field D] [NumberField D]
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 3800000

abbrev spectrum (v : Place D) : HeightOneSpectrum (𝓞 D) :=
  ⟨v.val,v.prop.1,v.prop.2⟩

abbrev place (v : HeightOneSpectrum (𝓞 D)) : Place D := ⟨v.asIdeal,v.isPrime,v.ne_bot⟩

abbrev integers (v : Place D) := ↥((spectrum v).adicCompletionIntegers D)

abbrev completion (v : HeightOneSpectrum (𝓞 D)) := v.adicCompletion D

abbrev ball (v : HeightOneSpectrum (𝓞 D)) : Set (completion v) :=
  v.adicCompletionIntegers D

def reindex (D : Type u) [Field D] [NumberField D] :
    (∀ v : Place D, integers v) ≃ₜ (∀ v : HeightOneSpectrum (𝓞 D), ↥(ball v)) where
  toFun x v := x (place v)
  invFun x v := x (spectrum v)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_apply (place i)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (spectrum i)

def inclusion (D : Type u) [Field D] [NumberField D] :
    (∀ v : Place D, integers v) →* FiniteAdeleRing (𝓞 D) D where
  toFun x := RestrictedProduct.structureMap completion ball Filter.cofinite (reindex D x)
  map_one' := FiniteAdeleRing.ext D fun _ ↦ rfl
  map_mul' _ _ := FiniteAdeleRing.ext D fun _ ↦ rfl

theorem inclusion_open (D : Type u) [Field D] [NumberField D] :
    IsOpenEmbedding (inclusion D) := by
  have h : ∀ v : HeightOneSpectrum (𝓞 D), IsOpen (ball v) := fun _ ↦
    Valued.valuationSubring_isOpen _
  exact (RestrictedProduct.isOpenEmbedding_structureMap h).comp (reindex D).isOpenEmbedding

end FiniteUnits

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.UnitMapOnFiniteIdeles
section



/-! # The actual product of completed unit groups in the finite ideles -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

namespace SinglePlace.Induction
open NumberField IsDedekindDomain Topology
open scoped NumberField Classical QuadraticData
namespace FiniteUnits
variable {D : Type u} [Field D] [NumberField D]
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 3800000

open UnitProduct

def integralUnits (D : Type u) [Field D] [NumberField D] :
    (∀ v : Place D, (integers v)ˣ) →* Ideles D :=
  liftUnits (R:=fun v : Place D ↦ integers v) (B:=FiniteAdeleRing (𝓞 D) D) (inclusion D)

theorem integralUnits_open (D : Type u) [Field D] [NumberField D] :
    IsOpenEmbedding (integralUnits D) := by
  have h := open_embedding_lift (R:=fun v : Place D ↦ integers v) (B:=FiniteAdeleRing (𝓞 D) D) (inclusion D) (inclusion_open D)
  exact h

theorem integralUnits_eval (x : ∀ v : Place D, (integers v)ˣ) (v : Place D) :
    (integralUnits D x).val (spectrum v) = (x v).val.val := rfl

def single (v : Place D) : (integers v)ˣ →* Ideles D where
  toFun u := integralUnits D (Pi.mulSingle v u)
  map_one' := by rw [Pi.mulSingle_one,map_one]
  map_mul' := by intro x y; rw [Pi.mulSingle_mul,map_mul]

theorem presents_single (D : Type u) [Field D] [NumberField D] :
    Presents (integralUnits D) (fun v ↦ (single v).range) :=
  ⟨integralUnits_open D,fun _ _ ↦ Iff.rfl⟩

end FiniteUnits

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.UnitsFromTheCompletion
section


/-! # The local fields that occur in the Artin map -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

namespace SinglePlace.Induction
open NumberField IsDedekindDomain Topology
open scoped NumberField Classical QuadraticData
namespace FiniteUnits
variable {D : Type u} [Field D] [NumberField D]
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 3800000

open IsLocalRing Primes

def CompletionLaws (D : Type u) [Field D] [NumberField D] : Prop :=
  ∀ v : Place D, HenselianRing (integers v) (maximalIdeal (integers v)) ∧
    Nonempty (ResidueField (integers v) ≃+* (OK D ⧸ v.val))

theorem root_off {ℓ : ℕ} [Fact ℓ.Prime] (h : CompletionLaws D)
    (v : Place D) (hv : Primes.below v ≠ ℓ) (x : (integers v)ˣ) (n : ℕ) :
    ∃ y : (integers v)ˣ, y ^ (ℓ ^ n) = x ^ (Primes.norm v - 1) := by
  obtain ⟨hh,⟨e⟩⟩ := h v
  haveI : HenselianRing (integers v) (maximalIdeal (integers v)) := hh
  have hp : (ℓ : ResidueField (integers v)) ≠ 0 := by
    intro hn
    haveI := v.prop.1
    apply hv
    exact CharP.ringChar_of_prime_eq_zero (Fact.out : ℓ.Prime)
      (by rw [← map_natCast e,hn,map_zero])
  rw [Primes.norm,← Nat.card_congr e.toEquiv]
  exact unit_after_residue_power (by rw [Nat.cast_pow]; exact pow_ne_zero _ hp) x

end FiniteUnits

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.FinitePlaceIntegerRing
section



/-! # Hensel's lemma and the residue map at an actual finite adele factor -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.FiniteUnits
open IsLocalRing NumberField IsDedekindDomain HeightOneSpectrum Topology Filter
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 530000

variable {K : Type u} [Field K] [NumberField K] (v : Place K)
open LocalIntegers

abbrev fieldAt := (spectrum v).adicCompletion K
abbrev intoField := algebraMap K (fieldAt v)
abbrev intoRing := algebraMap (𝓞 K) (integers v)

theorem compatible (a : 𝓞 K) : (intoRing v a).val = intoField v a.val := rfl

theorem global_value (x : K) : W (fieldAt v) (intoField v x) = (spectrum v).valuation K x :=
  (spectrum v).valuedAdicCompletion_eq_valuation' x

theorem henselian : HenselianRing (integers v) (maximalIdeal (integers v)) := by
  obtain ⟨π,hπ⟩ := (spectrum v).valuation_exists_uniformizer K
  have hp : W (fieldAt v) (intoField v π) = radius := (global_value v π).trans hπ
  let x : D (fieldAt v) := ⟨intoField v π,hp.le.trans radius_lt.le⟩
  haveI : IsAdicComplete (maximalIdeal (integers v)) (integers v) :=
    LocalIntegers.complete (π:=x) hp
  infer_instance

def modPlace : 𝓞 K →+* ResidueField (integers v) :=
  (residue _).comp (intoRing v)

theorem vanishes (a : 𝓞 K) : modPlace v a = 0 ↔ a ∈ v.val := by
  rw [modPlace,RingHom.comp_apply,residue_eq_zero_iff]
  refine (Valuation.mem_maximalIdeal_iff (fieldAt v) (W (fieldAt v)) (a:=intoRing v a)).trans ?_
  change W (fieldAt v) (intoField v a.val) < 1 ↔ _
  rw [global_value]
  exact ((spectrum v).valuation_lt_one_iff_dvd (K:=K) a).trans Ideal.dvd_span_singleton

theorem approximate (x : integers v) :
    ∃ t : K, W (fieldAt v) (intoField v t - x.val) < 1 := by
  have he : {y : fieldAt v | W (fieldAt v) (y - x.val) < 1} ∈ 𝓝 x.val :=
    Valued.mem_nhds.mpr ⟨1,Set.Subset.rfl⟩
  obtain ⟨t,ht⟩ := UniformSpace.Completion.denseRange_coe.mem_nhds he
  exact ⟨(WithVal.equiv ((spectrum v).valuation K)) t,ht⟩

end BUFM.PositiveBG.SinglePlace.Induction.FiniteUnits

end
end
