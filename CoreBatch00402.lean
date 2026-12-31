import CoreBatch00369
import Mathlib.LinearAlgebra.Dual.Lemmas
import CoreBatch00364
import CoreBatch00327
import CoreBatch00280
import CoreBatch00113
import CoreBatch00287


-- Positive.MaximalSolvableSubgroupsWithIrreducibleUnderlyingVariety
section


/-! # Maximal solvable subgroups with irreducible underlying variety -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

def geometricSoluble (B : Subgroup (GL ι k)) : Prop :=
  hull B = B ∧ (equations B).IsPrime ∧ IsSolvable B

def geometricBorel (H B : Subgroup (GL ι k)) : Prop :=
  geometricSoluble B ∧ B ≤ H ∧
    ∀ L, B ≤ L → L ≤ H → geometricSoluble L → L ≤ B

theorem geometricSoluble_iff (B : Subgroup (GL ι k)) :
    geometricSoluble B ↔ Soluble B :=
  ⟨fun h ↦ ⟨h.1,connectedOfPrime h.2.1,h.2.2⟩,
   fun h ↦ ⟨h.closed,primeOfConnected h.closed h.connected,h.soluble⟩⟩

theorem geometricBorel_iff (H B : Subgroup (GL ι k)) :
    geometricBorel H B ↔ Borel H B := by
  constructor
  · rintro ⟨hs,hB,hm⟩
    exact ⟨(geometricSoluble_iff B).mp hs,hB,
      fun L hl hL hs' ↦ hm L hl hL ((geometricSoluble_iff L).mpr hs')⟩
  · intro h
    exact ⟨(geometricSoluble_iff B).mpr h.toSoluble,h.sub,
      fun L hl hL hs ↦ h.maximal L hl hL ((geometricSoluble_iff L).mp hs)⟩

def trivialUnipotentRadical (H : Subgroup (GL ι k)) : Prop :=
  ∀ U : Subgroup (GL ι k), U ≤ H → hull U = U → (equations U).IsPrime →
    H ≤ U.normalizer → (∀ x ∈ U, IsNilpotent (action x - 1)) → U = ⊥

theorem noUnipotent_trivialUnipotentRadical (h : NoUnipotent H) : trivialUnipotentRadical H :=
  fun U hu _ _ hn ht ↦ h U hu hn ht
end Components
end BUFM.SingleBlock

end
end


-- Positive.BorelSubgroupsAndCentralProductsOnIrreducibleMatrixGroups
section


/-! # Triangularization, conjugacy, covering and the central product -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

/-- Rational point forms of Milne, Algebraic Groups (2017),
6.20(b), 16.30, 17.9(b), 17.34, 21.60 and its proof. -/
structure GeometricLaws.{a} : Prop where
  triangular : ∀ {k ι : Type a} [Field k] [IsAlgClosed k]
    [Fintype ι] [LinearOrder ι] [Nonempty ι] (B : Subgroup (GL ι k)), geometricSoluble B →
    ∃ P : GL ι k, ∀ A ∈ B, (P⁻¹*A*P).val.BlockTriangular id
  conjugate : ∀ {k ι : Type a} [Field k] [IsAlgClosed k]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (H : Subgroup (GL ι k)),
    hull H = H → (equations H).IsPrime → ∀ L S, geometricBorel H L →
    geometricBorel H S → ∃ x ∈ H, pre x S = L
  cover : ∀ {k ι : Type a} [Field k] [IsAlgClosed k]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (H : Subgroup (GL ι k)),
    hull H = H → (equations H).IsPrime → ∀ a ∈ H, ∃ B, geometricBorel H B ∧ a ∈ B
  product : ∀ {k ι : Type a} [Field k] [IsAlgClosed k]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (H : Subgroup (GL ι k)),
    hull H = H → (equations H).IsPrime → trivialUnipotentRadical H →
    ∀ a ∈ H, ∃ z ∈ H, (∀ y ∈ H, Commute z y) ∧ ∃ d ∈ ⁅H,H⁆, a = z*d

theorem GeometricLaws.laws (L : GeometricLaws.{u}) : BorelLaws.{u} where
  triangular B h := by
    obtain ⟨P,hP⟩ := L.triangular B ((geometricSoluble_iff B).mpr h)
    exact ⟨P,fun i A ha ↦ (upper_flag A P).mp (hP A ha) i⟩
  conjugate H hc ht B C hB hC :=
    L.conjugate H hc (primeOfConnected hc ht) B C
      ((geometricBorel_iff _ _).mpr hB) ((geometricBorel_iff _ _).mpr hC)
  cover H hc ht a ha := by
    obtain ⟨B,hB,hm⟩ := L.cover H hc (primeOfConnected hc ht) a ha
    exact ⟨B,(geometricBorel_iff _ _).mp hB,hm⟩
  product H hc ht hu a ha := by
    obtain ⟨z,hz,hc',d,hd,he⟩ := L.product H hc (primeOfConnected hc ht)
      (noUnipotent_trivialUnipotentRadical hu) a ha
    exact ⟨z⁻¹,H.inv_mem hz,fun x hx ↦ (hc' x hx).inv_left,
      by rw [he, inv_mul_cancel_left]; exact hd⟩
end Components
end BUFM.SingleBlock

end
end


-- Positive.FiniteValuedFunctionsOnAnIrreducibleMatrixGroup
section


/-! # Constancy of finite-valued regular functions on a matrix group -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Kolchin
open Finset
variable {D : Subgroup H} {V : Type u} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : H →* Module.End k V}

def ConstantOnFinite (D : Subgroup H) : Prop :=
  ∀ (p : Pol ι k) (T : Finset k), (∀ x ∈ D, plug x.val p ∈ T) →
    ∀ x ∈ D, plug x.val p = plug 1 p

theorem constant_top (h : (equations H).IsPrime) : ConstantOnFinite (⊤ : Subgroup H) := by
  intro p T hp x _
  have ht : (∏ a ∈ T, (p - C a)) ∈ equations H := by
    intro y hy
    rw [map_prod]
    refine prod_eq_zero (hp ⟨y,hy⟩ (Subgroup.mem_top _)) ?_
    rw [map_sub,show plug y (C (plug y p)) = plug y p from aeval_C (coords y) _]
    exact sub_self _
  obtain ⟨a,_,ha⟩ := Ideal.IsPrime.prod_mem_iff.mp ht
  have hv (y : GL ι k) (hy : y ∈ H) : plug y p = a := by
    have he := ha y hy
    rw [map_sub,show plug y (C a) = a from aeval_C (coords y) a] at he
    exact sub_eq_zero.mp he
  exact (hv _ x.property).trans (hv 1 H.one_mem).symm

theorem ConstantOnFinite.pull (h : ConstantOnFinite D) {f : GL ι k → GL ι k}
    (hf : Morph f) (p : Pol ι k) (T : Finset k)
    (hp : ∀ x ∈ D, plug (f x.val) p ∈ T) (x : H) (hx : x ∈ D) :
    plug (f x.val) p = plug (f 1) p := by
  obtain ⟨q,hq⟩ := hf.pull p
  simp only [← hq] at hp ⊢
  exact h q T hp x hx

end Kolchin
end Components
end BUFM.SingleBlock

end
end


-- Positive.EveryDerivedSubgroupHasConstantFiniteValuedFunctions
section


/-! # Finite-valued regular functions on the derived series -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Kolchin
open Finset
variable {D : Subgroup H} {V : Type u} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : H →* Module.End k V}

def periods (D : Subgroup H) (p : Pol ι k) : Subgroup H where
  carrier := {g | g ∈ D ∧ ∀ x ∈ D, plug (g*x : H).val p = plug x.val p}
  one_mem' := ⟨D.one_mem,by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨D.mul_mem ha.1 hb.1,fun x hx ↦ ?_⟩
    rw [mul_assoc,ha.2 _ (D.mul_mem hb.1 hx),hb.2 _ hx]
  inv_mem' {a} ha := by
    refine ⟨D.inv_mem ha.1,fun x hx ↦ ?_⟩
    have h := ha.2 (a⁻¹*x) (D.mul_mem (D.inv_mem ha.1) hx)
    rw [mul_inv_cancel_left] at h
    exact h.symm

theorem ConstantOnFinite.derived (h : ConstantOnFinite D) : ConstantOnFinite ⁅D,D⁆ := by
  intro p T hp x hx
  have hs : ⁅D,D⁆ ≤ periods ⁅D,D⁆ p := by
    refine Subgroup.commutator_le.mpr (fun a ha b hb ↦ ?_)
    refine ⟨Subgroup.commutator_mem_commutator ha hb,?_⟩
    intro y hy
    have hm : Morph (fun u ↦ ⁅u,b.val⁆ * y.val) := by
      simp only [commutatorElement_def]
      exact (((morph_id.mul (morph_const _)).mul morph_id.inv).mul
        (morph_const _)).mul (morph_const _)
    have he := h.pull hm p T
      (fun t ht ↦ hp (⁅t,b⁆*y) (Subgroup.mul_mem _ (Subgroup.commutator_mem_commutator ht hb) hy))
      a ha
    rw [commutatorElement_one_left,one_mul] at he
    exact he
  have he := (hs hx).2 (1 : H) (Subgroup.one_mem _)
  rw [mul_one] at he
  exact he

theorem constant_derived (h : (equations H).IsPrime) (n : ℕ) :
    ConstantOnFinite (derivedSeries H n) := by
  induction n with
  | zero => exact constant_top h
  | succ n ih => exact ih.derived

end Kolchin
end Components
end BUFM.SingleBlock

end
end


-- Positive.PolynomialCoefficientsDetectFiniteOrbitsOfScalars
section



/-! # Separating the finite scalar orbits by matrix coefficients -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Kolchin
open Finset
variable {D : Subgroup H} {V : Type u} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : H →* Module.End k V}

def Regular (ρ : H →* Module.End k V) : Prop :=
  ∀ (v : V) (l : Module.Dual k V), ∃ p : Pol ι k, ∀ x : H, plug x.val p = l (ρ x v)

theorem ConstantOnFinite.orbit (h : ConstantOnFinite D) (hr : Regular ρ)
    {F : GL ι k → GL ι k} (hf : Morph F) (f : H → H)
    (he : ∀ x, F x.val = (f x).val) (v : V) (T : Finset k)
    (ht : ∀ x ∈ D, ∃ a ∈ T, ρ (f x) v = a • v) :
    ∀ x ∈ D, ρ (f x) v = ρ (f 1) v := by
  intro x hx
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro l
  obtain ⟨p,hp⟩ := hr v l
  rw [map_sub,sub_eq_zero,← hp,← hp,← he,← he]
  apply h.pull hf p (T.image fun a ↦ l (a • v)) _ x hx
  intro y hy
  obtain ⟨a,ha,hu⟩ := ht y hy
  rw [he,hp,hu]
  exact mem_image_of_mem _ ha

end Kolchin
end Components
end BUFM.SingleBlock

end
end


-- Positive.IrreducibleFamiliesOfInvertibleMatrices
section


/-! # Nonempty principal opens on irreducible matrix families -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace IrreducibleFamilies
open Finset
variable {U W : Set (GL ι k)} {G : Subgroup (GL ι k)} {x y : GL ι k}

def Meets (U : Set (GL ι k)) :=
  ∀ (p q : Pol ι k), ∀ x ∈ U, ∀ y ∈ U, plug x p ≠ 0 → plug y q ≠ 0 →
    ∃ z ∈ U, plug z p ≠ 0 ∧ plug z q ≠ 0

theorem of_prime (h : (equations H).IsPrime) : Meets (H : Set (GL ι k)) := by
  intro p q x hx y hy hp hq
  by_contra! hc
  have he : p*q ∈ equations H := by
    intro z hz
    rw [map_mul]
    by_cases ht : plug z p = 0
    · rw [ht,zero_mul]
    rw [hc z hz ht,mul_zero]
  exact (h.mem_or_mem he).elim (fun h' ↦ hp (h' x hx)) (fun h' ↦ hq (h' y hy))

theorem Meets.prime (h : Meets (H : Set (GL ι k))) : (equations (hull H)).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨?_,?_⟩
  · intro he
    have h₁ : (1 : Pol ι k) ∈ equations (hull H) := he.symm ▸ Submodule.mem_top
    exact one_ne_zero ((map_one (plug (1 : GL ι k))).symm.trans (h₁ 1 (hull H).one_mem))
  intro p q hpq
  by_contra! hn
  have exist (p : Pol ι k) (hp : p ∉ equations (hull H)) : ∃ x ∈ H, plug x p ≠ 0 := by
    by_contra! ht
    exact hp (fun _ hx ↦ hx _ ht)
  obtain ⟨x,hx,hp⟩ := exist p hn.1
  obtain ⟨y,hy,hq⟩ := exist q hn.2
  obtain ⟨z,hz,hp',hq'⟩ := h p q _ hx _ hy hp hq
  exact mul_ne_zero hp' hq' ((map_mul _ p q).symm.trans (hpq z (le_hull _ hz)))

theorem Meets.image (h : Meets U) {f : GL ι k → GL ι k} (hf : Morph f) :
    Meets (f '' U) := by
  rintro p q _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hp hq
  obtain ⟨a,ha⟩ := hf.pull p
  obtain ⟨b,hb⟩ := hf.pull q
  rw [← ha] at hp
  rw [← hb] at hq
  obtain ⟨z,hz,h₁,h₂⟩ := h a b x hx y hy hp hq
  exact ⟨_,⟨z,hz,rfl⟩,by rwa [← ha],by rwa [← hb]⟩

end IrreducibleFamilies
end Components
end BUFM.SingleBlock

end
end


-- Positive.ProductsOfIrreducibleFamiliesAndTheirJoinAtTheIdentity
section


/-! # Products of families through the identity -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace IrreducibleFamilies
open Finset
variable {U W : Set (GL ι k)} {G : Subgroup (GL ι k)} {x y : GL ι k}

theorem Meets.mul (h : Meets U) (k' : Meets W) : Meets (Set.image2 (· * ·) U W) := by
  rintro p q _ ⟨a,ha,b,hb,rfl⟩ _ ⟨c,hc,d,hd,rfl⟩ hp hq
  obtain ⟨r,hr⟩ := (morph_id.mul (morph_const b)).pull p
  obtain ⟨s,hs⟩ := (morph_id.mul (morph_const d)).pull q
  obtain ⟨x,hx,h₁,h₂⟩ := h r s a ha c hc (by rwa [hr]) (by rwa [hs])
  rw [hr] at h₁
  rw [hs] at h₂
  obtain ⟨t,ht⟩ := ((morph_const x).mul morph_id).pull p
  obtain ⟨v,hv⟩ := ((morph_const x).mul morph_id).pull q
  obtain ⟨y,hy,h₃,h₄⟩ := k' t v b hb d hd (by rwa [ht]) (by rwa [hv])
  exact ⟨_,⟨x,hx,y,hy,rfl⟩,by rwa [ht] at h₃,by rwa [hv] at h₄⟩

def Through (G : Subgroup (GL ι k)) (x : GL ι k) :=
  ∃ U : Set (GL ι k), U ⊆ G ∧ 1 ∈ U ∧ x ∈ U ∧ Meets U

theorem Through.one (G : Subgroup (GL ι k)) : Through G 1 := by
  refine ⟨{1},Set.singleton_subset_iff.mpr G.one_mem,rfl,rfl,?_⟩
  rintro p q x (rfl : x = 1) y (rfl : y = 1) hp hq
  exact ⟨_,rfl,hp,hq⟩

theorem Through.mul (hx : Through G x) (hy : Through G y) : Through G (x*y) := by
  obtain ⟨U,hU,h₁,hx,hm⟩ := hx
  obtain ⟨W,hW,h₂,hy,hn⟩ := hy
  refine ⟨Set.image2 (· * ·) U W,?_,⟨1,h₁,1,h₂,one_mul _⟩,⟨x,hx,y,hy,rfl⟩,hm.mul hn⟩
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact G.mul_mem (hU ha) (hW hb)

theorem Through.inv (hx : Through G x) : Through G x⁻¹ := by
  obtain ⟨U,hU,h₁,hx,hm⟩ := hx
  refine ⟨(fun x ↦ x⁻¹) '' U,?_,⟨1,h₁,inv_one⟩,⟨x,hx,rfl⟩,hm.image morph_id.inv⟩
  rintro _ ⟨a,ha,rfl⟩
  exact G.inv_mem (hU ha)

end IrreducibleFamilies
end Components
end BUFM.SingleBlock

end
end


-- Positive.TheClosureOfAMixedCommutatorHasPrimeVanishingIdeal
section


/-! # The Zariski closure of a mixed commutator subgroup -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace IrreducibleFamilies
open Finset
variable {U W : Set (GL ι k)} {G : Subgroup (GL ι k)} {x y : GL ι k}

theorem generated (h : ∀ x ∈ G, Through G x) : Meets (G : Set (GL ι k)) := by
  intro p q x hx y hy hp hq
  obtain ⟨U,hU,h₁,hx,hm⟩ := h _ hx
  obtain ⟨W,hW,h₂,hy,hn⟩ := h _ hy
  obtain ⟨z,⟨a,ha,b,hb,he⟩,h₃,h₄⟩ := hm.mul hn p q x ⟨x,hx,1,h₂,mul_one _⟩
    y ⟨1,h₁,y,hy,one_mul _⟩ hp hq
  exact ⟨z,he ▸ G.mul_mem (hU ha) (hW hb),h₃,h₄⟩

theorem commutator_prime (h : (equations H).IsPrime) (G : Subgroup (GL ι k)) :
    (equations (hull ⁅H,G⁆)).IsPrime := by
  apply Meets.prime
  apply generated
  intro x hx
  rw [Subgroup.commutator_def] at hx
  induction hx using Subgroup.closure_induction with
  | one => exact Through.one _
  | mul _ _ _ _ hx hy => exact hx.mul hy
  | inv _ _ hx => exact hx.inv
  | mem z hz =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    have hm : Morph (fun t ↦ ⁅t,y⁆) := by
      simp only [commutatorElement_def]
      exact ((morph_id.mul (morph_const _)).mul morph_id.inv).mul (morph_const _)
    refine ⟨(fun t ↦ ⁅t,y⁆) '' (H : Set (GL ι k)),?_,
      ⟨1,H.one_mem,commutatorElement_one_left y⟩,⟨x,hx,rfl⟩,(of_prime h).image hm⟩
    rintro _ ⟨t,ht,rfl⟩
    exact Subgroup.commutator_mem_commutator ht hy

end IrreducibleFamilies
end Components
end BUFM.SingleBlock

end
end


-- Positive.AConnectedComponentFromIrreducibleSubsetsThroughTheIdentity
section


/-! # The identity component as the union of irreducible subsets through one -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace IrreducibleFamilies
open Finset
variable {U W : Set (GL ι k)} {G : Subgroup (GL ι k)} {x y : GL ι k}

def component (G : Subgroup (GL ι k)) : Subgroup (GL ι k) where
  carrier := {x | Through G x}
  one_mem' := Through.one G
  mul_mem' := Through.mul
  inv_mem' := Through.inv

theorem component_le (G : Subgroup (GL ι k)) : component G ≤ G := by
  rintro _ ⟨U,hU,_,hx,_⟩
  exact hU hx

theorem component_meets (G : Subgroup (GL ι k)) : Meets (component G : Set (GL ι k)) := by
  apply generated
  rintro x ⟨U,hU,h₁,hx,hu⟩
  exact ⟨U,fun y hy ↦ ⟨U,hU,h₁,hy,hu⟩,h₁,hx,hu⟩

theorem le_component (hp : (equations H).IsPrime) (hle : H ≤ G) : H ≤ component G :=
  fun _ hx ↦ ⟨H,hle,H.one_mem,hx,of_prime hp⟩

theorem component_prime (G : Subgroup (GL ι k)) :
    (equations (hull (component G))).IsPrime :=
  (component_meets G).prime

theorem component_closed (h : hull G = G) : hull (component G) = component G :=
  le_antisymm (le_component (component_prime G) ((hull_mono (component_le G)).trans h.le))
    (le_hull _)

theorem prime_component (h : hull G = G) : (equations (component G)).IsPrime := by
  have h' := component_prime G
  rwa [component_closed h] at h'

end IrreducibleFamilies
end Components
end BUFM.SingleBlock

end
end


-- Positive.CommutationAndTheIdentityComponentOfTheCentre
section


/-! # The centralizer and the identity component of the centre are closed -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace IrreducibleFamilies
open Finset
variable {U W : Set (GL ι k)} {G : Subgroup (GL ι k)} {x y : GL ι k}

theorem equal_on_closure {f g : GL ι k → GL ι k} (hf : Morph f) (hg : Morph g)
    (h : ∀ x ∈ H, f x = g x) (hx : x ∈ hull H) : f x = g x := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  obtain ⟨a,ha⟩ := hf.pull (X (false,i,j))
  obtain ⟨b,hb⟩ := hg.pull (X (false,i,j))
  have hm : a - b ∈ equations H := by
    intro y hy
    rw [map_sub,ha,hb,h y hy,sub_self]
  have ht := hx _ hm
  rw [map_sub,ha,hb,sub_eq_zero] at ht
  exact ((show plug (f x) (X (false,i,j)) = (f x).val i j from
    aeval_X (coords (f x)) (false,i,j)).symm.trans ht).trans
      (aeval_X (coords (g x)) (false,i,j))

theorem centralizer_closed (U : Set (GL ι k)) :
    hull (Subgroup.centralizer U) = Subgroup.centralizer U := by
  refine le_antisymm ?_ (le_hull _)
  intro x hx
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  exact equal_on_closure ((morph_const y).mul morph_id) (morph_id.mul (morph_const y))
    (fun _ ht ↦ Subgroup.mem_centralizer_iff.mp ht y hy) hx

def centre (H : Subgroup (GL ι k)) := H ⊓ Subgroup.centralizer (H : Set (GL ι k))

theorem centre_closed (h : hull H = H) : hull (centre H) = centre H := by
  refine le_antisymm (le_inf ?_ ?_) (le_hull _)
  · exact (hull_mono inf_le_left).trans h.le
  exact (hull_mono inf_le_right).trans (centralizer_closed _).le

end IrreducibleFamilies
end Components
end BUFM.SingleBlock

end
end


-- Positive.NormalComplement
section


/-! # Invariant complements on restriction to a normal subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace
namespace NormalBaseChange
open Clifford
variable {G H E ι : Type u} [Group G] [Group H] [Field E]
    [Fintype ι] [LinearOrder ι] {r : G →* GL ι E}
    {W T U B : Submodule E (ι → E)}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 3800000


theorem complement (hs : Simple r.range) {D : Subgroup G} [D.Normal]
    (h : Stable (linearAction r) D T) :
    ∃ W, Stable (linearAction r) D W ∧ IsCompl T W := by
  classical
  have botStable : Stable (linearAction r) D ⊥ := by
    intro g _ x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  obtain ⟨W,⟨hw,hd⟩,hmax⟩ := (extrema
    (P:=fun X ↦ Stable (linearAction r) D X ∧ Disjoint T X) ⟨⊥,botStable,disjoint_bot_right⟩).1
  refine ⟨W,hw,isCompl_iff.mpr ⟨hd,codisjoint_iff.mpr ?_⟩⟩
  by_contra hn
  have topStable : Stable (linearAction r) D ⊤ := fun _ _ _ _ ↦ Submodule.mem_top
  obtain ⟨B,⟨hb,h₀⟩,hmin⟩ := (extrema
    (P:=fun X ↦ Stable (linearAction r) D X ∧ X ≠ ⊥)
    ⟨⊤,topStable,fun q ↦ hn (top_unique (q.le.trans bot_le))⟩).2
  obtain ⟨g,hg⟩ := translate hs hn h₀
  let Y := B.map (linearAction r g)
  have hy := hb.move g
  have hd' : Disjoint (T ⊔ W) Y := by
    rw [disjoint_iff]
    by_contra he
    have hq := hmin _ ⟨(h.sum hw).meet hy,he⟩
    have hz : (T ⊔ W) ⊓ Y = Y :=
      Submodule.eq_of_le_of_finrank_le inf_le_right ((Submodule.finrank_map_le _ _).trans hq)
    exact hg (hz.ge.trans inf_le_left)
  have ht := hmax _ ⟨hw.sum hy,disjoint_sum hd hd'⟩
  have he : W = W ⊔ Y := Submodule.eq_of_le_of_finrank_le le_sup_left ht
  exact hg ((show Y ≤ W from le_sup_right.trans he.ge).trans le_sup_right)

end NormalBaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.TensorOfLabelledLines
section


/-! # Products of rank one characters with unramified Weil parameter -/
noncomputable section
namespace BUFM.Periods.LocalComparison.Lines
open Isobaric
open scoped Classical
universe u
set_option maxHeartbeats 1300000

variable {G I S F : Type u} [Group G] [Field F] [TopologicalSpace G] [TopologicalSpace F]
    [Fintype S] {T : Theory G I S F} {Y : G → ℤ → (S → Fˣ) → Prop}
    {a b : S → ℤ} {c d : Fˣ} {ξ η : G →* Fˣ}

def line (a : S → ℤ) (c : Fˣ) : Entry I S F := ⟨a,c.val,fun _ ↦ 1⟩

def law (Y : G → ℤ → (S → Fˣ) → Prop) (ξ : G →* Fˣ) (a : S → ℤ) (c : Fˣ) : Prop :=
  Continuous (values ξ) ∧
    ∀ g n x, Y g n x → ξ g = c ^ n / ∏ i, x i ^ a i

def realized (T : Theory G I S F) (Y : G → ℤ → (S → Fˣ) → Prop) (a : S → ℤ) : Prop :=
  ∃ (ξ : G →* Fˣ) (c : Fˣ), law Y ξ a c ∧ T.character ξ (line a c)

omit [TopologicalSpace F] [Fintype S] in
theorem line_mul : product (line (I:=I) a c) (line b d) = line (a+b) (c*d) := by
  simp only [line,product,one_mul,Units.val_mul]
  rfl

theorem zero : realized T Y 0 := by
  refine ⟨1,1,⟨continuous_const,fun g n x _ ↦ ?_⟩,T.trivial⟩
  simp

theorem mult [ContinuousMul F] (h : law Y ξ a c) (k : law Y η b d) :
    law Y (ξ*η) (a+b) (c*d) := by
  refine ⟨h.1.mul k.1,fun g n x hx ↦ ?_⟩
  rw [MonoidHom.mul_apply,h.2 _ _ _ hx,k.2 _ _ _ hx,div_mul_div_comm,mul_zpow]
  simp only [Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

theorem add [ContinuousMul F] (ha : realized T Y a) (hb : realized T Y b) :
    realized T Y (a+b) := by
  obtain ⟨ξ,c,h,hξ⟩ := ha
  obtain ⟨η,d,k,hη⟩ := hb
  have hm := T.mul hξ hη
  rw [line_mul] at hm
  exact ⟨_,_,mult h k,hm⟩

end BUFM.Periods.LocalComparison.Lines

end
end


-- Positive.AllIntegralLineWeights
section


/-! # Integral combinations of the individual Lubin–Tate weights -/
noncomputable section
namespace BUFM.Periods.LocalComparison.Lines
open Isobaric
open scoped Classical
universe u
set_option maxHeartbeats 1300000

variable {G I S F : Type u} [Group G] [Field F] [TopologicalSpace G] [TopologicalSpace F]
    [Fintype S] {T : Theory G I S F} {Y : G → ℤ → (S → Fˣ) → Prop}
    {a b : S → ℤ} {c d : Fˣ} {ξ η : G →* Fˣ}

variable [ContinuousMul F]

theorem axis (i : S) (h : realized T Y (Pi.single i 1))
    (h' : realized T Y (Pi.single i (-1))) (n : ℤ) : realized T Y (Pi.single i n) := by
  induction n using Int.induction_on with
  | hz => rw [Pi.single_zero]; exact zero
  | hp n ih => rw [Pi.single_add]; exact add ih h
  | hn n ih => rw [sub_eq_add_neg,Pi.single_add]; exact add ih h'

theorem sum (h : ∀ i, realized T Y (Pi.single i (a i))) (s : Finset S) :
    realized T Y (∑ i ∈ s, Pi.single i (a i)) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact add (h i) ih

theorem all_axes (h : ∀ i : S, realized T Y (Pi.single i 1) ∧
    realized T Y (Pi.single i (-1))) (a : S → ℤ) : realized T Y a := by
  have ha := sum (a:=a) (fun i ↦ axis i (h i).1 (h i).2 (a i)) Finset.univ
  rwa [Finset.univ_sum_single] at ha

variable [HasContinuousInv₀ F]

theorem quotient (h : law Y ξ a c) (k : law Y η a d) : law Y (ξ/η) 0 (c/d) := by
  have h₀ : Continuous (values (ξ/η)) := by
    convert h.1.div k.1 (fun g ↦ (η g).ne_zero) using 1
    funext g
    exact Units.val_div_eq_div_val (ξ g) (η g)
  refine ⟨h₀,fun g n x ht ↦ ?_⟩
  rw [MonoidHom.div_apply,h.2 _ _ _ ht,k.2 _ _ _ ht,div_div_div_cancel_right,div_zpow]
  simp

theorem complete (h : ∀ i : S, realized T Y (Pi.single i 1) ∧
    realized T Y (Pi.single i (-1)))
    (hu : ∀ (ψ : G →* Fˣ) (w : Fˣ), law Y ψ 0 w → T.character ψ (line 0 w))
    (hl : law Y ξ a c) : T.character ξ (line a c) := by
  obtain ⟨ψ,w,hw,hψ⟩ := all_axes h a
  have he := T.mul (hu _ _ (quotient hl hw)) hψ
  have hf : ξ / ψ * ψ = ξ := MonoidHom.ext fun g ↦ by
    rw [MonoidHom.mul_apply,MonoidHom.div_apply,div_mul_cancel]
  rwa [hf,line_mul,zero_add,div_mul_cancel] at he

end BUFM.Periods.LocalComparison.Lines

end
end


-- Positive.LubinTateGenerators
section


/-! # Inverse Lubin–Tate lines and their duals generate the algebraic factors -/
noncomputable section
namespace BUFM.Periods.LocalComparison.Lines
open Isobaric
open scoped Classical
universe u
set_option maxHeartbeats 1300000

variable {G I S F : Type u} [Group G] [Field F] [TopologicalSpace G] [TopologicalSpace F]
    [Fintype S] {T : Theory G I S F} {Y : G → ℤ → (S → Fˣ) → Prop}
    {a b : S → ℤ} {c d : Fˣ} {ξ η : G →* Fˣ}

def Basic (T : Theory G I S F) (Y : G → ℤ → (S → Fˣ) → Prop)
    (i : S) (c : Fˣ) : Prop :=
  ∃ ξ : G →* Fˣ, Continuous (values ξ) ∧ (∀ g n x, Y g n x → ξ g = c ^ n / x i) ∧
    T.character ξ (line (Pi.single i 1) c) ∧
    T.character ξ⁻¹ (line (Pi.single i (-1)) c⁻¹)

omit [TopologicalSpace F] in
theorem product_axis (x : S → Fˣ) (i : S) (k : ℤ) :
    (∏ j, x j ^ (Pi.single i k : S → ℤ) j) = x i ^ k := by
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zpow_zero]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

theorem Basic.both [HasContinuousInv₀ F] {i : S} (h : Basic T Y i c) :
    realized T Y (Pi.single i 1) ∧ realized T Y (Pi.single i (-1)) := by
  obtain ⟨ξ,hξ,hv,h₁,h₂⟩ := h
  refine ⟨⟨ξ,c,⟨hξ,fun g n x hy ↦ ?_⟩,h₁⟩,⟨ξ⁻¹,c⁻¹,⟨?_,fun g n x hy ↦ ?_⟩,h₂⟩⟩
  · rw [product_axis,zpow_one,hv g n x hy]
  · convert hξ.inv₀ (fun g ↦ (ξ g).ne_zero) using 1
    funext g
    exact Units.val_inv_eq_inv_val (ξ g)
  rw [MonoidHom.inv_apply,hv g n x hy,product_axis,zpow_neg_one,inv_zpow,inv_div]
  simp [div_eq_mul_inv,mul_comm]

end BUFM.Periods.LocalComparison.Lines

end
end


-- Positive.FieldChangeOfSimpleParts
section



/-! # Transport of simple subrepresentations and fixed vectors across coefficient isomorphisms -/
noncomputable section
namespace BUFM.Jacquet.FieldChange
open Module UnitaryForm
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {E F G H V W : Type u} [Field E] [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module F W]
    {r : G →* Module.End E V} {s : G →* Module.End F W} {j : E ≃+* F}
    {e : V ≃ₛₗ[(j : E →+* F)] W} {P : Submodule E V} {Q : Submodule F W}

def Intertwines (e : V ≃ₛₗ[(j : E →+* F)] W) (r : G →* Module.End E V)
    (s : G →* Module.End F W) : Prop :=
  ∀ g x, e (r g x) = s g (e x)

theorem Intertwines.inverse (h : Intertwines e r s) : Intertwines (j:=j.symm) e.symm s r := by
  intro g y
  apply e.injective
  rw [e.apply_symm_apply,h g,e.apply_symm_apply]

theorem Intertwines.comp (h : Intertwines e r s) (i : H →* G) :
    Intertwines e (r.comp i) (s.comp i) := fun g ↦ h (i g)

theorem Intertwines.fixed (h : Intertwines e r s) (hr : FixSpace r ≠ ⊥) :
    FixSpace s ≠ ⊥ := by
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp hr
  refine (Submodule.ne_bot_iff _).mpr ⟨e x,?_,(map_ne_zero_iff e e.injective).mpr hne⟩
  intro g
  rw [← h g,hx g]

theorem Intertwines.simple (h : Intertwines e r s) (hp : SimplePart r P)
    (he : ∀ x, x ∈ P ↔ e x ∈ Q) : SimplePart s Q := by
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp hp.1
  refine ⟨(Submodule.ne_bot_iff _).mpr ⟨e x,(he _).mp hx,
    (map_ne_zero_iff e e.injective).mpr hne⟩,?_,?_⟩
  · intro g y hy
    obtain ⟨t,rfl⟩ := e.surjective y
    rw [← h g,← he]
    exact hp.2.1 g t ((he _).mpr hy)
  intro U hu hi
  have hle : U.comap e ≤ P := fun t ht ↦ (he t).mpr (hu ht)
  have hs : Preserved r (U.comap e) := by
    intro g t ht
    rw [Submodule.mem_comap,h g]
    exact hi g _ ht
  rcases hp.2.2 _ hle hs with hb|hb
  · left
    rw [← Submodule.map_comap_eq_of_surjective e.surjective U,hb,Submodule.map_bot]
  · right
    ext y
    obtain ⟨t,rfl⟩ := e.surjective y
    rw [← he,← hb,Submodule.mem_comap]

def restrict (e : V ≃ₛₗ[(j : E →+* F)] W) (he : ∀ x, x ∈ P ↔ e x ∈ Q) :
    P ≃ₛₗ[(j : E →+* F)] Q :=
  e.ofSubmodules P Q (by
    ext y
    obtain ⟨t,rfl⟩ := e.surjective y
    rw [Submodule.mem_map,← he]
    exact ⟨by rintro ⟨x,hx,h⟩; exact e.injective h ▸ hx,fun ht ↦ ⟨t,ht,rfl⟩⟩)

theorem Intertwines.sub (h : Intertwines e r s) (hr : Preserved r P)
    (hs : Preserved s Q) (he : ∀ x, x ∈ P ↔ e x ∈ Q) :
    Intertwines (restrict e he) hr.subaction hs.subaction :=
  fun g x ↦ Subtype.ext (h g x.val)

end BUFM.Jacquet.FieldChange

end
end


-- Positive.DefiniteScalarFunctions
section



/-! # Coefficient change on the smooth part of a definite quotient -/
noncomputable section
namespace BUFM.Jacquet.FieldChange
open Module UnitaryForm
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {E F G H V W : Type u} [Field E] [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module F W]
    {r : G →* Module.End E V} {s : G →* Module.End F W} {j : E ≃+* F}
    {e : V ≃ₛₗ[(j : E →+* F)] W} {P : Submodule E V} {Q : Submodule F W}

def values (j : E ≃+* F) (I : Type u) : (I → E) ≃ₛₗ[(j : E →+* F)] (I → F) where
  toFun f t := j (f t)
  invFun f t := j.symm (f t)
  left_inv _ := funext fun _ ↦ j.symm_apply_apply _
  right_inv _ := funext fun _ ↦ j.apply_symm_apply _
  map_add' _ _ := funext fun _ ↦ map_add j _ _
  map_smul' a _ := funext fun _ ↦ map_mul j a _

open Control.Adeles CompactPoints
variable {I : Type u} {T : CompactPoints I} {Y : Submodule E (I → E)}
    {Z : Submodule F (I → F)}

theorem regular (j : E ≃+* F) (T : CompactPoints I) :
    Intertwines (values j I) (T.regularAction E) (T.regularAction F) := fun _ _ ↦ rfl

theorem automorphic (a : T.AutomorphicPart Y) (he : ∀ x, x ∈ Y ↔ values j I x ∈ Z) :
    T.AutomorphicPart Z := by
  refine ⟨(regular j T).simple a.simple he,?_⟩
  intro f hf
  obtain ⟨x,rfl⟩ := (values j I).surjective f
  obtain ⟨D,hD⟩ := a.smooth _ ((he x).mpr hf)
  exact ⟨D,fun g hg i ↦ congrArg j (hD g hg i)⟩

theorem at_factor (a : T.AutomorphicPart Y) (b : T.AutomorphicPart Z)
    (he : ∀ x, x ∈ Y ↔ values j I x ∈ Z) (i : G →* T.H) :
    Intertwines (restrict (values j I) he) (a.atPlace i) (b.atPlace i) :=
  ((regular j T).sub a.simple.2.1 b.simple.2.1 he).comp i

theorem in_image (e : V ≃ₛₗ[(j : E →+* F)] W) (P : Submodule E V) (x : V) :
    x ∈ P ↔ e x ∈ P.map e := by
  rw [← Submodule.mem_comap, Submodule.comap_map_eq_of_injective e.injective]

theorem Intertwines.simple_preimage (h : Intertwines e r s) (hq : SimplePart s Q) :
    SimplePart r (Q.comap e) := by
  apply h.inverse.simple hq
  intro x
  rw [Submodule.mem_comap,e.apply_symm_apply]

theorem Intertwines.from_simple (h : Intertwines e r s) (hq : SimplePart s Q) :
    ∃ (U : Submodule E V) (hu : SimplePart r U) (d : U ≃ₛₗ[(j : E →+* F)] Q),
      Intertwines d hu.2.1.subaction hq.2.1.subaction :=
  ⟨Q.comap e,h.simple_preimage hq,restrict e (fun _ ↦ Iff.rfl),
    h.sub (h.simple_preimage hq).2.1 hq.2.1 (fun _ ↦ Iff.rfl)⟩

end BUFM.Jacquet.FieldChange

end
end
