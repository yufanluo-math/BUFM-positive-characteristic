import CoreBatch00741
import Mathlib.RingTheory.DedekindDomain.Dvr
import CoreBatch00178
import Positive.JordanFlag
import CoreBatch00198


-- Positive.FractionsAtAPlace
section



/-! # Comparing two fractions in the local ring at a finite place -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

def LocalRatio (v : Place L) (x y : L) : Prop :=
  ∃ a b : OK L, b ∉ v.val ∧ x * b.val = y * a.val

theorem integral_pair (v : Place L) (x y : 𝓞 L) :
    LocalRatio v x.val y.val ∨ LocalRatio v y.val x.val := by
  let P : Ideal (𝓞 L) := v.val
  haveI : P.IsPrime := v.property.1
  let R := Localization.AtPrime P
  haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (𝓞 L) (show P ≠ ⊥ from v.property.2) R
  let i := algebraMap (𝓞 L) R
  obtain ⟨c,hc⟩ := ValuationRing.cond (i x) (i y)
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj P.primeCompl c
  change c * i b.val = i a at he
  have aux (s t : 𝓞 L) (h : i s * c = i t) : LocalRatio v t.val s.val := by
    have ht : t * b.val = s * a := by
      apply IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
      rw [map_mul,map_mul]
      change i t * i b.val = i s * i a
      rw [← h,mul_assoc,he]
    exact ⟨a,b.val,b.prop,congrArg Subtype.val ht⟩
  exact hc.elim (fun h ↦ Or.inr (aux _ _ h)) (fun h ↦ Or.inl (aux _ _ h))

theorem ratio_total (v : Place L) (x y : L) :
    LocalRatio v x y ∨ LocalRatio v y x := by
  obtain ⟨a,b,d,ha,hb⟩ := IsLocalization.surj₂ (nonZeroDivisors (𝓞 L)) L x y
  let δ := algebraMap (𝓞 L) L d.val
  have hd : δ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.prop
  have aux (s t : L) (h : LocalRatio v (s * δ) (t * δ)) : LocalRatio v s t := by
    obtain ⟨a',b',hb',he⟩ := h
    refine ⟨a',b',hb',mul_right_cancel₀ hd ?_⟩
    rwa [mul_right_comm s,mul_right_comm t]
  have h : LocalRatio v (x * δ) (y * δ) ∨ LocalRatio v (y * δ) (x * δ) := by
    dsimp [δ]
    rw [ha,hb]
    exact integral_pair v a b
  exact h.imp (aux _ _) (aux _ _)

end BUFM.PositiveBG.Specialization

end
end


-- Positive.PlaceByANorm
section


/-! # The local inequality in any isometric realization of a finite place -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

variable {C : Type u} [NormedField C]

/-- Recognition of a finite place on the ring of integers. -/
structure Induces (i : L →+* C) (v : Place L) : Prop where
  bounded : ∀ a : OK L, ‖i a.val‖ ≤ 1
  reduction : ∀ a : OK L, ‖i a.val‖ < 1 ↔ a ∈ v.val

namespace Induces
variable {i : L →+* C} {v : Place L} (h : Induces i v)
include h

omit [NumberField L] in
theorem outside {b : OK L} (hb : b ∉ v.val) : ‖i b.val‖ = 1 :=
  le_antisymm (h.bounded b) (not_lt.mp (mt (h.reduction b).mp hb))

omit [NumberField L] in
theorem equation {x y : L} {a b : OK L} (hb : b ∉ v.val)
    (he : x * b.val = y * a.val) : ‖i x‖ = ‖i y‖ * ‖i a.val‖ := by
  have ht := congrArg (fun z ↦ ‖i z‖) he
  simpa only [map_mul,norm_mul,h.outside hb,mul_one] using ht

theorem small {x y : L} (hx : ‖i x‖ < ‖i y‖) : Small v x y := by
  have hy := (norm_nonneg _).trans_lt hx
  rcases ratio_total v x y with ⟨a,b,hb,he⟩ | ⟨a,b,hb,he⟩
  · refine ⟨fun h' ↦ ?_,a,b,(h.reduction _).mp ?_,hb,he⟩
    · rw [h',map_zero,norm_zero] at hy
      exact lt_irrefl _ hy
    rw [h.equation hb he] at hx
    exact lt_of_not_ge fun h' ↦ (not_le.mpr hx)
      (le_mul_of_one_le_right hy.le h')
  have hl : ‖i y‖ ≤ ‖i x‖ := by
    rw [h.equation hb he]
    exact mul_le_of_le_one_right (norm_nonneg _) (h.bounded a)
  exact False.elim (not_le.mpr hx hl)

omit [NumberField L] in
theorem at_prime {p : ℕ} (hp : p.Prime) (hv : Primes.below v = p) :
    ‖(p : C)‖ < 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hm : (p : OK L) ∈ v.val := (not_iff_not.mp below_ne).mp hv
  have ht := (h.reduction _).mpr hm
  change ‖i (algebraMap (OK L) L p)‖ < 1 at ht
  simpa only [map_natCast] using ht

end Induces

end BUFM.PositiveBG.Specialization

end
end


-- Positive.ChangeBlockField
section



/-! # The geometric block may be tested after any injective realization -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

open SingleBlock SinglePlace
variable {ι k : Type u} [Field k] [Fintype ι] [LinearOrder ι]
  {T : GK K →* GL ι k} {q : ℕ}

variable {R : Type u} [CommRing R] {A : GL ι R} {f : R →+* k}

theorem block_over_iff (hf : Function.Injective f) :
    Block (GeneralLinearGroup.map f A) ↔
      (A.val - 1)^Fintype.card ι = 0 ∧ ∀ i < Fintype.card ι, (A.val - 1)^i ≠ 0 := by
  let q := (Matrix.toLinAlgEquiv'.toAlgHom : Matrix ι ι k →ₐ[k] Module.End k (ι → k)).toRingHom.comp
      f.mapMatrix
  have hi : Function.Injective q := Matrix.toLinAlgEquiv'.injective.comp
    (Matrix.map_injective hf)
  have he : action (GeneralLinearGroup.map f A) - 1 = q (A.val-1) := by
    rw [map_sub,map_one]
    rfl
  rw [SingleBlock.Block,he]
  constructor
  · intro h
    have h₀ := h.zero
    have h₁ := h.lower
    rw [Module.finrank_pi,← map_pow,map_eq_zero_iff q hi] at h₀
    rw [Module.finrank_pi] at h₁
    exact ⟨h₀,fun i hi' h' ↦ h₁ i hi' (by rw [← map_pow,h',map_zero])⟩
  rintro ⟨h₀,h₁⟩
  constructor
  · rw [Module.finrank_pi,← map_pow,h₀,map_zero]
  rw [Module.finrank_pi]
  intro i h
  rw [← map_pow,Ne,map_eq_zero_iff q hi]
  exact h₁ i h

theorem change_block (hf : Function.Injective f) {g : R →+* L}
    (hg : Function.Injective g) (h : Block (GeneralLinearGroup.map f A)) :
    Block (GeneralLinearGroup.map g A) :=
  (block_over_iff hg).mpr ((block_over_iff hf).mp h)

end Specialization

end BUFM.PositiveBG

end
end


-- Positive.TameDiagram
section




/-! # Specialization through the prime-to-residue-characteristic inertia quotient -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

open SingleBlock SinglePlace
variable {ι k : Type u} [Field k] [Fintype ι] [LinearOrder ι]
  {T : GK K →* GL ι k} {q : ℕ}

variable {E : Type u} [Field E] {H : Type u} [Field H] [Algebra H K]
    {w : RootIdeal K} {A : GL ι k} {D : Dwork.Numbers}
    {Γ : Type u} [Group Γ] {a b₀ : Γ}

/-- The bottom and middle rows in the diagram on p. 793 of HSBT.
We orient the generator using the coordinate 1/t. The comparison
at the top is made in the two local bases related by S. -/
structure TameDiagram (T : GK K →* GL ι k) (w : RootIdeal K) (A : GL ι k) where
  G : Type u
  [group : Group G]
  δ : G
  τ : inertia w →* G
  onto : Function.Surjective τ
  winding : ℕ
  positive : 0 < winding
  mon : G →* GL ι k
  S : GL ι k
  loop : mon δ = turn S A
  commutes : ∀ x : inertia w, T x.val = mon (τ x ^ winding)

attribute [instance] TameDiagram.group

theorem TameDiagram.specialize [CharZero k] (Z : TameDiagram T w A) (h : Block A) :
    ∃ g : GK K, InertiaAt w g ∧ SingleBlock.Block (T g) := by
  obtain ⟨x,hx⟩ := Z.onto Z.δ
  refine ⟨x.val,x.property,?_⟩
  rw [Z.commutes,hx,map_pow,Z.loop]
  exact ((turn_block Z.S A).mpr h).power Z.positive

theorem geometric_loop (F : Dwork.GeometricFibre D ι E a b₀) :
    Block (GeneralLinearGroup.map F.f (F.system a ^ D.m)) := by
  rw [map_pow,SingleBlock.Block,map_pow]
  exact F.local_data.at_infinity

end Specialization

end BUFM.PositiveBG

end
end


-- Positive.ExtendValuationSign
section



/-! # The two local signs survive every extension of the base field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

open NumberField
variable [NumberField K] [NumberField L] [Algebra K L]
    {v : Place L} {x y : K} {p ℓ r : ℕ}

omit [NumberField L] in
theorem Small.over (h : Small (Reduction.below K v) x y) :
    Small v (algebraMap K L x) (algebraMap K L y) := by
  obtain ⟨hn,a,b,ha,hb,he⟩ := h
  refine ⟨(map_ne_zero_iff _ (algebraMap K L).injective).mpr hn,
    algebraMap (𝓞 K) (𝓞 L) a,algebraMap (𝓞 K) (𝓞 L) b,ha,hb,?_⟩
  have ht := congrArg (algebraMap K L) he
  rw [map_mul,map_mul] at ht
  exact ht

theorem Signs.over (h : Signs p ℓ r x) (L : Type u) [Field L] [NumberField L] [Algebra K L] :
    Signs p ℓ r (algebraMap K L x) := by
  constructor
  · intro v hv
    simpa only [map_one] using (h.target _ ((RationalSet.same K v).trans hv)).over
  · intro v hv
    simpa only [map_one] using (h.further _ ((RationalSet.same K v).trans hv)).over
  intro v hv
  simpa only [map_one] using (h.auxiliary _ ((RationalSet.same K v).trans hv)).over

end Specialization

end BUFM.PositiveBG

end
end


-- Positive.DyadicBoundary
section



/-! # Specialization of the geometric infinity loop, including residue characteristic two -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

open SingleBlock SinglePlace
variable {ι k : Type u} [Field k] [Fintype ι] [LinearOrder ι]
  {T : GK K →* GL ι k} {q : ℕ}

variable {E : Type u} [Field E] {H : Type u} [Field H] [Algebra H K]
    {w : RootIdeal K} {A : GL ι k} {D : Dwork.Numbers}
    {Γ : Type u} [Group Γ] {a b₀ : Γ}

variable {ℓ r : ℕ} {t : K} {F : Dwork.GeometricFibre D ι E a b₀} {bad : Set ℕ}

/-- The specialization diagram applies wherever the degree and
coefficient prime are invertible, including the dyadic places. -/
def Boundary (F : Dwork.GeometricFibre D ι E a b₀) (ℓ : ℕ) (t : K)
    (T : GK K →* GL ι k) : Prop :=
  ∃ f : F.R →+* k, Function.Injective f ∧
    ∀ v : Place K, ¬ Primes.below v ∣ D.m → Primes.below v ≠ ℓ → Small v 1 t →
    ∀ w, Above w v → Nonempty (TameDiagram T w
      (GeneralLinearGroup.map f (F.system a ^ D.m)))

theorem Boundary.block [CharZero k] (h : Boundary F ℓ t T) (hq : ¬ q ∣ D.m) (hl : q ≠ ℓ)
    (ht : ∀ v : Place K, Primes.below v = q → Small v 1 t) : BlocksOver q T := by
  obtain ⟨f,hf,h⟩ := h
  intro v hv w hw
  obtain ⟨Z⟩ := h v (hv ▸ hq) (hv ▸ hl) (ht v hv) w hw
  exact Z.specialize (change_block F.inj hf (geometric_loop F))

theorem Boundary.pair [CharZero k] (h : Boundary F ℓ t T) (hl : 2 < ℓ)
    (hr : Further 2 ℓ D.m bad r) (ht : Signs 2 ℓ r t) : BlocksOver 2 T ∧ BlocksOver r T := by
  have h₂ : ¬ 2 ∣ D.m := fun he ↦ Nat.not_even_iff_odd.mpr D.odd (even_iff_two_dvd.mpr he)
  have hm : 0 < D.m := Nat.pos_of_ne_zero (fun hz ↦ h₂ (hz ▸ dvd_zero 2))
  have h₃ : ¬ r ∣ D.m := fun he ↦ not_le_of_gt hr.degree (Nat.le_of_dvd hm he)
  exact ⟨h.block h₂ hl.ne ht.target,h.block h₃ hr.aux ht.further⟩

end Specialization

end BUFM.PositiveBG

end
end
