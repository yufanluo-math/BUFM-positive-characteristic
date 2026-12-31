import Packed743.B0027
import Packed743.B0005
import CoreBatch10317
import CoreBatch10404
import Packed743.B0009


-- Extended755.E096
section



/-! # The coset of a power is independent of the lift -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil Isobaric LocalComparison.WD.SingleLift
open scoped Classical
universe u
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 450000
namespace LocalWD
variable {K F : Type u} [Field K] [NumberField K] [Field F] {n : ℕ} {z : Frobenius K}
    {r : group z →* Matrix (Fin n) (Fin n) F}

open Isobaric.FrobeniusPart
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000

variable {a : GK K}

/-- Replace the arithmetic lift while retaining the very same prime. -/
def replaceLift (z : Frobenius K) (ha : IsFrobenius z.w z.v a) : Frobenius K :=
  ⟨z.v,z.w,a,ha⟩

omit [NumberField K] in
@[simp] theorem original_lift (z : Frobenius K) : replaceLift z z.frob = z := rfl

/-- Changing the arithmetic lift only permutes the inertia translates
of a fixed power of geometric Frobenius. -/
theorem translate_power (ha : IsFrobenius z.w z.v a) (i : inertia z.w) (j : ℕ) :
    ∃ k : inertia z.w, LocalWeil.incl z i * geometricLift z ha ^ j =
      LocalWeil.incl z k * (frob z)⁻¹ ^ j := by
  let U := (LocalWeil.incl z).range
  letI : U.Normal := inertia_normal z
  let q := QuotientGroup.mk' U
  have hi (t : inertia z.w) : q (LocalWeil.incl z t) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨t,rfl⟩
  have hg : q (geometricLift z ha) = q (frob z)⁻¹ := by
    obtain ⟨c,hc⟩ := differ (z:=z) ha
    rw [hc,map_mul,map_inv,map_inv,hi,inv_one,mul_one]
  have hm : LocalWeil.incl z i * geometricLift z ha ^ j * ((frob z)⁻¹ ^ j)⁻¹ ∈ U := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q _ = 1
    rw [map_mul,map_mul,map_inv,map_pow,map_pow,hi,hg,one_mul,mul_inv_cancel]
  obtain ⟨k,hk⟩ := hm
  exact ⟨k,by rw [hk,inv_mul_cancel_right]⟩

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Extended755.E097
section



/-! # The two matrix evaluations for a different Frobenius lift -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil Isobaric LocalComparison.WD.SingleLift
open scoped Classical
universe u
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 450000
namespace LocalWD
variable {K F : Type u} [Field K] [NumberField K] [Field F] {n : ℕ} {z : Frobenius K}
    {r : group z →* Matrix (Fin n) (Fin n) F}

open Isobaric.FrobeniusPart
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000

variable {a : GK K}
open Dwork.Correction

theorem Family.inertia_replace (A : Family K n) (R : LocalWeil.Reciprocity R₁)
    (ha : IsFrobenius z.w z.v a) (i : inertia z.w) :
    A.representation R (replaceLift z ha) (LocalWeil.incl (replaceLift z ha) i) =
      A.representation R z (LocalWeil.incl z i) := by
  apply Units.ext
  simp only [Family.representation,twist,MonoidHom.mk'_apply,weight_inertia]
  rfl

theorem Family.geometric_replace (A : Family K n) (R : LocalWeil.Reciprocity R₁)
    (ha : IsFrobenius z.w z.v a) :
    A.representation R (replaceLift z ha) (frob (replaceLift z ha))⁻¹ =
      A.representation R z (geometricLift z ha) := by
  let y := replaceLift z ha
  change A.representation R y (geometricLift y y.frob) = _
  apply Units.ext
  simp only [Family.representation,twist,MonoidHom.mk'_apply,weight_lift]
  rfl

end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Extended755.E255
section




/-! # The closed commutator subgroup from the dense Weil group -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open DirectArtin
open scoped Classical
universe u v
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 520000
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {z : Frobenius K}

/-- A representation with central inertia factors through the abstract
abelianization of the Weil group. -/
theorem commuting (P : DirectArtin.Family.{u}) {G : Type v} [Group G]
    (r : group z →* G) (hi : ∀ i g, Commute (r (LocalWeil.incl z i)) (r g))
    (x y : group z) : Commute (r x) (r y) := by
  have part (g : group z) : ∃ (i : inertia z.w) (j : ℤ),
      g = LocalWeil.incl z i * (frob z)⁻¹ ^ j := by
    let U := (LocalWeil.incl z).range
    letI : U.Normal := inertia_normal z
    let q := QuotientGroup.mk' U
    have hu : ∀ t, q (LocalWeil.incl z t) = 1 :=
      fun t ↦ (QuotientGroup.eq_one_iff _).mpr ⟨t,rfl⟩
    let a := (frob z)⁻¹ ^ exponentAt P.weilSystem z g
    have ha : q g = q a := by
      rw [show a = _ from rfl,map_zpow,← via_degree q hu P.weilSystem g]
    have hm : g * a⁻¹ ∈ U :=
      (QuotientGroup.eq_one_iff _).mp (show q (g * a⁻¹) = 1 by
        rw [map_mul,map_inv,ha,mul_inv_cancel])
    obtain ⟨i,he⟩ := hm
    exact ⟨i,_,mul_inv_eq_iff_eq_mul.mp he.symm⟩
  obtain ⟨i,a,rfl⟩ := part x
  rw [map_mul]
  apply Commute.mul_left (hi i _)
  obtain ⟨j,b,rfl⟩ := part y
  rw [map_mul]
  apply Commute.mul_right (hi j _).symm
  rw [map_zpow,map_zpow]
  exact ((Commute.refl _).zpow_left a).zpow_right b

theorem commutator_inertia (P : DirectArtin.Family.{u}) (x y : group z) :
    ⁅x,y⁆ ∈ (LocalWeil.incl z).range := by
  let U := (LocalWeil.incl z).range
  letI : U.Normal := inertia_normal z
  let q := QuotientGroup.mk' U
  have h (i : inertia z.w) (g : group z) : Commute (q (LocalWeil.incl z i)) (q g) := by
    rw [show q (LocalWeil.incl z i) = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨i,rfl⟩]
    exact Commute.one_left _
  apply (QuotientGroup.eq_one_iff (N:=U) _).mp
  change q ⁅x,y⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (commuting P q h x y).eq

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open DirectArtin
open scoped Classical
universe u v
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 520000
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {z : Frobenius K}

theorem closed_test (E : ArtinInputs.{u}) (z : Frobenius K)
    {V : Set (decomp z.w)} (hV : IsClosed V)
    (h : ∀ y : group z, Subgroup.inclusion (inside z) y ∈ V) (x : decomp z.w) :
    x ∈ V := by
  by_contra hx
  obtain ⟨y,hy,hy'⟩ := approximate E z hV.isOpen_compl x hx
  exact hy' (h ⟨y.val,hy⟩)

theorem closed_commutators (E : ArtinInputs.{u}) (z : Frobenius K)
    (H : Subgroup (decomp z.w)) (hc : IsClosed (H : Set (decomp z.w)))
    (h : ∀ x y : group z, Subgroup.inclusion (inside z) ⁅x,y⁆ ∈ H) :
    (commutator (decomp z.w)).topologicalClosure ≤ H := by
  apply Subgroup.topologicalClosure_minimal _ _ hc
  change ⁅(⊤ : Subgroup (decomp z.w)),⊤⁆ ≤ H
  rw [Subgroup.commutator_le]
  intro x _ y _
  have hx : Continuous (fun t : decomp z.w ↦ ⁅t,y⁆) := by
    simp only [commutatorElement_def]
    fun_prop
  refine closed_test E z (hc.preimage hx) (fun a ↦ ?_) x
  let b := Subgroup.inclusion (inside z)
  have hy : Continuous (fun t : decomp z.w ↦ ⁅b a,t⁆) := by
    simp only [commutatorElement_def]
    fun_prop
  refine closed_test E z (hc.preimage hy) (fun c ↦ ?_) y
  change ⁅b a,b c⁆ ∈ H
  rw [← map_commutatorElement]
  exact h a c

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
end
end


-- Extended755.E256
section


/-! # Descent of central inertia to the unit group -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open DirectArtin
open scoped Classical
universe u v
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 520000
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {z : Frobenius K}

/-- Central inertia suffices for the character to descend through the
actual units map of the chosen local symbol. No continuous extension of
the full Weil representation to the decomposition group is required. -/
theorem artin_kernel (P : DirectArtin.Family.{u}) (E : ArtinInputs.{u})
    {G : Type v} [Group G] (r : group z →* G)
    (hc : IsLocallyConstant (r.comp (LocalWeil.incl z)))
    (hi : ∀ i g, Commute (r (LocalWeil.incl z i)) (r g)) :
    (P.atPlace z.v z.w z.frob.1).δ.ker ≤ (r.comp (LocalWeil.incl z)).ker := by
  let s := r.comp (LocalWeil.incl z)
  let j := AtCoefficient.incl z.w
  let H := s.ker.map j
  haveI := compact_inertia z.w
  haveI : T2Space (GK K) := inferInstanceAs (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hs : IsClosed (s.ker : Set (inertia z.w)) := hc.isClosed_fiber 1
  have hH : IsClosed (H : Set (decomp z.w)) := (hs.isCompact.image hj).isClosed
  have h (x y : group z) : Subgroup.inclusion (inside z) ⁅x,y⁆ ∈ H := by
    obtain ⟨i,hi'⟩ := commutator_inertia P x y
    refine ⟨i,?_,congrArg (Subgroup.inclusion (inside z)) hi'⟩
    change r (LocalWeil.incl z i) = 1
    rw [hi',map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (commuting P r hi x y).eq
  intro x hx
  have he : DirectArtin.onInertia z.w x = 1 := by
    rw [← (P.atPlace z.v z.w z.frob.1).value,MonoidHom.mem_ker.mp hx,map_one,map_one]
  have ht : j x ∈ (commutator (decomp z.w)).topologicalClosure :=
    (QuotientGroup.eq_one_iff _).mp he
  obtain ⟨y,hy,hyx⟩ := closed_commutators E z H hH h ht
  have hxy : y = x := Subtype.ext (congrArg (fun a : decomp z.w ↦ a.val) hyx)
  exact hxy ▸ hy

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
end
end


-- Extended755.E257
section



/-! # The scalar character of a full monodromy block on the local units -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open DirectArtin
open scoped Classical
universe u v
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 520000
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {z : Frobenius K}

theorem inertia_character (D : Parameter z n) (hn : 0 < n) (hm : D.N ^ (n-1) ≠ 0) :
    ∃ δ : inertia z.w →* ℂˣ, IsLocallyConstant δ ∧
      ∀ i, (D.r (LocalWeil.incl z i)).val = (δ i).val • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  haveI := compact_inertia z.w
  obtain ⟨δ,hδ,h⟩ := LocalSegments.finite_character (RingHom.id ℂ) hn D.lc
    (fun i ↦ Family.character_on_block _ D.lc D.N hn (D.nil hn) hm i (D.onInertia i))
  exact ⟨δ,hδ,fun i ↦ h i⟩

theorem local_character (P : DirectArtin.Family.{u}) (E : ArtinInputs.{u})
    (D : Parameter z n) (hn : 0 < n) (hm : D.N ^ (n-1) ≠ 0) :
    ∃ f : (O z.v)ˣ →* ℂˣ, Continuous f ∧ ∀ i,
      (D.r (LocalWeil.incl z i)).val =
        (f ((P.atPlace z.v z.w z.frob.1).δ i)).val • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨δ,hδ,h⟩ := inertia_character D hn hm
  let A := P.atPlace z.v z.w z.frob.1
  have hi (i : inertia z.w) (g : group z) : Commute (D.r (LocalWeil.incl z i)) (D.r g) := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,h,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  have hk : A.δ.ker ≤ δ.ker := by
    intro i hx
    have hs := h i
    rw [show D.r (LocalWeil.incl z i) = 1 from artin_kernel P E D.r D.lc hi hx,Units.val_one] at hs
    let o : Fin n := ⟨0,hn⟩
    have he := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X o o) hs.symm
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    simpa only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,Units.val_one] using he
  let e := MonoidHom.liftOfSurjective (G₃:=ℂˣ) A.δ A.surj
  let f := e ⟨δ,hk⟩
  have hf : f.comp A.δ = δ := congrArg Subtype.val (e.symm_apply_apply ⟨δ,hk⟩)
  have he (i) : f (A.δ i) = δ i := DFunLike.congr_fun hf i
  refine ⟨f,A.quotient.continuous_iff.mpr ?_,fun i ↦ ?_⟩
  · rw [show f ∘ A.δ = δ from funext he]
    exact hδ.continuous
  change _ = (f (A.δ i)).val • _
  rw [he,h]

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
end
end
