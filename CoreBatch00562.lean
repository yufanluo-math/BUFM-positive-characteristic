import CoreBatch00557
import BUFM.AdjustCosets
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.RingDivision


-- Extended755.E221
section


/-! # The subgroup of the torus acting through the character on one layer. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T] [IsTopologicalGroup G]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

def travel (t : T) : End F (C.Jac η) :=
  Torus.action (action η) C.N (D.diag t) (D.normalizes t)

theorem travel_image (t : T) (f : induced η) :
    C.travel η D t (C.project η f) = C.project η (action η (D.diag t) f) := rfl

theorem travel_one (x : C.Jac η) : C.travel η D 1 x = x := by
  obtain ⟨f,rfl⟩ := (coinvKer (action η) C.N).mkQ_surjective x
  change C.project η (action η (D.diag 1) f) = _
  rw [map_one,map_one]
  rfl

theorem travel_mul (s t : T) (x : C.Jac η) :
    C.travel η D (s*t) x = C.travel η D s (C.travel η D t x) := by
  obtain ⟨f,rfl⟩ := (coinvKer (action η) C.N).mkQ_surjective x
  change C.project η (action η (D.diag (s*t)) f) = _
  rw [map_mul,map_mul]
  rfl

theorem travel_preserves (hs : C.stable R) (t : T) {x : C.Jac η} (hx : x ∈ C.layer η R) :
    C.travel η D t x ∈ C.layer η R := by
  obtain ⟨f,hf,rfl⟩ := hx
  exact ⟨action η (D.diag t) f,fun _ hy ↦ hf _ (C.preserves D hs t hy),rfl⟩

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T] [IsTopologicalGroup G]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

def tests (hs : C.stable R) (i : I) (θ : T →* F) : Subgroup T where
  carrier := {t | ∀ y ∈ C.layer η (R \ C.orbit i),
    C.travel η D t y - θ t • y ∈ C.layer η R}
  one_mem' := by
    intro y _
    rw [C.travel_one,map_one,one_smul,sub_self]
    exact Submodule.zero_mem _
  mul_mem' := by
    intro s t a b y hy
    have e := (C.layer η R).add_mem
      (a _ (C.travel_preserves η D (C.remove hs i) t hy)) ((C.layer η R).smul_mem (θ s) (b y hy))
    rw [smul_sub,smul_smul,sub_add_sub_cancel] at e
    rw [C.travel_mul,map_mul]
    exact e
  inv_mem' := by
    intro t a y hy
    have h : θ t ≠ 0 := ((Group.isUnit t).map θ).ne_zero
    have e := (C.layer η R).neg_mem ((C.layer η R).smul_mem (θ t)⁻¹
      (a _ (C.travel_preserves η D (C.remove hs i) t⁻¹ hy)))
    rw [← C.travel_mul, mul_inv_cancel,C.travel_one,smul_sub,inv_smul_smul₀ h,neg_sub] at e
    rw [map_inv]
    exact e

end Cells

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E222
section


/-! # A finite sum test for diagonal operators. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T] [IsTopologicalGroup G]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

theorem tests_of_piece [CharZero F] (hr : IsClosed R) (hs : C.stable R)
    (hp : C.boundedAt R i) {K : Set G} (hK : IsCompact K)
    (hI : ∀ x : G, ∃ b ∈ C.B, ∃ y ∈ K, x = b*y)
    (θ : T →* F) (t : T)
    (ht : ∀ f : induced η, C.onPiece η R i f → C.averaged η f →
      C.travel η D t (C.project η f) - θ t • C.project η f ∈ C.layer η R) :
    t ∈ C.tests η D hs i θ := by
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨s,g,hg,ha,he⟩ := C.supported_representative η D hr hs hp hK hI hf
  have hx := C.travel_preserves η D hs s⁻¹ (ht g hg ha)
  rw [he,← C.travel_image η D s, map_sub, map_smul,← C.travel_mul η D t,
    mul_comm t s, ← C.travel_mul, ← C.travel_mul,inv_mul_cancel_left,
    inv_mul_cancel, C.travel_one] at hx
  exact hx

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T] [IsTopologicalGroup G]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

theorem from_sum [CharZero F] {Z : Type u} [Fintype Z] [Nonempty Z]
    (r : Z → G) (hr : ∀ z, r z ∈ C.N) (t : T) (a : F) (f : induced η)
    (h : ∀ x ∈ R, (∑ z, f.val (x * r z * D.diag t)) = (Fintype.card Z:F) * (a * f.val x)) :
    C.travel η D t (C.project η f) - a • C.project η f ∈ C.layer η R := by
  let d := (Fintype.card Z:F)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let g := (∑ z, action η (r z) (action η (D.diag t) f)) - d • a • f
  have hg : g ∈ C.vanish η R := by
    intro x hx
    change (∑ z, action η (r z) (action η (D.diag t) f)).val x - d * (a * f.val x) = 0
    rw [C.sum_at]
    exact sub_eq_zero.mpr (h x hx)
  refine ⟨d⁻¹ • g,(C.vanish η R).smul_mem _ hg,?_⟩
  unfold g
  rw [map_smul,map_sub,C.shifted_sum η r hr,map_smul,map_smul, C.travel_image]
  rw [show (Fintype.card Z:F) = d from rfl,← smul_sub,inv_smul_smul₀ hd]

end Cells

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E223
section


/-! # Evaluating the translate on the compact piece of a double coset. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

def trivialAt (i : I) : Prop :=
  ∀ (b : C.B) (n : G), n ∈ C.N → C.w i * n = b.val * C.w i → η b = 1

theorem constant_on (ht : C.trivialAt η i) {f : induced η} (hf : C.averaged η f)
    {n : G} (hn : n ∈ C.N) (he : C.w i * n ∈ C.piece i 0) :
    f.val (C.w i * n) = f.val (C.w i) := by
  obtain ⟨b,hb,u,hu,eq⟩ := he
  have h : η ⟨b,hb⟩ = 1 :=
    ht _ _ (C.N.mul_mem hn (C.N.inv_mem (C.inside _ hu))) (by
      rw [← mul_assoc,eq,mul_inv_cancel_right])
  rw [eq,hf _ u hu]
  exact (f.prop.1 ⟨b,hb⟩ _).trans (by rw [h,one_mul])

theorem value_at (hs : C.stable R) (ht : C.trivialAt η i) {f : induced η}
    (hp : C.onPiece η R i f) (ha : C.averaged η f) {n : G} (hn : n ∈ C.N)
    (b : C.B) (h : b.val * C.w i * n ∈ R) :
    f.val (b.val * C.w i * n) =
      if C.w i * n ∈ C.piece i 0 then η b * f.val (C.w i) else 0 := by
  rw [mul_assoc,f.prop.1]
  split
  · rw [C.constant_on η ht ha hn (by assumption)]
  next hno =>
    have he : C.w i * n ∈ R := by
      simpa using hs 1 C.B.one_mem n hn _ ((C.transport hs b.prop hn).mp h)
    exact mul_eq_zero.mpr (Or.inr (Classical.byContradiction fun h' ↦ hno (hp _ he h')))

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

theorem piece_eval (hs : C.stable R) (ht : C.trivialAt η i) {f : induced η}
    (hp : C.onPiece η R i f) (ha : C.averaged η f) (b : C.B) (u : G)
    (hu : u ∈ C.U 0) (hh : b.val * C.w i * u ∈ R) :
    f.val (b.val * C.w i * u) = η b * f.val (C.w i) := by
  rw [C.value_at η hs ht hp ha (C.inside _ hu) _ hh]
  apply if_pos
  exact ⟨1,C.B.one_mem,u,hu,by rw [one_mul]⟩

def lands (i : I) (t : T) (u z : G) : Prop :=
  C.w i * ((D.diag t)⁻¹ * (u*z) * D.diag t) ∈ C.piece i 0

theorem translated_eval (hs : C.stable R) (ht : C.trivialAt η i) {f : induced η}
    (hp : C.onPiece η R i f) (ha : C.averaged η f) (b : C.B) (t : T) {u z : G}
    (hu : u ∈ C.U 0) (hz : z ∈ C.U 0) (hh : b.val * C.w i * u ∈ R) :
    f.val (b.val * C.w i * u * z * D.diag t) =
      if C.lands D i t u z then η (C.shift D i t) * f.val (b.val * C.w i * u) else 0 := by
  have h₁ : (D.diag t)⁻¹ * (u*z) * D.diag t ∈ C.N := by
    have h' := (Subgroup.mem_normalizer_iff.mp (C.N.normalizer.inv_mem
      (D.normalizes t)) (u*z)).mp (C.inside 0 ((C.U 0).mul_mem hu hz))
    rwa [inv_inv] at h'
  have h₂ : b.val * C.w i * u * z * D.diag t ∈ R := by
    apply C.preserves D hs
    simpa only [one_mul] using hs 1 C.B.one_mem _ (C.inside 0 hz) _ hh
  rw [mul_assoc (b.val * C.w i),C.expansion D] at h₂ ⊢
  have e := C.value_at η hs ht hp ha h₁ (b * C.shift D i t) h₂
  rw [map_mul,mul_comm (η b),mul_assoc (η _)] at e
  rw [C.piece_eval η hs ht hp ha b u hu hh]
  exact e

end Cells

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E224
section


/-! # A finite count that suffices for the action on the layer. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

def positive (t : T) : Prop := ∀ n ∈ C.U 0, D.diag t * n * (D.diag t)⁻¹ ∈ C.U 0

theorem outside (hs : C.stable R) {f : induced η} (hp : C.onPiece η R i f)
    {t : T} (ht : C.positive D t) (hx : x ∈ R) (h : x ∉ C.piece i 0)
    {z : G} (hz : z ∈ C.U 0) : f.val (x * z * D.diag t) = 0 := by
  by_contra he
  have hx' : x*z ∈ R := by simpa using hs 1 C.B.one_mem _ (C.inside 0 hz) _ hx
  have e := C.contract_back D ht (hp _ (C.preserves D hs t hx') he)
  have e' := C.stays C.B.one_mem ((C.U 0).inv_mem hz) e
  exact h (by simpa using e')

def count {Z : Type u} [Fintype Z] (i : I) (t : T) (u : G) (r : Z → G) : ℕ :=
  (Finset.univ.filter (fun z ↦ C.lands D i t u (r z))).card

theorem sum_identity (hs : C.stable R) (ht : C.trivialAt η i)
    {f : induced η} (hp : C.onPiece η R i f) (ha : C.averaged η f)
    {t : T} (h : C.positive D t) {Z : Type u} [Fintype Z] (r : Z → G)
    (hr : ∀ z, r z ∈ C.U 0) (a : F)
    (hc : ∀ u ∈ C.U 0, (C.count D i t u r:F) * η (C.shift D i t) =
      (Fintype.card Z:F) * a) :
    ∀ x ∈ R, (∑ z, f.val (x * r z * D.diag t)) =
      (Fintype.card Z:F) * (a * f.val x) := by
  intro x hx
  by_cases he : x ∈ C.piece i 0
  · obtain ⟨b,hb,u,hu,rfl⟩ := he
    let g : C.B := ⟨b,hb⟩
    let v := η (C.shift D i t) * f.val (b * C.w i * u)
    have eq : (∑ z, f.val (b * C.w i * u * r z * D.diag t)) =
        ∑ z, if C.lands D i t u (r z) then v else 0 :=
      Finset.sum_congr rfl (fun z _ ↦ C.translated_eval η D hs ht hp ha g t hu (hr z) hx)
    rw [eq,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    change (C.count D i t u r:F) * (η _ * _) = _
    rw [← mul_assoc,hc u hu,mul_assoc]
  have hz : f.val x = 0 := Classical.byContradiction fun e ↦ he (hp _ hx e)
  rw [hz,mul_zero,mul_zero]
  exact Finset.sum_eq_zero fun z _ ↦ C.outside η D hs hp h hx he (hr z)

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T] [IsTopologicalGroup G]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

def sampled (i : I) (t : T) (a : F) : Prop :=
  C.positive D t ∧ ∃ (Z : Type u) (_z : Nonempty Z) (_q : Fintype Z) (r : Z → G),
    (∀ z, r z ∈ C.U 0) ∧
    ∀ u ∈ C.U 0, (C.count D i t u r:F) * η (C.shift D i t) = (Fintype.card Z:F) * a

theorem from_sample [CharZero F] (hr : IsClosed R) (hs : C.stable R)
    (hp : C.boundedAt R i) {K : Set G} (hK : IsCompact K)
    (hI : ∀ x : G, ∃ b ∈ C.B, ∃ y ∈ K, x = b*y)
    (ht : C.trivialAt η i) (θ : T →* F) (t : T) (h : C.sampled η D i t (θ t)) :
    t ∈ C.tests η D hs i θ := by
  obtain ⟨h,Z,hz,hf,r,hu,hc⟩ := h
  apply C.tests_of_piece η D hr hs hp hK hI
  intro f hp' ha
  exact C.from_sum η D r (fun z ↦ C.inside 0 (hu z)) t (θ t) f
    (C.sum_identity η D hs ht hp' ha h r hu _ hc)

end Cells

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E225
section


/-! # A flag on the Jacquet quotient from positive generators and finite counts. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T] [IsTopologicalGroup G]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

variable (θ : I → T →* F)

structure Flag (A : Submodule F (C.Jac η)) (s : Finset I) where
  level : ℕ → Submodule F (C.Jac η)
  length : ℕ
  order : ℕ → I
  first : level 0 = A
  last : level length = ⊤
  mem : ∀ j < length, order j ∈ s
  distinct : ∀ j k, j < k → k < length → order j ≠ order k
  law : ∀ j < length, ∀ t : T, ∀ y ∈ level (j+1),
    C.travel η D t y - θ (order j) t • y ∈ level j

theorem last_flag [Nonempty I] (s : Finset I) :
    Nonempty (C.Flag η D θ (C.layer η ∅) s) := by
  rw [C.layer_end]
  exact ⟨⟨fun _ ↦ ⊤,0,fun _ ↦ Classical.arbitrary I,rfl,rfl,
    fun _ h ↦ (Nat.not_lt_zero _ h).elim,fun _ _ _ h ↦ (Nat.not_lt_zero _ h).elim,
    fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩⟩

theorem prepend {A B : Submodule F (C.Jac η)} {s : Finset I} (i : I) (hi : i ∈ s)
    (h : ∀ t, ∀ y ∈ B, C.travel η D t y - θ i t • y ∈ A)
    (q : C.Flag η D θ B (s.erase i)) : Nonempty (C.Flag η D θ A s) := by
  let φ : ℕ → Submodule F (C.Jac η) := fun j ↦ Nat.casesOn j A q.level
  let p : ℕ → I := fun j ↦ Nat.casesOn j i q.order
  refine ⟨⟨φ,q.length+1,p,rfl,q.last,?_,?_,?_⟩⟩
  · rintro (_|j) hj
    · exact hi
    exact (Finset.mem_erase.mp (q.mem j (Nat.lt_of_succ_lt_succ hj))).2
  · rintro (_|j) (_|k) hj hk
    · exact (Nat.not_lt_zero _ hj).elim
    · exact (Finset.mem_erase.mp (q.mem k (Nat.lt_of_succ_lt_succ hk))).1.symm
    · exact (Nat.not_lt_zero _ hj).elim
    exact q.distinct j k (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hk)
  · rintro (_|j) hj
    · change ∀ t, ∀ y ∈ q.level 0, C.travel η D t y - θ i t • y ∈ A
      rwa [q.first]
    exact q.law j (Nat.lt_of_succ_lt_succ hj)

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T] [IsTopologicalGroup G]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

variable (θ : I → T →* F)

def sufficient : Prop :=
  ∀ i, ∀ H : Subgroup T, (∀ t, C.sampled η D i t (θ i t) → t ∈ H) → ∀ t, t ∈ H

/-- A geometric filtration from positive generators with the indicated finite
counts and a character trivial on each intersection with the unipotent group. -/
theorem filtration [T2Space G] [LocallyCompactSpace G]
    [Nonempty I] [Fintype I] [CharZero F]
    {K : Set G} (hK : IsCompact K) (hI : ∀ x : G, ∃ b ∈ C.B, ∃ y ∈ K, x = b*y)
    (ht : ∀ i, C.trivialAt η i) (h : C.sufficient η D θ) :
    Nonempty (C.Flag η D θ ⊥ Finset.univ) := by
  rw [← C.layer_start η]
  refine C.reduce_by_orbits (fun R s ↦ Nonempty (C.Flag η D θ (C.layer η R) s))
    (C.last_flag η D θ) ?_
  rintro R s i hi hr hs hp ⟨q⟩
  exact C.prepend η D θ i hi
    (fun t ↦ h i (C.tests η D hs i (θ i))
      (C.from_sample η D hr hs hp hK hI (ht i) (θ i)) t) q

end Cells

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E226
section



/-! # Torus units and permutations of a set of right coset representatives. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

open BUFM.Control
theorem sampled_unit (i : I) {t : T} {a : F}
    (h : C.positive D t) (hi : C.positive D t⁻¹) (he : η (C.shift D i t) = a) :
    C.sampled η D i t a := by
  refine ⟨h, ULift.{u} Unit, inferInstance, inferInstance, fun _ ↦ 1,
    fun _ ↦ (C.U 0).one_mem, ?_⟩
  intro u hu
  have hz : ∀ z : ULift.{u} Unit, C.lands D i t u ((fun _ ↦ (1 : G)) z) := by
    intro z
    have e := hi u hu
    rw [map_inv,inv_inv] at e
    exact ⟨1,C.B.one_mem,_,e,by simp⟩
  rw [he, count, Finset.filter_eq_self.mpr (fun z _ ↦ hz z), Finset.card_univ]

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

open BUFM.Control
omit [TopologicalSpace G] in
theorem rotate_reps {U : Subgroup G} {s : G} {Z : Type u} [Fintype Z]
    (A : OrdinaryReps U s Z) (u : U) :
    ∃ (e : Equiv.Perm Z) (v : Z → U), ∀ z,
      u.val * ((A.c z).val * s) = (A.c (e z)).val * s * (v z).val := by
  choose p v h using fun z ↦ A.cover (u * A.c z)
  simp only [Subgroup.coe_mul,mul_assoc u.val] at h
  have hi : Function.Injective p := by
    intro a b e
    apply A.unique a b ((v b)⁻¹*v a)
    apply mul_left_cancel (a := u.val)
    rw [h a,← mul_assoc u.val ((A.c b).val * s),h b,e,
      Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc ((A.c (p b)).val * s),mul_inv_cancel_left]
  exact ⟨Equiv.ofBijective p ⟨hi,Finite.surjective_of_injective hi⟩,v,h⟩

end Cells

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E227
section


/-! # The count is independent of the left multiplier. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

open BUFM.Control
theorem count_left (i : I) {t : T} {Z : Type u} [Fintype Z]
    (A : OrdinaryReps (C.U 0) (D.diag t) Z) {u : G} (hu : u ∈ C.U 0) :
    C.count D i t u (fun z ↦ (A.c z).val) = C.count D i t 1 (fun z ↦ (A.c z).val) := by
  obtain ⟨e,v,h⟩ := rotate_reps A ⟨u,hu⟩
  rw [count,count,Finset.card_filter,Finset.card_filter]
  apply Fintype.sum_equiv e
  intro z
  have eq : C.w i * ((D.diag t)⁻¹ * (u*(A.c z).val) * D.diag t) =
      C.w i * ((D.diag t)⁻¹ * (1*(A.c (e z)).val) * D.diag t) * (v z).val := by
    rw [one_mul,mul_assoc (D.diag t)⁻¹,mul_assoc u,h z]
    simp only [mul_assoc]
  have he : C.lands D i t u (A.c z).val ↔ C.lands D i t 1 (A.c (e z)).val := by
    unfold lands
    rw [eq]
    exact ⟨fun hz ↦ by simpa using C.stays C.B.one_mem ((C.U 0).inv_mem (v z).property) hz,
      fun hz ↦ by simpa using C.stays C.B.one_mem (v z).property hz⟩
  simp only [he]

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

open BUFM.Control
theorem sampled_of_reps (i : I) {t : T} {a : F} {Z : Type u} [Nonempty Z] [Fintype Z]
    (A : OrdinaryReps (C.U 0) (D.diag t) Z) (ht : C.positive D t)
    (he : (C.count D i t 1 (fun z ↦ (A.c z).val):F) * η (C.shift D i t) =
      (Fintype.card Z:F) * a) : C.sampled η D i t a := by
  refine ⟨ht,Z,inferInstance,inferInstance,fun z ↦ (A.c z).val,fun z ↦ (A.c z).property,?_⟩
  intro u hu
  rwa [C.count_left D i A hu]

end Cells

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E228
section


/-! # The contributing cosets are precisely those meeting the compact stabilizer. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

open BUFM.Control
theorem lands_coset (i : I) (t : T) (y : G) :
    C.lands D i t 1 y ↔
      ∃ b ∈ C.B, ∃ v ∈ C.U 0, C.w i * y * D.diag t = b * C.w i * D.diag t * v := by
  let b := C.shift D i t
  have e : b.val * (C.w i * ((D.diag t)⁻¹ * (1*y) * D.diag t)) = C.w i * y * D.diag t := by
    simp only [b,shift,mul_assoc,one_mul,inv_mul_cancel_left,mul_inv_cancel_left]
  have d : b.val * C.w i = C.w i * D.diag t := by
    simp only [b,shift,mul_assoc,inv_mul_cancel]
    simp
  constructor
  · rintro ⟨c,hc,v,hv,h⟩
    refine ⟨b.val*c*b.val⁻¹,C.B.mul_mem (C.B.mul_mem b.property hc)
      (C.B.inv_mem b.property),v,hv,?_⟩
    rw [← e,h,mul_assoc (b.val*c*b.val⁻¹),← d]
    simp only [mul_assoc,inv_mul_cancel_left]
  · rintro ⟨c,hc,v,hv,h⟩
    refine ⟨b.val⁻¹*c*b.val,C.B.mul_mem (C.B.mul_mem (C.B.inv_mem b.property) hc)
      b.property,v,hv,?_⟩
    apply mul_left_cancel (a := b.val)
    rw [e,h,mul_assoc c,← d]
    simp only [mul_assoc,mul_inv_cancel_left]

end Cells

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Set Filter Topology
open scoped Pointwise Classical
universe u
variable {G I : Type u} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 370000

open BUFM.Jacquet BUFM.Jacquet.Series Module
variable {F T : Type u} [Field F] [CommGroup T]
namespace Cells
variable (C : Cells G I) {R : Set G} {i : I} {k l : ℕ} {x : G}

variable (η : C.B →* F)

variable (D : C.Directions T)

open BUFM.Control
theorem lands_one_iff (i : I) {t : T} (ht : C.positive D t) {y : G} (hy : y ∈ C.U 0) :
    C.lands D i t 1 y ↔
      ∃ h ∈ C.U 0, C.w i * h * (C.w i)⁻¹ ∈ C.B ∧
        ∃ v ∈ C.U 0, h * D.diag t = y * D.diag t * v := by
  rw [C.lands_coset D]
  constructor
  · rintro ⟨b,hb,v,hv,e⟩
    refine ⟨y*(D.diag t*v⁻¹*(D.diag t)⁻¹),
      (C.U 0).mul_mem hy (ht _ ((C.U 0).inv_mem hv)),?_,v⁻¹,(C.U 0).inv_mem hv,?_⟩
    · rw [← mul_assoc (C.w i),← mul_assoc _ _ (D.diag t)⁻¹,
        ← mul_assoc (C.w i*y),e]
      simpa only [mul_inv_cancel_right] using hb
    · simp only [mul_assoc,inv_mul_cancel,mul_one]
  · rintro ⟨h,_,hh,v,hv,e⟩
    refine ⟨_,hh,v⁻¹,(C.U 0).inv_mem hv,?_⟩
    rw [inv_mul_cancel_right,mul_assoc (C.w i) h,e]
    simp only [mul_assoc,mul_inv_cancel,mul_one]

end Cells

end BUFM.PositiveBG.CellCalculation

end
end


-- Positive.DeterminantCongruencesInAnAssociativeCoefficientAlgebra
section



/-! # A determinant comparison with coefficients in a noncommutative algebra -/

noncomputable section
namespace BUFM.PositiveBG.TraceCriterion
open Matrix Polynomial
universe u
set_option maxHeartbeats 1900000
variable {k A ι : Type u} [Field k] [Ring A] [Algebra k A]
    [Fintype ι] [DecidableEq ι] {m n : ℕ}
    {u v : A →ₐ[k] Matrix ι ι k}
/-- Apply the representation to the coefficients, keeping the variable central. -/
def polyMatrix (u : A →ₐ[k] Matrix ι ι k) : A[X] →+* Matrix ι ι k[X] :=
  matPolyEquiv.symm.toRingHom.comp (mapRingHom u.toRingHom)

def detSeries (u : A →ₐ[k] Matrix ι ι k) (f : A[X]) : k[X] := (polyMatrix u f).det

theorem polyMatrix_C (x : A) : polyMatrix u (C x) = (u x).map C := by
  change matPolyEquiv.symm (Polynomial.map u.toRingHom (C x)) = _
  rw [map_C,matPolyEquiv_symm_C]
  rfl

theorem polyMatrix_X_mul (f : A[X]) :
    polyMatrix u (X^m * f) = ((X : k[X])^m) • polyMatrix u f := by
  apply matPolyEquiv.injective
  rw [matPolyEquiv_map_smul]
  change matPolyEquiv (matPolyEquiv.symm (Polynomial.map u.toRingHom (X ^ m * f))) =
    _ * matPolyEquiv (matPolyEquiv.symm (Polynomial.map u.toRingHom f))
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_pow, Polynomial.map_X]

theorem detSeries_mul (f g : A[X]) :
    detSeries u (f*g) = detSeries u f * detSeries u g := by
  rw [detSeries, map_mul, Matrix.det_mul]
  rfl

end BUFM.PositiveBG.TraceCriterion

end


noncomputable section
namespace BUFM.PositiveBG.TraceCriterion
open Matrix Polynomial
universe u
set_option maxHeartbeats 1900000
variable {k A ι : Type u} [Field k] [Ring A] [Algebra k A]
    [Fintype ι] [DecidableEq ι] {m n : ℕ}
    {u v : A →ₐ[k] Matrix ι ι k}
theorem detSeries_trivial {B : Type*} [CommRing B] (φ : k[X] →+* B)
    (h : φ (X^m) = 0) (f : A[X]) : φ (detSeries u (1 + X^m*f)) = 1 := by
  rw [detSeries,RingHom.map_det,map_add,map_one,polyMatrix_X_mul,map_add,map_one]
  have he : φ.mapMatrix (((X : k[X])^m) • polyMatrix u f) = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    change φ (X^m * polyMatrix u f i j) = 0
    rw [map_mul,h,zero_mul]
  rw [he,add_zero,det_one]

theorem detSeries_unit (hm : 0 < m) (f : A[X]) :
    ¬ X ∣ detSeries u (1 + X^m*f) := by
  rw [X_dvd_iff,← constantCoeff_apply,detSeries_trivial constantCoeff (by
    rw [map_pow,show constantCoeff (X : k[X]) = 0 from coeff_X_zero,zero_pow hm.ne'])]
  exact one_ne_zero

/-- Congruence of determinants of two representations through order n - 1. -/
def Near (u v : A →ₐ[k] Matrix ι ι k) (n : ℕ) (f : A[X]) :=
  X^n ∣ detSeries u f - detSeries v f

theorem Near.high (hm : n ≤ m) (f : A[X]) : Near u v n (1+X^m*f) := by
  let I : Ideal k[X] := Ideal.span {X^n}
  let φ := Ideal.Quotient.mk I
  have h : φ (X^m) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow _ hm))
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,detSeries_trivial φ h,detSeries_trivial φ h,sub_self]

theorem Near.remove {f g : A[X]} (hf : Near u v n f)
    (hu : ¬ X ∣ detSeries u f) (h : Near u v n (f*g)) : Near u v n g := by
  rw [Near,detSeries_mul,detSeries_mul] at h
  apply Polynomial.prime_X.pow_dvd_of_dvd_mul_left n hu
  have hx := dvd_sub h (dvd_mul_of_dvd_left hf (detSeries v g))
  rwa [sub_mul,sub_sub_sub_cancel_right,← mul_sub] at hx

end BUFM.PositiveBG.TraceCriterion

end
end


-- Positive.RemovingOnePolynomialFactorAtAPrescribedOrder
section


/-! # Removing one linear coefficient without dividing by its order -/

noncomputable section
namespace BUFM.PositiveBG.TraceCriterion
open Matrix Polynomial
universe u
set_option maxHeartbeats 1900000
variable {k A ι : Type u} [Field k] [Ring A] [Algebra k A]
    [Fintype ι] [DecidableEq ι] {m n : ℕ}
    {u v : A →ₐ[k] Matrix ι ι k}
theorem detSeries_of_charpoly (a : k) (x : A) :
    detSeries u (1 + X^m*C (a • x)) =
    (eval₂RingHom C (-(X^m * C a))) (u x).charpolyRev := by
  let φ : k[X] →+* k[X] := eval₂RingHom C (-(X^m * C a))
  change _ = φ _
  rw [Matrix.charpolyRev, RingHom.map_det, map_sub, map_one,detSeries,map_add,map_one,
    polyMatrix_X_mul,polyMatrix_C,map_smul]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
    Matrix.smul_apply,smul_eq_mul,map_mul]
  change _ = _ - φ (X * C (u x i j))
  have hx : φ X = -(X^m * C a) := eval₂_X _ _
  have hc (t : k) : φ (C t) = C t := eval₂_C _ _
  rw [map_mul,hx,hc]
  ring

theorem Near.elementary {x : A} (h : (u x).charpoly = (v x).charpoly) (a : k) :
    Near u v n (1 + X^m*C (a • x)) := by
  rw [Near,detSeries_of_charpoly,detSeries_of_charpoly,← reverse_charpoly,← reverse_charpoly,h,sub_self]
  exact dvd_zero _

end BUFM.PositiveBG.TraceCriterion

end


noncomputable section
namespace BUFM.PositiveBG.TraceCriterion
open Matrix Polynomial
universe u
set_option maxHeartbeats 1900000
variable {k A ι : Type u} [Field k] [Ring A] [Algebra k A]
    [Fintype ι] [DecidableEq ι] {m n : ℕ}
    {u v : A →ₐ[k] Matrix ι ι k}
/-- Remove one factor at the current order. Only the constant coefficient
of the remaining polynomial is prescribed. The coefficient algebra may be noncommutative. -/
theorem Near.step {x : A} {f : A[X]} (hm : 0 < m)
    (hx : Near u v n (1+X^m*C x))
    (H : ∀ g : A[X], constantCoeff g = x + constantCoeff f → Near u v n (1+X^m*g)) :
    Near u v n (1+X^m*f) := by
  apply hx.remove (detSeries_unit hm _)
  have eq : (1+X^m*C x)*(1+X^m*f) =
      1+X^m*(C x+f+(C x)*(X^m*f)) := by
    rw [add_mul, one_mul, mul_add (X^m * C x),mul_one,mul_assoc,
      mul_add ((X : A[X])^m),mul_add ((X : A[X])^m)]
    abel
  rw [eq]
  apply H
  rw [map_add,map_add,map_mul,map_mul,map_pow,show constantCoeff (X : A[X]) = 0
    from coeff_X_zero,zero_pow hm.ne',zero_mul,mul_zero,add_zero]
  simp

theorem Near.increase {f : A[X]} (h : constantCoeff f = 0)
    (H : ∀ g, Near u v n (1+X^(m+1)*g)) : Near u v n (1+X^m*f) := by
  obtain ⟨g,rfl⟩ := X_dvd_iff.mpr (show f.coeff 0 = 0 from h)
  rw [← mul_assoc,← pow_succ]
  exact H _

end BUFM.PositiveBG.TraceCriterion

end
end


-- Positive.CharacteristicPolynomialsOnALinearSpanningSet
section


/-! # Characteristic polynomials on a linear spanning set in arbitrary characteristic -/

noncomputable section
namespace BUFM.PositiveBG.TraceCriterion
open Matrix Polynomial
universe u
set_option maxHeartbeats 1900000
variable {k A ι : Type u} [Field k] [Ring A] [Algebra k A]
    [Fintype ι] [DecidableEq ι] {m n : ℕ}
    {u v : A →ₐ[k] Matrix ι ι k}
theorem Near.descend (hm : 0 < m) {S : Set A} (hs : Submodule.span k S = ⊤)
    (he : ∀ x ∈ S, (u x).charpoly = (v x).charpoly)
    (H : ∀ g, Near u v n (1+X^(m+1)*g)) (f : A[X]) :
    Near u v n (1+X^m*f) := by
  let P (x : A) : Prop :=
    ∀ (a : k) (g : A[X]), constantCoeff g = a • x → Near u v n (1+X^m*g)
  have hl (x : A) (hx : x ∈ Submodule.span k S) : P x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro a g hg
      apply Near.step hm (Near.elementary (he x hx) (-a))
      intro t ht
      rw [hg,neg_smul,neg_add_cancel] at ht
      exact Near.increase ht H
    | zero =>
      intro a g hg
      rw [smul_zero] at hg
      exact Near.increase hg H
    | add x y _ _ ix iy =>
      intro a g hg
      apply Near.step hm (ix (-a) (C ((-a) • x)) (by simp))
      intro t ht
      apply iy a
      rw [ht,hg,smul_add,neg_smul,neg_add_cancel_left]
    | smul b x _ ix =>
      intro a g hg
      rw [smul_smul] at hg
      exact ix _ _ hg
  exact hl (constantCoeff f) (hs.symm ▸ Submodule.mem_top) 1 f (one_smul _ _).symm

theorem Near.every {S : Set A} (hs : Submodule.span k S = ⊤)
    (he : ∀ x ∈ S, (u x).charpoly = (v x).charpoly)
    (t : ℕ) (hm : 0 < m) (h : n ≤ m+t) (f : A[X]) :
    Near u v n (1+X^m*f) := by
  induction t generalizing m f with
  | zero => exact Near.high (by omega) f
  | succ t ih =>
    exact Near.descend hm hs he (fun g ↦ ih (by omega) (by omega) g) f

end BUFM.PositiveBG.TraceCriterion

end


noncomputable section
namespace BUFM.PositiveBG.TraceCriterion
open Matrix Polynomial
universe u
set_option maxHeartbeats 1900000
variable {k A ι : Type u} [Field k] [Ring A] [Algebra k A]
    [Fintype ι] [DecidableEq ι] {m n : ℕ}
    {u v : A →ₐ[k] Matrix ι ι k}
theorem detSeries_charpoly (x : A) :
    detSeries u (1 + X^1*C (-x)) = (u x).charpoly.reverse := by
  rw [detSeries,map_add,map_one,polyMatrix_X_mul,polyMatrix_C,map_neg,reverse_charpoly,
    charpolyRev,pow_one,← sub_neg_eq_add]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp [sub_eq_add_neg]

/-- Equality of characteristic polynomials on any linear spanning set extends
to the entire associative algebra, in arbitrary characteristic. -/
theorem charpoly_on_span {S : Set A} (hs : Submodule.span k S = ⊤)
    (he : ∀ x ∈ S, (u x).charpoly = (v x).charpoly) (x : A) :
    (u x).charpoly = (v x).charpoly := by
  have h (n : ℕ) : X^n ∣ (u x).charpoly.reverse - (v x).charpoly.reverse := by
    rw [← detSeries_charpoly,← detSeries_charpoly]
    exact Near.every hs he n (by decide) (by omega) _
  have heq : (u x).charpoly.reverse = (v x).charpoly.reverse := by
    apply sub_eq_zero.mp
    let n := ((u x).charpoly.reverse - (v x).charpoly.reverse).natDegree
    exact eq_zero_of_dvd_of_natDegree_lt (h (n+1)) (by rw [natDegree_X_pow]; exact Nat.lt_succ_self _)
  ext i
  have hi := congrArg (fun f : k[X] ↦ f.coeff (revAt (Fintype.card ι) i)) heq
  simpa only [coeff_reverse,Matrix.charpoly_natDegree_eq_dim,revAt_invol] using hi

end BUFM.PositiveBG.TraceCriterion

end
end
