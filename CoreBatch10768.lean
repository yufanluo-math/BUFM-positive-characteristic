import Packed743.B0042
import CoreBatch00503
import CoreBatch00464
import CoreBatch10765
import CoreBatch00559


-- Extended755.E019
section


/-! # Recovering a matching of equal labels from one on the individual coordinates -/
noncomputable section
namespace BUFM.PositiveBG.SupportMatching
open Matrix Module
open scoped Classical
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 380000
theorem count_slots {I X : Type*} [Fintype I] (d : I → ℕ) (c : I → X) (z : ℕ × X) :
    (∑ a : Σ i, Fin (d i), if (d a.1,c a.1) = z then (1:ℕ) else 0) =
      Fintype.card {i // (d i,c i) = z} * z.1 := by
  rw [Fintype.sum_sigma,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (d i,c i) = z
  · subst z
    simp
  · simp [h]
end BUFM.PositiveBG.SupportMatching

end

noncomputable section
namespace BUFM.PositiveBG.SupportMatching
open Matrix Module
open scoped Classical
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 380000
theorem match_labels {I J X : Type*} [Fintype I] [Fintype J]
    {d : I → ℕ} {b : J → ℕ} (c : I → X) (a : J → X)
    (hd : ∀ i, 0 < d i) (hb : ∀ j, 0 < b j)
    (p : (Σ i, Fin (d i)) ≃ (Σ j, Fin (b j)))
    (hp : ∀ t, (d t.1,c t.1) = (b (p t).1,a (p t).1)) :
    ∃ e : I ≃ J, (∀ i, d i = b (e i)) ∧ ∀ i, c i = a (e i) := by
  have equal (z : ℕ × X) :
      Fintype.card {i // (d i,c i) = z} = Fintype.card {j // (b j,a j) = z} := by
    rcases Nat.eq_zero_or_pos z.1 with h|h
    · have h₁ (i) : (d i,c i) ≠ z := fun e ↦ (hd i).ne' ((congrArg Prod.fst e).trans h)
      have h₂ (j) : (b j,a j) ≠ z := fun e ↦ (hb j).ne' ((congrArg Prod.fst e).trans h)
      simp [Fintype.card_subtype,h₁,h₂]
    apply Nat.eq_of_mul_eq_mul_right h
    rw [← count_slots,← count_slots,← Equiv.sum_comp p]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hp]
  let u := fun z ↦ Fintype.equivOfCardEq (equal z)
  have f (i) := Prod.mk.inj (Equiv.ofFiberEquiv_map u i).symm
  exact ⟨Equiv.ofFiberEquiv u,fun i ↦ (f i).1,fun i ↦ (f i).2⟩
end BUFM.PositiveBG.SupportMatching

end
end


-- Extended755.E020
section


/-! # The nonzero blocks of an intertwiner between two completely reducible actions -/
noncomputable section
namespace BUFM.PositiveBG.SupportMatching
open Matrix Module
open scoped Classical
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 380000
theorem block_entry {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {d : I → ℕ} {b : J → ℕ}
    (U : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (V : ∀ j, Matrix (Fin (b j)) (Fin (b j)) ℂ)
    (T : Matrix (Σ j, Fin (b j)) (Σ i, Fin (d i)) ℂ)
    (h : T * blockDiagonal' U = blockDiagonal' V * T) (j : J) (i : I) :
    (T.submatrix (Sigma.mk j) (Sigma.mk i)) * U i =
      V j * (T.submatrix (Sigma.mk j) (Sigma.mk i)) := by
  ext p q
  have he := congrArg (fun M ↦ M ⟨j,p⟩ ⟨i,q⟩) h
  dsimp only at he
  rw [mul_apply,mul_apply,Fintype.sum_sigma,Fintype.sum_sigma] at he
  rw [Finset.sum_eq_single i,Finset.sum_eq_single j] at he
  · simpa only [blockDiagonal'_apply_eq,mul_apply,submatrix_apply] using he
  · intro k _ hk
    exact Finset.sum_eq_zero fun y _ ↦ by rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hk),zero_mul]
  · simp
  · intro k _ hk
    exact Finset.sum_eq_zero fun y _ ↦ by rw [blockDiagonal'_apply_ne _ _ _ hk,mul_zero]
  · simp
end BUFM.PositiveBG.SupportMatching

end

noncomputable section
namespace BUFM.PositiveBG.SupportMatching
open Matrix Module
open scoped Classical
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 380000
theorem reindex_action {n : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    (e : Fin n ≃ I) (f : Fin n ≃ J) (T : Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (h : T * A.submatrix e e = B.submatrix f f * T) :
    T.submatrix f.symm e.symm * A = B * T.submatrix f.symm e.symm := by
  have ha : (A.submatrix e e).submatrix e.symm e.symm = A := by
    ext
    simp only [submatrix_apply,Equiv.apply_symm_apply]
  have hb : (B.submatrix f f).submatrix f.symm f.symm = B := by
    ext
    simp only [submatrix_apply,Equiv.apply_symm_apply]
  calc
    _ = T.submatrix f.symm e.symm * (A.submatrix e e).submatrix e.symm e.symm := by rw [ha]
    _ = (B.submatrix f f).submatrix f.symm f.symm * T.submatrix f.symm e.symm := by
      rw [submatrix_mul_equiv,h,submatrix_mul_equiv]
    _ = _ := by rw [hb]
end BUFM.PositiveBG.SupportMatching

end

noncomputable section
namespace BUFM.PositiveBG.SupportMatching
open Matrix Module
open scoped Classical
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 380000
theorem degrees_and_det {G : Type*} {n m : ℕ}
    {r : G → Matrix (Fin n) (Fin n) ℂ} {s : G → Matrix (Fin m) (Fin m) ℂ}
    (hr : ∀ H : Submodule ℂ (Fin n → ℂ),
      (∀ g x, x ∈ H → r g *ᵥ x ∈ H) → H = ⊥ ∨ H = ⊤)
    (hs : ∀ H : Submodule ℂ (Fin m → ℂ),
      (∀ g x, x ∈ H → s g *ᵥ x ∈ H) → H = ⊥ ∨ H = ⊤)
    (T : Matrix (Fin m) (Fin n) ℂ) (ht : ∀ g, T * r g = s g * T)
    {p : Fin m} {q : Fin n} (hp : T p q ≠ 0) :
    n = m ∧ ∀ g, (r g).det = (s g).det := by
  have hn : T.mulVecLin ≠ 0 := by
    intro h
    apply hp
    have he := LinearMap.congr_fun h (Pi.single q 1)
    simpa [mulVec_single] using congrFun he p
  have hi : Function.Injective T.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    refine (hr _ ?_).resolve_right (mt LinearMap.ker_eq_top.mp hn)
    intro g x hx
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_mulVec,ht,← mulVec_mulVec,
      show T *ᵥ x = 0 from hx,mulVec_zero]
  have ho : Function.Surjective T.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    refine (hs _ ?_).resolve_left (mt LinearMap.range_eq_bot.mp hn)
    rintro g x ⟨v,rfl⟩
    exact ⟨r g *ᵥ v,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,ht,mulVec_mulVec]⟩
  have h : n = m := by
    simpa using (LinearEquiv.ofBijective T.mulVecLin ⟨hi,ho⟩).finrank_eq
  subst m
  have hh : T.det ≠ 0 := ((isUnit_iff_isUnit_det T).mp (mulVec_injective_iff_isUnit.mp hi)).ne_zero
  refine ⟨rfl,fun g ↦ mul_left_cancel₀ hh ?_⟩
  rw [← det_mul,ht,det_mul,mul_comm]
end BUFM.PositiveBG.SupportMatching

end
end


-- Extended755.E021
section



/-! # The constituents matched by a single nonzero term of the determinant -/
noncomputable section
namespace BUFM.PositiveBG.SupportMatching
open Matrix Module
open scoped Classical
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 380000
theorem match_blocks {I J G : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {n : ℕ} {d : I → ℕ} {b : J → ℕ}
    (hd : ∀ i, 0 < d i) (hb : ∀ j, 0 < b j)
    (e : Fin n ≃ Σ i, Fin (d i)) (f : Fin n ≃ Σ j, Fin (b j))
    (U : ∀ i, G → Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (V : ∀ j, G → Matrix (Fin (b j)) (Fin (b j)) ℂ)
    (hu : ∀ i, ∀ H : Submodule ℂ (Fin (d i) → ℂ),
      (∀ g x, x ∈ H → U i g *ᵥ x ∈ H) → H = ⊥ ∨ H = ⊤)
    (hv : ∀ j, ∀ H : Submodule ℂ (Fin (b j) → ℂ),
      (∀ g x, x ∈ H → V j g *ᵥ x ∈ H) → H = ⊥ ∨ H = ⊤)
    (T : GL (Fin n) ℂ)
    (h : ∀ g, T.val * (blockDiagonal' fun i ↦ U i g).submatrix e e =
      (blockDiagonal' fun j ↦ V j g).submatrix f f * T.val) :
    ∃ p : I ≃ J, (∀ i, d i = b (p i)) ∧ ∀ i g, (U i g).det = (V (p i) g).det := by
  obtain ⟨σ,hσ⟩ := SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType.nonzero_permutation T
  let π := e.symm.trans (σ.trans f)
  let A := T.val.submatrix f.symm e.symm
  have he (t) : A (π t) t ≠ 0 := by
    simpa only [A,π,Equiv.trans_apply,submatrix_apply,Equiv.symm_apply_apply] using hσ (e.symm t)
  have hp (t) : (d t.1,fun g ↦ (U t.1 g).det) =
      (b (π t).1,fun g ↦ (V (π t).1 g).det) := by
    have ht (g) := block_entry (fun i ↦ U i g) (fun j ↦ V j g) A
      (reindex_action e f T.val _ _ (h g)) (π t).1 t.1
    obtain ⟨h₁,h₂⟩ := degrees_and_det (hu t.1) (hv (π t).1) _ ht
      (p:=(π t).2) (q:=t.2) (he t)
    exact Prod.ext h₁ (funext h₂)
  obtain ⟨l,h₁,h₂⟩ := match_labels (fun i g ↦ (U i g).det) (fun j g ↦ (V j g).det) hd hb π hp
  exact ⟨l,h₁,fun i ↦ congrFun (h₂ i)⟩
end BUFM.PositiveBG.SupportMatching

end

noncomputable section
namespace BUFM.PositiveBG.SupportMatching
open Matrix Module
open scoped Classical
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 380000
theorem transition {n : ℕ} (X Y : GL (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (Y * X⁻¹).val * (X.val * M * X.inv) =
      (Y.val * M * Y.inv) * (Y * X⁻¹).val := by
  change Y.val * X.inv * (X.val * M * X.inv) = (Y.val * M * Y.inv) * (Y.val * X.inv)
  rw [← mul_assoc,← mul_assoc,mul_assoc Y.val X.inv X.val,X.inv_val,mul_one]
  rw [← mul_assoc,mul_assoc (Y.val * M) Y.inv Y.val,Y.inv_val,mul_one]
end BUFM.PositiveBG.SupportMatching

end
end


-- Extended755.E074
section




/-! # The hyperplane fixed on a summand with reversal -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Module Matrix Polynomial Control.Adeles.Pieces
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 380000
variable {Δ k V : Type u} [CommGroup Δ] [Fintype Δ] [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : Δ →* End k V} {T J : End k V} {P : Submodule k V} {n : ℕ}

omit [FiniteDimensional k V] [CharZero k] in
theorem differenceOnSummand {Z : End k P}
    (hz : ∀ x, (Z x).val = T x.val) (x : P) :
    ((Z - 1) x).val = (T - 1) x.val := by
  change (Z x).val - x.val = T x.val - x.val
  rw [hz]

omit [FiniteDimensional k V] [CharZero k] in
theorem squareOnSummand {Z : End k P}
    (hz : ∀ x, (Z x).val = T x.val) (ht : (T - 1)^2 = 0) :
    (Z - 1)^2 = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [sq,End.mul_apply,differenceOnSummand hz,differenceOnSummand hz,
      ← End.mul_apply,← sq,ht]
  rfl

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Module Matrix Polynomial Control.Adeles.Pieces
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 380000
variable {Δ k V : Type u} [CommGroup Δ] [Fintype Δ] [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : Δ →* End k V} {T J : End k V} {P : Submodule k V} {n : ℕ}


omit [FiniteDimensional k V] [CharZero k] [Fintype Δ] in
theorem rangeOnRealSummand {Z : End k P} (χ : Δ →* kˣ)
    (hz : ∀ x, (Z x).val = T x.val) (hj : Commute T J)
    (hp : ∀ x : P, ∃ y ∈ Diamond.weight ρ χ, x.val = y + J y) :
    (LinearMap.range (Z-1)).map P.subtype ≤
      ((Diamond.weight ρ χ).map (T-1)).map (1+J) := by
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  obtain ⟨y,hy,e⟩ := hp x
  refine ⟨(T-1) y,⟨y,hy,rfl⟩,?_⟩
  change (T y - y) + J (T y - y) = ((Z-1) x).val
  have hc : T (J y) = J (T y) := DFunLike.congr_fun hj.eq y
  rw [differenceOnSummand hz,e,LinearMap.sub_apply,End.one_apply,map_add,hc,map_sub]
  abel

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Module Matrix Polynomial Control.Adeles.Pieces
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 380000
variable {Δ k V : Type u} [CommGroup Δ] [Fintype Δ] [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : Δ →* End k V} {T J : End k V} {P : Submodule k V} {n : ℕ}


/-- On a summand obtained by adding the reversal, one diagonal orbit on
the full fibre gives a unipotent turn with a fixed hyperplane. -/
theorem atOne_of_orbit {Z : End k P} (χ : Δ →* kˣ)
    (hd : finrank k P = n)
    (hz : ∀ x, (Z x).val = T x.val) (hj : Commute T J)
    (hp : ∀ x : P, ∃ y ∈ Diamond.weight ρ χ, x.val = y + J y)
    (hc : ∀ g, Commute T (ρ g)) (h : Diamond.OneOrbit ρ T) :
    atOne Z n := by
  have h₁ := rangeOnRealSummand χ hz hj hp
  have h₂ := Submodule.finrank_mono h₁
  rw [Submodule.finrank_map_subtype_eq] at h₂
  have h₃ : finrank k (LinearMap.range (Z-1)) ≤ 1 :=
    h₂.trans ((Submodule.finrank_map_le _ _).trans (h.rank hc χ))
  refine ⟨Diamond.charpoly_of_deviation (J:=ULift.{u} (Fin n))
    (by simp) hd ⟨2,squareOnSummand hz (h.square_zero hc)⟩,?_⟩
  have h₄ := (Z-1).finrank_range_add_finrank_ker
  omega

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Extended755.E069
section




/-! # Restricting the closed boundary loop to a character space -/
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
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open Dwork.Hypergeometric


variable {O : Operators e hz} {R : RootLoops pr D.m}
namespace Operators


variable {T₂ : CircleComparison O R δ p} {ι' : Type u}


def rawCharacter (O : Operators e hz) (a : Slots (labels D e) → ZMod D.m) :
    Submodule Cplx.{u} (O.W → Cplx.{u}) :=
  ⨅ z : symmetry (labels D e) N,
    Module.End.eigenspace
      (Matrix.toLin' ((Int.castRingHom Cplx.{u}).mapMatrix (O.a z.val)))
      ((std.symm.toRingHom.comp O.j) (coordinate (labels D e) N a z).val)

omit [NumberField N] in
theorem preserves_raw (h : O.OneTurn) (w : Words.{u})
    (a : Slots (labels D e) → ZMod D.m) :
    ∀ x ∈ O.rawCharacter a,
      Matrix.toLin' ((Int.castRingHom Cplx.{u}).mapMatrix (O.integral w)) x ∈
        O.rawCharacter a := by
  intro x hx
  rw [rawCharacter,Submodule.mem_iInf] at hx ⊢
  intro z
  have hc := (O.preserves (fun z ↦ h.natural z) w z).map
    (Int.castRingHom Cplx.{u}).mapMatrix
  have hm := hc.map Matrix.toLinAlgEquiv'.toRingHom
  rw [Module.End.mem_eigenspace_iff]
  exact (congrArg (fun f : Module.End Cplx.{u} (O.W → Cplx.{u}) ↦ f x)
    hm.symm.eq).trans (by
      change Matrix.toLin' _ (Matrix.toLin' _ x) = _
      rw [Module.End.mem_eigenspace_iff.mp (hx z),map_smul])
end Operators
end CharacterPair
end BUFM.PositiveBG
end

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
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open Dwork.Hypergeometric


variable {O : Operators e hz} {R : RootLoops pr D.m}
namespace Operators


variable {T₂ : CircleComparison O R δ p} {ι' : Type u}


/-- The specialization of Katz's Lemma 10.1 on the original parameter line.
The input uses unipotence and the dimension of inertia invariants. -/
def boundaryInvariants (O : Operators e hz) : Prop :=
  ∀ a : Slots (labels D e) → ZMod D.m, (∑ i, a i) = 0 →
    oneRepeatedValue a → Nontrivial (O.rawCharacter a) →
    ∀ T : Module.End Cplx.{u} (O.rawCharacter a),
    (∀ v : O.rawCharacter a, (T v).val =
      (Int.castRingHom Cplx.{u}).mapMatrix (punctureProduct O.B O.C D.m).val *ᵥ v.val) →
      IsNilpotent (T - 1) ∧ finrank Cplx.{u} (LinearMap.ker (T - 1)) ≤ 1
end Operators
end CharacterPair
end BUFM.PositiveBG
end
end


-- Extended755.E070
section




/-! # One block at infinity from the boundary on the original line -/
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
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open Dwork.Hypergeometric


variable {O : Operators e hz} {R : RootLoops pr D.m}
namespace Operators


variable {T₂ : CircleComparison O R δ p} {ι' : Type u}


omit [NumberField N] in
theorem fractional_turn (h : O.OneTurn) :
    ∃ S : Module.End Cplx.{u} O.partAt,
      (∀ z : O.partAt, (S z).val =
        (Int.castRingHom Cplx.{u}).mapMatrix (O.C⁻¹ * O.B).val *ᵥ z.val) ∧
      ∀ z : O.partAt, ((S ^ D.m) z).val =
        (Int.castRingHom Cplx.{u}).mapMatrix (punctureProduct O.B O.C D.m).val *ᵥ z.val := by
  let f : Matrix O.W O.W ℤ →+* Matrix O.W O.W Cplx.{u} := (Int.castRingHom Cplx.{u}).mapMatrix
  let A := f (O.integral infinity)
  let S : Module.End Cplx.{u} O.partAt :=
    (Matrix.toLin' A).restrict (preserves_raw h infinity (Fermat.exponentAt (labels D e)))
  have he (k : ℕ) (z : O.partAt) : ((S ^ k) z).val = A ^ k *ᵥ z.val := by
    induction k with
    | zero => rw [pow_zero,pow_zero,one_mulVec];rfl
    | succ k ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply]
      change A *ᵥ ((S ^ k) z).val = _
      rw [ih,mulVec_mulVec]
  refine ⟨S,?_,?_⟩
  · intro z
    change f (read O.B O.C infinity).val *ᵥ z.val = _
    rw [infinity,map_mul,map_inv,read_one,read_zero]
  · intro z
    rw [he,O.boundary_product,map_pow,map_pow]
end Operators
end CharacterPair
end BUFM.PositiveBG
end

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
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open Dwork.Hypergeometric


variable {O : Operators e hz} {R : RootLoops pr D.m}
namespace Operators


variable {T₂ : CircleComparison O R δ p} {ι' : Type u}


omit [NumberField L] [Algebra L N] in
theorem boundaryInvariants.at_infinity (h : O.boundaryInvariants) (h₁ : O.OneTurn)
    (T : CircleComparison O R δ p) : O.BlockAtInfinity := by
  intro data
  obtain ⟨S,hS,hB⟩ := fractional_turn h₁
  have hn : Nontrivial O.partAt := (finrank_pos_iff (R:=Cplx.{u})).mp (by
    rw [character_dimension T]
    exact Nat.lt_trans (by decide : 0 < 2) data.large)
  obtain ⟨hu,hk⟩ := h (Fermat.exponentAt (labels D e))
    (balanced_character D e) data.repetition hn (S ^ D.m) hB
  exact ⟨S,hS,SingleBlock.long_of_invariants hu hk⟩
end Operators
end CharacterPair
end BUFM.PositiveBG
end
end
