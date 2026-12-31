import CoreBatch10007
import CoreBatch00504
import CoreBatch00248
import CoreBatch00560
import CoreBatch00464


-- Extended755.E003
section



/-! # Transport of a scalar subquotient to normalized tensor induction -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2840000
set_option synthInstance.maxHeartbeats 260000
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}}
    {F : Type u} [Field F] {n : ℕ} {w : F}
namespace DiagonalLevi

variable {V : Type u} [AddCommGroup V] [Module F V]
  [TopologicalSpace P.F] [IsTopologicalRing P.F]
  {r : GL ι P.F →* Module.End F V} {χ : ι → P.Fˣ →* F}

theorem induced_from_subquotient (D : Panel.Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
    (μ : Multiplicative ℤ →* Fˣ) (hμ : ∀ m, (μ m).val = w ^ m.toAdd)
    (a : Panel.Frame.SubquotientOf r (Series.action (D.borelCharacter d hw χ))) :
    Panel.Frame.SubquotientOf (P:=P)
      (W:=↥(smoothVectors (P:=P.standardB ι) (V:=productSpace F ι) (onTensor d μ χ))) r
      (translate (P:=P.standardB ι) (V:=productSpace F ι) (onTensor d μ χ)) := by
  have h := tensor_character D d hw μ hμ χ
  let q := includeLine (r:=onTensor d μ χ) (η:=D.borelCharacter d hw χ) (z:=vector F ι) h
  have hq : Function.Injective q := includeLine_injective (r:=onTensor d μ χ)
    (η:=D.borelCharacter d hw χ) (z:=vector F ι) h vector_ne
  exact appears.inject (W:=↥(smoothVectors (P:=P.standardB ι) (V:=productSpace F ι) (onTensor d μ χ)))
    (a:=Series.action (D.borelCharacter d hw χ))
    (b:=translate (P:=P.standardB ι) (V:=productSpace F ι) (onTensor d μ χ))
    (r:=r) a q hq (fun _ _ ↦ rfl)

end DiagonalLevi
end BUFM.Jacquet.Parabolic

end
end


-- Extended755.E315
section



/-! # Transport of the parabolic and its modulus along the ordered labels -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control Filter
open scoped TensorProduct Multiplicative Topology
universe u
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 600000
namespace Blocks
namespace OrderedChange
variable {ι A B τ : Type u} [LinearOrder ι] [Fintype ι] [LinearOrder A] [Fintype A]
    [LinearOrder B] [Fintype B] [LinearOrder τ] [Fintype τ]
    (D : Blocks ι (fun _ : A ↦ τ)) (E : Blocks ι (fun _ : B ↦ τ)) (s : A ≃o B)
    (P : Panel.Place.{u})

/-- The underlying permutation includes both the block labels and
all choices of bijections inside the blocks. -/
def indices : Equiv.Perm ι where
  toFun x := E.e.symm ⟨s (D.tag x),(D.e x).2⟩
  invFun y := D.e.symm ⟨s.symm (E.tag y),(E.e y).2⟩
  left_inv x := by simp [tag]
  right_inv y := by simp [tag]

omit [Fintype A] [Fintype B] [Fintype ι] [Fintype τ] [LinearOrder τ] in
theorem onTag (x : ι) : E.tag (indices D E s x) = s (D.tag x) := by
  simp [indices,tag]

omit [Fintype A] [Fintype B] [Fintype ι] [Fintype τ] [LinearOrder τ] in
theorem onRow (i : A) (x : τ) :
    indices D E s (D.row i x) = E.row (s i) x := by
  simp [indices,tag,row]

def matrix : GL ι P.F := P.mono (Iwahori.Alcove.constant (indices D E s))

omit [Fintype A] [Fintype B] [Fintype τ] [LinearOrder τ] in
theorem conjugate {a b : GL ι P.F}
    (h : matrix D E s P * a = b * matrix D E s P) (i j : ι) :
    a.val i j = b.val (indices D E s i) (indices D E s j) := by
  have he := congrArg (fun x : GL ι P.F ↦ x.val (indices D E s i) j) h
  change ((matrix D E s P).val * a.val) _ _ = (b.val * (matrix D E s P).val) _ _ at he
  simp only [Matrix.mul_apply,matrix,Panel.Place.constant_val,Equiv.apply_eq_iff_eq,
    ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero] at he
  simpa using he
end OrderedChange
end Blocks
end BUFM.Jacquet.Parabolic

end

noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control Filter
open scoped TensorProduct Multiplicative Topology
universe u
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 600000
namespace Blocks
namespace OrderedChange
variable {ι A B τ : Type u} [LinearOrder ι] [Fintype ι] [LinearOrder A] [Fintype A]
    [LinearOrder B] [Fintype B] [LinearOrder τ] [Fintype τ]
    (D : Blocks ι (fun _ : A ↦ τ)) (E : Blocks ι (fun _ : B ↦ τ)) (s : A ≃o B)
    (P : Panel.Place.{u})

omit [Fintype A] [Fintype B] [Fintype τ] [LinearOrder τ] in
theorem conjugate_group {a b : GL ι P.F}
    (h : matrix D E s P * a = b * matrix D E s P) :
    a ∈ D.group P ↔ b ∈ E.group P := by
  constructor
  · intro ha i j hij
    obtain ⟨x,rfl⟩ := (indices D E s).surjective i
    obtain ⟨y,rfl⟩ := (indices D E s).surjective j
    rw [← conjugate D E s P h]
    apply ha
    rwa [onTag,onTag,s.lt_iff_lt] at hij
  · intro hb i j hij
    rw [conjugate D E s P h]
    apply hb
    rwa [onTag,onTag,s.lt_iff_lt]

theorem conjugate_project {a : D.group P} {b : E.group P}
    (h : matrix D E s P * a.val = b.val * matrix D E s P) (i : A) :
    D.project P i a = E.project P (s i) b := by
  apply Units.ext
  ext x y
  change a.val.val (D.row i x) (D.row i y) = b.val.val (E.row (s i) x) (E.row (s i) y)
  rw [conjugate D E s P h,onRow,onRow]

theorem conjugate_normalize (v : P.Valuation) {a : D.group P} {b : E.group P}
    (h : matrix D E s P * a.val = b.val * matrix D E s P) :
    D.normalize P v 0 a = E.normalize P v 0 b := by
  change Multiplicative.ofAdd (normalizedDegree _ _ _) =
    Multiplicative.ofAdd (normalizedDegree _ _ _)
  congr 1
  simp only [normalizedDegree,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,
    modulusDegree]
  rw [← s.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← s.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [show ∀ i, s.toEquiv i = s i from fun _ ↦ rfl,s.lt_iff_lt,valDet,conjugate_project D E s P h]
end OrderedChange
end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Extended755.E316
section




/-! # Normalized induction under a change of block coordinates -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control Filter
open scoped TensorProduct Multiplicative Topology
universe u
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 600000
namespace Blocks
namespace OrderedChange
variable {ι A B τ : Type u} [LinearOrder ι] [Fintype ι] [LinearOrder A] [Fintype A]
    [LinearOrder B] [Fintype B] [LinearOrder τ] [Fintype τ]
    (D : Blocks ι (fun _ : A ↦ τ)) (E : Blocks ι (fun _ : B ↦ τ)) (s : A ≃o B)
    (P : Panel.Place.{u})

variable {F : Type u} [Field F] (v : P.Valuation) (C : B → CompactModule F (P.hyp τ))
    (R : ∀ i, GL τ P.F →* Module.End F (C i).space) (w : Multiplicative ℤ →* Fˣ)

theorem on_tensor {a : D.group P} {b : E.group P}
    (h : matrix D E s P * a.val = b.val * matrix D E s P)
    (z : ⨂[F] j, (C j).space) :
    let e := PiTensorProduct.reindex F (fun j ↦ (C j).space) s.toEquiv.symm
    e (E.tensor C R (E.normalize P v 0) w b z) =
      D.tensor (fun i ↦ C (s i)) (fun i ↦ R (s i)) (D.normalize P v 0) w a (e z) := by
  dsimp only
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [tensor,MonoidHom.coe_mk,OneHom.coe_mk,LinearMap.smul_apply,map_smul,
      PiTensorProduct.map_tprod,PiTensorProduct.reindex_tprod,conjugate_normalize D E s P v h,
      conjugate_project D E s P h]
    congr 1
    congr 1
    exact (PiTensorProduct.map_tprod (s:=fun i ↦ (C (s i)).space) (t:=fun i ↦ (C (s i)).space)
      (fun i ↦ R (s i) (E.project P (s i) b)) (fun i ↦ f (s i))).symm
  | add x y hx hy => simp only [map_add,hx,hy]
end OrderedChange
end Blocks
end BUFM.Jacquet.Parabolic

end

noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control Filter
open scoped TensorProduct Multiplicative Topology
universe u
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 600000
namespace Blocks
namespace OrderedChange
variable {ι A B τ : Type u} [LinearOrder ι] [Fintype ι] [LinearOrder A] [Fintype A]
    [LinearOrder B] [Fintype B] [LinearOrder τ] [Fintype τ]
    (D : Blocks ι (fun _ : A ↦ τ)) (E : Blocks ι (fun _ : B ↦ τ)) (s : A ≃o B)
    (P : Panel.Place.{u})

variable {F : Type u} [Field F] (v : P.Valuation) (C : B → CompactModule F (P.hyp τ))
    (R : ∀ i, GL τ P.F →* Module.End F (C i).space) (w : Multiplicative ℤ →* Fˣ)

/-- Transport of normalized induction along a change of block coordinates.
No assertion of commutativity of parabolic induction is needed here. -/
theorem induced [TopologicalSpace P.F] [IsTopologicalRing P.F] :
    let α := E.tensor C R (E.normalize P v 0) w
    let β := D.tensor (fun i ↦ C (s i)) (fun i ↦ R (s i)) (D.normalize P v 0) w
    ∃ f : smoothVectors α ≃ₗ[F] smoothVectors β,
      ∀ g x, f (translate α g x) = translate β g (f x) := by
  dsimp only
  refine Transport.equivalence (matrix D E s P)
    (PiTensorProduct.reindex F (fun j ↦ (C j).space) s.toEquiv.symm) ?_ ?_
    (fun a b h ↦ on_tensor D E s P v C R w h)
  · intro a
    apply (conjugate_group D E s P (a:=a.val) ?_).mp a.prop
    rw [inv_mul_cancel_right]
  · intro b
    apply (conjugate_group D E s P (b:=b.val) ?_).mpr b.prop
    rw [← mul_assoc,mul_inv_cancel_left]
end OrderedChange
end Blocks
end BUFM.Jacquet.Parabolic

end
end
