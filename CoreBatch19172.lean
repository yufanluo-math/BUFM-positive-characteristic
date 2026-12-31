import RedKExterior
import CoreBatch18130
import CoreBatch16146
import CoreBatch16127
import CoreBatch16101
import CoreBatch18132
import CoreBatch10683
import CoreBatch10902
import CoreBatch10670
import RedEResidual


-- RedKConjugate
section


/-! # Transport of the large-circle operator to every exterior slit point -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
open Pencil Milnor Topology
open unitInterval
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {z : ℂ} {i j k : J}


namespace Angular
open PencilCharts LocalSystem
variable {W : Type u}

open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open Analytic Analytic.Radial
attribute [local instance] localPaths
variable (D : Frame m J W) {s s' : ℝ} {b : Plane.{u} m}


open scoped ComplexConjugate
open Matrix
variable {T : ℝ}

open Real
variable [Fintype W] [DecidableEq W]
  {V : Integral m W} {a d : Slit.{u} m} {A B : Matrix W W ℤ}
  {G : Type u} [Group G]

theorem conjugate (r : G →* Matrix W W ℤ)
    (h : ∀ i, ∃ g, ∀ x, V.turn i x = r g *ᵥ x) (ha : 1 < ‖a.val‖)
    (hd : 1 < ‖d.val‖) (hA : V.CircleAt a A) (hB : V.CircleAt d B) :
    ∃ g, B * r g = r g * A := by
  obtain ⟨p,hp₀,hp₁,hp⟩ := outside ha hd
  choose F hF h₁ h₀ using deform hp hp₀ hA
  have hπ (x : W → ℤ) (t : I) : (V.p (F x (t,2*π))).val = p t := by
    rw [hF,phase_end,one_mul]
  obtain ⟨g,hg⟩ := V.common_transport r h a d (0:I) 1 p p.continuous hp₀ hp₁
    (fun x t ↦ F x (t,2*π)) (fun x ↦ (F x).continuous.comp
      (continuous_id.prodMk continuous_const)) hπ h₁
  have hw (x : W → ℤ) : F x (1,0) = V.readAt d (r g *ᵥ (A *ᵥ x)) := by
    have eq : (fun t ↦ F x (t,0)) = fun t ↦ F (A *ᵥ x) (t,2*π) := by
      apply V.cover.eq_of_comp_eq
        ((F x).continuous.comp (continuous_id.prodMk continuous_const))
        ((F _).continuous.comp (continuous_id.prodMk continuous_const)) _ 0
        ((h₀ x).trans (h₁ _).symm)
      exact funext fun t ↦ Subtype.ext (by
        simp only [Function.comp_apply,hF,phase_zero,phase_end,one_mul])
    exact (congrFun eq 1).trans (hg _)
  refine ⟨g,Matrix.ext_of_mulVec_single fun i ↦ ?_⟩
  rw [←mulVec_mulVec,←mulVec_mulVec]
  let v : W → ℤ := Pi.single i 1
  obtain ⟨q,hq,hq',h₁',h₀'⟩ := hB (r g *ᵥ v)
  have eq : q = fun s ↦ F v (1,s) := by
    apply V.cover.eq_of_comp_eq hq
      ((F v).continuous.comp (continuous_const.prodMk continuous_id))
      _ (2*π) (h₁'.trans (hg v).symm)
    exact funext fun t ↦ Subtype.ext (by simp only [Function.comp_apply,id_eq,hq',hF,hp₁])
  exact V.read_injective d (h₀'.symm.trans ((congrFun eq 0).trans (hw v)))


end Angular

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKPower
section



/-! # Positive powers of a unipotent operator in characteristic zero -/
noncomputable section
namespace BUFM.Singular.Central.Join.Fraction
open Finset Cell Pair
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

open BUFM.PositiveBG Module
namespace Shift
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {T : Module.End K V} {x : V} {m : ℕ}

theorem iterate_delta (y : V) (hy : T y = y) (hx : T x = x + y) (d : ℕ) :
    (T^d) x = x + (d:K) • y := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',Module.End.mul_apply,ih,map_add,hx,map_smul,hy,
      Nat.cast_succ,add_smul,one_smul,add_comm ((d:K) • y),add_assoc]

theorem eigen_power [CharZero K] (hm : 0 < m) {c : K} (hn : ∃ d, (T-1)^d = 0)
    (hx : x ≠ 0) (hc : (T^m) x = c • x) : c = 1 ∧ T x = x := by
  obtain ⟨d,hd⟩ := hn
  have h : ((T-1)^d) x = 0 := by rw [hd,LinearMap.zero_apply]
  clear hd
  induction d generalizing x with
  | zero => exact (hx (by simpa using h)).elim
  | succ d ih =>
    rw [pow_succ,Module.End.mul_apply] at h
    let y := (T-1) x
    by_cases hy : y = 0
    · have e : T x = x := sub_eq_zero.mp hy
      rw [iterate_delta 0 (map_zero T) (by rw [e,add_zero]) _,smul_zero,add_zero] at hc
      exact ⟨(smul_left_injective K hx) (hc.symm.trans (one_smul _ x).symm),e⟩
    have e : (T^m) y = c • y := by
      change (T^m) (T x - x) = c • (T x - x)
      rw [map_sub,←Module.End.mul_apply,←pow_succ,pow_succ',Module.End.mul_apply,
        hc,map_smul,smul_sub]
    obtain ⟨rfl,ty⟩ := ih hy e h
    have t : T x = x + y := by change T x = x + (T x - x);abel
    rw [iterate_delta y ty t,one_smul] at hc
    exact (hy ((smul_eq_zero.mp (add_eq_left.mp hc)).resolve_left
      (Nat.cast_ne_zero.mpr hm.ne'))).elim

theorem power_chain [FiniteDimensional K V] [Nontrivial V] [IsAlgClosed K] [CharZero K]
    (T : Module.End K V) (hm : 0 < m)
    (he : ∀ (a : K) (x : V), x ≠ 0 → T x = a • x → a = 1)
    (hl : ∀ x y : V, x ≠ 0 → y ≠ 0 → T x = x → T y = y → ∃ b : K, y = b • x) :
    JordanChain (T^m - 1) := by
  have hn : ∃ d, (T-1)^d = 0 := ⟨_,nil_power T he⟩
  apply from_eigenline
  · exact fun _ _ h e ↦ (eigen_power hm hn h e).1
  intro x y hx hy h₁ h₂
  exact hl x y hx hy (eigen_power hm hn hx (h₁.trans (one_smul K x).symm)).2
    (eigen_power hm hn hy (h₂.trans (one_smul K y).symm)).2

end Shift

end BUFM.Singular.Central.Join.Fraction
end


end


-- RedKRoots
section




/-! # The inverse convention for coordinate rotations -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction
universe u v w
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 580000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes SinglePlace
open Dwork.Hecke Dwork.Fermat
namespace CharacterPair
variable {N : Type u} [Field N] [NumberField N]
  {ι : Type u} [Fintype ι] [DecidableEq ι] {D : Numbers}
  {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open ComplexPoints.Compass Control.Adeles.Pieces SinglePlace.Middle
open scoped Classical
namespace Operators.LocalMonodromy
variable (O : Operators e hz)

open CyclicCover
variable (a : Slots (labels D e) → ZMod D.m) (i j : Slots (labels D e))

abbrev embedding := std.symm.toRingHom.comp O.j

def singleRoot (hz : IsPrimitiveRoot ζ D.m) (i : Slots (labels D e)) : Slots (labels D e) → rootsOfUnity D.m N :=
  Pi.mulSingle i (⟨(anchor hz)⁻¹,(mem_rootsOfUnity _ _).mpr
    (anchor_primitive hz).inv.pow_eq_one⟩ : rootsOfUnity D.m N)

def deckAt (i : Slots (labels D e)) : GL O.W ℤ := O.a.toHomUnits (singleRoot (e:=e) hz i)

def scalar (b : ZMod D.m) : Cplx.{u} := (embedding O ζ⁻¹)^b.val

omit [NumberField N]
theorem primitive_scalar : IsPrimitiveRoot (embedding O ζ⁻¹) D.m :=
  hz.inv.map_of_injective (embedding O).injective

theorem scalar_injective : Function.Injective (scalar O) :=
  fun b c h ↦ ZMod.val_injective _ ((primitive_scalar O).pow_inj b.val_lt c.val_lt h)

theorem scalar_ne (b : ZMod D.m) : scalar O b ≠ 0 :=
  pow_ne_zero _ ((primitive_scalar O).ne_zero (NeZero.ne _))

theorem scalar_order (b : ZMod D.m) : scalar O b ^ D.m = 1 := by
  rw [scalar,←pow_mul,mul_comm,pow_mul,(primitive_scalar O).pow_eq_one,one_pow]

theorem scalar_zero : scalar O 0 = 1 := by simp [scalar]

theorem scalar_one {b : ZMod D.m} (h : scalar O b = 1) : b = 0 :=
  scalar_injective O (h.trans (scalar_zero O).symm)

theorem label_root :
    Diamond.value (label (embedding O) a) (singleRoot (e:=e) hz i) = scalar O (a i) := by
  change embedding O (tupleChar (Integral.Diagonal.eigenvalue (RingHom.id N)) a _) = _
  unfold tupleChar Fermat.weight singleRoot
  rw [prod_eq_single_of_mem i (mem_univ _) (fun x _ hxi ↦ by
    rw [Pi.mulSingle_eq_of_ne hxi];exact map_one (Integral.Diagonal.eigenvalue _ _)),
    Pi.mulSingle_eq_same]
  change embedding O ((ζ⁻¹)^(a i).val) = _
  exact map_pow _ _ _

theorem belongs : singleRoot (e:=e) hz i / singleRoot (e:=e) hz j ∈ symmetry (labels D e) N := by
  change ∏ x, (singleRoot (e:=e) hz i x / singleRoot (e:=e) hz j x) = 1
  rw [prod_div_distrib]
  simp [singleRoot]

def pair (hz : IsPrimitiveRoot ζ D.m) (i j : Slots (labels D e)) : symmetry (labels D e) N :=
  ⟨_,belongs (e:=e) (hz:=hz) i j⟩

end Operators.LocalMonodromy
end CharacterPair
end BUFM.PositiveBG
end


end


-- RedKCharacter
section


/-! # Symmetry weights and the absence of fixed vectors on a Fermat deck coordinate -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction
universe u v w
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 580000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes SinglePlace
open Dwork.Hecke Dwork.Fermat
namespace CharacterPair
variable {N : Type u} [Field N] [NumberField N]
  {ι : Type u} [Fintype ι] [DecidableEq ι] {D : Numbers}
  {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open ComplexPoints.Compass Control.Adeles.Pieces SinglePlace.Middle
open scoped Classical
namespace Operators.LocalMonodromy
variable (O : Operators e hz)

open CyclicCover
variable (a : Slots (labels D e) → ZMod D.m) (i j : Slots (labels D e))

omit [NumberField N]

def tag : symmetry (labels D e) N →* Cplx.{u}ˣ :=
  (label (embedding O) a).comp (symmetry (labels D e) N).subtype

theorem tag_eval (g : symmetry (labels D e) N) :
    Diamond.value (tag O a) g = embedding O (coordinate (labels D e) N a g).val := by
  exact congrArg (embedding O) (Integral.Diagonal.eval (RingHom.id N) a g).symm

theorem in_weight (x : O.rawCharacter a) :
    x.val ∈ Diamond.weight O.diagonalBetti (tag O a) := by
  have hx : x.val ∈ O.rawCharacter a := x.prop
  unfold rawCharacter at hx
  rw [Submodule.mem_iInf] at hx
  intro g
  rw [tag_eval]
  exact Module.End.mem_eigenspace_iff.mp (hx g)

theorem pair_eval :
    Diamond.value (tag O a) (pair hz i j) = scalar O (a i) / scalar O (a j) := by
  change ((label (embedding O) a) (singleRoot hz i / singleRoot hz j)).val = _
  rw [map_div,div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val,div_eq_mul_inv]
  exact congrArg₂ HMul.hMul (label_root O a i) (congrArg Inv.inv (label_root O a j))

abbrev extMat : Matrix O.W O.W ℤ →+* Matrix O.W O.W Cplx.{u} :=
  (Int.castRingHom Cplx.{u}).mapMatrix

theorem no_fixed (v : O.W → Cplx.{u}) (h : extMat O (deckAt O i).val *ᵥ v = v) :
    v = 0 := by
  by_contra hv
  have hd := label_bijective (α:=Slots (labels D e)) (embedding O) (anchor_primitive hz)
  obtain ⟨U,B,hU,hB,hm⟩ := (O.ranks.multiplicities hd Characters.val
    all_survivors).matrices (hd.injective.comp (fun _ _ e ↦ Characters.ext e))
  obtain ⟨b,hb⟩ := diagonal_restriction (fun _ : ULift.{u} Unit ↦ extMat O (deckAt O i).val)
    (fun _ t ↦ Diamond.value (label (embedding O) (Characters.val t)) (singleRoot hz i))
    U B hU hB (fun _ ↦ hm (singleRoot hz i)) (fun _ ↦ 1) v hv
    (fun _ ↦ h.trans (one_smul _ v).symm)
  exact b.prop.1 i (scalar_one O ((label_root O b.val i).symm.trans (hb ⟨()⟩)))



end Operators.LocalMonodromy
end CharacterPair
end BUFM.PositiveBG
end


end


-- RedKRatio
section


/-! # Coordinate operators on a fixed symmetry character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction
universe u v w
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 580000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes SinglePlace
open Dwork.Hecke Dwork.Fermat
namespace CharacterPair
variable {N : Type u} [Field N] [NumberField N]
  {ι : Type u} [Fintype ι] [DecidableEq ι] {D : Numbers}
  {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open ComplexPoints.Compass Control.Adeles.Pieces SinglePlace.Middle
open scoped Classical
namespace Operators.LocalMonodromy
variable (O : Operators e hz)

open CyclicCover
variable (a : Slots (labels D e) → ZMod D.m) (i j : Slots (labels D e))

omit [NumberField N]

def angleAt (i : Slots (labels D e)) := (O.C⁻¹ * deckAt O i).val

theorem ratio_matrix :
    angleAt O i = angleAt O j * O.a (pair hz i j).val := by
  change (O.C⁻¹).val * O.a (singleRoot hz i) =
    (O.C⁻¹).val * O.a (singleRoot hz j) * O.a (singleRoot hz i / singleRoot hz j)
  rw [Matrix.mul_assoc,←map_mul,mul_div_cancel]

theorem ratio_action (x : O.rawCharacter a) :
    extMat O (angleAt O i) *ᵥ x.val =
      (scalar O (a i) / scalar O (a j)) • (extMat O (angleAt O j) *ᵥ x.val) := by
  have hx : extMat O (O.a (pair hz i j).val) *ᵥ x.val =
      (scalar O (a i) / scalar O (a j)) • x.val := by
    rw [←pair_eval]
    exact in_weight O a x (pair hz i j)
  rw [ratio_matrix O i j,map_mul,←mulVec_mulVec,hx,mulVec_smul]

def action (h : O.OneTurn) (w : Words.{u}) : Module.End Cplx.{u} (O.rawCharacter a) :=
  (Matrix.toLin' (extMat O (O.integral w))).restrict (preserves_raw h w a)

theorem action_val (h : O.OneTurn) (w : Words.{u}) (x : O.rawCharacter a) :
    (action O a h w x).val = extMat O (O.integral w) *ᵥ x.val := rfl

theorem action_mul (h : O.OneTurn) (w w' : Words.{u}) :
    action O a h (w*w') = action O a h w * action O a h w' := by
  ext x : 1
  apply Subtype.ext
  rw [Module.End.mul_apply,action_val,action_val,action_val,map_mul,map_mul,mulVec_mulVec]

theorem action_one (h : O.OneTurn) : action O a h 1 = 1 := by
  ext x : 1
  apply Subtype.ext
  rw [action_val,map_one,map_one,one_mulVec]
  rfl

def represents (h : O.OneTurn) : Words.{u} →* Module.End Cplx.{u} (O.rawCharacter a) :=
  ⟨⟨action O a h,action_one O a h⟩,action_mul O a h⟩

theorem distinguished : angleAt O (Sum.inl O.i) = O.integral infinity := by
  change (O.C⁻¹ * O.B).val = (read O.B O.C infinity).val
  simp only [infinity,map_mul,map_inv,read_one,read_zero]

end Operators.LocalMonodromy
end CharacterPair
end BUFM.PositiveBG
end


end


-- RedKNormalized
section


/-! # Normalizing the clockwise generator by its character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction
universe u v w
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 580000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes SinglePlace
open Dwork.Hecke Dwork.Fermat
namespace CharacterPair
variable {N : Type u} [Field N] [NumberField N]
  {ι : Type u} [Fintype ι] [DecidableEq ι] {D : Numbers}
  {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open ComplexPoints.Compass Control.Adeles.Pieces SinglePlace.Middle
open scoped Classical
namespace Operators.LocalMonodromy
variable (O : Operators e hz)

open CyclicCover
variable (a : Slots (labels D e) → ZMod D.m) (i j : Slots (labels D e))

omit [NumberField N]

def normalized (h : O.OneTurn) : Module.End Cplx.{u} (O.rawCharacter a) :=
  (scalar O (a (Sum.inl O.i)))⁻¹ • action O a h infinity

theorem on_character (h : O.OneTurn) (x : O.rawCharacter a) :
    extMat O (angleAt O i) *ᵥ x.val = scalar O (a i) • (normalized O a h x).val := by
  rw [ratio_action O a i (Sum.inl O.i),distinguished,div_eq_mul_inv,MulAction.mul_smul]
  rfl

theorem power (h : O.OneTurn) :
    (normalized O a h)^D.m = action O a h (infinity ^ D.m) := by
  rw [normalized,smul_pow,inv_pow,scalar_order,inv_one,one_smul]
  exact (map_pow (represents O a h) infinity D.m).symm

theorem eigenvalue (h : O.OneTurn)
    (hm : multiple a = {0})
    (he : ∀ (v : O.W → Cplx.{u}), v ≠ 0 → ∀ χ : Slots (labels D e) → Cplx.{u},
      (∀ i, extMat O (angleAt O i) *ᵥ v = χ i • v) →
      ∀ k, ∃ i, i ≠ k ∧ χ i = 1)
    (c : Cplx.{u}) (x : O.rawCharacter a) (hx : x ≠ 0)
    (hc : normalized O a h x = c • x) : c = 1 := by
  have hx' : x.val ≠ 0 := fun e ↦ hx (Subtype.ext e)
  have H := he x.val hx' (fun i ↦ scalar O (a i)*c) (by
    intro i
    dsimp only
    rw [on_character O a i h,hc,MulAction.mul_smul]
    rfl)
  obtain ⟨i,_,hi⟩ := H (Sum.inl O.i)
  obtain ⟨j,hj,hj'⟩ := H i
  dsimp only at hi hj'
  have hne : c ≠ 0 := by intro hc;rw [hc,mul_zero] at hi;exact zero_ne_one hi
  have eq : a j = a i := scalar_injective O (mul_right_cancel₀ hne (hj'.trans hi.symm))
  have hs : a i ∈ multiple a := ⟨j,i,hj,eq,rfl⟩
  rw [hm,Set.mem_singleton_iff] at hs
  rw [hs,scalar_zero,one_mul] at hi
  exact hi



end Operators.LocalMonodromy
end CharacterPair
end BUFM.PositiveBG
end


end


-- RedKFixed
section


/-! # The unique fixed line from the orbit of vanishing cycles -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction
universe u v w
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 580000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes SinglePlace
open Dwork.Hecke Dwork.Fermat
namespace CharacterPair
variable {N : Type u} [Field N] [NumberField N]
  {ι : Type u} [Fintype ι] [DecidableEq ι] {D : Numbers}
  {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open ComplexPoints.Compass Control.Adeles.Pieces SinglePlace.Middle
open scoped Classical
namespace Operators.LocalMonodromy
variable (O : Operators e hz)

open CyclicCover
variable (a : Slots (labels D e) → ZMod D.m) (i j : Slots (labels D e))

omit [NumberField N]

def loss (i : Slots (labels D e)) : Module.End Cplx.{u} (O.W → Cplx.{u}) :=
  Matrix.toLin' (extMat O (deckAt O i).val) - 1

theorem loss_injective : Function.Injective (loss O i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  exact no_fixed O i v (sub_eq_zero.mp hv)

theorem loss_eq (h : O.OneTurn) (hi : a i = 0) (x : O.rawCharacter a)
    (hx : normalized O a h x = x) :
    loss O i x.val = (O.punctureBetti - 1) x.val := by
  have t := on_character O a i h x
  rw [hx,hi,scalar_zero,one_smul] at t
  have he : extMat O (deckAt O i).val *ᵥ x.val = extMat O O.C.val *ᵥ x.val := by
    have hh := congrArg (fun y ↦ extMat O O.C.val *ᵥ y) t
    dsimp only at hh
    rw [mulVec_mulVec,←map_mul,angleAt,←Units.val_mul,mul_inv_cancel_left] at hh
    exact hh
  exact congrArg (fun v ↦ v - x.val) he

theorem line (h : O.OneTurn) (ho : Diamond.OneOrbit O.diagonalBetti O.punctureBetti)
    (hm : multiple a = {0}) (x y : O.rawCharacter a) (hx : x ≠ 0) (_hy : y ≠ 0)
    (ex : normalized O a h x = x) (ey : normalized O a h y = y) :
    ∃ c : Cplx.{u}, y = c • x := by
  obtain ⟨i,_,_,hi,_⟩ := show (0:ZMod D.m) ∈ multiple a by rw [hm];exact Set.mem_singleton _
  obtain ⟨v,hv⟩ := ho.line (commute_turn h) (tag O a)
  have ct (z : O.rawCharacter a) (ez : normalized O a h z = z) :
      ∃ c : Cplx.{u}, c • v = loss O i z.val := by
    apply Submodule.mem_span_singleton.mp
    apply hv
    exact ⟨z.val,in_weight O a z,(loss_eq O a i h hi z ez).symm⟩
  obtain ⟨r,hr⟩ := ct x ex
  obtain ⟨s,hs⟩ := ct y ey
  have hr' : r ≠ 0 := by
    intro e
    rw [e,zero_smul] at hr
    exact hx (Subtype.ext (loss_injective O i (hr.symm.trans (map_zero _).symm)))
  refine ⟨s/r,Subtype.ext (loss_injective O i ?_)⟩
  change loss O i y.val = loss O i ((s/r) • x.val)
  rw [map_smul,←hr,←hs,←MulAction.mul_smul,div_mul_cancel₀ _ hr']



end Operators.LocalMonodromy
end CharacterPair
end BUFM.PositiveBG
end


end


-- RedKSimilarity
section


/-! # Conjugating the Jordan chain by a transport word -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction
universe u v w
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 580000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes SinglePlace
open Dwork.Hecke Dwork.Fermat
namespace CharacterPair
variable {N : Type u} [Field N] [NumberField N]
  {ι : Type u} [Fintype ι] [DecidableEq ι] {D : Numbers}
  {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open ComplexPoints.Compass Control.Adeles.Pieces SinglePlace.Middle
open scoped Classical
namespace Operators.LocalMonodromy
variable (O : Operators e hz)

open CyclicCover
variable (a : Slots (labels D e) → ZMod D.m) (i j : Slots (labels D e))

omit [NumberField N]

variable (h : O.OneTurn) (g : Words.{u})

def exchange : (O.rawCharacter a) ≃ₗ[Cplx.{u}] O.rawCharacter a :=
  LinearEquiv.ofLinear (action O a h g⁻¹) (action O a h g)
    (show action O a h g⁻¹ * action O a h g = 1 by
      rw [←action_mul,inv_mul_cancel,action_one])
    (show action O a h g * action O a h g⁻¹ = 1 by
      rw [←action_mul,mul_inv_cancel,action_one])

theorem exchange_cancel (x : O.rawCharacter a) :
    exchange O a h g (action O a h g x) = x :=
  (exchange O a h g).apply_symm_apply x

theorem conjugation (M : Matrix O.W O.W ℤ)
    (he : M * O.integral g = O.integral g * O.integral (infinity ^ D.m))
    (T : Module.End Cplx.{u} (O.rawCharacter a))
    (ht : ∀ x : O.rawCharacter a, (T x).val = extMat O M *ᵥ x.val)
    (hj : JordanChain (action O a h (infinity ^ D.m) - 1)) :
    JordanChain (T-1) := by
  have hh (x : O.rawCharacter a) :
      T (action O a h g x) = action O a h g (action O a h (infinity^D.m) x) := by
    apply Subtype.ext
    rw [ht,action_val,action_val,action_val,mulVec_mulVec,mulVec_mulVec,
      ←map_mul,←map_mul,he]
  obtain ⟨d,f,hf⟩ := hj
  refine ⟨d,(exchange O a h g).trans f,fun x i ↦ ?_⟩
  obtain ⟨y,hy⟩ := (exchange O a h g).symm.surjective x
  change action O a h g y = x at hy
  subst x
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearMap.sub_apply,Module.End.one_apply,
    hh,map_sub,exchange_cancel,exchange_cancel]
  exact hf y i



end Operators.LocalMonodromy
end CharacterPair
end BUFM.PositiveBG
end


end


-- RedKMonodromy
section



/-! # Local monodromy at infinity on the actual symmetry character -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction
universe u v w
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 580000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes SinglePlace
open Dwork.Hecke Dwork.Fermat
namespace CharacterPair
variable {N : Type u} [Field N] [NumberField N]
  {ι : Type u} [Fintype ι] [DecidableEq ι] {D : Numbers}
  {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open ComplexPoints.Compass Control.Adeles.Pieces SinglePlace.Middle
open scoped Classical
namespace Operators.LocalMonodromy
variable (O : Operators e hz)

open CyclicCover
variable (a : Slots (labels D e) → ZMod D.m) (i j : Slots (labels D e))

omit [NumberField N]

open BUFM.Singular.Central.Join.Fraction
variable (U : PencilCharts.Frame D.m (Slots (labels D e)) O.W)

theorem canonical (h : O.LocalVariation) (hc : U.matrix = O.C)
    (hB : ∀ i, U.lattice.matrixAt i (primitive D.m).pow_eq_one (deckAt O i).val.mulVec)
    (hm : multiple a = {0}) (hn : Nontrivial (O.rawCharacter a)) :
    JordanChain (action O a h.turn (infinity ^ D.m) - 1) := by
  rw [←power]
  apply Shift.power_chain _ (NeZero.pos D.m) _ (line O a h.turn h.full_orbit hm)
  apply eigenvalue O a h.turn hm
  intro v hv χ hχ k
  apply Angular.repeated U (deckAt O) (oddDegree D) hB v hv χ _ k
  intro i
  rw [Angular.coordinate,hc]
  exact hχ i

theorem on_frame {L : Type u} [Field L] [NumberField L] (b : AlgebraicClosure L →+* ℂ)
    (h : O.LocalVariation) (hc : U.matrix = O.C)
    (hB : ∀ i, U.lattice.matrixAt i (primitive D.m).pow_eq_one (deckAt O i).val.mulVec) :
    O.KatzAtZero U.integral := by
  have hR : U.integral.Rotates O.B.val :=
    U.rotates (Sum.inl O.i) _ (hB (Sum.inl O.i))
  have hC : ∀ v, U.integral.turn 0 v = O.C.val *ᵥ v := by
    intro v
    rw [U.meridian,hc]
  have hv : U.integral.Acts O.circleMatrix := hR.all O.period hC
  obtain ⟨z,hz,h₁⟩ := ComplexPoints.Compass.Integral.clockwise
    (ComplexPoints.Compass.analytic b D.m) (oddDegree D) hR hC
  have h₂ : U.integral.CircleAt z (O.integral (infinity^D.m)) := by
    rw [←O.boundary_product]
    exact h₁
  intro d hd M hM a _ hm hn T ht
  obtain ⟨g,hg⟩ := Angular.conjugate O.integral (generated_turns hv) hz hd h₂ hM
  exact conjugation O a h.turn g M.val hg T ht (canonical O a U h hc hB hm hn)



end Operators.LocalMonodromy
end CharacterPair
end BUFM.PositiveBG
end


end


-- RedKFrame
section


/-! # Katz’s one repeated value criterion at the marked odd pencil -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction
universe u v w
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 580000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes SinglePlace
open Dwork.Hecke Dwork.Fermat
namespace CharacterPair
variable {N : Type u} [Field N] [NumberField N]
  {ι : Type u} [Fintype ι] [DecidableEq ι] {D : Numbers}
  {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open ComplexPoints.Compass Control.Adeles.Pieces SinglePlace.Middle
open scoped Classical
namespace Operators.LocalMonodromy
variable (O : Operators e hz)

open BUFM.Singular.Central
open RealCohomology.Descent.ProjectiveBetti
open Integral.NodalOrbit
variable {L : Type u} [Field L] [NumberField L] [Algebra L N]
omit [NumberField N]

theorem on_marking {Y : ProjectiveBetti.Lattice N (Slots (labels D e)) D.m}
    (U : OddFrame.Frame e Y) (j : ι) (hz : IsPrimitiveRoot ζ D.m)
    (ht : U.lattice.Matches Y.j (ProjectiveBetti.pull Y.action))
    (hi : Y.j ζ⁻¹ = unit D.m)
    (hp : OddFrame.pairing (Y:=Y) U) (b : AlgebraicClosure L →+* ℂ) :
    ((OddFrame.project (Y:=Y) U j).ops hz).KatzAtZero U.integral := by
  let O := (OddFrame.project (Y:=Y) U j).ops hz
  have h : O.LocalVariation := (OddFrame.fibre (Y:=Y) U j hz ht (hp.disk j).node).toLocal.one.variation
  refine on_frame O U b h rfl (fun i ↦ ?_)
  refine ht.one_coordinate (primitive D.m).pow_eq_one i (x:=singleRoot (e:=e) hz i) ?_ ?_
  · rw [singleRoot,Pi.mulSingle_eq_same]
    exact hi
  intro j hji
  exact Pi.mulSingle_eq_of_ne hji _



end Operators.LocalMonodromy
end CharacterPair
end BUFM.PositiveBG
end


end


-- RedKMarked
section


/-! # Katz’s one repeated value criterion at the marked odd pencil -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module Finset Reduction
universe u v w
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 580000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes SinglePlace
open Dwork.Hecke Dwork.Fermat
namespace CharacterPair
variable {N : Type u} [Field N] [NumberField N]
  {ι : Type u} [Fintype ι] [DecidableEq ι] {D : Numbers}
  {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open ComplexPoints.Compass Control.Adeles.Pieces SinglePlace.Middle
open scoped Classical
namespace Operators.LocalMonodromy
variable (O : Operators e hz)

open BUFM.Singular.Central
open RealCohomology.Descent.ProjectiveBetti
open Integral.NodalOrbit
variable {L : Type u} [Field L] [NumberField L] [Algebra L N]


theorem actual (hF : Fourier.Chenevert.{u}) (hD : FermatTopology.{u}) (Q : FieldView L N)
    (hz : IsPrimitiveRoot ζ D.m) (e : ι ≃ Index D.r) :
    let G := oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)
    ((OddFrame.project (Y:=G.projective) G.U (oddIndex e)).ops hz).KatzAtZero G.U.integral := by
  let G := oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)
  have hc := (oddOrigin hD D e).sphere (oddDegree D) D.odd (slot_count (admissible D e).injective)
  have hp : OddFrame.pairing (Y:=G.projective) G.U := ⟨BUFM.Singular.Cell.Horn.sphere_class _,hc.intersection⟩
  exact on_marking (L:=L) (Y:=G.projective) G.U (oddIndex e) hz G.agrees
    (oddMark_normalization hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) hp
    (ComplexPoints.Compass.geometric (hz.map_of_injective Q.subfield.injective))



end Operators.LocalMonodromy
end CharacterPair
end BUFM.PositiveBG
end


end


-- RedKFull
section



/-! # Removing the odd-rank monodromy hypothesis -/
set_option Elab.async false
set_option autoImplicit false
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

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 4400000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

theorem PencilCheckOddReduced.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : PencilCheckOddReduced hF hD T H) :
    PencilCheckOdd hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  exact .sheaves (Operators.LocalMonodromy.actual hF hD Q hz e) t w


end CharacterPair
end BUFM.PositiveBG
end


end


-- RedGOldInterface
section


/-! # The same explicit matrix equations for every representative of the framed functor -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open MatrixTheorem Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open MatrixTheorem.FixedResidue Primes NormSymbol PositiveBG.PlaceRing.DirectArtin
attribute [local instance] local_top
open FixedResidue.UnitType FiniteComparison.FiniteExtensions.Independent

theorem components_of_characters [Fact p.Prime] (H : CharacterStatements.{u} p)
    (d : FiniteReciprocity.{u}) : UnitType.Components d p := by
  intro A ι _ _ _ _ _ _ _ _ _ _ ℓ _ V _ _ _ _ _ a q ha hv hne hu hq he hn χ hχ X hX
  subst q
  let C := (d V.D).finiteLaws.symbol
  obtain ⟨φ,hφ⟩ := arithmetic_lift (A:=V.D) ℓ
  obtain ⟨T⟩ := PositiveBG.Published.deriveTame.localTame ℓ V.D φ hφ
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=(ResidueField V.D)ˣ)
  obtain ⟨r⟩ := residue_coordinate T g rfl
  obtain ⟨η,hη,he'⟩ := compatible_characters (χ:=χ) r hg C hne (fun i ↦ (hχ i).2)
  let ψ := characters r η
  have hψ (i) : IsLocallyConstant (ψ i) := (smooth_characters r hη i).1
  have hm : character C hψ = χ := by
    funext i
    apply MonoidHom.ext
    intro u
    obtain ⟨x,_,hx⟩ := inertia_for_unit C u
    rw [UnitType.value hψ C i hx,show ψ i x = _ from he' i x u hx,inv_inv]
  have hx : Natural X.l (fun x ↦ ResiduePower V.D x 1) ψ :=
    presented hψ C (by rw [hm];exact hX)
  obtain ⟨hB,h⟩ := coefficient_algebra (Nat.card (ResidueField V.D)) g hη
  letI := h.noeth
  letI := h.complete
  obtain ⟨hl,hs⟩ := residue_fixed h
  let Y : Yoneda.Source A := {
    R := ringOf (Nat.card (ResidueField V.D)) g η
    l := MatrixTheorem.coeff (Nat.card (ResidueField V.D)) g η
    same := hs }
  have hp := (Nat.coprime_primes (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).mpr hne
  have hc := he.gcd_eq.trans (Nat.gcd_one_left _)
  obtain ⟨f,hf⟩ := Yoneda.representing_iso (X:=X) (Y:=Y) hx
    (represents (represents_local r η hp hc)).natural
  obtain ⟨hr,hi⟩ := H (ι:=ι) hu hq he rfl hg
  have htr (ht : ∀ i, χ i = 1) :
      CaseOne (characterEquations (Nat.card (ResidueField V.D)) g η) (base ι A a)
        (Fintype.card ι ^ 2) := by
    have ht' : η = fun _ ↦ 1 := by
      funext i
      apply (MonoidHom.eq_iff_eq_on_generator hg _ _).2
      obtain ⟨u,hu'⟩ := unit_for_inertia C T.inert
      have e := he' i T.τ u hu'
      change (η i (r.d (T.β T.τ)))⁻¹ = _ at e
      rw [r.at_tau,ht i,MonoidHom.one_apply,inv_one,inv_eq_one] at e
      exact e
    rw [ht']
    exact hr
  have hdi (ht : Function.Injective χ) : Function.Injective η := by
    intro i j h
    apply ht
    apply MonoidHom.ext
    intro u
    obtain ⟨x,_,hx⟩ := inertia_for_unit C u
    apply inv_injective
    rw [← he' i x u hx,← he' j x u hx]
    change (η i _)⁻¹ = (η j _)⁻¹
    rw [h]
  rw [← hf a]
  refine ⟨?_,fun ht ↦ Yoneda.unique_lift f (htr ht).unique,
    fun ht ↦ Yoneda.irreducible f (hi η (hdi ht) hη).irreducible⟩
  rintro (ht|ht)
  · exact Yoneda.whole f (htr ht).horizontal
  exact Yoneda.whole f (hi η (hdi ht) hη).horizontal

theorem components_of_matrix [Fact p.Prime] (H : MatrixTheorem.Thorne.{u} p)
    (d : FiniteReciprocity.{u}) : UnitType.Components d p :=
  components_of_characters (characters_of_matrix H) d



end BUFM.TameGeometry.Direct
end


end


-- RedGOldClosed
section


/-! # The original tame component conclusion for every finite reciprocity law -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open MatrixTheorem Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open MatrixTheorem.FixedResidue Primes NormSymbol PositiveBG.PlaceRing.DirectArtin
open FixedResidue.UnitType FiniteComparison.FiniteExtensions.Independent

theorem old (D : FiniteReciprocity.{u}) (p : ℕ) [Fact p.Prime] :
    MatrixTheorem.FixedResidue.UnitType.Components D p :=
  components_of_matrix (thorne p) D

#check @old


end BUFM.TameGeometry.Direct
end


end


-- RedEApplication
section



/-! # Residual image from the marked sphere duality -/
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

open Dwork.DualPair.Integral.NodalOrbit Dwork.Fermat


theorem PencilCheckEvenData.application [Fact m.Prime]
    (G : BUFM.Singular.Central.EvenMarking m K) [CharZero K]
    (hm : 2 < m) (ho : Odd m) (hω : IsPrimitiveRoot ω m)
    {n : ℕ} (hn : 0 < n) (he : Even n) (hd : n+2 < m)
    (hs : SphereDuality G.U G.reversal.L.Q.val) :
    Circles.residualImage hω (G.reversal.ranked hω) n G.U.integral := by
  have hp : Circles.EvenFrame.pairing (Y:=G.reversal) G.U :=
    ⟨BUFM.Singular.Cell.Horn.sphere_class _,hs.intersection⟩
  exact Transvection.Full.residual (Y:=G.reversal) G.U hm ho he hn hd hω G.acts
    (Circles.EvenFrame.disc (Y:=G.reversal) G.U hω G.acts G.flip ((hp.disk ho).node hm))



end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end


end


-- RedERoute
section


/-! # Removing the residual-image input from the even pencil -/
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 1500000

open Dwork.DualPair.Integral.NodalOrbit Dwork.Fermat


theorem PencilCheckEvenData.actual [Fact m.Prime] [NumberField K]
    (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u})
    (ht : RootTrace m K) (hm : 2 < m) (ho : Odd m)
    {n : ℕ} (hn : 0 < n) (he : Even n) (hd : n+2 < m) :
    Circles.residualImage ht.choose_spec.1
      ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.ranked
        ht.choose_spec.1) n (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.integral := by
  let G := evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)
  have hs : SphereDuality G.U G.reversal.L.Q.val :=
    (evenOrigin hD m hm ho).sphere hm ho
      ((Fintype.card_congr (Circles.Nodal.coordinates m)).symm.trans (Fintype.card_fin _))
  exact PencilCheckEvenData.application G hm ho ht.choose_spec.1 hn he hd hs

theorem PencilCheckEvenReduced.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}} {M : Rational.Models}
    (X : PencilCheckEvenReduced hF hD M) : PencilCheckEven hF hD M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨t⟩ := X (ι:=ι) hm hn he hr ht dim ho
  exact .sheaves (PencilCheckEvenData.actual hF hD ht hm ho hn he dim) t




end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end


end
