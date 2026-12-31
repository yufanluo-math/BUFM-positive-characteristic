import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import BUFM.FreeFactors
import BUFM.LevelNorm
import Positive.UniformTranslates
import Positive.ProjectedSpace
import CoreBatch00103
import CoreBatch00108
import CoreBatch00253
import CoreBatch10062
import CoreBatch00281
import CoreBatch00277
import CoreBatch00283
import Positive.RawFromSpectrum


-- ExteriorPlane
section




/-! # The canonical pairing with values in the exterior square of a plane -/

noncomputable section
namespace BUFM.Dwork.Binary.Elliptic.Curve
open Matrix Module
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

namespace Plane
variable {k : Type u} [Field k]
abbrev V (k : Type u) := Fin 2 → k

theorem update_left (x y z : V k) :
    Function.update ![x,y] (0 : Fin 2) z = ![z,y] := by
  funext i
  fin_cases i <;> simp

theorem update_right (x y z : V k) :
    Function.update ![x,y] (1 : Fin 2) z = ![x,z] := by
  funext i
  fin_cases i <;> simp

def wedge : V k →+ V k →+ ⋀[k]^2 (V k) :=
  AddMonoidHom.mk' (fun x ↦
    AddMonoidHom.mk' (fun y ↦ exteriorPower.ιMulti k 2 ![x,y]) (by
      intro y z
      simpa only [update_right] using
        (exteriorPower.ιMulti k 2).map_update_add ![x,y] 1 y z)) (by
    intro x z
    apply AddMonoidHom.ext
    intro y
    exact (show exteriorPower.ιMulti k 2 ![x+z,y] =
      exteriorPower.ιMulti k 2 ![x,y] + exteriorPower.ιMulti k 2 ![z,y] by
        simpa only [update_left] using
          (exteriorPower.ιMulti k 2).map_update_add ![x,y] 0 x z))

theorem alternating (x : V k) : wedge x x = 0 :=
  (exteriorPower.ιMulti k 2).map_eq_zero_of_eq ![x,x]
    (i:=0) (j:=1) rfl (by decide)

theorem detect (x y : V k) (h : wedge x y = 0) : x 0 * y 1 - x 1 * y 0 = 0 := by
  let d : (⋀[k]^2 (V k)) →ₗ[k] k :=
    exteriorPower.alternatingMapLinearEquiv Matrix.detRowAlternating
  have h' : d (exteriorPower.ιMulti k 2 ![x,y]) = 0 := by
    change d (wedge x y) = 0
    rw [h,map_zero]
  unfold d at h'
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at h'
  change (Matrix.of ![x,y]).det = 0 at h'
  rw [Matrix.det_fin_two] at h'
  exact h'

theorem perfect (x : V k) (h : ∀ y, wedge x y = 0) : x = 0 := by
  have h₀ := detect x ![0,1] (h _)
  have h₁ := detect x ![1,0] (h _)
  funext i
  fin_cases i
  · simpa using h₀
  · simpa using h₁

theorem functorial (f : V k →ₗ[k] V k) (x y : V k) :
    exteriorPower.map 2 f (wedge x y) = wedge (f x) (f y) := by
  change exteriorPower.map 2 f (exteriorPower.ιMulti k 2 ![x,y]) =
    exteriorPower.ιMulti k 2 ![f x,f y]
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  fin_cases i <;> rfl

end Plane

end BUFM.Dwork.Binary.Elliptic.Curve
end

end


-- ExteriorCarrier
section


/-! # Transport of the universal exterior pairing through additive identifications -/

noncomputable section
namespace BUFM.Dwork.Binary.Elliptic.Curve
open Matrix Module
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

namespace Plane
variable {k A W Γ Y : Type u} [Field k] [AddCommGroup A] [AddCommGroup W]
    (b : V k ≃+ A) (e : (⋀[k]^2 (V k)) ≃+ W)

def squareForm : A →+ A →+ W :=
  AddMonoidHom.mk' (fun x ↦ e.toAddMonoidHom.comp
    ((wedge (b.symm x)).comp b.symm.toAddMonoidHom)) (by
      intro x y
      apply AddMonoidHom.ext
      intro z
      change e (wedge (b.symm (x+y)) (b.symm z)) =
        e (wedge (b.symm x) (b.symm z)) + e (wedge (b.symm y) (b.symm z))
      rw [map_add b.symm,map_add wedge,AddMonoidHom.add_apply,map_add e])

theorem squareForm_alt (x : A) : squareForm b e x x = 0 := by
  change e (wedge (b.symm x) (b.symm x)) = 0
  rw [alternating,map_zero]

theorem squareForm_perfect (x : A) (h : ∀ y, squareForm b e x y = 0) : x = 0 := by
  apply b.symm.injective
  rw [map_zero]
  apply perfect
  intro v
  apply e.injective
  rw [map_zero]
  have h' : e (wedge (b.symm x) (b.symm (b v))) = 0 := h (b v)
  rwa [b.symm_apply_apply] at h'

variable (r : Γ → V k →ₗ[k] V k) (j : W → Y) (s : Γ → Y → Y)

def intertwines : Prop :=
  ∃ E : (⋀[k]^2 (V k)) ≃+ W, ∀ g v, s g (j (E v)) = j (E (exteriorPower.map 2 (r g) v))

theorem pairingOfSquare (a : Γ → A →+ A)
    (ha : ∀ g x, r g (b.symm x) = b.symm (a g x)) (h : intertwines r j s) :
    ∃ B : A →+ A →+ W, (∀ x, B x x = 0) ∧ (∀ x, (∀ y, B x y = 0) → x = 0) ∧
      ∀ g x y, s g (j (B x y)) = j (B (a g x) (a g y)) := by
  obtain ⟨E,hE⟩ := h
  refine ⟨squareForm b E,squareForm_alt b E,squareForm_perfect b E,?_⟩
  intro g x y
  change s g (j (E (wedge (b.symm x) (b.symm y)))) = _
  rw [hE,functorial,ha,ha]
  rfl
end Plane

end BUFM.Dwork.Binary.Elliptic.Curve
end

end


-- FixedDepthGrid
section



/-! # Passage to a smaller diagonal group on free regular coordinates -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra
universe u
variable {O Δ Γ X Y : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [Finite Δ] [Finite Γ] [MulAction Δ Y] [MulAction Γ X]
    {q : Δ →* Γ} {a : Module.End O (X → O)} {b : Module.End O (Y → O)}

omit [Finite Δ] [Finite Γ] in
theorem map_of (q : Δ →* Γ) (d : Δ) :
    mapDomainRingHom O q (of O Δ d) = of O Γ (q d) := by
  exact Finsupp.mapDomain_single

omit [Finite Δ] [Finite Γ] in
theorem map_onto (O : Type u) [CommRing O] (hq : Function.Surjective q) :
    Function.Surjective (mapDomainRingHom O q) := by
  intro y
  induction y using MonoidAlgebra.induction_on with
  | hM d =>
    obtain ⟨x,rfl⟩ := hq d
    exact ⟨of O Δ x,map_of _ _⟩
  | hadd _ _ h k =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨y,rfl⟩ := k
    exact ⟨x+y,map_add _ _ _⟩
  | hsmul r x h =>
    obtain ⟨z,rfl⟩ := h
    exact ⟨r • z,map_smul (mapDomainAlgHom O O q) r z⟩

/-- Equivariance when the two levels have different deck groups. -/
def Along (q : Δ →* Γ) (s : (Y → O) →ₗ[O] (X → O)) : Prop :=
  ∀ (d : Δ) f, s (shift d f) = shift (q d) (s f)

variable {s : (Y → O) →ₗ[O] (X → O)}
    (h : Free Γ X) (k : Free Δ Y)
    (ha : Equivariant Γ a) (hb : Equivariant Δ b)

def raw (h : Free Γ X) (k : Free Δ Y) (s : (Y → O) →ₗ[O] (X → O)) :
    Reg O Δ Y →ₗ[O] Reg O Γ X :=
  (grid h).toLinearMap.comp (s.comp (grid k).symm.toLinearMap)

theorem raw_grid (f : Y → O) : raw h k s (grid k f) = grid h (s f) := by
  simp [raw]

theorem raw_smul (e : Along q s) (f : Reg O Δ Y) (r : MonoidAlgebra O Δ) :
    raw h k s (r • f) = mapDomainRingHom O q r • raw h k s f := by
  induction r using MonoidAlgebra.induction_on with
  | hM d =>
    obtain ⟨g,rfl⟩ := (grid k).surjective f
    rw [map_of,← on_grid,raw_grid,raw_grid,← on_grid]
    exact congrArg (grid h) (e d g)
  | hadd x y hx hy => rw [add_smul,map_add,hx,hy,map_add,add_smul]
  | hsmul r x hx =>
    rw [smul_assoc,map_smul,hx,← smul_assoc]
    exact congrArg (fun a ↦ a • raw h k s f) (map_smul (mapDomainAlgHom O O q) r x).symm

def regular (h : Free Γ X) (k : Free Δ Y) (e : Along q s) :
    Reg O Δ Y →ₛₗ[mapDomainRingHom O q] Reg O Γ X where
  toFun := raw h k s
  map_add' := map_add _
  map_smul' r f := raw_smul h k e f r

theorem on_grid_sum (e : Along q s) (f : Y → O) :
    regular h k e (grid k f) = grid h (s f) := raw_grid _ _ _

theorem commutes (e : Along q s) (c : ∀ f, s (b f) = a (s f)) (z : Reg O Δ Y) :
    regular h k e (hb.converted k k z) = ha.converted h h (regular h k e z) := by
  obtain ⟨f,rfl⟩ := (grid k).surjective z
  rw [on_functions,on_grid_sum,c,on_grid_sum,on_functions]

/-- The restriction of summation to the chosen projected modules. -/
def restrict (e : Along q s) (c : ∀ f, s (b f) = a (s f)) :
    factor k hb →ₛₗ[mapDomainRingHom O q] factor h ha :=
  LinearMap.codRestrict _ ((regular h k e).domRestrict (factor k hb)) fun y ↦ by
    obtain ⟨z,w,rfl⟩ := y
    exact ⟨regular h k e w,(commutes h k ha hb e c w).symm⟩

theorem onto (e : Along q s) (c : ∀ f, s (b f) = a (s f)) (hs : Function.Surjective s) :
    Function.Surjective (restrict h k ha hb e c) := by
  rintro ⟨y,z,rfl⟩
  obtain ⟨f,rfl⟩ := (grid h).surjective z
  obtain ⟨g,rfl⟩ := hs f
  refine ⟨⟨_,grid k g,rfl⟩,?_⟩
  apply Subtype.ext
  change regular h k e (hb.converted k k (grid k g)) = _
  rw [commutes h k ha hb e c,on_grid_sum]

theorem kernel (e : Along q s) (c : ∀ f, s (b f) = a (s f)) (ib : Idempotent b)
    (hd : ∀ f, s f = 0 → grid k f ∈ RingHom.ker (mapDomainRingHom O q) •
      (⊤ : Submodule (MonoidAlgebra O Δ) (Reg O Δ Y))) :
    LinearMap.ker (restrict h k ha hb e c) = RingHom.ker (mapDomainRingHom O q) •
      (⊤ : Submodule (MonoidAlgebra O Δ) (factor k hb)) := by
  apply le_antisymm
  · intro x hx
    have hx' : regular h k e x.val = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hz : x.val ∈ RingHom.ker (mapDomainRingHom O q) •
        (⊤ : Submodule (MonoidAlgebra O Δ) (Reg O Δ Y)) := by
      obtain ⟨g,hg⟩ := (grid k).surjective x.val
      rw [← hg,on_grid_sum] at hx'
      rw [← hg]
      apply hd
      exact (grid h).injective (hx'.trans (map_zero _).symm)
    let A := (hb.converted k k).rangeRestrict
    let I := RingHom.ker (mapDomainRingHom O q)
    let L := I • (⊤ : Submodule (MonoidAlgebra O Δ) (factor k hb))
    have hp : I • (⊤ : Submodule (MonoidAlgebra O Δ) (Reg O Δ Y)) ≤ L.comap A := by
      refine Submodule.smul_le.mpr ?_
      intro z hz y _
      rw [Submodule.mem_comap,map_smul]
      exact Submodule.smul_mem_smul hz (Submodule.mem_top)
    have hv : A x.val = x := Subtype.ext ((factor_projection k hb ib).fixed x)
    have hmem : A x.val ∈ L := hp hz
    exact hv ▸ hmem
  refine Submodule.smul_le.mpr ?_
  intro z hz y _
  rw [LinearMap.mem_ker,map_smulₛₗ,RingHom.mem_ker.mp hz,zero_smul]

end BUFM.Control.FixedDepth
end

end


-- FixedDepthOrbit
section



/-! # Summation and the augmentation ideal for a quotient of deck groups

No splitting of the homomorphism between the two finite groups is used.
The decomposition of a function of fibre sum zero uses translates of
one section of the map of sets.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra
universe u
variable {O Δ Γ X Y : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [Finite Δ] [Finite Γ] [MulAction Δ Y] [MulAction Γ X]
    {q : Δ →* Γ} {a : Module.End O (X → O)} {b : Module.End O (Y → O)}

open Adeles

structure Orbit (q : Δ →* Γ) (X Y : Type u) [MulAction Γ X] [MulAction Δ Y] where
  π : Y → X
  lift : X → Y
  right : ∀ x, π (lift x) = x
  equiv : ∀ d y, π (d • y) = q d • π y
  fibre : ∀ u v, π u = π v → ∃ d : q.ker, d.val • u = v

namespace Orbit
variable (B : Orbit q X Y)

omit [Finite Δ] [Finite Γ] in
theorem at_lift (x : X) (d : q.ker) : B.π (d.val • B.lift x) = x := by
  rw [B.equiv,B.right,MonoidHom.mem_ker.mp d.property,one_smul]

omit [Finite Δ] [Finite Γ] in
theorem injective : Function.Injective (pull O B.π) := by
  intro x y h
  funext a
  have e : x (B.π (B.lift a)) = y (B.π (B.lift a)) := congrFun h (B.lift a)
  rwa [B.right] at e

variable [Fintype q.ker]

def sum : (Y → O) →ₗ[O] (X → O) where
  toFun f x := ∑ d : q.ker, f (d.val • B.lift x)
  map_add' _ _ := funext fun _ ↦ Finset.sum_add_distrib
  map_smul' c f := funext fun x ↦
    (Finset.mul_sum Finset.univ (fun d : q.ker ↦ f (d.val • B.lift x)) c).symm

omit [Finite Δ] [Finite Γ] in
theorem norm (f : Y → O) :
    pull O B.π (B.sum f) = ∑ d : q.ker, shift d.val f := by
  funext y
  obtain ⟨d,hd⟩ := B.fibre (B.lift (B.π y)) y (B.right _)
  rw [Finset.sum_apply]
  change (∑ t : q.ker, f (t.val • B.lift (B.π y))) = ∑ t : q.ker, f (t.val • y)
  symm
  refine Fintype.sum_equiv (Equiv.mulRight d) _ _ ?_
  intro t
  change f (t.val • y) = f ((t.val*d.val) • B.lift (B.π y))
  rw [mul_smul,hd]

omit [Finite Δ] [Finite Γ] in
theorem along : Along q (B.sum (O := O)) := by
  intro d f
  apply B.injective
  have he : pull O B.π (shift (q d) (B.sum f)) = shift d (pull O B.π (B.sum f)) := by
    funext y
    exact congrArg (B.sum f) (B.equiv d y).symm
  rw [he,B.norm,B.norm,map_sum]
  refine Finset.sum_congr rfl ?_
  intro g _
  exact funext fun y ↦ congrArg f (smul_comm d g.val y)

variable (k : Free Δ Y)
include k

omit [Finite Δ] [Finite Γ] in
theorem onto : Function.Surjective (B.sum (O := O)) := by
  classical
  intro x
  refine ⟨fun y ↦ if y = B.lift (B.π y) then x (B.π y) else 0,?_⟩
  funext i
  change (∑ d : q.ker, if d.val • B.lift i = B.lift (B.π (d.val • B.lift i))
    then x (B.π (d.val • B.lift i)) else 0) = x i
  simp only [B.at_lift]
  rw [Fintype.sum_eq_single (1 : q.ker)]
  · simp
  intro d hd
  exact if_neg fun e ↦ hd (Subtype.ext (k _ (e.trans (one_smul Δ _).symm)))

omit [Finite Γ] in
theorem differences (f : Y → O) (hf : B.sum f = 0) :
    grid k f ∈ RingHom.ker (mapDomainRingHom O q) •
      (⊤ : Submodule (MonoidAlgebra O Δ) (Reg O Δ Y)) := by
  classical
  let g : q.ker → Y → O := fun d y ↦
    if y = B.lift (B.π y) then f (d.val • y) else 0
  have hzero : (∑ d : q.ker, g d) = 0 := by
    funext y
    rw [Finset.sum_apply]
    by_cases he : y = B.lift (B.π y)
    · simp only [g,if_pos he]
      have hz : ∑ d : q.ker, f (d.val • y) = 0 := by
        have hh := B.norm f
        rw [hf,map_zero] at hh
        have h₁ := congrFun hh.symm y
        rw [Finset.sum_apply] at h₁
        exact h₁
      exact hz
    simp only [g,if_neg he,Finset.sum_const_zero,Pi.zero_apply]
  have hdec : (∑ d : q.ker, shift d.val⁻¹ (g d)) = f := by
    funext y
    rw [Finset.sum_apply]
    obtain ⟨c,hc⟩ := B.fibre (B.lift (B.π y)) y (B.right _)
    have hd (d : q.ker) : B.π (d.val⁻¹ • y) = B.π y := by
      rw [B.equiv,map_inv,MonoidHom.mem_ker.mp d.property,inv_one,one_smul]
    change (∑ d : q.ker, g d (d.val⁻¹ • y)) = f y
    simp only [g,hd,smul_inv_smul]
    rw [Fintype.sum_eq_single c]
    · exact if_pos (inv_smul_eq_iff.mpr hc.symm)
    intro d hne
    exact if_neg fun e ↦ hne (Subtype.ext (k _ (((inv_smul_eq_iff.mp e).symm).trans hc.symm)))
  have hd : (∑ d : q.ker, (shift d.val⁻¹ (g d) - g d)) = f := by
    rw [Finset.sum_sub_distrib,hdec,hzero,sub_zero]
  rw [← hd,map_sum]
  apply Submodule.sum_mem
  intro d _
  rw [map_sub]
  have hmem : of O Δ d.val⁻¹ - 1 ∈ RingHom.ker (mapDomainRingHom O q) := by
    rw [RingHom.mem_ker,map_sub,map_of,map_inv,MonoidHom.mem_ker.mp d.property,inv_one,
      map_one,map_one,sub_self]
  have he : grid k (shift d.val⁻¹ (g d)) = of O Δ d.val⁻¹ • grid k (g d) :=
    on_grid k (g d) d.val⁻¹
  have hm := Submodule.smul_mem_smul hmem
    (show grid k (g d) ∈ (⊤ : Submodule (MonoidAlgebra O Δ) (Reg O Δ Y)) from Submodule.mem_top)
  rw [sub_smul,one_smul,← he] at hm
  exact hm

end Orbit
end BUFM.Control.FixedDepth
end

end


-- FixedDepthStep
section




/-! # Fixed auxiliary places and a change of the diagonal subgroup -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra
universe u
variable {O Δ Γ X Y : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [Finite Δ] [Finite Γ] [MulAction Δ Y] [MulAction Γ X]
    {q : Δ →* Γ} {a : Module.End O (X → O)} {b : Module.End O (Y → O)}

open Adeles
variable {A I : Type u} {R : Representatives A I} [IsLocalRing O]
    [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The Hecke action is specified by the common adelic translations.
The ordinary idempotents and transition maps are constructed below. -/
structure Site (R : Representatives A I) (O Γ X : Type u) [CommRing O]
    [CommGroup Γ] [MulAction Γ X] where
  P : Level A X
  H : RawHecke I O (X → O)
  reads : Formulas R P H
  normal : R.Normalized P Γ
  free : Free Γ X

namespace Site

variable (S : Site R O Γ X) (T : Site R O Δ Y) (L : GoodLabels I O)
omit [Finite Γ] in
theorem equivariant : Equivariant Γ (S.H.projector L) :=
  (S.reads.shifts S.normal).equivariant (S.H.selected L)

abbrev M := factor S.free (S.equivariant L)

theorem finite_free {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]
    (hp : ∀ g : Γ, ∃ n : ℕ, g^(p^n) = 1) :
    Module.Finite (MonoidAlgebra O Γ) (S.M L) ∧
    Module.Free (MonoidAlgebra O Γ) (S.M L) :=
  factor_free S.free (S.equivariant L) (S.H.idempotent L) hp

variable {S T} {B : Orbit q X Y}

section
variable [Fintype q.ker]
omit [Finite Δ] [Finite Γ] [IsLocalRing O] [IsNoetherianRing O]
  [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem intertwines (h : S.P.Compatible T.P B.π) :
    T.H.Intertwines S.H B.sum :=
  (S.reads.intertwine T.reads h).sum_of_norm B.injective B.norm
    (fun d : q.ker ↦ T.reads.shifts T.normal d.val)

omit [Finite Δ] [Finite Γ] in
theorem commutes (h : S.P.Compatible T.P B.π) (f : Y → O) :
    B.sum (T.H.projector L f) = S.H.projector L (B.sum f) :=
  (intertwines (S := S) (T := T) (B := B) h).projector
    (T.H.selected L) (S.H.selected L) f

/-- Summation on the actual ordinary factors, written on their regular grids. -/
def descend (h : S.P.Compatible T.P B.π) :
    T.M L →ₛₗ[mapDomainRingHom O q] S.M L :=
  restrict S.free T.free (S.equivariant L) (T.equivariant L) B.along
    (commutes (S := S) (T := T) (B := B) L h)

theorem descend_onto (h : S.P.Compatible T.P B.π) :
    Function.Surjective (descend (S := S) (T := T) (B := B) L h) :=
  onto _ _ _ _ _ _ (B.onto T.free)

theorem descend_kernel (h : S.P.Compatible T.P B.π) :
    LinearMap.ker (descend (S := S) (T := T) (B := B) L h) =
      RingHom.ker (mapDomainRingHom O q) •
        (⊤ : Submodule (MonoidAlgebra O Δ) (T.M L)) :=
  kernel _ _ _ _ _ _ (T.H.idempotent L) (B.differences T.free)
end

end Site

/- At common lower depth, construct the forgetful map from the kernels
of the two characters on one level subgroup. -/
omit [Finite Δ] [Finite Γ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem from_characters {G : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} (χ : G →* Δ)
    (hs : Function.Surjective χ) (h : Kernel P (q.comp χ)) (k : Kernel Q χ)
    (r : Realizes P (q.comp χ)) (s : Realizes Q χ) :
    ∃ B : Orbit q X Y, P.Compatible Q B.π := by
  let π := P.π ∘ Q.sectionAt
  have hc : P.Compatible Q π := by
    apply P.factors
    intro a b he
    obtain ⟨g,hg,v⟩ := (k _ _).mp he
    exact (h _ _).mpr ⟨g,by rw [MonoidHom.comp_apply,hg,map_one],v⟩
  refine ⟨⟨π,Q.π ∘ P.sectionAt,fun x ↦ (hc _).trans (P.at_point x),?_,?_⟩,hc⟩
  · intro d y
    obtain ⟨g,rfl⟩ := hs d
    obtain ⟨a,rfl⟩ := Q.onto y
    rw [s,hc,hc]
    exact (r g a).symm
  intro u v huv
  obtain ⟨a,rfl⟩ := Q.onto u
  obtain ⟨b,rfl⟩ := Q.onto v
  rw [hc,hc] at huv
  obtain ⟨g,hg,rfl⟩ := (h _ _).mp huv
  exact ⟨⟨χ g,hg⟩,s g a⟩

end BUFM.Control.FixedDepth
end

end


-- FixedDepthLower
section



/-! # Lower triangular depth comparison by the actual pullback -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra
universe u
variable {O Δ Γ X Y : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [Finite Δ] [Finite Γ] [MulAction Δ Y] [MulAction Γ X]
    {q : Δ →* Γ} {a : Module.End O (X → O)} {b : Module.End O (Y → O)}

open Adeles
variable {A I : Type u} {R : Representatives A I} [IsLocalRing O]
    [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]


section
variable {P : Level A X} {Q : Level A Y}
    {H : RawHecke I O (X → O)} {H' : RawHecke I O (Y → O)}

omit [Finite Δ] [Finite Γ] [MulAction Γ X] [MulAction Δ Y] in
theorem selected_lifts (L : GoodLabels I O)
    (w : Lowering R P Q) :
    ∀ [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (_ : Formulas R P H) (_ : Formulas R Q H')
    (v : Y → X) (_ : P.Compatible Q v)
    (f : Y → O) (_ : H'.projector L f = f),
    ∃ g, H.projector L g = g ∧ pull O v g = f := by
  classical
  induction w with
  | @one X Y P Q z h hz =>
    intro _ _ _ _ a b v hv f hf
    have ev : v = z := by
      funext y
      obtain ⟨u,rfl⟩ := Q.onto y
      exact (hv u).trans (h u).symm
    subst v
    have e := a.intertwine b h
    have hl := (H.selected L).depth (H'.selected L)
      e.ordinary (e.coeff_map L) h.injective (b.ordinary.depth h hz)
    obtain ⟨x,hx⟩ := hl.2 ⟨f,f,hf⟩
    refine ⟨x.val,(H.idempotent L).fixed x,?_⟩
    have eq := congrArg Subtype.val hx
    change H'.projector L (pull O z x.val) = f at eq
    rw [← e.projector (H.selected L) (H'.selected L),(H.idempotent L).fixed] at eq
    exact eq
  | @join X Y Z _ P Q S left right eff ih ik =>
    intro _ _ _ _ a b v hv f hf
    obtain ⟨s,hs⟩ := left.compatible
    obtain ⟨t,ht⟩ := right.compatible
    obtain ⟨D,hD⟩ := b.descend ht eff
    obtain ⟨g,hg,eg⟩ := ik hD b t ht f hf
    obtain ⟨w,hw,ew⟩ := ih a hD s hs g hg
    have ev : v = s ∘ t := by
      funext y
      obtain ⟨u,rfl⟩ := S.onto y
      exact (hv u).trans ((hs.trans ht) u).symm
    refine ⟨w,hw,?_⟩
    rw [ev]
    exact (congrArg (pull O t) ew).trans eg
end

namespace Site
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [MulAction Γ Y]
    {S : Site R O Γ X} {T : Site R O Γ Y}
    (L : GoodLabels I O) {v : Y → X}
    (h : S.P.Compatible T.P v) (e : ∀ d : Γ, ∀ y, v (d • y) = d • v y)

omit [Finite Γ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] in
include e in
theorem pull_equivariant : Equivariant Γ (pull O v) :=
  fun d f ↦ funext fun y ↦ congrArg f (e d y).symm

include h e in
theorem pull_formula (z : Reg O Γ X) :
    (pull_equivariant e).converted S.free T.free
      ((S.equivariant L).converted S.free S.free z) =
    (T.equivariant L).converted T.free T.free
      ((pull_equivariant e).converted S.free T.free z) := by
  obtain ⟨f,rfl⟩ := (grid S.free).surjective z
  simp only [on_functions]
  exact congrArg (grid T.free)
    ((S.reads.intertwine T.reads h).projector (S.H.selected L) (T.H.selected L) f)

def raise (L : GoodLabels I O) (h : S.P.Compatible T.P v)
    (e : ∀ d : Γ, ∀ y, v (d • y) = d • v y) :
    S.M L →ₗ[MonoidAlgebra O Γ] T.M L :=
  LinearMap.codRestrict _ (((pull_equivariant e).converted S.free T.free).domRestrict
      (S.M L)) fun x ↦ by
    obtain ⟨z,u,rfl⟩ := x
    exact ⟨_,(pull_formula L h e u).symm⟩

include h e in
theorem raise_bijective (w : Lowering R S.P T.P) :
    Function.Bijective (raise L h e) := by
  have he : Equivariant Γ (pull O v) := pull_equivariant e
  constructor
  · intro x y hx
    have hp : he.converted S.free T.free x.val = he.converted S.free T.free y.val :=
      congrArg Subtype.val hx
    apply Subtype.ext
    obtain ⟨f,hf⟩ := (grid S.free).surjective x.val
    obtain ⟨g,hg⟩ := (grid S.free).surjective y.val
    rw [← hf,← hg,on_functions,on_functions] at hp
    rw [← hf,← hg,h.injective ((grid T.free).injective hp)]
  · intro y
    obtain ⟨g,hg⟩ := (grid T.free).surjective y.val
    have hfix := (factor_projection T.free (T.equivariant L)
      (T.H.idempotent L)).fixed y
    rw [← hg,on_functions] at hfix
    obtain ⟨f,hf,ef⟩ := selected_lifts L w S.reads T.reads v h g
      ((grid T.free).injective hfix)
    have hf' : grid S.free f ∈ factor S.free (S.equivariant L) :=
      ⟨grid S.free f,by rw [on_functions,hf]⟩
    refine ⟨⟨_,hf'⟩,Subtype.ext ?_⟩
    change he.converted S.free T.free (grid S.free f) = y.val
    rw [on_functions,ef,hg]

def lower (L : GoodLabels I O) (h : S.P.Compatible T.P v)
    (e : ∀ d : Γ, ∀ y, v (d • y) = d • v y) (w : Lowering R S.P T.P) :
    T.M L ≃ₗ[MonoidAlgebra O Γ] S.M L :=
  (LinearEquiv.ofBijective (raise L h e) (raise_bijective L h e w)).symm
end Site

end BUFM.Control.FixedDepth
end

end


-- FixedDepthLink
section



/-! # Changing the diagonal and lower triangular depths together -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra
universe u
variable {O Δ Γ X Y : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [Finite Δ] [Finite Γ] [MulAction Δ Y] [MulAction Γ X]
    {q : Δ →* Γ} {a : Module.End O (X → O)} {b : Module.End O (Y → O)}

open Adeles
variable {A I : Type u} {R : Representatives A I} [IsLocalRing O]
    [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Only quotient geometry is recorded. The intermediate level
keeps the coarse diagonal and uses the fine lower depth. -/
structure Link (S : Site R O Γ X) (T : Site R O Δ Y) (q : Δ →* Γ) where
  Z : Type u
  [fin : Fintype Z]
  [dec : DecidableEq Z]
  [act : MulAction Γ Z]
  middle : Site R O Γ Z
  map : Z → X
  over : S.P.Compatible middle.P map
  equiv : ∀ d : Γ, ∀ z, map (d • z) = d • map z
  depth : Lowering R S.P middle.P
  orbit : Orbit q Z Y
  forget : middle.P.Compatible T.P orbit.π

attribute [instance] Link.fin Link.dec Link.act
namespace Link
variable {S : Site R O Γ X} {T : Site R O Δ Y} (B : Link S T q)
    (L : GoodLabels I O)

local instance finKer : Fintype q.ker := Fintype.ofFinite _

def change : B.middle.M L ≃ₗ[MonoidAlgebra O Γ] S.M L :=
  Site.lower L B.over B.equiv B.depth

def drop : T.M L →ₛₗ[mapDomainRingHom O q] B.middle.M L :=
  Site.descend (B := B.orbit) L B.forget

def transition : T.M L →ₛₗ[mapDomainRingHom O q] S.M L :=
  (B.change L).toLinearMap.comp (B.drop L)

theorem onto : Function.Surjective (B.transition L) :=
  (B.change L).surjective.comp
    (Site.descend_onto (B := B.orbit) L B.forget)

theorem ker :
    LinearMap.ker (B.transition L) = RingHom.ker (mapDomainRingHom O q) •
      (⊤ : Submodule (MonoidAlgebra O Δ) (T.M L)) := by
  rw [← Site.descend_kernel (B := B.orbit) (S := B.middle) (T := T) L B.forget]
  ext x
  simp only [LinearMap.mem_ker]
  change B.change L (B.drop L x) = 0 ↔ B.drop L x = 0
  exact (B.change L).map_eq_zero_iff
end Link

variable {S : Site R O Γ X} {T : Site R O Δ Y} {Z : Type u} [Fintype Z]
    [DecidableEq Z] {P : Level A Z}
    {G : Type u} [Group G] [MulAction G A] {χ : G →* Δ}

omit [Finite Δ] [Finite Γ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O] in
theorem normal_down [MulAction Γ Z] (B : Orbit q Z Y)
    (hq : Function.Surjective q) (h : P.Compatible T.P B.π) :
    R.Normalized P Γ := by
  have hd : ∀ (V : Translates A), (∀ d : Δ, V.Normalized T.P d) →
      ∀ e : Γ, V.Normalized P e := by
    intro V hv e a
    obtain ⟨d,rfl⟩ := hq e
    obtain ⟨b,hb,σ,hσ⟩ := hv d a
    refine ⟨b,?_,σ,fun i ↦ ?_⟩
    · rw [← h,← h,hb,B.equiv]
    rw [← h,← h,hσ,B.equiv]
  exact ⟨hd _ T.normal.positive,fun d i j ↦ hd _ (fun u ↦ T.normal.good u i j) d⟩

omit [Finite Δ] [Finite Γ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] in
theorem link_of_kernels
    (hq : Function.Surjective q) (hχ : Function.Surjective χ)
    (hP : Kernel P (q.comp χ)) (hT : Kernel T.P χ)
    (rS : Realizes S.P (q.comp χ)) (rT : Realizes T.P χ)
    (depth : Lowering R S.P P) (he : Effective R P) :
    Nonempty (Link S T q) := by
  have hqχ := hq.comp hχ
  obtain ⟨m,hm⟩ := hP.action hqχ
  letI : MulAction Γ Z := m
  obtain ⟨B,hB⟩ := from_characters χ hχ hP hT hm rT
  obtain ⟨f,hf⟩ := depth.compatible
  obtain ⟨H,hH⟩ := T.reads.descend hB he
  have hnormal := normal_down (T := T) B hq hB
  have equiv (d : Γ) (z : Z) : f (d • z) = d • f z := by
    obtain ⟨g,rfl⟩ := hqχ d
    obtain ⟨x,rfl⟩ := P.onto z
    change f ((q.comp χ) g • P.π x) = (q.comp χ) g • f (P.π x)
    rw [hm,hf,hf,rS]
  have fr : Free Γ Z := by
    intro z a b h
    apply S.free (f z)
    exact ((equiv a z).symm.trans (congrArg f h)).trans (equiv b z)
  exact ⟨⟨Z,⟨P,H,hH,hnormal,fr⟩,f,hf,equiv,depth,B,hB⟩⟩

omit [Finite Δ] [Finite Γ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] in
theorem link_of_endpoints {C : Grid.{u}} [MulAction C.GroupAt A] [Fintype C.V]
    {W W' : C.Shape} (reps : Lists (allFactors C.N) C.s R.positive)
    (hq : Function.Surjective q) (hχ : Function.Surjective χ)
    (hP : Kernel P (q.comp χ)) (hT : Kernel T.P χ)
    (rS : Realizes S.P (q.comp χ)) (rT : Realizes T.P χ)
    (hd : Grid.Endpoints W W' R S.P P) :
    Nonempty (Link S T q) :=
  link_of_kernels hq hχ hP hT rS rT (hd.path.lower reps) (hd.level.effective reps)

end BUFM.Control.FixedDepth
end

end


-- FixedDepthTower
section



/-! # Control in a succession of finite diagonal quotients at fixed auxiliary set

The same translations and localization are used at every level.
Each map is obtained by summing over the diagonal fibre and undoing the
change of lower triangular depth on the ordinary part.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 360000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {A I O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]
    {R : Representatives A I} {Δ X : ℕ → Type u} [∀ i, CommGroup (Δ i)]
    [∀ i, Finite (Δ i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, MulAction (Δ i) (X i)]

theorem control (L : GoodLabels I O) (S : ∀ i, Site R O (Δ i) (X i))
    (q : ∀ i, Δ (i+1) →* Δ i)
    (B : ∀ i, Link (S i) (S (i+1)) (q i))
    (hp : ∀ i, ∀ g : Δ i, ∃ n : ℕ, g^(p^n) = 1)
    (hq : ∀ i, Function.Surjective (q i)) :
    InverseBases.Controlled (R := fun i ↦ MonoidAlgebra O (Δ i)) (M := fun i ↦ (S i).M L)
      (fun i ↦ mapDomainRingHom O (q i)) (fun i ↦ (B i).transition L) := by
  letI : ∀ i, IsLocalRing (MonoidAlgebra O (Δ i)) := fun i ↦ group_local (hp i) O
  haveI : ∀ i, Module.Finite (MonoidAlgebra O (Δ i)) ((S i).M L) :=
    fun i ↦ ((S i).finite_free L (hp i)).1
  haveI : ∀ i, Module.Free (MonoidAlgebra O (Δ i)) ((S i).M L) :=
    fun i ↦ ((S i).finite_free L (hp i)).2
  exact InverseBases.control (fun i ↦ MonoidAlgebra O (Δ i)) (fun i ↦ (S i).M L)
    (fun i ↦ mapDomainRingHom O (q i)) (fun i ↦ (B i).transition L)
    (fun i ↦ map_onto O (hq i)) (fun i ↦ (B i).onto L) (fun i ↦ (B i).ker L)

end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.control

end


-- FixedDepthCompact
section







/-! # The intermediate level as a compact adelic quotient -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace BUFM.Control.FixedDepth
open Adeles Adeles.CompactPoints Common TriangularLevel
universe u
variable {A I Γ Δ X Y O : Type u} [CommRing O] [CommGroup Γ] [CommGroup Δ]
    [MulAction Γ X] [MulAction Δ Y] {D : CompactPoints A}
    {U V : Subgroup D.H} {ψ : V →* Γ} {χ : U →* Δ} {q : Δ →* Γ}
    {C : Grid.{u}} [MulAction C.GroupAt A] {e : D.Part C.GroupAt} {W : C.Shape}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}

/-- The original two inputs for a level are the compact deck test
and the separating spherical spectrum. -/
theorem site_of_deck {p : ℕ} [Fact p.Prime] {ι B : Type u} [Fintype ι] [LinearOrder ι]
    {P : Level A X} {Q : Level A B} {K E : Type u} [Field K] [Algebra O K]
    {J : E → Type u} {α : I → E → ℕ → K} {Z : ∀ i, (X → O) →ₗ[O] (J i → K)}
    (h : OrdinaryLevel e W R P U) (d : CompactDeck D p ι Γ Q P)
    (hp : IsPGroup p Γ) (reps : Lists (allFactors C.N) C.s R.positive)
    (dia : C.Diamonds R P Γ) (hc : R.Disjoint)
    (hd : ∀ x, (∀ i, Z i x = 0) → x = 0)
    (ht : ∀ i j k x, Z j ((R.good i k).op P x) = α i j k • Z j x) :
    ∃ S : Site R O Γ X, S.P = P := by
  obtain ⟨B, _⟩ := d.cover hp
  have ha := h.factored.level
  obtain ⟨H,hH,_⟩ := (ha.effective reps).operators hc hd ht
  exact ⟨⟨P,H,hH,ha.diamonds reps h.separate dia,B.free⟩,rfl⟩

omit [MulAction Γ X] in
theorem kernel_on_points {P : Level A X} (h : D.At P (kernelGroup ψ)) :
    letI := D.act
    Kernel P ψ := by
  letI := D.act
  intro a b
  rw [h.fibre]
  constructor
  · rintro ⟨⟨_,v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,rfl⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨⟨_,kernel_mem v hv⟩,rfl⟩

/-- Only the strictly lower entries change before the new diagonal
character is read. -/
def LowerEntries (e : D.Part C.GroupAt) (b : C.V → ℕ) (u : D.H) : Prop :=
  ∀ v i j, j < i → congruent (C.O v) (C.π v) (b v) ((e.proj u v).val i j)

def deeperShape (W : C.Shape) (b : C.V → ℕ) (hb : ∀ v, W.b v ≤ b v) : C.Shape :=
  ⟨fun v ↦ increase (W.atPlace v) (C.regular v).mem (hb v),b,W.D,
    fun v ↦ increase_shape (W.atPlace v) (C.regular v).mem (hb v)⟩

theorem kernel_of_inclusion (inc : U ≤ V)
    (agree : ∀ u : U, ψ ⟨u.val,inc u.prop⟩ = q (χ u)) :
    kernelGroup (q.comp χ) = kernelGroup ψ ⊓ U := by
  apply le_antisymm
  · rintro x ⟨u,hu,rfl⟩
    exact ⟨kernel_mem (χ := ψ) ⟨u.val,inc u.prop⟩ ((agree u).trans hu),u.prop⟩
  rintro x ⟨⟨v,hv,rfl⟩,hx⟩
  exact kernel_mem ⟨v.val,hx⟩ ((agree _).symm.trans hv)

theorem kernel_of_depth {V₀ : Subgroup D.H}
    (inc : U ≤ V) (agree : ∀ u : U, ψ ⟨u.val,inc u.prop⟩ = q (χ u))
    (h : Box e (kernelGroup ψ) (allFactors W.K) V₀)
    (b : C.V → ℕ) (hb : ∀ v, W.b v ≤ b v)
    (hu : ∀ x ∈ V, x ∈ U ↔ LowerEntries e b x) :
    kernelGroup (q.comp χ) =
      e.refineAt (kernelGroup ψ) (allFactors (deeperShape W b hb).K) := by
  rw [kernel_of_inclusion inc agree]
  apply le_antisymm
  · rintro x ⟨hx,hx'⟩
    refine ⟨hx,?_⟩
    have h₀ : e.proj x ∈ allFactors W.K := h.image ⟨x,hx⟩
    have h₁ := (hu x (inc hx')).mp hx'
    intro v hv
    have ha := ((W.atPlace v).level _).mp (h₀ v hv)
    exact ((deeperShape W b hb).atPlace v).level _ |>.mpr ⟨ha.1,h₁ v,ha.2.2⟩
  rintro x ⟨hx,hx'⟩
  refine ⟨hx,(hu x (included (T := D) (χ := ψ) rfl hx)).mpr ?_⟩
  intro v
  exact (((deeperShape W b hb).atPlace v).level _ |>.mp
    (hx' v (Set.mem_univ v))).2.1

theorem spherical_refine {K : Subgroup C.GroupAt} {T : Translates A}
    (h : SphericalBox e V T) : SphericalBox e (e.refineAt V K) T := by
  obtain ⟨B,i,j,f,L,W,t,he,hb,ht⟩ := h
  exact ⟨B,i,j,f,L,_,t,he,hb.refineAway he K,ht⟩

end BUFM.Control.FixedDepth
end

end


-- FixedDepthAdelic
section



/-! # The ordinary tower with a fixed away level and varying p-power quotients -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace BUFM.Control.FixedDepth
open Adeles Adeles.CompactPoints Common TriangularLevel
universe u
variable {A I Γ Δ X Y O : Type u} [CommRing O] [CommGroup Γ] [CommGroup Δ]
    [MulAction Γ X] [MulAction Δ Y] {D : CompactPoints A}
    {U V : Subgroup D.H} {ψ : V →* Γ} {χ : U →* Δ} {q : Δ →* Γ}
    {C : Grid.{u}} [MulAction C.GroupAt A] {e : D.Part C.GroupAt} {W : C.Shape}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}

/-- A character of the unreduced level at one depth. It can retain
any fixed finite old and auxiliary factors. -/
structure Ray (D : CompactPoints A) {C : Grid.{u}} [MulAction C.GroupAt A]
    (e : D.Part C.GroupAt) (S : Site R O Γ X) where
  U : Subgroup D.H
  η : U →* Γ
  onto : Function.Surjective η
  W : C.Shape
  localLevel : OrdinaryLevel e W R S.P (kernelGroup η)
  acts : ∀ (u : U) a, S.P.π (D.translate u.val a) = η u • S.P.π a

/-- The two local facts to check from the matrix entries. -/
structure Refinement (J : Ray D e S) (K : Ray D e T) (q : Δ →* Γ) : Prop where
  inc : K.U ≤ J.U
  character : ∀ u : K.U, J.η ⟨u.val,inc u.prop⟩ = q (K.η u)
  order : ∀ v, J.W.b v ≤ K.W.b v
  lower : ∀ x ∈ J.U, x ∈ K.U ↔ LowerEntries e K.W.b x

variable [Fintype C.V]
theorem Refinement.link {J : Ray D e S} {K : Ray D e T}
    (d : Refinement J K q) (reps : Lists (allFactors C.N) C.s R.positive)
    (hq : Function.Surjective q) : Nonempty (Link S T q) := by
  classical
  letI := D.act
  let W' := deeperShape J.W K.W.b d.order
  have hh : Grid.Deeper J.W W' := ⟨rfl,d.order⟩
  obtain ⟨V₀,hbox⟩ := J.localLevel.primary
  have hk : kernelGroup (q.comp K.η) =
      e.refineAt (kernelGroup J.η) (allFactors W'.K) :=
    kernel_of_depth d.inc d.character hbox _ d.order d.lower
  let L := kernelGroup (q.comp K.η)
  have hs : kernelGroup K.η ≤ L := by
    rintro _ ⟨t,ht,rfl⟩
    exact kernel_mem t (by
      rw [MonoidHom.comp_apply,show K.η t = 1 from ht,map_one])
  have ha : L ≤ kernelGroup J.η := by
    change kernelGroup (q.comp K.η) ≤ _
    rw [hk]
    exact inf_le_left
  have ho : IsOpen (L : Set D.H) := Subgroup.isOpen_mono hs K.localLevel.level.opn
  have hc : IsCompact (L : Set D.H) :=
    J.localLevel.level.compact.of_isClosed_subset (L.isClosed_of_isOpen ho) ha
  let P := cosets A L
  have hl : D.At P L := At.from_cosets L ho hc
  letI : Finite (MulAction.orbitRel.Quotient L A) := hl.finite
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient L A)
  have raised : Raised e W' R S.P P L := by
    refine ⟨J.W,_,V₀,J.localLevel.level,hl,hh,hbox,?_,?_⟩
    · dsimp only [L]
      rw [hk]
      exact hbox.narrow hh.inclusion
    intro i j
    dsimp only [L]
    rw [hk]
    exact spherical_refine (J.localLevel.good i j)
  obtain ⟨W₀,ends⟩ := raised.depths.ends
  have rS : Realizes S.P (q.comp K.η) := by
    intro u a
    change q (K.η u) • S.P.π a = S.P.π (D.translate u.val a)
    rw [← d.character]
    exact (J.acts _ a).symm
  have rT : Realizes T.P K.η := fun u a ↦ (K.acts u a).symm
  exact link_of_endpoints reps hq K.onto (kernel_on_points hl)
    (kernel_on_points K.localLevel.level) rS rT ends

section
variable [IsLocalRing O] [IsNoetherianRing O] [Finite (IsLocalRing.ResidueField O)]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField O) p]
    {G H : ℕ → Type u} [∀ i, CommGroup (G i)] [∀ i, Finite (G i)]
    [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] [∀ i, MulAction (G i) (H i)]

theorem control_of_rays (L : GoodLabels I O) (S : ∀ i, Site R O (G i) (H i))
    (q : ∀ i, G (i+1) →* G i)
    (J : ∀ i, Ray D e (S i)) (d : ∀ i, Refinement (J i) (J (i+1)) (q i))
    (reps : Lists (allFactors C.N) C.s R.positive)
    (hp : ∀ i, ∀ g : G i, ∃ n : ℕ, g^(p^n) = 1)
    (hq : ∀ i, Function.Surjective (q i)) :
    ∃ B : ∀ i, Link (S i) (S (i+1)) (q i),
      InverseBases.Controlled (R := fun i ↦ MonoidAlgebra O (G i)) (M := fun i ↦ (S i).M L)
        (fun i ↦ MonoidAlgebra.mapDomainRingHom O (q i)) (fun i ↦ (B i).transition L) := by
  let B := fun i ↦ Classical.choice ((d i).link reps (hq i))
  exact ⟨B,control L S q B hp hq⟩

end
end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.control_of_rays

end


-- AnyDepthOrbit
section


/-! # The quotient of a free adelic level by any kernel -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 330000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Γ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}

namespace Orbit

/-- The quotient action is constructed from the original action. -/
theorem quotient (Y : Type u) [MulAction Δ Y] (hq : Function.Surjective q) :
    ∃ _ : MulAction Γ (MulAction.orbitRel.Quotient q.ker Y),
      ∃ B : Orbit q (MulAction.orbitRel.Quotient q.ker Y) Y, B.π = (cosets Y q.ker).π := by
  let P := cosets Y q.ker
  have hp : Kernel P q := Kernel.of_by (cosets_by Y q.ker)
  obtain ⟨m,hm⟩ := hp.action hq
  letI := m
  refine ⟨m,⟨P.π,P.sectionAt,P.at_point,fun d y ↦ (hm d y).symm,?_⟩,rfl⟩
  exact fun u v e ↦ (cosets_by Y q.ker u v).mp e

variable (B : Orbit q X Y)

include B in
theorem free (hq : Function.Surjective q) (h : Free Δ Y) : Free Γ X := by
  intro x a b e
  obtain ⟨d,rfl⟩ := hq a
  obtain ⟨c,rfl⟩ := hq b
  obtain ⟨t,ht⟩ := B.fibre (d • B.lift x) (c • B.lift x) (by
    rw [B.equiv,B.equiv,B.right]; exact e)
  rw [← mul_smul] at ht
  have e' := congrArg q (h _ ht)
  rwa [map_mul,MonoidHom.mem_ker.mp t.property,one_mul] at e'

def level (Q : Level A Y) : Level A X :=
  ⟨B.π ∘ Q.π,(Function.surjective_iff_hasRightInverse.mpr ⟨B.lift,B.right⟩).comp Q.onto⟩

theorem compatible (Q : Level A Y) : (B.level Q).Compatible Q B.π := fun _ ↦ rfl

theorem matched {P : Level A X} {Q : Level A Y} {V : Translates A}
    (h : P.Compatible Q B.π) (hm : Matched V Q Q)
    (hn : ∀ d : Δ, V.Normalized Q d) : Matched V P P := by
  intro a b hab
  obtain ⟨d,hd⟩ := B.fibre (Q.π a) (Q.π b) (by rw [h,h,hab])
  obtain ⟨u,hu,σ,hσ⟩ := hn d.val a
  obtain ⟨τ,hτ⟩ := hm u b (hu.trans hd)
  refine ⟨σ.symm.trans τ,fun i ↦ ?_⟩
  have e := (hσ (σ.symm i)).symm.trans (hτ _)
  rw [Equiv.apply_symm_apply] at e
  have z := congrArg B.π e
  rw [B.equiv,MonoidHom.mem_ker.mp d.property,one_smul,h,h] at z
  exact z

theorem effective {P : Level A X} (h : P.Compatible T.P B.π)
    (he : Effective R T.P) : Effective R P :=
  ⟨B.matched h he.positive T.normal.positive,
    fun i j ↦ B.matched h (he.good i j) (fun d ↦ T.normal.good d i j)⟩

end Orbit

end BUFM.Control.FixedDepth
end

end


-- AnyDepthCut
section



/-! # Actual intermediate ordinary levels at an arbitrary diagonal quotient -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 330000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Γ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}

/-- The quotient and all Hecke data live on one intermediate set. -/
structure Cut (T : Site R O Δ Y) (q : Δ →* Γ) where
  X : Type u
  [fin : Fintype X]
  [dec : DecidableEq X]
  [act : MulAction Γ X]
  site : Site R O Γ X
  orbit : Orbit q X Y
  compatible : site.P.Compatible T.P orbit.π
  effective : Effective R site.P

attribute [instance] Cut.fin Cut.dec Cut.act

theorem cut [Finite Y] (T : Site R O Δ Y) (he : Effective R T.P)
    (q : Δ →* Γ) (hq : Function.Surjective q) :
    Nonempty (Cut T q) := by
  classical
  obtain ⟨m,B,_⟩ := Orbit.quotient Y hq
  letI := m
  haveI : Finite (MulAction.orbitRel.Quotient q.ker Y) :=
    Finite.of_surjective B.π (Function.surjective_iff_hasRightInverse.mpr ⟨B.lift,B.right⟩)
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient q.ker Y)
  have h := B.compatible T.P
  have h' := B.effective (T:=T) h he
  obtain ⟨H,hH⟩ := T.reads.descend h h'
  let S : Site R O Γ _ := ⟨B.level T.P,H,hH,normal_down (T:=T) B hq h,B.free hq T.free⟩
  exact ⟨⟨_,S,B,h,h'⟩⟩

namespace Ray
open Adeles.CompactPoints Common
variable {D : CompactPoints A} {C : Grid.{u}} [MulAction C.GroupAt A]
    {e : D.Part C.GroupAt}

/-- A retained level supplies the effective lists by its local factorizations. -/
theorem cut [Finite Y] (J : Ray D e T)
    (reps : Lists (allFactors C.N) C.s R.positive)
    (q : Δ →* Γ) (hq : Function.Surjective q) :
    Nonempty (Cut T q) :=
  FixedDepth.cut T (J.localLevel.factored.level.effective reps) q hq
end Ray

namespace Cut
variable (B : Cut T q)

def link : Link B.site T q where
  Z := B.X
  middle := B.site
  map := id
  over := fun _ ↦ rfl
  equiv := fun _ _ ↦ rfl
  depth := .one (f:=id) (fun _ ↦ rfl) B.effective.positive
  orbit := B.orbit
  forget := B.compatible

variable [Finite Δ] [Finite Γ] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]
    (L : GoodLabels I O)
local instance finKer : Fintype q.ker := Fintype.ofFinite _

def sum : T.M L →ₛₗ[mapDomainRingHom O q] B.site.M L :=
  Site.descend (B := B.orbit) L B.compatible

theorem onto : Function.Surjective (B.sum L) :=
  Site.descend_onto (B := B.orbit) L B.compatible

theorem ker : LinearMap.ker (B.sum L) = RingHom.ker (mapDomainRingHom O q) •
    (⊤ : Submodule (MonoidAlgebra O Δ) (T.M L)) :=
  Site.descend_kernel (B := B.orbit) L B.compatible

omit [Finite Δ] [Fintype Y] [DecidableEq Y] in
theorem finite_free {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]
    (hp : IsPGroup p Γ) :
    Module.Finite (MonoidAlgebra O Γ) (B.site.M L) ∧
    Module.Free (MonoidAlgebra O Γ) (B.site.M L) :=
  B.site.finite_free L hp

end Cut

end BUFM.Control.FixedDepth
end

end


-- AnyDepthFunctions
section


/-! # Ordinary module elements as actual functions on the chosen site -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 330000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Γ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}

variable [Finite Δ] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]
    (L : GoodLabels I O)

namespace Site
variable (T : Site R O Δ Y)

def values : T.M L →ₗ[O] (Y → O) where
  toFun f := (grid T.free).symm f.val
  map_add' f g := map_add _ f.val g.val
  map_smul' a f := map_smul (grid T.free).symm a f.val

theorem grid_values (x : T.M L) : grid T.free (T.values L x) = x.val :=
  (grid T.free).apply_symm_apply _

theorem values_injective : Function.Injective (T.values L) :=
  fun _ _ h ↦ Subtype.ext ((grid T.free).symm.injective h)

theorem values_fixed (x : T.M L) : T.H.projector L (T.values L x) = T.values L x := by
  have h := (factor_projection T.free (T.equivariant L) (T.H.idempotent L)).fixed x
  rw [← T.grid_values L x,on_functions] at h
  exact (grid T.free).injective h

def pack (f : Y → O) (h : T.H.projector L f = f) : T.M L :=
  ⟨grid T.free f,grid T.free f,by rw [on_functions,h]⟩

theorem values_pack (f : Y → O) (h : T.H.projector L f = f) :
    T.values L (T.pack L f h) = f :=
  (grid T.free).symm_apply_apply _

theorem values_shift (d : Δ) (x : T.M L) :
    T.values L (of O Δ d • x) = shift d (T.values L x) := by
  apply (grid T.free).injective
  rw [grid_values]
  exact ((on_grid T.free (T.values L x) d).trans
    (congrArg (fun z ↦ of O Δ d • z) (T.grid_values L x))).symm

end Site

end BUFM.Control.FixedDepth
end

end


-- AnyDepthPull
section


/-! # Pullback along the physical quotient and the sum on each fibre -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 330000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Γ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}

variable [Finite Δ] [Finite Γ] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]
    (L : GoodLabels I O)

namespace Cut
variable (B : Cut T q)
attribute [local instance] finKer

theorem values_sum (x : T.M L) :
    B.site.values L (B.sum L x) = B.orbit.sum (T.values L x) := by
  apply (grid B.site.free).injective
  rw [Site.grid_values]
  change regular B.site.free T.free B.orbit.along x.val = _
  rw [← T.grid_values L x,on_grid_sum]

theorem sum_at (x : T.M L) (z : B.X) :
    B.site.values L (B.sum L x) z =
      ∑ d : q.ker, T.values L x (d.val • B.orbit.lift z) := by
  rw [B.values_sum]
  rfl

omit [Finite Δ] in
theorem pull_fixed (x : B.site.M L) :
    T.H.projector L (pull O B.orbit.π (B.site.values L x)) =
      pull O B.orbit.π (B.site.values L x) := by
  rw [← (B.site.reads.intertwine T.reads B.compatible).projector
    (B.site.H.selected L) (T.H.selected L),Site.values_fixed]

def back : B.site.M L →ₗ[O] T.M L where
  toFun x := T.pack L _ (B.pull_fixed L x)
  map_add' x y := by
    apply T.values_injective L
    rw [Site.values_pack,map_add,map_add,map_add,Site.values_pack,Site.values_pack]
  map_smul' a x := by
    apply T.values_injective L
    rw [Site.values_pack,RingHom.id_apply,map_smul,map_smul,map_smul,Site.values_pack]

theorem values_back (x : B.site.M L) :
    T.values L (B.back L x) = pull O B.orbit.π (B.site.values L x) :=
  T.values_pack L _ (B.pull_fixed L x)

theorem injective : Function.Injective (B.back L) := by
  intro x y e
  apply B.site.values_injective L
  apply B.orbit.injective
  rw [← B.values_back,← B.values_back,e]

theorem back_sum (x : T.M L) :
    B.back L (B.sum L x) = ∑ d : q.ker, of O Δ d.val • x := by
  apply T.values_injective L
  rw [B.values_back,B.values_sum,B.orbit.norm,map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ (T.values_shift L d.val x).symm

theorem sum_back (x : B.site.M L) :
    B.sum L (B.back L x) = Nat.card q.ker • x := by
  apply B.site.values_injective L
  funext z
  rw [B.sum_at,B.values_back,map_nsmul,Nat.card_eq_fintype_card]
  change (∑ d : q.ker, B.site.values L x (B.orbit.π (d.val • B.orbit.lift z))) = _
  simp only [Orbit.at_lift,Finset.sum_const,Finset.card_univ,Pi.smul_apply]

end Cut

end BUFM.Control.FixedDepth
end

end


-- AnyDepthInvariants
section


/-! # Pullback identifies the ordinary functions fixed by the kernel -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 330000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Γ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}

variable [Finite Δ] [Finite Γ] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]
    (L : GoodLabels I O)

namespace Cut
variable (B : Cut T q)
attribute [local instance] finKer

theorem back_equivariant (d : Δ) (x : B.site.M L) :
    B.back L (of O Γ (q d) • x) = of O Δ d • B.back L x := by
  apply T.values_injective L
  rw [B.values_back,Site.values_shift,Site.values_shift,B.values_back]
  exact funext fun y ↦ congrArg (B.site.values L x) (B.orbit.equiv d y).symm

theorem back_range (x : T.M L) :
    x ∈ LinearMap.range (B.back L) ↔ ∀ d : q.ker, of O Δ d.val • x = x := by
  constructor
  · rintro ⟨u,rfl⟩ d
    rw [← B.back_equivariant,MonoidHom.mem_ker.mp d.property,map_one,one_smul]
  intro h
  let f := T.values L x
  let g := f ∘ B.orbit.lift
  have hfg : pull O B.orbit.π g = f := by
    funext y
    obtain ⟨d,hd⟩ := B.orbit.fibre (B.orbit.lift (B.orbit.π y)) y (B.orbit.right _)
    have hh : shift d.val f = f := (T.values_shift L d.val x).symm.trans (congrArg _ (h d))
    have he : f (d.val • B.orbit.lift (B.orbit.π y)) = f (B.orbit.lift (B.orbit.π y)) :=
      congrFun hh _
    rw [hd] at he
    exact he.symm
  have hg : B.site.H.projector L g = g := by
    apply B.orbit.injective
    rw [(B.site.reads.intertwine T.reads B.compatible).projector
      (B.site.H.selected L) (T.H.selected L),hfg]
    exact T.values_fixed L x
  refine ⟨B.site.pack L g hg,T.values_injective L ?_⟩
  rw [B.values_back,Site.values_pack,hfg]

/-- No lower-depth change is necessary for this quotient. -/
theorem transition_eq : B.link.transition L = B.sum L := by
  apply LinearMap.ext
  intro x
  apply (B.link.change L).symm.injective
  change (B.link.change L).symm (B.link.change L (B.link.drop L x)) = _
  rw [LinearEquiv.symm_apply_apply]
  change B.sum L x = Site.raise (S:=B.site) (T:=B.site) (v:=id)
    L (fun _ ↦ rfl) (fun _ _ ↦ rfl) (B.sum L x)
  apply Subtype.ext
  generalize B.sum L x = z
  let h : Equivariant Γ (pull O (id : B.X → B.X)) :=
    Site.pull_equivariant (fun _ _ ↦ rfl)
  change z.val = h.converted B.site.free B.site.free z.val
  rw [← B.site.grid_values L z,on_functions]
  rfl

end Cut

end BUFM.Control.FixedDepth
end

end


-- AnyDepthDivide
section


/-! # Factoring an orbit through a finer quotient -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 330000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Γ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Γ X} {T : Site R O Δ Y}

variable {Ω Z : Type u} [CommGroup Ω] [MulAction Ω Z] {r : Γ →* Ω} {s : Δ →* Ω}
    (hq : Function.Surjective q) (eqn : ∀ d, r (q d) = s d)

namespace Orbit
variable (B : Orbit q X Y) (D : Orbit s Z Y)

include eqn in
theorem divides {u v : Y} (h : B.π u = B.π v) : D.π u = D.π v := by
  obtain ⟨d,rfl⟩ := B.fibre _ _ h
  rw [D.equiv,← eqn,MonoidHom.mem_ker.mp d.property,map_one,one_smul]

include eqn in
theorem factor_π (y : Y) : D.π (B.lift (B.π y)) = D.π y :=
  B.divides eqn D (B.right _)

/-- Divide the second orbit map by the first one. -/
def divide (hq : Function.Surjective q) (eqn : ∀ d, r (q d) = s d) : Orbit r Z X where
  π := D.π ∘ B.lift
  lift := B.π ∘ D.lift
  right z := (B.factor_π eqn D (D.lift z)).trans (D.right z)
  equiv d x := by
    obtain ⟨a,rfl⟩ := hq d
    obtain ⟨y,rfl⟩ := (show Function.Surjective B.π from fun t ↦ ⟨B.lift t,B.right _⟩) x
    simp only [Function.comp_apply,← B.equiv,B.factor_π eqn D,D.equiv,eqn]
  fibre u v h := by
    obtain ⟨a,ha⟩ := D.fibre (B.lift u) (B.lift v) h
    refine ⟨⟨q a.val,(eqn a.val).trans a.prop⟩,?_⟩
    have hh := congrArg B.π ha
    rw [B.equiv,B.right,B.right] at hh
    exact hh
end Orbit

namespace Cut
variable (D : Cut T s) (B : Link S T q)

/-- The fine quotient as a quotient of the intermediate site in the link. -/
def middle : Cut B.middle r where
  X := D.X
  site := D.site
  orbit := B.orbit.divide D.orbit hq eqn
  compatible a := by
    change D.orbit.π (B.orbit.lift (B.middle.P.π a)) = _
    rw [← B.forget,B.orbit.factor_π eqn D.orbit,D.compatible]
  effective := D.effective

end Cut

end BUFM.Control.FixedDepth
end

end
