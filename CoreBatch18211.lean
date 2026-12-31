import CoreBatch10663
import DPeriodCpDisk
import CoreBatch10564
import DPeriodCompare
import CoreBatch16198
import CoreBatch18200
import CoreBatch18101
import CompatLubinSymbol


-- CFDiskPoint
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 290000
variable {p : ℕ} [Fact p.Prime]
open BUFM.Periods.Truncated
namespace Radicals.Tilt
open IsLocalRing
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace Division.Fontaine.LT
open BUFM.PositiveBG.Specialization.NormExtension UniformSpace
open BUFM.Periods.DivisionTower
open Fundamental BUFM.Periods

attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image
attribute [local instance] wint aint
open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing
set_option maxHeartbeats 4800000
set_option maxRecDepth 6800

theorem entry (r : Ring p) (y : Inertial.O p) (h : r.val 0=reduce p y) :
    (p:disk p) ∣ th p (repOf r) - alg p y := by
  obtain ⟨w,hw⟩ := mod_theta (repOf r) y (by rw [modP,RingHom.comp_apply,rep_digit];exact h)
  refine ⟨th p w,(disk p).subtype_injective ?_⟩
  rw [map_sub,map_mul,map_natCast]
  exact hw

theorem disk_approx (x : disk p) : ∃ y, (p:disk p) ∣ x-alg p y := by
  obtain ⟨w,hw⟩ := x.property
  obtain ⟨y,hy⟩ := (show Function.Surjective (reduce p) from Ideal.Quotient.mk_surjective) (modP p w)
  obtain ⟨u,hu⟩ := mod_theta w y hy.symm
  refine ⟨y,th p u,(disk p).subtype_injective ?_⟩
  rw [map_sub,map_mul,map_natCast]
  rw [hw] at hu
  exact hu

theorem disk_rep (x : Inertial.O p) : ∃ r, (p:disk p) ∣ th p (repOf r) - alg p x := by
  choose k hk using fun a : A p ↦ IsAlgClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos
  let y : towers p := ⟨fun n ↦ k^[n] x.val,x.property,by
    intro n
    change (k^[n+1] x.val)^p = k^[n] x.val
    rw [Function.iterate_succ_apply',hk]⟩
  exact ⟨toTilt p y,entry _ _ rfl⟩

theorem disk_polynomial (π x : disk p) :
    ∃ y : Inertial.O p, (p:disk p) ∣ mainTerm p π (alg p y) - x := by
  obtain ⟨π',hπ⟩ := disk_approx π
  obtain ⟨x',hx⟩ := disk_approx x
  obtain ⟨y,hy⟩ := main_solution (A p) (A:=Inertial.O p) Subtype.val_injective
    (fun x hx ↦ ⟨⟨x,isIntegral_trans x hx⟩,rfl⟩) (Fact.out : p.Prime).two_le π' x'
  have h := congrArg (alg p) hy
  rw [map_main] at h
  refine ⟨y,?_⟩
  have he : mainTerm p π (alg p y) - x =
      (π-alg p π')*(alg p y) - (x-alg p x') := by
    rw [←h,mainTerm,mainTerm]
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_left hπ _) hx

theorem disk_root (π x : disk p) :
    ∃ r, (p:disk p) ∣ mainTerm p π (th p (repOf r)) - x := by
  obtain ⟨y,hy⟩ := disk_polynomial π x
  obtain ⟨r,hr⟩ := disk_rep y
  exact ⟨r,by
    rw [←sub_add_sub_cancel _ (mainTerm p π (alg p y))]
    exact dvd_add (mainTerm_diff p π hr) hy⟩


end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- DPeriodFlip
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

def flip (B : Model p) (M : Type u) [Field M] [Algebra ℚ_[p] M] :
    B.R ⊗[ℚ_[p]] M →+* Logarithm.constants B M :=
  ((Algebra.TensorProduct.comm ℚ_[p] B.R M).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=ℚ_[p]) (A₁:=M))
      (Rational.copy.{u} ℚ_[p] B.R).symm)).toRingEquiv.toRingHom

theorem flip_tmul (w : B.R) (v : M) :
    flip B M (w ⊗ₜ[ℚ_[p]] v) = v ⊗ₜ[ℚ_[p]] (ULift.up w : ULift.{u} B.R) := rfl

theorem flip_right (v : M) :
    flip B M (R₁ v) = algebraMap M (Logarithm.constants B M) v := rfl

theorem flip_act (g : G p) (x : Abs) :
    constantAction M B g (flip B M x) = flip B M (Ext.op M (B.σ g).toAlgHom x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul w v => rw [flip_tmul,LocalCrystal.action_pure,Ext.op_tmul,flip_tmul]; rfl

theorem flip_step (D : Logarithm B) (x : Abs) :
    constantFrobenius D M (flip B M x) = flip B M (Ext.op M D.φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul w v => rw [flip_tmul,frobenius_pure,Ext.op_tmul,flip_tmul]

theorem flip_iter (D : Logarithm B) (x : Abs) (n : ℕ) :
    Rational.power (constantFrobenius D M) n (flip B M x) = flip B M (Ext.orbit D.φ x n) := by
  induction n with
  | zero => rw [Ext.orbit_zero]; rfl
  | succ n ih => rw [Rational.power,RingHom.comp_apply,ih,flip_step,Ext.orbit_step]

def read (P : ScalarPeriods.{u} D) (i : M →ₐ[ℚ_[p]] RootA) : Abs →+* P.Y :=
  (readAt P i).comp (flip B M)

def inField (P : ScalarPeriods.{u} D) : B.R →+* P.Y :=
  (P.j.comp (Polynomial.C : ULift.{u} B.R →+* _)).comp (Rational.copy.{u} ℚ_[p] B.R).symm.toRingEquiv.toRingHom

theorem read_left (P : ScalarPeriods.{u} D) (i : M →ₐ[ℚ_[p]] RootA) (x : B.R) :
    read P i (L₁ x) = inField P x := by
  letI := rationalOver P.j
  change readAt P i (flip B M (x ⊗ₜ[ℚ_[p]] (1:M))) = _
  rw [flip_tmul,readAt_tmul,map_one,map_one,one_mul]
  rfl

theorem read_right (P : ScalarPeriods.{u} D) (i : M →ₐ[ℚ_[p]] RootA) (x : M) :
    read P i (R₁ x) = P.ι (i x) := by
  letI := rationalOver P.j
  rw [read,RingHom.comp_apply,flip_right,readAt_scalar]

theorem read_conjugate (P : ScalarPeriods.{u} D) (i : M →ₐ[ℚ_[p]] RootA) (g : G p) (x : Abs) :
    P.ρ g (read P i x) = read P (moved g i) (Ext.op M (B.σ g).toAlgHom x) := by
  letI := rationalOver P.j
  rw [read,RingHom.comp_apply,readAt_conjugate,flip_act]
  rfl



end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- DPeriodFiltration
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

local instance filAlg (P : ScalarPeriods.{u} D) : Algebra ℚ_[p] P.Y := rationalOver P.j
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
attribute [local instance] cpBase
theorem positive_strict (W : P.ValuationData) : W.t⁻¹ ∉ W.O := by
  letI := rationalOver P.j
  letI := cpBase (standardCp p)
  intro h
  have he : (⟨W.t,W.positive⟩ : W.O) * ⟨W.t⁻¹,h⟩=1 := Subtype.ext (mul_inv_cancel₀ W.nz)
  have hz := congrArg W.θ he
  rw [map_mul,W.zero,zero_mul,map_one] at hz
  exact zero_ne_one hz

theorem exact_filtration (W : P.ValuationData) (n : ℤ) (x : P.Y)
    (hx : Clean W.O.toSubring (W.t^(-n)*x)) :
    x ∈ W.filtration n ∧ x ∉ W.filtration (n+1) := by
  letI := rationalOver P.j
  refine ⟨hx.integral,?_⟩
  intro hh
  change W.t ^ (-(n+1)) * x ∈ W.O at hh
  have he : W.t ^ (-(n+1)) * x = W.t⁻¹ * (W.t^(-n)*x) := by
    rw [show -(n+1)= -1 + -n by omega,zpow_add₀ W.nz,zpow_neg_one,mul_assoc]
  rw [he] at hh
  have h := W.O.mul_mem hh hx.inv
  rw [mul_assoc,mul_inv_cancel₀ hx.nz,mul_one] at h
  exact positive_strict W h

theorem simple_filtration (W : P.ValuationData) (i s : M →ₐ[ℚ_[p]] RootA)
    (x : Abs) (hx : Simple (read P) i W.t W.O.toSubring x) :
    read P s x ∈ W.filtration (labelOrder i s) ∧
      read P s x ∉ W.filtration (labelOrder i s + 1) := by
  apply exact_filtration
  have he := hx s
  unfold lead weight at he
  unfold labelOrder
  split_ifs with hs
  · rw [if_pos hs,div_eq_mul_inv,mul_comm] at he
    rw [zpow_neg_one]
    exact he
  · rw [if_neg hs,div_one] at he
    rw [neg_zero,zpow_zero,one_mul]
    exact he



end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- DPeriodRawWindow
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

local instance perAlg (P : ScalarPeriods.{u} D) : Algebra ℚ_[p] P.Y := rationalOver P.j
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected SinglePlace.Hodge
attribute [local instance] cpBase
theorem fixed_raw (W : P.ValuationData) :
    RationalFixed D.φ (inField P) W.O.toSubring := by
  letI := rationalOver P.j
  intro x hx he
  have ht : copyOp (frobenius D) (Polynomial.C (ULift.up x : ULift.{u} B.R)) =
      Polynomial.C (ULift.up x : ULift.{u} B.R) := by
    apply (down B).injective
    rw [down_copy,down_C,frobenius_C,he]
  obtain ⟨c,hc⟩ := (W.crystalline (ULift.up x)).mp ⟨ht,hx⟩
  exact ⟨c,congrArg ULift.down hc.symm⟩

theorem algebraic_integral (W : P.ValuationData) (x : RootA) : P.ι x∈W.O := by
  obtain ⟨v,hv,_⟩ := W.closure x
  exact hv ▸ v.property

theorem raw_scalar (P : ScalarPeriods.{u} D) (c : ℚ_[p]) :
    letI := rationalOver P.j
    inField P (algebraMap ℚ_[p] B.R c) = algebraMap ℚ_[p] P.Y c := by
  letI := rationalOver P.j
  exact ((rationalMap P.j).comp
    ((Polynomial.CAlgHom : ULift.{u} B.R →ₐ[ℚ_[p]] rawRing.{u} B).comp
      (Rational.copy.{u} ℚ_[p] B.R).symm.toAlgHom)).commutes c

def frame (W : P.ValuationData) (M : Type u) [Field M] [Algebra ℚ_[p] M]
    (t : B.Rˣ) (p₀ : ℚ_[p]ˣ) (ht : D.φ t.val = algebraMap ℚ_[p] B.R p₀.val * t.val) :
    Window ℚ_[p] M RootA B.R P.Y where
  φ := D.φ
  r := inField P
  s := P.ι.toRingHom
  U := W.O.toSubring
  J := read P
  left := read_left P
  right := read_right P
  base c := by
    letI := rationalOver P.j
    rw [raw_scalar]
    exact W.O.algebraMap_mem c
  closure := algebraic_integral W
  t := t
  p₀ := p₀
  eigen := ht
  fundamental := fixed_raw W

theorem sharp_conjugate (W : P.ValuationData) (i : M →ₐ[ℚ_[p]] RootA)
    (g : G p) (hg : ∀ a, g (i a) = i a) (x : Abs)
    (hx : Simple (read P) i W.t W.O.toSubring x) :
    Simple (read P) i W.t W.O.toSubring (Ext.op M (B.σ g).toAlgHom x) := by
  letI := rationalOver P.j
  have hu : Clean W.O.toSubring (algebraMap ℚ_[p] P.Y (SinglePlace.Hodge.TateFixed.χ g).val) :=
    Clean.of_field _ (fun c ↦ W.O.algebraMap_mem c) ((SinglePlace.Hodge.TateFixed.χ g).isUnit.map (algebraMap ℤ_[p] ℚ_[p])).ne_zero
  refine hx.transport _ (P.ρ g).toRingHom ?_ ?_ W.nz hu (W.tate g)
  · intro z hz
    obtain ⟨y,he,_⟩ := W.equivariant g ⟨z,hz⟩
    exact he ▸ y.property
  intro s
  refine ⟨moved g.symm s,?_,?_⟩
  · simpa only [unmoved] using (moved_eq (s:=moved g.symm s) g hg)
  · have hh := read_conjugate P (moved g.symm s) g x
    rw [unmoved] at hh
    exact hh.symm




end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- DPeriodRelative
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

attribute [local instance] filAlg

theorem relative_from_tensor (W : P.ValuationData) (i : M →ₐ[ℚ_[p]] RootA)
    (d : H →* G p) (χ : H →* Mˣ) (m : Mˣ) (f : ℕ) (x : Abs)
    (hr₀ : ∀ s, ∃ j : Fin f, residueIndex i s j.val)
    (hu : IsUnit x)
    (hg : ∀ g, Ext.op M (B.σ (d g)).toAlgHom x = R₁ (χ g).val * x)
    (hφ : Ext.orbit D.φ x f = R₁ m.val*x)
    (ho : ∀ n : ℕ, Simple (read P) i W.t W.O.toSubring (Ext.orbit D.φ x n)) :
    relativeUnit W i d χ m f := by
  letI := overField B i
  letI := field_tower B i
  let q := Algebra.TensorProduct.mapOfCompatibleSMul (GroundField i) ℚ_[p] M (ULift.{u} B.R)
  intro X
  have ht : IsUnit (q (flip B M x)) := (hu.map (flip B M)).map q
  have he (v : M) : q (flip B M (R₁ v)) = v ⊗ₜ[GroundField i] (1:ULift.{u} B.R) :=
    Algebra.TensorProduct.mapOfCompatibleSMul_tmul ..
  refine ⟨ht.unit,?_,?_,?_⟩
  · intro g
    change X.action g (q (flip B M x)) = _ * q (flip B M x)
    rw [X.act_eq,flip_act,hg,map_mul,map_mul,he]
  · change X.frobenius (q (flip B M x)) = _ * q (flip B M x)
    rw [X.phi_eq,flip_iter,hφ,map_mul,map_mul,he]
  intro s
  have hr : ∃ j : Fin f, residueIndex i s j.val := by
    exact hr₀ s
  obtain ⟨j,hj⟩ := hr
  have hx : X.atLabel s ht.unit.val = read P s (Ext.orbit D.φ x j.val) := by
    change X.atLabel s (q (flip B M x)) = _
    rw [X.read_eq s j hj,flip_iter]
    rfl
  rw [hx]
  exact simple_filtration W i s _ (ho _)



end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- DPeriodCharResult
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
open Primes Reduction IsLocalRing Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {p : ℕ} [Fact p.Prime]
open LocalCrystal RationalLT OverUnramified
open LocalModel LocalModel.ScalarPeriods LocalModel.ScalarPeriods.FieldData
open LocalCrystal.StructuralFactor LocalCrystal.StructuralFactor.Coordinates
open BUFM.Periods.DivisionTower
open Polynomial
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {P : ScalarPeriods.{u} D} {W : P.ValuationData} {i : M →ₐ[ℚ_[p]] SinglePlace.Hodge.TateFixed.A p}
    {H : Type u} [Group H] {d : H →* G p} {χ : H →* Mˣ}
local notation "Abs" => B.R ⊗[ℚ_[p]] M
local notation "RootA" => SinglePlace.Hodge.TateFixed.A p
local notation "R₁" => Ext.right ℚ_[p] B.R M
local notation "L₁" => Ext.left ℚ_[p] B.R M

attribute [local instance] perAlg
variable [IsDomain B.R] [FiniteDimensional ℚ_[p] M]

theorem character_from_line (W : P.ValuationData) (i : M →ₐ[ℚ_[p]] RootA)
    (d : H →* G p) (m : Mˣ) (f : ℕ) (x a : Abs)
    (t : B.Rˣ) (p₀ : ℚ_[p]ˣ) (ht : D.φ t.val = algebraMap ℚ_[p] B.R p₀.val * t.val)
    (hT : inField P t.val = W.t)
    (hr : ∀ s, ∃ j : Fin f, residueIndex i s j.val)
    (hg : ∀ g v, d g (i v)=i v) (hc : ∀ g y, B.σ (d g) (D.φ y) = D.φ (B.σ (d g) y))
    (ha : ∀ g, Ext.op M (B.σ (d g)).toAlgHom a = a)
    (h : (frame W M t p₀ ht).Line i a x m f) :
    ∃ χ : H →* Mˣ, (∀ g, Ext.op M (B.σ (d g)).toAlgHom x = R₁ (χ g).val*x) ∧
      relativeUnit W i d χ m f := by
  have hx : ∀ n : ℕ, Simple (read P) i W.t W.O.toSubring (Ext.orbit D.φ x n) := by
    intro n
    rw [←hT]
    exact (frame W M t p₀ ht).orbit_simple h.idem h.first h.sharp n
  have h' : Simple (read P) i W.t W.O.toSubring x := by
    have h₀ := hx 0
    rwa [Ext.orbit_zero] at h₀
  have hs (g : H) :
      Simple (read P) i (inField P t.val) W.O.toSubring (Ext.op M (B.σ (d g)).toAlgHom x) := by
    rw [hT]
    exact sharp_conjugate W i (d g) (hg g) x h'
  obtain ⟨χ,hχ⟩ := h.character (B.σ.comp d) hc ha hs
  exact ⟨χ,hχ,relative_from_tensor W i d χ m f x hr h.unit hχ h.period hx⟩



end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.LT
end

end


-- DPeriodConcrete
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 290000
variable {p : ℕ} [Fact p.Prime]
open BUFM.Periods.Truncated
namespace Radicals.Tilt
open IsLocalRing
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace Division.Fontaine.LT
open BUFM.PositiveBG.Specialization.NormExtension UniformSpace
open BUFM.Periods.DivisionTower
open Fundamental BUFM.Periods
attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image

attribute [local instance] wint aint
variable {a : Inertial.O p} {f e : ℕ} {z : ℕ → Inertial.O p}

open scoped TensorProduct
variable {V : Type u} [CommRing V] [Algebra ℤ_[p] V] {ι : Type v} [Fintype ι] {π : V}

theorem Digit.eigen (t : Digit a f e z) (b : Basis ι ℤ_[p] V) (hf : 0 < f) (he : 0 < e)
    (hz : z 0 = 0) (hne : z 1 ≠ 0) (h : ∀ n, step a (p^f) (z (n+1)) = z n)
    (h₁ : a ∣ (p:Inertial.O p)) (h₂ : (p:Inertial.O p) ∣ a^e)
    (hp : π ∣ (p:V)) (hp' : (p:V) ∣ π^e) :
    ∃ (v : Witt p ⊗[ℤ_[p]] V) (n : ℕ) (y : Acris p ⊗[ℤ_[p]] V),
      Ext.right ℤ_[p] (Witt p) V π ∣ v - Ext.left ℤ_[p] (Witt p) V (repOf t.r) ∧
      Ext.equiv V (frobW p ^ f) v = step (Ext.right ℤ_[p] (Witt p) V π) (p^f) v ∧
      Ext.op V (frobA p ^ f) y = Ext.right ℤ_[p] (Acris p) V π * y ∧ Algebra.norm (Acris p) y ≠ 0 ∧
      Associated (Ext.op V (input p) ((Ext.equiv V (frobW p ^ f))^[n] v))
        ((Ext.right ℤ_[p] (Acris p) V π)^2*y) ∧
      Ext.Controls (input p) (frobW p ^ f) π (repOf t.r) y := by
  haveI := adic_A p
  have hq : p ∣ p^f := dvd_pow_self p hf.ne'
  have hq₂ : 2 ≤ p^f := (Fact.out : p.Prime).two_le.trans (Nat.le_of_dvd
    (pow_pos (Fact.out : p.Prime).pos f) hq)
  have hr : IsLeftRegular (p:Acris p) := by
    intro x y h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p) : (p:Acris p) ≠ 0) h
  have hw : (frobW p ^ f) (repOf t.r) = repOf t.r ^ (p^f) := by
    rw [rep_frob,repOf,repOf,map_pow]
  have hn (k:ℕ) : WittVector.constantCoeff (repOf t.r)^k ≠ 0 := by
    rw [rep_digit]
    exact powers _ (t.nonzero hf h₁ h₂ h hne) k
  exact Ext.tensor_eigen b he hq hq₂ hp hp' hr (frobW p ^ f) (frobA p ^ f) (input p)
    (toA_injective p) (frob_pow f) WittVector.constantCoeff _ hw hn (t.nil hz h₂)



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- DPeriodStabilizer
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 290000
variable {p : ℕ} [Fact p.Prime]
open BUFM.Periods.Truncated
namespace Radicals.Tilt
open IsLocalRing
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace Division.Fontaine.LT
open BUFM.PositiveBG.Specialization.NormExtension UniformSpace
open BUFM.Periods.DivisionTower
open Fundamental BUFM.Periods
attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image

attribute [local instance] wint aint
variable {a : Inertial.O p} {f e : ℕ} {z : ℕ → Inertial.O p}

open scoped TensorProduct
variable {V : Type u} [CommRing V] [Algebra ℤ_[p] V] {ι : Type v} [Fintype ι] {π : V}

variable {y : Acris p ⊗[ℤ_[p]] V} {d : Witt p ⊗[ℤ_[p]] V}

theorem Digit.stabilizer (t : Digit a f e z) (hf : 0 < f)
    (h : ∀ n, step a (p^f) (z (n+1)) = z n)
    (h₁ : a ∣ (p:Inertial.O p)) (h₂ : (p:Inertial.O p) ∣ a^e)
    (hp : π ∣ (p:V)) (hc : Ext.Controls (input p) (frobW p ^ f) π (repOf t.r) y)
    (j : Witt p ⊗[ℤ_[p]] V →+* Ring p)
    (hj : ∀ w, j (Ext.left ℤ_[p] (Witt p) V w) = WittVector.constantCoeff w)
    (hz : j (Ext.right ℤ_[p] (Witt p) V π) = 0)
    (he : IsIdempotentElem d) (hd : Ext.equiv V (frobW p ^ f) d = d) (hu : j d = 1)
    (g : G p) (hg : onIntegral g a = a) :
    Ext.op V (input p) d * Ext.op V (autoA g) y = Ext.op V (input p) d * y ↔
      ∀ n, onIntegral g (z n) = z n := by
  have hr (w : Witt p) (hw : WittVector.constantCoeff w = 0) : (p:Witt p) ∣ w := by
    rw [←Ideal.mem_span_singleton,WittVector.mem_span_p_iff_coeff_zero_eq_zero,
      ←WittVector.constantCoeff_apply,hw]
  rw [hc.test hp WittVector.constantCoeff hr j hj hz he hd hu (autoW g) (autoA g)
      (auto_map g) (auto_commute g f),rep_action,rep_digit,rep_digit,t.fixed hf h₁ h₂ h g hg]



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- DPeriodNorm
section



/-! # A uniformizer is a norm from every sufficiently deep division field -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation.Division
open scoped Classical
universe u v
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 190000
open Primes Reduction NormSymbol IntegralBoundary LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Polynomial IntermediateField InfiniteGalois BUFM.Periods.DivisionTower
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
local notation "A₀" => AlgebraicClosure (FractionRing R)

theorem fixing (d : FiniteReciprocity.{u}) (t : A₀) (u : F₀ˣ)
    (hn : Algebra.norm F₀ (AdjoinSimple.gen F₀ t) = u.val) :
    ∃ g : G₀, projection _ g = artin d R u ∧ actOn g t = t := by
  haveI : CharZero F₀ := IsFractionRing.charZero R
  haveI := adjoin.finiteDimensional (show IsIntegral F₀ t from Algebra.IsIntegral.isIntegral t)
  obtain ⟨B,hB⟩ := integer_model (R:=R) F₀⟮t⟯
  letI := B.f.toAlgebra
  haveI := FiniteDVR.is_local B.finite.to_isIntegral
  have he : B.J.subfield.fieldRange = F₀⟮t⟯ := by
    have h : B.J.emb.range = F₀⟮t⟯.fixingSubgroup := hB
    rw [B.J.range_eq] at h
    simpa only [InfiniteGalois.fixedField_fixingSubgroup] using congrArg fixedField h
  let E := (AlgEquiv.ofInjectiveField B.J.subfield).trans
    (IntermediateField.equivOfEq he)
  let y := E.symm (AdjoinSimple.gen F₀ t)
  have hnorm : Algebra.norm F₀ y = u.val := by
    rw [←Algebra.norm_eq_of_algEquiv E y]
    exact (congrArg (Algebra.norm F₀) (E.apply_symm_apply _)).trans hn
  have hy : y ≠ 0 := by
    intro h
    haveI : Module.Finite F₀ (FractionRing B.S) := B.relative
    rw [h,Algebra.norm_zero] at hnorm
    exact u.ne_zero hnorm.symm
  let v := Units.mk0 y hy
  obtain ⟨γ,hγ⟩ := projection_onto (FractionRing B.S) (artin d B.S v)
  refine ⟨B.J.emb γ,?_,?_⟩
  · have hv : Units.map (Algebra.norm F₀) v = u := Units.ext hnorm
    rw [←hv]
    exact transfer d B.j B.f B.relative B.over B.J v γ hγ
  have hg : B.J.emb γ ∈ F₀⟮t⟯.fixingSubgroup := hB.le ⟨γ,rfl⟩
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg t (mem_adjoin_simple_self _ _)

variable {a : R} {q : ℕ}
local notation "basisAt" b:max => (algebraMap R A₀ b)

omit [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
     [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
theorem norm (ha : Irreducible a) (Y : Chain (basisAt a) q) (n : ℕ) :
    Algebra.norm F₀ (AdjoinSimple.gen F₀ (Y.x (n+2))) = (parameterUnit a ha).val := by
  have ht : IsIntegral F₀ (Y.x (n+2)) := Algebra.IsIntegral.isIntegral _
  have hd := (primitive.order a Y.index (n+1))
  have hm := Y.minimal F₀ ha (n+1)
  have even : Even ((q-1)*q^(n+1)) := by
    rcases Nat.even_or_odd q with h | h
    · exact Even.mul_left (h.pow_of_ne_zero (Nat.succ_ne_zero n)) _
    · obtain ⟨k,hk⟩ := h
      exact (show Even (q-1) from ⟨k,by omega⟩).mul_right _
  rw [←adjoin.powerBasis_gen ht,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  simp only [adjoin.powerBasis_dim,adjoin.powerBasis_gen,minpoly_gen,hm,hd.1.natDegree_map,hd.2,
    coeff_map,primitive.start a Y.index,even.neg_one_pow,one_mul]
  rfl



end BUFM.PositiveBG.ProPresentation.Division
end

end


-- DPeriodFix
section

/-! # One lift of the symbol of a uniformizer fixes the whole tower -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation.Division
open scoped Classical
universe u v
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 190000
open Primes Reduction NormSymbol IntegralBoundary LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Polynomial IntermediateField InfiniteGalois BUFM.Periods.DivisionTower
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
local notation "A₀" => AlgebraicClosure (FractionRing R)

variable {a : R} {q : ℕ}
local notation "basisAt" b:max => (algebraMap R A₀ b)

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
theorem step_lower (Y : Chain (basisAt a) q) (g : G₀) (n : ℕ)
    (h : actOn g (Y.x (n+1)) = Y.x (n+1)) : actOn g (Y.x n) = Y.x n := by
  have hb : actOn g (basisAt a) = basisAt a := by
    rw [IsScalarTower.algebraMap_apply R F₀ A₀,AlgEquiv.commutes]
  rw [←Y.recur n,step,map_add,map_mul,map_pow,h,hb]

theorem lift_artin (d : FiniteReciprocity.{u}) (ha : Irreducible a)
    (Y : Chain (basisAt a) q) :
    ∃ g : G₀, projection _ g = artin d R (parameterUnit a ha) ∧
      ∀ n, actOn g (Y.x n) = Y.x n := by
  haveI : CharZero F₀ := IsFractionRing.charZero R
  haveI : CompactSpace G₀ := compact_galois (K:=F₀)
  haveI := ConjugateArtin.separated F₀
  have hp : Continuous (projection G₀) := QuotientGroup.continuous_mk
  let t := fun n : ℕ ↦ {g : G₀ | projection _ g = artin d R (parameterUnit a ha) ∧
    actOn g (Y.x (n+2)) = Y.x (n+2)}
  have hc (n : ℕ) : IsClosed (t n) :=
    (isClosed_eq hp continuous_const).inter ((radical_lc _).isClosed_fiber _)
  have hn (n : ℕ) : (t n).Nonempty := fixing d _ _ (norm ha Y n)
  have hd (n : ℕ) : t (n+1) ⊆ t n :=
    fun g h ↦ ⟨h.1,step_lower Y g (n+2) h.2⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t hd hn (hc 0).isCompact hc
  have ht := Set.mem_iInter.mp hg
  exact ⟨g,(ht 0).1,fun n ↦ step_lower Y g n (step_lower Y g (n+1) (ht n).2)⟩


end BUFM.PositiveBG.ProPresentation.Division
end

end


-- DPeriodCharacter
section


/-! # Identifying a character from its closed kernel and uniformizer values -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation.Division
open scoped Classical
universe u v
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 190000
open Primes Reduction NormSymbol IntegralBoundary LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Polynomial IntermediateField InfiniteGalois BUFM.Periods.DivisionTower
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
local notation "A₀" => AlgebraicClosure (FractionRing R)

variable {a : R} {q : ℕ}
local notation "basisAt" b:max => (algebraMap R A₀ b)

attribute [local instance] local_top

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
theorem closed_stabilizer (χ : G₀ →* F₀ˣ) (z : ℕ → A₀)
    (h : ∀ g, χ g = 1 ↔ ∀ n, actOn g (z n) = z n) :
    IsClosed (χ.ker : Set G₀) := by
  have he : (χ.ker : Set G₀) = ⋂ n, {g | actOn g (z n) = z n} := by
    ext g
    simpa only [Set.mem_iInter,Set.mem_setOf_eq] using h g
  rw [he]
  exact isClosed_iInter fun n ↦ (radical_lc (z n)).isClosed_fiber _

theorem identify (d : FiniteReciprocity.{u}) (ha : Irreducible a)
    (X : LocalUnit R (d R).finiteLaws.symbol a ha)
    (χ : G₀ →* F₀ˣ) (hc : IsClosed (χ.ker : Set G₀))
    (hv : ∀ u : Rˣ, ∃ g : G₀, projection _ g =
      artin d R (parameterUnit a ha * unitsInto R u) ∧ χ g = unitsInto R u) :
    χ = (unitsInto R).comp (X.χ.comp (projection _)) := by
  haveI : CharZero F₀ := IsFractionRing.charZero R
  haveI : CompactSpace G₀ := compact_galois (K:=F₀)
  haveI := ConjugateArtin.separated F₀
  have hp : Continuous (projection G₀) := QuotientGroup.continuous_mk
  let A : F₀ˣ →* TopologicalAbelianization G₀ := artin d R
  let C : TopologicalAbelianization G₀ →* Rˣ := X.χ
  have hC : Continuous C := X.continuous
  have hden : DenseRange A := (d R).finiteLaws.dense
  let U : Rˣ →* F₀ˣ := unitsInto R
  let π := parameterUnit a ha
  let H := χ.ker.map (projection _)
  have hH : IsClosed (H : Set (TopologicalAbelianization G₀)) :=
    (hc.isCompact.image hp).isClosed
  have hπ : A π ∈ H := by
    obtain ⟨g,hg,he⟩ := hv 1
    rw [map_one,mul_one] at hg
    rw [map_one] at he
    exact ⟨g,he,hg⟩
  have hs : ∀ y : TopologicalAbelianization G₀, y / A (U (X.χ y)) ∈ H := by
    intro y
    have hu : Continuous (A.comp U) := (d R).finiteLaws.symbol.units_continuous
    refine DenseRange.induction_on (p:=fun z : TopologicalAbelianization G₀ ↦ z / A (U (C z)) ∈ H)
      hden y (hH.preimage (continuous_id.div' (hu.comp hC))) ?_
    intro x
    obtain ⟨n,u,he⟩ := Local.factors ha x.val x.ne_zero
    let v := Units.map (integralCopy R).symm.toRingHom.toMonoidHom u
    have hx : x = π ^ n * U v := by
      apply Units.ext
      rw [Units.val_mul,Units.val_zpow_eq_zpow_val]
      refine he.trans ?_
      have hv : (U v).val = u.val.val :=
        congrArg Subtype.val ((integralCopy R).apply_symm_apply u.val)
      rw [hv]
      rfl
    change A x / A (U (X.χ (A x))) ∈ H
    have h1 : X.χ (A π) = 1 := X.uniformizer
    have h2 : X.χ (A (U v)) = v := X.units v
    rw [hx,map_mul,map_zpow,map_mul,map_zpow,h1,h2,one_zpow,one_mul,mul_div_cancel_right]
    exact H.zpow_mem hπ n
  apply MonoidHom.ext
  intro g
  let v := X.χ (projection _ g)
  obtain ⟨k,hk,hχ⟩ := hv v
  have hh : projection _ (g / k) ∈ H := by
    rw [_root_.map_div,hk,map_mul]
    change projection _ g / (A π * A (U v)) ∈ H
    rw [mul_comm,←div_div]
    exact H.div_mem (hs _) hπ
  obtain ⟨b,hb,hp⟩ := hh
  have hm : b⁻¹ * (g / k) ∈ (commutator G₀).topologicalClosure :=
    QuotientGroup.eq.mp hp
  have hk' : b⁻¹ * (g / k) ∈ χ.ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker χ) hc hm
  have h := χ.ker.mul_mem hb hk'
  rw [mul_inv_cancel_left,MonoidHom.mem_ker,_root_.map_div,div_eq_one] at h
  exact h.trans hχ


end BUFM.PositiveBG.ProPresentation.Division
end

end


-- DPeriodMatch
section

/-! # Recovering finite arithmetic reciprocity from the parameter change -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation.Division
open scoped Classical
universe u v
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 190000
open Primes Reduction NormSymbol IntegralBoundary LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Polynomial IntermediateField InfiniteGalois BUFM.Periods.DivisionTower
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
local notation "A₀" => AlgebraicClosure (FractionRing R)

variable {a : R} {q : ℕ}
local notation "basisAt" b:max => (algebraMap R A₀ b)

attribute [local instance] local_top

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
theorem same_character (χ : G₀ →* F₀ˣ) (hc : IsClosed (χ.ker : Set G₀))
    (g h : G₀) (he : projection _ g = projection _ h) : χ g = χ h := by
  have hm : g⁻¹ * h ∈ (commutator G₀).topologicalClosure := QuotientGroup.eq.mp he
  have hk : g⁻¹ * h ∈ χ.ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker χ) hc hm
  simpa only [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] using hk

-- Adapted from Positive.LiftingFrobeniusWithSpecifiedAbelianization.
omit [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
theorem lift_frob (A : CompleteSymbol R) {π : R} (h : Irreducible π) :
    ∃ α : LocalGroup R, ResiduePower R α (Nat.card (ResidueField R)) ∧
    projection _ α = (A.art (parameterUnit π h))⁻¹ := by
  obtain ⟨ℓ,hℓ⟩ := CharP.exists (ResidueField R)
  haveI : Fact ℓ.Prime := ⟨CharP.char_is_prime (ResidueField R) ℓ⟩
  obtain ⟨β,hβ⟩ := TameGeometry.MatrixTheorem.arithmetic_lift (A:=R) ℓ
  obtain ⟨γ,hγ,he⟩ := (A.image _).mp (A.normalized π h β hβ)
  refine ⟨β * γ⁻¹,?_,?_⟩
  · letI := integral_local R (ValRing R)
    intro x
    have hx := hγ (integralAction γ⁻¹ x)
    have hc : integralAction γ (integralAction γ⁻¹ x) = x :=
      Subtype.ext (γ.apply_symm_apply x.val)
    rw [hc,pow_one] at hx
    exact (hβ (integralAction γ⁻¹ x)).trans (congrArg (· ^ Nat.card (ResidueField R)) hx.symm)
  · rw [map_mul,map_inv,he,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]

theorem match_symbol (d : FiniteReciprocity.{u}) (ha : Irreducible a)
    (χ : G₀ →* F₀ˣ) (Y : Chain (basisAt a) q)
    (hy : ∀ g, χ g = 1 ↔ ∀ n, actOn g (Y.x n) = Y.x n)
    (hu : ∀ u : Rˣ, ∃ (Z : Chain (basisAt (a*u.val)) q) (κ : G₀ →* F₀ˣ),
      (∀ g, κ g = 1 ↔ ∀ n, actOn g (Z.x n) = Z.x n) ∧
      ∀ g : G₀, ResiduePower R g (Nat.card (ResidueField R)) →
        κ g = χ g * unitsInto R u) :
    ∃ ξ : LocalGroup R →* Rˣ, LubinAtFiniteLevels ha ξ ∧
      χ = (unitsInto R).comp ξ := by
  let F := (d R).finiteLaws
  obtain ⟨X⟩ := UnitProjection.exists_character F.symbol F.dense ha
  refine ⟨_,LubinAtFiniteLevels.from_normalized F X,
    identify d ha X χ (closed_stabilizer χ Y.x hy) ?_⟩
  intro u
  have hb : Irreducible (a*u.val) := (irreducible_mul_units u).mpr ha
  obtain ⟨Z,κ,hk,hκ⟩ := hu u
  obtain ⟨g,hg,hs⟩ := lift_artin d hb Z
  obtain ⟨β,hβ,hπ⟩ := lift_frob F.symbol hb
  have he : projection G₀ (β⁻¹) = projection _ g := by
    rw [map_inv,hg]
    change (projection (LocalGroup R) β)⁻¹ = _
    rw [hπ,inv_inv]
    rfl
  have ht := (same_character κ (closed_stabilizer κ Z.x hk) _ _ he).trans ((hk _).mpr hs)
  have hπu : parameterUnit (a*u.val) hb = parameterUnit a ha * unitsInto R u :=
    Units.ext (map_mul (algebraMap R F₀) _ _)
  refine ⟨β⁻¹,he.trans (hg.trans (congrArg _ hπu)),?_⟩
  rw [map_inv,hκ β hβ,mul_inv_rev] at ht
  rw [map_inv]
  exact (inv_mul_eq_one.mp ht).symm


end BUFM.PositiveBG.ProPresentation.Division
end

end


-- DPeriodEvaluation
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open scoped Classical
open Kummer BUFM.Periods.Weil.RationalDescent
open LocalModel LocalModel.PeriodField Polynomial
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral
open LocalModel.ScalarPeriods.FieldData
open BUFM.Periods.LogSeries
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 290000
variable {p : ℕ} [Fact p.Prime]
open BUFM.Periods.Truncated
namespace Radicals.Tilt
open IsLocalRing
attribute [local instance] Ambient.base RawField.valuation RawField.complete RawField.fractions
open Constants
namespace Division.Fontaine.LT
open BUFM.PositiveBG.Specialization.NormExtension UniformSpace
open BUFM.Periods.DivisionTower
open Fundamental BUFM.Periods
attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image

attribute [local instance] wint aint
variable {a : Inertial.O p} {f e : ℕ} {z : ℕ → Inertial.O p}

open scoped TensorProduct
variable {V : Type u} [CommRing V] [Algebra ℤ_[p] V] {ι : Type v} [Fintype ι] {π : V}

variable {j : V →+* Inertial.O p} {n : ℕ} {v₀ : Witt p ⊗[ℤ_[p]] V}
    {y : Acris p ⊗[ℤ_[p]] V}

theorem read_iter (f n : ℕ) (w : Witt p) :
    (Ext.equiv V (frobW p ^ f)).symm^[n] (Ext.left ℤ_[p] (Witt p) V w) =
      Ext.left ℤ_[p] (Witt p) V ((frobW p ^ f).symm^[n] w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    apply (Ext.equiv V (frobW p ^ f)).injective
    rw [RingEquiv.apply_symm_apply]
    change _ = Ext.op V (frobW p ^ f).toAlgHom (Ext.left ℤ_[p] (Witt p) V _)
    rw [Ext.op_left]
    exact congrArg (Ext.left ℤ_[p] (Witt p) V) ((frobW p ^ f).apply_symm_apply _).symm

theorem Digit.evaluation (t : Digit a f e z) (hf : 0 < f)
    (hz : z 0 = 0) (h : ∀ n, step a (p^f) (z (n+1)) = z n)
    (h₁ : a ∣ (p:Inertial.O p)) (h₂ : (p:Inertial.O p) ∣ a^e)
    (hj : j π = a) (ha : a ≠ 0)
    (hv : Ext.right ℤ_[p] (Witt p) V π ∣ v₀ - Ext.left ℤ_[p] (Witt p) V (repOf t.r))
    (he : Ext.equiv V (frobW p ^ f) v₀ = step (Ext.right ℤ_[p] (Witt p) V π) (p^f) v₀)
    (hy : Associated (Ext.op V (input p) ((Ext.equiv V (frobW p ^ f))^[n] v₀))
        ((Ext.right ℤ_[p] (Acris p) V π)^2*y))
    (J : Acris p ⊗[ℤ_[p]] V →+* (standardCp p).C)
    (hW : ∀ w : Witt p, J (Ext.left ℤ_[p] (Acris p) V (input p w)) = theta p w)
    (hV : ∀ x : V, J (Ext.right ℤ_[p] (Acris p) V x) = emb (standardCp p) (j x).val) :
    J y = 0 := by
  have hJ : ∀ x, J (Ext.op V (input p) x) ∈ disk p := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add,map_add]; exact add_mem hx hy
    | tmul w x =>
      have hm : w ⊗ₜ[ℤ_[p]] x = Ext.left ℤ_[p] (Witt p) V w * Ext.right ℤ_[p] (Witt p) V x := by
        change _ = (w ⊗ₜ[ℤ_[p]] (1:V)) * ((1:Witt p) ⊗ₜ[ℤ_[p]] x)
        rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
      rw [hm,map_mul,map_mul,Ext.op_left,Ext.op_right,hW,hV]
      exact mul_mem (th p w).property (alg p (j x)).property
  let K : Witt p ⊗[ℤ_[p]] V →+* disk p :=
    (J.comp (Ext.op V (input p))).codRestrict _ hJ
  have hK : K (Ext.right ℤ_[p] (Witt p) V π) = alg p a := by
    apply Subtype.ext
    change J (Ext.op V (input p) _) = emb (standardCp p) a.val
    rw [Ext.op_right,hV,hj]
  have hk : K v₀ = 0 := by
    refine t.annihilate hf h₁ h₂ ?_ (Ext.equiv V (frobW p ^ f))
      (Ext.op_right (frobW p ^ f).toAlgHom π) K hK ?_ hv he
    · intro m
      simpa only [zero_add,hz] using BUFM.Periods.DivisionTower.back h m 0
    · intro m
      rw [read_iter]
      apply Subtype.ext
      change J (Ext.op V (input p) _) = theta p _
      rw [Ext.op_left,hW]
  have hv₀ : J (Ext.op V (input p) ((Ext.equiv V (frobW p ^ f))^[n] v₀)) = 0 := by
    have hw : K ((Ext.equiv V (frobW p ^ f))^[n] v₀) = 0 := by
      have hi : (Ext.equiv V (frobW p ^ f))^[n] v₀ =
          (step (Ext.right ℤ_[p] (Witt p) V π) (p^f))^[n] v₀ :=
        iterate_phi (Ext.equiv V (frobW p ^ f)).toRingHom
          (Ext.op_right (frobW p ^ f).toAlgHom π) he n
      rw [hi,step.iterate_map,hk]
      exact Function.iterate_fixed (by
        rw [step,mul_zero,zero_add,zero_pow (pow_pos (Fact.out : p.Prime).pos f).ne']) n
    exact congrArg Subtype.val hw
  have hp : emb (standardCp p) a.val ≠ 0 :=
    (map_ne_zero_iff _ (emb (standardCp p)).injective).mpr (fun h ↦ ha (Subtype.ext h))
  obtain ⟨u,hu⟩ := hy
  have hm := congrArg J hu
  rw [map_mul,hv₀,zero_mul,map_mul,map_pow,hV,hj] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ hp)



end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- RedKEncode
section

/-! # Injecting constant second classes into the Brauer group -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

namespace Root
variable (Z : Root n K) {z : GK K → GK K → ZMod n}

def encode (hz : Cocy z) : ZTwo (Sc K) where
  val g k := Z.coeff (z g k)
  property := by
    refine ⟨hz.1.comp Z.coeff,?_⟩
    intro g h k
    simp only [d₂,Z.fixed,←map_sub,←map_add]
    rw [show z h k - z (g*h) k + z g (h*k) - z g h = 0 by
      rw [show z (g*h) k = z h k + z g (h*k) - z g h from eq_sub_of_add_eq' (hz.2 g h k)]
      abel,map_zero]

def symbol (hz : Cocy z) := qTwo (Sc K) (Z.encode hz)

theorem symbol_zero (hz : Cocy z) (hp : Primitive z) : Z.symbol hz = 0 := by
  obtain ⟨b,hb,he⟩ := hp
  apply (zero_iff _).mpr
  refine ⟨Z.coeff ∘ b,hb.comp Z.coeff,?_⟩
  funext g h
  change Z.coeff (z g h) = _
  rw [he,map_sub,map_add,d₁,Function.comp_apply,Function.comp_apply,Function.comp_apply,Z.fixed]

theorem symbol_killed (hz : Cocy z) : n • Z.symbol hz = 0 := by
  unfold symbol
  rw [←map_nsmul]
  suffices he : n • Z.encode hz = 0 by rw [he,map_zero]
  apply Subtype.ext
  funext g h
  rw [AddSubgroup.coe_nsmul,Pi.smul_apply,Pi.smul_apply]
  exact Z.kill (z g h)

theorem zero_symbol [CharZero K] (hz : Cocy z) (he : Z.symbol hz = 0) : Primitive z := by
  obtain ⟨b,hb,hz'⟩ := (zero_iff _).mp he
  have h (g k : GK K) : Z.coeff (z g k) = d₁ (Sc K) b g k := congrFun (congrFun hz' g) k
  have hb' : Z₁ (Sc K) (fun g ↦ n • b g) := by
    refine ⟨hb.comp (n • ·),?_⟩
    intro g k
    simp only [d₁,map_nsmul,←nsmul_add,←nsmul_sub]
    change n • d₁ (Sc K) b g k = 0
    rw [←h,Z.kill]
  obtain ⟨a,ha⟩ := hilbert hb'
  obtain ⟨d,hd⟩ := sc_divisible n a
  have ht (g) : n • (b g - d₀ (Sc K) d g) = 0 := by
    rw [nsmul_sub,d₀,nsmul_sub,←map_nsmul,hd,sub_eq_zero]
    exact congrFun ha g
  obtain ⟨c,hc,ec⟩ := Z.decode (hb.sub (delta_lc d)) ht
  refine ⟨c,hc,fun g k ↦ Z.injective ?_⟩
  rw [h,map_sub,map_add]
  have eg (g) : Z.coeff (c g) = b g - d₀ (Sc K) d g := ec g
  have hv := d₁_d₀ (Sc K) d g k
  have hf := Z.fixed g (c k)
  rw [eg,map_sub] at hf
  rw [eg,eg,eg,←hf,d₁]
  rw [d₁,sub_eq_zero] at hv
  rw [←hv]
  abel
end Root

end BUFM.PositiveBG.ProPresentation
end

end


-- RedKAlgebra
section

/-! # Cups in the prime-field and the scalar second group -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

namespace Cocy
omit [NeZero n]
variable {G : Type u} [Group G] [TopologicalSpace G] {f g : G → G → ZMod n}

theorem cup (a b : Ch n G) : Cocy (fun x y ↦ a.val x * b.val y) := by
  refine ⟨((Ch.lc a).comp_continuous continuous_fst).mul
    ((Ch.lc b).comp_continuous continuous_snd),?_⟩
  intro x y z
  simp only [Ch.mul]
  ring

theorem sub (hf : Cocy f) (hg : Cocy g) : Cocy (fun x y ↦ f x y - g x y) := by
  refine ⟨hf.1.sub hg.1,?_⟩
  intro x y z
  rw [sub_add_sub_comm,hf.2,hg.2,add_sub_add_comm]

theorem add (hf : Cocy f) (hg : Cocy g) : Cocy (fun x y ↦ f x y + g x y) := by
  refine ⟨hf.1.add hg.1,?_⟩
  intro x y z
  rw [add_add_add_comm,hf.2,hg.2,add_add_add_comm]

theorem mul (hf : Cocy f) (c : ZMod n) : Cocy (fun x y ↦ c * f x y) := by
  refine ⟨hf.1.comp (c * ·),?_⟩
  intro x y z
  rw [←mul_add,hf.2,mul_add]
end Cocy

namespace Root
variable (Z : Root n K) {f g : GK K → GK K → ZMod n}

theorem symbol_sub (hf : Cocy f) (hg : Cocy g) :
    Z.symbol (hf.sub hg) = Z.symbol hf - Z.symbol hg := by
  unfold symbol
  rw [←map_sub]
  apply congrArg
  exact Subtype.ext (funext fun x ↦ funext fun y ↦ map_sub Z.coeff (f x y) (g x y))

theorem symbol_add (hf : Cocy f) (hg : Cocy g) :
    Z.symbol (hf.add hg) = Z.symbol hf + Z.symbol hg := by
  unfold symbol
  rw [←map_add]
  apply congrArg
  exact Subtype.ext (funext fun x ↦ funext fun y ↦ map_add Z.coeff (f x y) (g x y))

theorem symbol_mul (hf : Cocy f) (c : ZMod n) :
    Z.symbol (hf.mul c) = c.val • Z.symbol hf := by
  unfold symbol
  rw [←map_nsmul]
  apply congrArg
  apply Subtype.ext
  funext x y
  rw [AddSubgroup.coe_nsmul,Pi.smul_apply,Pi.smul_apply]
  exact Z.smul c (f x y)
end Root

end BUFM.PositiveBG.ProPresentation
end

end


-- RedKIndex
section


/-! # Reducing the Brauer invariant on a finite torsion subgroup -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

open Primes.Catalogue.CompactSecond.FiniteRing
namespace Root
variable (Z : Root n K) (φ : Br K →+ CompactSupport.Circle)
    {f g : GK K → GK K → ZMod n}

theorem index_exists (hf : Cocy f) : ∃ c, fraction n c = φ (Z.symbol hf) := by
  have hz : n • φ (Z.symbol hf) = 0 := by rw [←map_nsmul,Z.symbol_killed,map_zero]
  obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (CompactSupport.cyclic_range (NeZero.pos n) hz)
  exact ⟨m,(integer_fraction _ m).trans hm⟩

def index (hf : Cocy f) := (Z.index_exists φ hf).choose
theorem index_spec (hf : Cocy f) : fraction n (Z.index φ hf) = φ (Z.symbol hf) :=
  (Z.index_exists φ hf).choose_spec

theorem index_sub (hf : Cocy f) (hg : Cocy g) :
    Z.index φ (hf.sub hg) = Z.index φ hf - Z.index φ hg := by
  apply fraction_injective n
  rw [Z.index_spec,map_sub,Z.index_spec,Z.index_spec,Z.symbol_sub,map_sub]

theorem index_add (hf : Cocy f) (hg : Cocy g) :
    Z.index φ (hf.add hg) = Z.index φ hf + Z.index φ hg := by
  apply fraction_injective n
  rw [Z.index_spec,map_add,Z.index_spec,Z.index_spec,Z.symbol_add,map_add]

theorem index_mul (hf : Cocy f) (c : ZMod n) :
    Z.index φ (hf.mul c) = c * Z.index φ hf := by
  apply fraction_injective n
  rw [Z.index_spec,Z.symbol_mul,map_nsmul,←Z.index_spec,←map_nsmul,nsmul_eq_mul,
    ZMod.natCast_zmod_val]

theorem index_of_primitive (hf : Cocy f) (hp : Primitive f) : Z.index φ hf = 0 := by
  apply fraction_injective n
  rw [Z.index_spec,Z.symbol_zero hf hp,map_zero,map_zero]

theorem primitive_of_index [CharZero K] (hi : Function.Injective φ)
    (hf : Cocy f) (h : Z.index φ hf = 0) : Primitive f := by
  apply Z.zero_symbol hf
  apply hi
  rw [←Z.index_spec,h,map_zero,map_zero]
end Root

end BUFM.PositiveBG.ProPresentation
end

end
