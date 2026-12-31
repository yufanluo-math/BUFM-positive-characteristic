import RedTSecant
import CoreBatch10593
import CoreBatch10626
import CoreBatch10613
import CoreBatch10300
import CoreBatch10342
import CoreBatch10333
import CoreBatch10339
import CoreBatch10561
import Mathlib.Algebra.Field.ZMod
import BUFM.JetCompletion
import BUFM.CommonDomain


-- RedTSimple
section



/-! # Persistence of a simple root in an arbitrary continuous polynomial family -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Filter Topology Polynomial
open scoped Polynomial
namespace Newton

variable {P : Type z} [TopologicalSpace P] {R : Type v} [CommRing R]
    {F : Type u} [NontriviallyNormedField F]

variable (f : R[X]) {s : P → (R →+* F)} (hs : ∀ r, Continuous fun p ↦ s p r)
    {x y : P → F} (hx : Continuous x) (hy : Continuous y)

variable [CompleteSpace F]

include hs in
theorem simple {p : P} {b : F} (hz : f.eval₂ (s p) b = 0)
    (hd : f.derivative.eval₂ (s p) b ≠ 0) {U : P × F → Prop}
    (h : ∀ᶠ z in 𝓝 (p,b), U z) :
    ∀ᶠ a in 𝓝 p, ∃ y, f.eval₂ (s a) y = 0 ∧ U (a,y) := by
  let G : P × F → F := fun z ↦ f.eval₂ (s z.1) z.2
  let u := (f.derivative.eval₂ (s p) b)⁻¹
  let T : P × F → F := fun z ↦ z.2 - u * G z
  have c (r : R) : Continuous (fun z : P × F ↦ s z.1 r) := (hs r).comp continuous_fst
  have cg : Continuous G := eval_cont f (s:=fun z : P × F ↦ s z.1) c continuous_snd
  have ct : Continuous T := continuous_snd.sub (continuous_const.mul cg)
  have et : T (p,b) = b := by simp [T,G,hz]
  obtain ⟨a,ca,ha⟩ := secant f (s:=fun z : P × F ↦ s z.1) c ct continuous_snd
  have zero : 1 - u * a (p,b) = 0 := by
    rw [(ha (p,b)).2 et]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ hd).symm
  have ce : Continuous fun z ↦ ‖1 - u * a z‖ :=
    (continuous_const.sub (continuous_const.mul ca)).norm
  have small : ∀ᶠ z in 𝓝 (p,b), ‖1 - u * a z‖ < (1/2:ℝ) :=
    (ce.tendsto _).eventually (gt_mem_nhds (by rw [zero,norm_zero]; norm_num))
  refine shrink (U:=U) cg hz (u:=u) (inv_ne_zero hd) ?_
  filter_upwards [h,small] with z hz' hs'
  refine ⟨hz',?_⟩
  have e : G (z.1,T z) - G z = (T z - z.2) * a z := (ha z).1
  have e' : G (z.1,T z) = (1 - u * a z) * G z := by
    rw [sub_eq_iff_eq_add.mp e]
    unfold T
    ring
  change ‖G (z.1,T z)‖ ≤ _
  rw [e',norm_mul]
  exact mul_le_mul_of_nonneg_right hs'.le (norm_nonneg _)

end Newton

end BUFM.PositiveBG.Specialization.Approx
end

end


-- SGLine
section






/-! # Recovery of every matching model from the same Dwork systems -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM
open Completions SinglePlace Requirements
variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)
open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
set_option synthInstance.maxHeartbeats 800000
open AuxiliaryPrime Dwork.Binary
variable (A₀ : Spectra.{u}) {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r} {ζ₀ : N}
    {Λ : CoefficientTheory.{u}} {ℓ : ℕ} [Fact ℓ.Prime] {k₁ : Type u} [Field k₁]
variable [Finite k₁] {U₁ : GK F →* GL (Rows (D.JAny × Fin n) O) k₁}
set_option maxHeartbeats 6500000

variable {Z₀ : Parameters.{u}}

include a in
theorem signed_geometry_of_line (h : ParameterLaws Z₀ Λ A₀) (hc : Z₀.characters)
    (hp : p = 2) (ch : Primes.Chebotarev N)
    (hx : RealLift ψ x) (he : W₀.emb x = c)
    (w : DworkLine Λ Z₀ Q a.degree ζ₀ e₀ (ResidueField k) ℓ k₁) :
    a.SignedFibre Λ A₀ hx he e₀ ζ₀ f ℓ U₁ := by
  cases w with
  | systems pr cont T ht X₀ X₁ h₀ h₁ J₀ u v hs =>
    obtain ⟨Z,hZ,hJ⟩ := origin_pair ch (quadraticSign_ker Q a.degree) h₀ h₁ u v J₀
    refine .family pr cont X₀ X₁ Z ?_
    intro b₀ hb E C
    exact signed_curve_sections Y h hc hp a.nonreal ht (η := a.source hx he)
      Z hZ (by rw [hJ]; exact hs) C

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- SGSystems
section





/-! # The dyadic families from cohomology and the arithmetic parameter laws -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

def SignedSystems (Λ : CoefficientTheory.{u}) (A₀ : Spectra.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1},
        SignedFamilies Λ A₀ Y


theorem signed_from_systems (E : Arithmetic.{u}) (A₀ : Spectra.{u}) (Λ : CoefficientTheory.{u})
    (B : Parameters.{u}) (h : ParameterLaws B Λ A₀) (hc : B.characters) (g : DworkSystems Λ B) :
    SignedSystems Λ A₀ := by
  intro p n _ hp _ F _ _ _ _ φ c _ U _ V P Z _ _ Y
  intro L N _ _ _ _ _ _ _ _ _ I Q W a x ψ hx he D e ζ hζ s _ _ _ _ k _ _ _ _ f hk
  obtain ⟨b,hb⟩ := g Q a.real a.nonreal a.degree D ζ hζ e hk
  refine ⟨b,?_⟩
  intro ℓ _ hl hn hd T _ _
  have hL : Nat.card (ULift.{u} (ZMod ℓ)) = ℓ := (Nat.card_ulift _).trans (Nat.card_zmod ℓ)
  exact signed_geometry_of_line a A₀ h hc hp (E.fields.split N) hx he (hb ℓ hl hn hd hL)

end BUFM.PositiveBG

end
end


-- HZKernel
section


/-! # A single residual coordinate detects primitive eigenvectors -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}

namespace Setup
variable (d : Setup p W A)


variable [IsDomain A] [CharZero A] [Fact p.Prime]
variable {η : W →+* R} (D : Digits p d.q d.σ η)
  [Nontrivial R] [CharP R p]
variable (hφ : ∀ a, d.φ a ∈ d.T j)

include hφ in
theorem bounded {x : A} (hx : x ∈ d.L j) :
    ∃ y ∈ d.T j, d.φ x = (p:A)^weight p j*y := by
  obtain ⟨g,a,rfl⟩ := hx
  exact ⟨_,add_mem (d.divided_mem j g) (mul_mem (natCast_mem _ _) (d.tail_term hφ a)),
    d.linear j g a⟩

theorem nz : (p:A)^weight p j ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

include hφ D
theorem kernel_coeff (hj : 0 < j) (hd : p ∣ j) {g : ℕ → W} {a : A}
    (he : d.φ (d.total j g+d.u^(j+1)*a) =
        (p:A)^weight p j*(d.total j g+d.u^(j+1)*a)) :
    (∃ z : ℕ, η (g j) = z) ∧
      (η (g j) = 0 → d.total j g+d.u^(j+1)*a ∈ scaled (d.L j) p) := by
  rw [d.linear] at he
  have heq := mul_left_cancel₀ (nz (p := p) (A := A) (j := j)) he
  have hmod : d.eval (d.model j g) + d.u^(j+1)*(-a) ∈ d.M j := by
    have hh := sub_mem (neg_mem (d.model_mod hj g)) (times (d.tail_term hφ a))
    rw [show d.u^(j+1)*(-a) = d.total j g - (d.divided j g+p*d.lastDiv j a) by
      rw [heq];ring]
    convert hh using 1
    ring
  obtain ⟨t,ht,eq⟩ := hmod
  have h := d.eval_zero D ht eq
  obtain ⟨hs,hv⟩ := d.coefficients D hj hd h
  refine ⟨hs,fun hz ↦ ?_⟩
  have h0 := hv hz
  apply add_mem h0
  obtain ⟨b,hb,hb'⟩ := h0
  obtain ⟨y,hy,hfy⟩ := d.bounded hφ hb
  have hf : d.divided j g = p*y := by
    apply mul_left_cancel₀ (nz (p := p) (A := A) (j := j))
    rw [← d.divide,hb',map_mul,map_natCast,hfy];ring
  have hh := add_mem (times hy) (times (d.tail_term hφ a))
  rw [← hf,heq] at hh
  have h₁ : d.total j g ∈ d.M j := ⟨b,d.sub _ hb,hb'⟩
  have h₂ := sub_mem hh h₁
  rw [add_sub_cancel_left] at h₂
  obtain ⟨c,hc,hc'⟩ := h₂
  obtain ⟨z,rfl⟩ := d.tail_p D hc hc'
  exact ⟨_,d.tail_mem j z,by ring⟩

end Setup


end BUFM.Periods.FiniteFiltration
end

end


-- HZReduce
section



/-! # Reduction by a primitive eigenvector -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}

namespace Setup
variable (d : Setup p W A)


variable [Fact p.Prime]

theorem nat_ratio [CharP R p] {b c : R} (hb : ∃ z : ℕ, b = z)
    (hc : ∃ z : ℕ, c = z) (h : c ≠ 0) : ∃ z : ℕ, b = z*c := by
  obtain ⟨m,rfl⟩ := hb
  obtain ⟨l,rfl⟩ := hc
  let ι := ZMod.castHom (n:=p) (m:=p) (dvd_refl _) R
  have hn : (l : ZMod p) ≠ 0 := fun he ↦ h (by simpa using congrArg ι he)
  let u := (m:ZMod p) / (l:ZMod p)
  refine ⟨u.val,?_⟩
  have hh : (m:ZMod p) = u.val * (l:ZMod p) := by
    rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hn]
  simpa using congrArg ι hh

theorem total_sub (f g : ℕ → W) (m : ℕ) :
    d.total j (fun i ↦ f i - m*g i) = d.total j f - m*d.total j g := by
  simp only [total,map_sub,map_mul,map_natCast,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]

variable [IsDomain A] [CharZero A]
variable {η : W →+* R} (D : Digits p d.q d.σ η)
  [Nontrivial R] [CharP R p]
variable (hφ : ∀ a, d.φ a ∈ d.T j)

include hφ D
theorem by_primitive (hj : 0 < j) (hd : p ∣ j)
    {k y : A} (hk : k ∈ d.L j) (he : d.φ k = (p:A)^weight p j*k)
    (hp : k ∉ scaled (d.L j) p)
    (hy : y ∈ d.L j) (hf : d.φ y = (p:A)^weight p j*y) :
    ∃ m : ℕ, ∃ z ∈ d.L j, d.φ z = (p:A)^weight p j*z ∧ y = m*k+p*z := by
  obtain ⟨g,a,rfl⟩ := hk
  obtain ⟨f,b,rfl⟩ := hy
  obtain ⟨hs,h0⟩ := d.kernel_coeff D hφ hj hd he
  obtain ⟨m,hm⟩ := nat_ratio (p:=p) (d.kernel_coeff D hφ hj hd hf).1 hs (fun h ↦ hp (h0 h))
  let Y := d.total j f + d.u^(j+1)*b
  let K := d.total j g + d.u^(j+1)*a
  have hh : d.φ (Y-m*K) = (p:A)^weight p j*(Y-m*K) := by
    rw [map_sub,map_mul,map_natCast,hf,he]
    unfold Y K
    ring
  have H : Y - m*K ∈ scaled (d.L j) p := by
    have heq : Y - m*K = d.total j (fun i ↦ f i - m*g i)+d.u^(j+1)*(b-m*a) := by
      rw [total_sub];unfold Y K;ring
    rw [heq] at hh ⊢
    apply (d.kernel_coeff D hφ hj hd hh).2
    rw [map_sub,map_mul,map_natCast,hm,sub_self]
  obtain ⟨z,hz,e⟩ := H
  refine ⟨m,z,hz,?_,?_⟩
  · rw [e,map_mul,map_natCast] at hh
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p:A) ≠ 0)
      (hh.trans (by ring))
  exact sub_eq_iff_eq_add'.mp e

end Setup


end BUFM.Periods.FiniteFiltration
end

end


-- HZLift
section



/-! # Integral surjectivity by successive approximation -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}

open SeriesRing

namespace Setup
variable (d : Setup p W A)


variable [IsDomain A] [CharZero A] [Fact p.Prime]
variable {η : W →+* R} (D : Digits p d.q d.σ η)
  [Nontrivial R] [CharP R p]
variable (hφ : ∀ a, d.φ a ∈ d.T j)
variable (sep : Separated p A)
include hφ D sep

theorem solve (hj : 0 < j) (hd : p ∣ j) (hW : Tails p W) (hA : Tails p A)
    {z : A} (hz : z ∈ d.T j) :
    ∃ y ∈ d.L j, d.φ y = (p:A)^weight p j * (y + z) := by
  have step (b : d.T j) : ∃ (y : A) (c : d.T j), y ∈ d.L j ∧
      d.φ y = (p:A)^weight p j*(y + b.val - p*c.val) := by
    obtain ⟨y,hy,c,hc,he⟩ := d.solve_mod D hφ hj hd b.property
    exact ⟨y,⟨c,hc⟩,hy,he⟩
  choose y f hy he using step
  let b : ℕ → d.T j := Nat.rec ⟨z,hz⟩ (fun _ t ↦ f t)
  have heq (k : ℕ) : d.φ (y (b k)) =
      (p:A)^weight p j * (y (b k) + (b k).val - p*(b (k+1)).val) := he (b k)
  obtain ⟨l,hl,hs⟩ := d.lattice_tails hW hA j (fun k ↦ y (b k)) (fun _ ↦ hy _)
  refine ⟨l 0,hl 0,sub_eq_zero.mp ?_⟩
  apply converges_zero sep (fun k ↦ d.φ (l k) - (p:A)^weight p j * (l k+(b k).val))
  intro k
  rw [hs k,map_add,map_mul,map_natCast,heq k]
  ring

end Setup


end BUFM.Periods.FiniteFiltration
end

end


-- HZPrimitive
section


/-! # The integral eigenspace is generated by any primitive eigenvector -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}

open SeriesRing

namespace Setup
variable (d : Setup p W A)


variable [IsDomain A] [CharZero A] [Fact p.Prime]

theorem primitive (sep : Separated p A)
    {x : A} (hx : x ∈ d.L j) (he : d.φ x = (p:A)^weight p j*x) (hn : x ≠ 0) :
    ∃ k ∈ d.L j, d.φ k = (p:A)^weight p j*k ∧ k ∉ scaled (d.L j) p ∧
      ∃ n : ℕ, x = (p:A)^n*k := by
  have hu : ∃ n : ℕ, ¬(p:A)^n ∣ x := by
    by_contra! h
    exact hn (sep x h)
  obtain ⟨n,h⟩ := hu
  clear hn
  induction n generalizing x with
  | zero => simp at h
  | succ n ih =>
    by_cases hp : x ∈ scaled (d.L j) p
    · obtain ⟨b,hb,rfl⟩ := hp
      rw [map_mul,map_natCast,← mul_assoc,mul_comm ((p:A)^_),mul_assoc] at he
      have he' := mul_left_cancel₀ ((Nat.cast_ne_zero.mpr
        (Fact.out : p.Prime).ne_zero) : (p:A) ≠ 0) he
      have hh : ¬(p:A)^n ∣ b := fun h' ↦ h (by rw [pow_succ'];exact mul_dvd_mul_left _ h')
      obtain ⟨k,hk,heq,hn,m,rfl⟩ := ih hb he' hh
      exact ⟨k,hk,heq,hn,m+1,by rw [pow_succ',mul_assoc]⟩
    exact ⟨x,hx,he,hp,0,by simp⟩

variable {η : W →+* R} (D : Digits p d.q d.σ η)
  [Nontrivial R] [CharP R p]
variable (hφ : ∀ a, d.φ a ∈ d.T j)
variable (sep : Separated p A)
include hφ D sep

theorem dependent (hj : 0 < j) (hd : p ∣ j) {S : Type*} [CommRing S] (s : S →+* A)
    (hS : Tails p S)
    {k y : A} (hk : k ∈ d.L j) (he : d.φ k = (p:A)^weight p j*k)
    (hp : k ∉ scaled (d.L j) p)
    (hy : y ∈ d.L j) (hf : d.φ y = (p:A)^weight p j*y) :
    ∃ a, y = s a * k := by
  let M := {x : A // x ∈ d.L j ∧ d.φ x = (p:A)^weight p j*x}
  have step (b : M) : ∃ (m : ℕ) (z : M), b.val = m*k+p*z.val := by
    obtain ⟨m,z,hz,hz',eq⟩ := d.by_primitive D hφ hj hd hk he hp
      b.property.1 b.property.2
    exact ⟨m,⟨z,hz,hz'⟩,eq⟩
  choose m f hm using step
  let x : ℕ → M := Nat.rec ⟨y,hy,hf⟩ (fun _ z ↦ f z)
  have hx (i : ℕ) : (x i).val = (m (x i):A)*k + p*(x (i+1)).val := hm (x i)
  obtain ⟨a,ha⟩ := hS (fun i ↦ m (x i))
  refine ⟨a 0,sub_eq_zero.mp ?_⟩
  apply converges_zero sep (fun n ↦ (x n).val - s (a n)*k)
  intro n
  rw [hx n,ha n,map_add,map_mul,map_natCast,map_natCast]
  ring

end Setup


end BUFM.Periods.FiniteFiltration
end

end


-- RedGIntegral
section


/-! # Geometric integrality over a characteristic-zero coefficient DVR -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

theorem integral [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    [IsLocalRing R] [IsLocalRing K] [IsDomain R] [IsDomain K] [Algebra O R] [Algebra O K]
    (sr : SameResidue (algebraMap O R)) (sk : SameResidue (algebraMap O K))
    (fr : Module.Flat O R) (fk : Module.Flat O K) (hr : AllExtensions O R) (hk : AllExtensions O K) :
    Module.Flat O (Completed O R K) ∧ AllExtensions O (Completed O R K) := by
  apply mixed_integral sr sk _ fr hr hk
  obtain ⟨nk,ck,lk,_,bk⟩ := sk
  haveI : Finite (ResidueField K) := Finite.of_surjective _ bk
  exact dvr_approximation fk

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGSeriesOverDVR
section

/-! # A finite map from a power series ring with the specified coefficient map -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

open Geometry.Parameters Geometry.Parameters.Punctured Series MvPowerSeries
open Geometry.FiniteResidueNormalization IsDiscreteValuationRing
variable [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    [IsDomain K] [IsLocalRing K] [IsNoetherianRing K] [Finite (ResidueField K)]
    [IsAdicComplete (maximalIdeal K) K] [Algebra O K]

theorem series_over_dvr {σ : Type u} [Fintype σ] (e : Fin n ≃ σ)
    (fk : Module.Flat O K) (hd : ringKrullDim K = ↑(n+1)) :
    ∃ (g : MvPowerSeries σ O →+* K), (∀ x, g (C σ O x) = algebraMap O K x) ∧
      Function.Injective g ∧ g.Finite := by
  let f := algebraMap O K
  obtain ⟨t,ht⟩ := exists_irreducible O
  have hv : maximalIdeal O = equations (fun _ : Fin 1 ↦ t) := by
    rw [equations,Set.range_const]
    exact (irreducible_iff_uniformizer t).mp ht
  have hl : Lower (Ideal.map f (maximalIdeal O)) 1 := by
    intro P _ hP _
    rw [Nat.cast_one]
    apply positive_height (show f t ≠ 0 from (map_ne_zero_iff f (injective_of_flat fk)).mpr ht.ne_zero)
    exact hP (Ideal.mem_map_of_mem f (by
      rw [hv,equations,Set.range_const]
      exact Ideal.subset_span (Set.mem_singleton _)))
  rw [Nat.add_comm] at hd
  obtain ⟨z,hz,hcut⟩ := cut (k:=n) hd hl le_rfl
  let S := MvPowerSeries σ O
  obtain ⟨g,hg,hx⟩ := Series.at_complete (maximalIdeal K) f (z ∘ e.symm)
    (fun i ↦ equations_le.mp hz _)
  haveI := Filtration.series_complete (A:=O) (σ:=σ)
  haveI := Filtration.series_noetherian (A:=O) (σ:=σ)
  haveI := Polar.residue_series (τ:=σ) (Λ:=O)
  haveI := toward_finite g
  have h₁ : Ideal.map f (maximalIdeal O) ≤ Ideal.map g (maximalIdeal S) := by
    rw [show f = g.comp (C σ O) from (RingHom.ext hg).symm,← Ideal.map_map]
    apply Ideal.map_mono
    apply Ideal.map_le_iff_le_comap.mpr
    exact (Variables.closed_ideal (σ:=σ) (A:=O)).symm.le
  have h₂ : equations z ≤ Ideal.map g (maximalIdeal S) := by
    apply equations_le.mpr
    intro i
    simpa only [hx,Function.comp_apply,Equiv.symm_apply_apply] using
      Ideal.mem_map_of_mem g (variable_mem (L:=O) (e i))
  have hfin : g.Finite := by
    apply Series.finite_radical
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro P hp
    haveI := hp.2
    exact (hcut P ((sup_le h₁ h₂).trans hp.1)).symm.le
  haveI : IsDomain S := NoZeroDivisors.to_isDomain _
  exact ⟨g,hg,injective_of_dimension hd (series_bound hv e) g hfin,hfin⟩

end BUFM.TameGeometry.TensorCompletion.Direct
end


end


-- RedGPowerPresentation
section


/-! # Adjoining formal variables before extending one factor -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

open Series MvPowerSeries
variable {σ : Type u} {r : O →+* R} {k : O →+* K} {g : MvPowerSeries σ O →+* K}
    {j : MvPowerSeries σ R →+* B} {i : K →+* B} {a : R →+* A} {b : K →+* A} {w : A →+* B}

structure Presentation (r : O →+* R) (k : O →+* K) (g : MvPowerSeries σ O →+* K)
    (j : MvPowerSeries σ R →+* B) (i : K →+* B) (a : R →+* A) (b : K →+* A)
    (w : A →+* B) : Prop where
  poly : Pushout (MvPowerSeries.map σ r) g j i
  tens : Pushout r k a b
  coeff : ∀ x, g (C σ O x) = k x
  left : ∀ x, w (a x) = j (C σ R x)
  right : ∀ x, w (b x) = i x

theorem presentation_exists (h : Pushout (MvPowerSeries.map σ r) g j i)
    (h' : Pushout r k a b) (hc : ∀ x, g (C σ O x) = k x) :
    ∃ w : A →+* B, Presentation r k g j i a b w := by
  have he (x) : j (C σ R (r x)) = i (k x) := by
    rw [← map_C, h.comm, hc]
  obtain ⟨w,⟨hw,hw'⟩,_⟩ := h'.univ (j.comp (C σ R)) i he
  exact ⟨w,h,h',hc,hw,hw'⟩

theorem Presentation.variable (H : Presentation r k g j i a b w) (s : σ) :
    j (X s) = w (b (g (X s))) := by
  rw [H.right,← H.poly.comm,map_X]

theorem variable_small [IsLocalRing O] [IsLocalRing K] [IsLocalHom g] (s : σ) :
    g (X s) ∈ maximalIdeal K := map_nonunit _ _ (variable_mem _)

theorem in_image [IsLocalRing R] [IsLocalRing K] {x : K}
    (hx : x ∈ maximalIdeal K) : b x ∈ center a b :=
  (show (maximalIdeal K).map b ≤ center a b from le_sup_right) (Ideal.mem_map_of_mem _ hx)

theorem compare_nil {f h : MvPowerSeries σ O →+* D} [Fintype σ]
    {J : Ideal D} (hn : J^n = ⊥) (hc : ∀ x, f (C σ O x) = h (C σ O x))
    (hx : ∀ s, f (X s) = h (X s)) (hm : ∀ s, h (X s) ∈ J) : f = h := by
  apply RingHom.ext
  intro x
  have he := compare_hom f h hc hx hm n x
  rwa [hn, Ideal.mem_bot,sub_eq_zero] at he

end BUFM.TameGeometry.TensorCompletion.Direct
end


end


-- RedGPresentationLevel
section

/-! # Finite-order extensions to the algebraic pushout -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

open Series MvPowerSeries
variable {σ : Type u} {r : O →+* R} {k : O →+* K} {g : MvPowerSeries σ O →+* K}
    {j : MvPowerSeries σ R →+* B} {i : K →+* B} {a : R →+* A} {b : K →+* A} {w : A →+* B}

variable [Fintype σ] [IsLocalRing O] [IsLocalRing R] [IsLocalRing K] [IsLocalHom g]
    (H : Presentation r k g j i a b w)
include H

theorem Presentation.level (n : ℕ) :
    ∃ q : B →+* A ⧸ (center a b)^n, q.comp w = Ideal.Quotient.mk _ := by
  let J := center a b
  let p := Ideal.Quotient.mk (J^n)
  let z : σ → A ⧸ J^n := fun s ↦ p (b (g (X s)))
  have hz (s) : IsNilpotent (z s) := by
    refine ⟨n,?_⟩
    unfold z
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_mem_pow (in_image (variable_small _)) _)
  obtain ⟨f,hf,hx⟩ := at_nilpotents (p.comp a) z hz
  have he : f.comp (MvPowerSeries.map σ r) = (p.comp b).comp g := by
    apply compare_nil (Series.nil_layer J n)
    · intro t
      simp only [RingHom.comp_apply,map_C,hf,H.coeff,H.tens.comm]
    · intro s
      rw [RingHom.comp_apply,map_X,hx]
      rfl
    intro s
    exact Ideal.mem_map_of_mem _ (in_image (variable_small _))
  obtain ⟨q,⟨hq,hq'⟩,_⟩ := H.poly.univ f (p.comp b) (DFunLike.congr_fun he)
  refine ⟨q,tensor_ext H.tens _ _ (RingHom.ext fun x ↦ ?_) (RingHom.ext fun x ↦ ?_)⟩
  · exact (congrArg q (H.left x)).trans ((hq _).trans (hf x))
  · exact (congrArg q (H.right x)).trans (hq' x)

theorem Presentation.agree {J : Ideal D} {f h : B →+* D}
    (hn : J^n = ⊥) (he : f.comp w = h.comp w)
    (hm : center a b ≤ Ideal.comap (h.comp w) J) : f = h := by
  apply tensor_ext H.poly
  · apply compare_nil hn
    · intro x
      rw [RingHom.comp_apply,RingHom.comp_apply,← H.left]
      exact DFunLike.congr_fun he _
    · intro s
      rw [RingHom.comp_apply,RingHom.comp_apply,H.variable]
      exact DFunLike.congr_fun he _
    intro s
    rw [RingHom.comp_apply,H.variable]
    exact hm (in_image (variable_small _))
  refine RingHom.ext fun x ↦ ?_
  rw [RingHom.comp_apply,RingHom.comp_apply,← H.right]
  exact DFunLike.congr_fun he _

end BUFM.TameGeometry.TensorCompletion.Direct
end


end


-- RedGFiniteTensor
section


/-! # The first map in a finite pushout between domains -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

theorem finite_pushout (f : O →+* R) (g : O →+* K) (hg : g.Finite) :
    ∃ (B : Type u) (_ : CommRing B) (j : R →+* B) (i : K →+* B),
      Pushout f g j i ∧ j.Finite := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  haveI : Module.Finite O K := hg
  exact ⟨R ⊗[O] K,_,firstMap O R K,secondMap O R K,ordinary,
    finite_alg (F:=R) (L:=R ⊗[O] K)⟩

theorem pushout_injection [IsDomain O] [IsDomain R] [IsDomain K]
    {f : O →+* R} {g : O →+* K} {j : R →+* B} {i : K →+* B} (H : Pushout f g j i)
    (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective j := by
  let a := algebraMap R (FractionRing R)
  let b := algebraMap K (FractionRing K)
  have ha : Function.Injective (a.comp f) := (IsFractionRing.injective _ _).comp hf
  have hb : Function.Injective (b.comp g) := (IsFractionRing.injective _ _).comp hg
  let F : FractionRing O →+* FractionRing R := IsFractionRing.lift ha
  let G : FractionRing O →+* FractionRing K := IsFractionRing.lift hb
  obtain ⟨L,_,v,u,h⟩ := amalgamate F G
  have he (x) : v (a (f x)) = u (b (g x)) := by
    have ht := DFunLike.congr_fun h (algebraMap O (FractionRing O) x)
    rw [RingHom.comp_apply,RingHom.comp_apply,show F _ = _ from IsFractionRing.lift_algebraMap ha _,
      show G _ = _ from IsFractionRing.lift_algebraMap hb _] at ht
    exact ht
  obtain ⟨q,⟨hq,_⟩,_⟩ := H.univ (v.comp a) (u.comp b) he
  intro x y e
  have hh : v (a x) = v (a y) := (hq x).symm.trans ((congrArg q e).trans (hq y))
  exact IsFractionRing.injective R (FractionRing R) (v.injective hh)

theorem series_injective {σ : Type u} {r : O →+* R} (hr : Function.Injective r) :
    Function.Injective (MvPowerSeries.map σ r) := by
  intro x y h
  apply MvPowerSeries.ext
  intro v
  apply hr
  rw [← MvPowerSeries.coeff_map,← MvPowerSeries.coeff_map,h]

end BUFM.TameGeometry.TensorCompletion.Direct
end


end


-- RedGPresentationBounds
section

/-! # Cofinality of the defining ideals on the finite pushout -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

open Series MvPowerSeries
variable {σ : Type u} {r : O →+* R} {k : O →+* K} {g : MvPowerSeries σ O →+* K}
    {j : MvPowerSeries σ R →+* B} {i : K →+* B} {a : R →+* A} {b : K →+* A} {w : A →+* B}

open Patch.CompleteAlgebra
variable [IsLocalRing O] [IsLocalRing R] [IsLocalRing K]

theorem constants_small {x : R} (hx : x ∈ maximalIdeal R) :
    C σ R x ∈ maximalIdeal (MvPowerSeries σ R) :=
  fun hu ↦ hx (by simpa only [constantCoeff_C] using isUnit_iff_constantCoeff.mp hu)

theorem map_local [IsLocalHom r] :
    (maximalIdeal (MvPowerSeries σ O)).map (MvPowerSeries.map σ r) ≤
    maximalIdeal (MvPowerSeries σ R) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change ¬ IsUnit (MvPowerSeries.map σ r x)
  rw [isUnit_iff_constantCoeff,← coeff_zero_eq_constantCoeff_apply,coeff_map,
    coeff_zero_eq_constantCoeff_apply]
  exact map_nonunit _ _ (fun hu ↦ hx (isUnit_iff_constantCoeff.mpr hu))

variable (H : Presentation r k g j i a b w)
include H

omit [IsLocalRing O] in
theorem Presentation.small_left {x : R} (hx : x ∈ maximalIdeal R) :
    j (C σ R x) ∈ (center a b).map w := by
  rw [← H.left]
  apply Ideal.mem_map_of_mem
  exact (show (maximalIdeal R).map a ≤ center a b from le_sup_left)
    (Ideal.mem_map_of_mem _ hx)

theorem Presentation.above [Fintype σ] [IsLocalHom g] :
    (maximalIdeal (MvPowerSeries σ R)).map j ≤ (center a b).map w := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  obtain ⟨z,hz⟩ := Series.expand x
  rw [Ideal.mem_comap,hz,map_add,map_sum]
  apply Ideal.add_mem _ (H.small_left (fun hu ↦ hx (isUnit_iff_constantCoeff.mpr hu)))
  apply Ideal.sum_mem
  intro s _
  rw [map_mul,H.variable]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem w (in_image (variable_small _)))

theorem Presentation.below [IsLocalHom r] [IsNoetherianRing K] (hg : g.Finite) :
    ∃ t : ℕ, ((center a b).map w) ^ (t+1) ≤ (maximalIdeal (MvPowerSeries σ R)).map j := by
  obtain ⟨t,ht⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (closed_prime hg.to_isIntegral)
    (IsNoetherian.noetherian _)
  have h : (center a b).map w = (maximalIdeal K).map i ⊔ (maximalIdeal R).map (j.comp (C σ R)) := by
    change ((maximalIdeal R).map a ⊔ (maximalIdeal K).map b).map w = _
    rw [Ideal.map_sup,Ideal.map_map,Ideal.map_map,sup_comm,
      show w.comp b = i from RingHom.ext H.right,
      show w.comp a = j.comp (C σ R) from RingHom.ext H.left]
  refine ⟨t,?_⟩
  rw [h]
  apply le_trans Ideal.sup_pow_add_le_pow_sup_pow
  apply sup_le
  · rw [← Ideal.map_pow]
    apply le_trans (Ideal.map_mono ht)
    rw [Ideal.map_map,← show j.comp (MvPowerSeries.map σ r) = i.comp g from RingHom.ext H.poly.comm,
      ← Ideal.map_map]
    exact Ideal.map_mono map_local
  rw [pow_one,← Ideal.map_map]
  exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr (fun _ hx ↦ constants_small hx))

end BUFM.TameGeometry.TensorCompletion.Direct
end


end


-- RedGPresentationJets
section

/-! # Identical finite levels at the sum of the two maximal ideals -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

open Series MvPowerSeries
variable {σ : Type u} {r : O →+* R} {k : O →+* K} {g : MvPowerSeries σ O →+* K}
    {j : MvPowerSeries σ R →+* B} {i : K →+* B} {a : R →+* A} {b : K →+* A} {w : A →+* B}

variable [Fintype σ] [IsLocalRing O] [IsLocalRing R] [IsLocalRing K] [IsLocalHom g]
    (H : Presentation r k g j i a b w)
include H

theorem Presentation.jets : SameJets w (center a b) ((center a b).map w) := by
  intro n
  obtain ⟨q,he⟩ := H.level n
  let J := center a b
  let M := J.map w
  let p := Ideal.Quotient.mk (M^n)
  have hl : J^n ≤ RingHom.ker (p.comp w) := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    unfold M
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem w hx
  let f := Ideal.Quotient.lift _ (p.comp w) (fun _ hx ↦ hl hx)
  have hh : f.comp q = p := by
    apply H.agree (Series.nil_layer M n)
    · rw [RingHom.comp_assoc,he]
      exact Ideal.Quotient.lift_comp_mk _ _ _
    intro x hx
    exact Ideal.mem_map_of_mem p (Ideal.mem_map_of_mem w hx)
  refine ⟨q,he,le_antisymm ?_ ?_⟩
  · intro x hx
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=M^n)).mp
    change p x = 0
    rw [← hh,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]
  rw [← Ideal.map_pow,Ideal.map_le_iff_le_comap,RingHom.comap_ker,he,Ideal.mk_ker]

end BUFM.TameGeometry.TensorCompletion.Direct
end


end


-- RedGPresentationComplete
section


/-! # Formal identification with the finite algebra over a power series ring -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

open Series MvPowerSeries
variable {σ : Type u} {r : O →+* R} {k : O →+* K} {g : MvPowerSeries σ O →+* K}
    {j : MvPowerSeries σ R →+* B} {i : K →+* B} {a : R →+* A} {b : K →+* A} {w : A →+* B}

open Patch.CompleteAlgebra
variable [Fintype σ] [IsLocalRing O] [IsLocalRing R] [IsLocalRing K]
    [IsNoetherianRing K] [IsLocalHom r] [IsLocalHom g]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]

theorem Presentation.complete (H : Presentation r k g j i a b w)
    (hg : g.Finite) (hj : j.Finite) :
    IsAdicComplete ((center a b).map w) B := by
  let S := MvPowerSeries σ R
  letI := j.toAlgebra
  haveI : Module.Finite S B := hj
  haveI : IsNoetherianRing S := Filtration.series_noetherian
  haveI : IsAdicComplete (maximalIdeal S) S := Filtration.series_complete
  haveI : IsNoetherianRing B := IsNoetherianRing.of_finite S B
  let I := (maximalIdeal S).map j
  let J := (center a b).map w
  obtain ⟨t,h⟩ := H.below hg
  have hi : I ≤ (⊥ : Ideal B).jacobson :=
    PositiveBG.Specialization.RadicalCover.Generic.Splitting.mapped_ideal_le (R:=S)
  have hj : J ≤ (⊥ : Ideal B).jacobson := by
    have hh := Ideal.radical_mono (h.trans hi)
    rw [Ideal.radical_pow _ (Nat.succ_ne_zero _), (Ideal.isRadical_jacobson _).radical] at hh
    exact Ideal.le_radical.trans hh
  haveI : IsHausdorff J B := IsHausdorff.of_le_jacobson J B hj
  haveI : IsPrecomplete I B := extend_prec (I:=maximalIdeal S) (S:=B)
  haveI : IsPrecomplete J B := cofinal_prec H.above h
  exact IsAdicComplete.mk

theorem Presentation.identify (H : Presentation r k g j i a b w)
    (hg : g.Finite) (hj : j.Finite) :
    ∃ e : AdicCompletion (center a b) A ≃+* B, ∀ x,
      e (AdicCompletion.of (center a b) A x) = w x := by
  haveI := H.complete hg hj
  exact H.jets.equiv

end BUFM.TameGeometry.TensorCompletion.Direct
end


end


-- RedGSeriesDimension
section

/-! # Dimension of the finite pushout through the regular sequence of variables -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

open Geometry.Parameters Series MvPowerSeries
variable {σ : Type u} [Fintype σ] [IsLocalRing R] [IsNoetherianRing R]

theorem variables_dimension (e : Fin m ≃ σ) (hd : ringKrullDim R = n) :
    ringKrullDim (MvPowerSeries σ R) = ↑(n+m) := by
  haveI := Variables.noetherian (A:=R) (σ:=σ)
  have hy := Variables.regular (A:=R) e
  have he : ringKrullDim (MvPowerSeries σ R ⧸ equations (fun s ↦ X (e s))) = n := by
    rw [← Variables.augmentation_eq e,Variables.augmentation,
      ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective Variables.constant_onto),hd]
  obtain ⟨a,ha⟩ := FlatCut.lift hy.1 he
  refine le_antisymm ?_ ?_
  · have hh := HeightBound.height _ a _ ha
    rw [localization_max _ le_rfl,Nat.add_comm m n] at hh
    exact hh
  rw [Nat.cast_add,← he]
  exact FlatCut.lower hy

theorem finite_pushout_dimension [IsDomain O] [IsDomain R] [IsDomain K]
    {r : O →+* R} {g : MvPowerSeries σ O →+* K}
    {j : MvPowerSeries σ R →+* B} {i : K →+* B}
    (H : Pushout (MvPowerSeries.map σ r) g j i) (hr : Function.Injective r)
    (hg : Function.Injective g) (hj : j.Finite) (e : Fin m ≃ σ) (hd : ringKrullDim R = n) :
    ringKrullDim B = ↑(n+m) := by
  haveI : IsDomain (MvPowerSeries σ O) := NoZeroDivisors.to_isDomain _
  haveI : IsDomain (MvPowerSeries σ R) := NoZeroDivisors.to_isDomain _
  letI := j.toAlgebra
  haveI : Module.Finite (MvPowerSeries σ R) B := hj
  exact (integral_dimension (S:=MvPowerSeries σ R)
    (pushout_injection H (series_injective hr) hg)).trans (variables_dimension e hd)

end BUFM.TameGeometry.TensorCompletion.Direct
end


end
