import Thm13Taylor
import PencilJOrigin


-- OriginUnits
section


/-! # Crystalline periods with prescribed action of the whole decomposition group. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes IsLocalRing Module
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational Crystalline.Rational.Logarithm.Change OverUnramified
open Ground.Radicals Ground.Radicals.Tilt
namespace Ordinary
namespace LocalFrobenius
variable {p : ℕ} [Fact p.Prime]

open PlaceRing.LocalWeil PlaceRing
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Primes
open RealCohomology
variable {K : Type u} [Field K] [NumberField K] {z : Primes.Frobenius K} {h : Primes.below z.v = p}
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 700000
open Filter Topology
open WittVector

theorem trunc_zero (n : ℕ) :
    WittVector.truncate n ((p : W₀ p)^n) = 0 := by
  rw [← map_zero (WittVector.truncate (p:=p) (R:=residueClosure p) n)]
  apply TruncatedWittVector.ext
  intro i
  rw [coeff_truncate,coeff_truncate,zero_coeff]
  exact coeff_p_pow_eq_zero _ _ i.isLt.ne

theorem trunc_congr (n : ℕ) (f : ℤ_[p] →+* W₀ p) (x y : ℤ_[p])
    (h : x - y ∈ Ideal.span {(p:ℤ_[p])^n}) :
    WittVector.truncate n (f x) = WittVector.truncate n (f y) := by
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp h
  rw [← sub_eq_zero, ← map_sub, ← map_sub, hw, map_mul, map_pow, map_natCast,
    map_mul, trunc_zero, zero_mul]

theorem scalars_fixed (f : W₀ p →+* W₀ p) (x : ℤ_[p]) :
    f (Constants.base p x) = Constants.base p x := by
  ext n
  have e : WittVector.truncate (n+1) (f (Constants.base p x)) =
      WittVector.truncate (n+1) (Constants.base p x) := by
    have h₁ := trunc_congr (n+1) (f.comp (Constants.base p)) x _ (x.appr_spec (n+1))
    have h₂ := trunc_congr (n+1) (Constants.base p) x _ (x.appr_spec (n+1))
    rw [map_natCast] at h₁ h₂
    exact h₁.trans h₂.symm
  exact congrArg (TruncatedWittVector.coeff ⟨n,Nat.lt_succ_self n⟩) e

end LocalFrobenius
end Ordinary
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes IsLocalRing Module
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational Crystalline.Rational.Logarithm.Change OverUnramified
open Ground.Radicals Ground.Radicals.Tilt
namespace Ordinary
namespace LocalFrobenius
variable {p : ℕ} [Fact p.Prime]

open PlaceRing.LocalWeil PlaceRing
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Primes
open RealCohomology
variable {K : Type u} [Field K] [NumberField K] {z : Primes.Frobenius K} {h : Primes.below z.v = p}
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 700000
open Filter Topology
open WittVector

def σ (g : G p) : W₀ p →+* W₀ p := WittVector.map (Constants.residueAction g)

theorem on_residue (g : G p) (x : Inertial.O p) :
    Constants.residueAction g (residue _ x) = residue _ (onIntegral g x) := by
  haveI : IsLocalHom (onIntegral g).toRingHom :=
    IsLocalHom.of_surjective _ (onIntegral g).surjective
  exact ResidueField.map_residue (onIntegral g).toRingHom x

theorem on_mul (g t : G p) (x : W₀ p) : σ (g*t) x = σ g (σ t x) := by
  ext i
  simp only [σ,WittVector.map_coeff]
  obtain ⟨y,hy⟩ := residue_surjective (x.coeff i)
  rw [← hy,on_residue,on_residue,on_residue]
  rfl

theorem on_one (x : W₀ p) : σ (1:G p) x = x := by
  ext i
  rw [σ,WittVector.map_coeff]
  obtain ⟨y,hy⟩ := residue_surjective (x.coeff i)
  rw [← hy,on_residue]
  rfl

theorem on_phi (d : Position (localPoint z h))
    (a : ℤ_[p]) (x : W₀ p) (he : WittVector.frobenius x = Constants.base p a * x) :
    σ (d.lift ⟨z.φ,frob_decomp z.frob⟩) x =
      Constants.base p (a ^ Nat.log p (Primes.norm z.v)) * x := by
  ext i
  have hiter : ∀ n : ℕ, (Constants.base p a ^ n * x).coeff i = (x.coeff i) ^ (p ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e := WittVector.coeff_frobenius_charP p (Constants.base p a ^ n * x) i
      rw [map_mul,map_pow,scalars_fixed,he,← mul_assoc,← pow_succ,ih,← pow_mul,← pow_succ] at e
      exact e
  rw [map_pow,hiter,norm_from_log z.v h,σ,WittVector.map_coeff]
  obtain ⟨y,hy⟩ := residue_surjective (x.coeff i)
  rw [← hy,on_residue]
  exact residue_power d (g:=⟨z.φ,frob_decomp z.frob⟩) z.frob y

end LocalFrobenius
end Ordinary
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes IsLocalRing Module
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational Crystalline.Rational.Logarithm.Change OverUnramified
open Ground.Radicals Ground.Radicals.Tilt
namespace Ordinary
namespace LocalFrobenius
variable {p : ℕ} [Fact p.Prime]

open PlaceRing.LocalWeil PlaceRing
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Primes
open RealCohomology
variable {K : Type u} [Field K] [NumberField K] {z : Primes.Frobenius K} {h : Primes.below z.v = p}
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 700000
open Filter Topology
open WittVector

variable (d : Position (localPoint z h))
    (χ : decomp z.w →* ℤ_[p]ˣ) (x : W₀ p)

def stabilizer : Subgroup (decomp z.w) where
  carrier := {g | σ (d.lift g) x = Constants.base p (χ g).val * x}
  one_mem' := by simp only [Set.mem_setOf_eq,map_one,on_one,Units.val_one,one_mul]
  mul_mem' := by
    intro g j hg hj
    simp only [Set.mem_setOf_eq] at *
    rw [map_mul,on_mul,hj,map_mul,scalars_fixed,hg,map_mul,Units.val_mul,map_mul]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  inv_mem' := by
    intro g hg
    simp only [Set.mem_setOf_eq] at *
    have e := on_mul (d.lift g⁻¹) (d.lift g) x
    rw [← map_mul,inv_mul_cancel,map_one,on_one,hg,map_mul,scalars_fixed] at e
    conv_rhs => rhs; rw [e]
    rw [← mul_assoc,← map_mul,← Units.val_mul,← map_mul,inv_mul_cancel,
        map_one,Units.val_one,map_one,one_mul]

theorem on_weil
    (hi : ∀ g : decomp z.w, InertiaAt z.w g.val → χ g = 1)
    (hp : σ (d.lift ⟨z.φ,frob_decomp z.frob⟩) x =
        Constants.base p (χ ⟨z.φ,frob_decomp z.frob⟩).val * x)
    (g : decomp z.w) (hg : g.val ∈ group z) :
    σ (d.lift g) x = Constants.base p (χ g).val * x := by
  have hu : group z ≤ (stabilizer d χ x).map (decomp z.w).subtype := by
    refine sup_le ?_ (Subgroup.zpowers_le.mpr ?_)
    · intro y hy
      let gy : decomp z.w := ⟨y,inside z (contains z hy)⟩
      refine ⟨gy,?_,rfl⟩
      change σ (d.lift gy) x = Constants.base p (χ gy).val * x
      rw [hi gy hy,Units.val_one,map_one,one_mul]
      exact Constants.inertia_witt ((d.inertial gy).mpr hy) x
    · exact ⟨⟨z.φ,frob_decomp z.frob⟩,hp,rfl⟩
  obtain ⟨b,hb,e⟩ := hu hg
  have eb : b = g := Subtype.ext e
  subst b
  exact hb

end LocalFrobenius
end Ordinary
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes IsLocalRing Module
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational Crystalline.Rational.Logarithm.Change OverUnramified
open Ground.Radicals Ground.Radicals.Tilt
namespace Ordinary
namespace LocalFrobenius
variable {p : ℕ} [Fact p.Prime]

open PlaceRing.LocalWeil PlaceRing
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Primes
open RealCohomology
variable {K : Type u} [Field K] [NumberField K] {z : Primes.Frobenius K} {h : Primes.below z.v = p}
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 700000
open Filter Topology
open WittVector
open Completions AtCoefficient.Demushkin.Primary
theorem unramified_maps (f : Frobenius K) :
    UnramifiedMaps (I₀ f.w) ⟨f.φ,frob_decomp f.frob⟩ := by
  have hp : ∃ p : ℕ, p.Prime ∧ Primes.below f.v ≠ p := by
    by_cases h : Primes.below f.v = 2
    · exact ⟨3,Nat.prime_three,by rw [h]; decide⟩
    exact ⟨2,Nat.prime_two,h⟩
  obtain ⟨p,hp,hf⟩ := hp
  obtain ⟨b,⟨U⟩⟩ := (Published.deriveTame.localTame.quotients K p hp).presentation f hf
  intro F _ _ x
  have he : ∀ g : decomp f.w →* F, I₀ f.w ≤ g.ker →
      g U.σ = g ⟨f.φ,frob_decomp f.frob⟩ := by
    intro g h
    rw [← mul_inv_eq_one,← map_inv,← map_mul]
    apply h
    change U.σ.val * f.φ⁻¹ ∈ inertia f.w
    rw [U.lift]
    exact b.diff
  have hu := AtCoefficient.Demushkin.Primary.unramified U F x
  obtain ⟨g,⟨hc,hi,hg⟩,uniq⟩ := hu
  refine ⟨g,⟨hc,hi,(he g hi).symm.trans hg⟩,?_⟩
  rintro d ⟨hd,hi',hx⟩
  exact uniq d ⟨hd,hi',(he d hi').trans hx⟩

theorem approximate_weil (f : Frobenius K)
    {V : Set (decomp f.w)} (hV : IsOpen V) (x : decomp f.w) (hx : x ∈ V) :
    ∃ y : decomp f.w, y.val ∈ group f ∧ y ∈ V := by
  haveI := compact_decomp f.w
  haveI : TotallyDisconnectedSpace (GK K) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨N,hN⟩ := Marked.separates hV hx
  haveI := Subgroup.quotient_finite_of_isOpen N.toSubgroup N.toOpenSubgroup.isOpen'
  let q := QuotientGroup.mk' N.toSubgroup
  let J := (I₀ f.w).map q
  haveI : J.Normal := Subgroup.Normal.map inferInstance q
    (QuotientGroup.mk'_surjective N.toSubgroup)
  let d := QuotientGroup.mk' J
  have hi : I₀ f.w ≤ (d.comp q).ker := by
    intro y hy
    exact (QuotientGroup.eq_one_iff (N:=J) (q y)).mpr ⟨y,hy,rfl⟩
  let g : decomp f.w := ⟨f.φ,frob_decomp f.frob⟩
  obtain ⟨t,ht⟩ := (unramified_maps f).power (d.comp q)
    ((Marked.lc_quot N.toOpenSubgroup.isOpen').comp d) hi x
  have hx' : q (x * (g^t)⁻¹) ∈ J := by
    apply (QuotientGroup.eq_one_iff (N:=J) _).mp
    change d.comp q (x * (g^t)⁻¹) = 1
    rw [map_mul,map_inv,map_zpow,show (d.comp q) g ^ t = (d.comp q) x from ht,mul_inv_cancel]
  obtain ⟨y,hy,he⟩ := hx'
  refine ⟨y*g^t,(group f).mul_mem (contains f hy)
    ((group f).zpow_mem (frob f).prop t),hN _ ?_⟩
  change q (y*g^t) = q x
  rw [map_mul,he,← map_mul,inv_mul_cancel_right]


end LocalFrobenius
end Ordinary
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes IsLocalRing Module
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational Crystalline.Rational.Logarithm.Change OverUnramified
open Ground.Radicals Ground.Radicals.Tilt
namespace Ordinary
namespace LocalFrobenius
variable {p : ℕ} [Fact p.Prime]

open PlaceRing.LocalWeil PlaceRing
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Primes
open RealCohomology
variable {K : Type u} [Field K] [NumberField K] {z : Primes.Frobenius K} {h : Primes.below z.v = p}
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 700000
open Filter Topology
open WittVector

variable (d : Position (localPoint z h)) (χ : decomp z.w →* ℤ_[p]ˣ) (x : W₀ p)

theorem locally_residue (g : decomp z.w) (i : ℕ) :
    ∀ᶠ j in 𝓝 g, (σ (d.lift j) x).coeff i = (σ (d.lift g) x).coeff i := by
  obtain ⟨y,hy⟩ := residue_surjective (x.coeff i)
  have ht : Tendsto (fun j => g⁻¹ * j) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using
      (continuous_const.mul continuous_id : Continuous (fun j : decomp z.w => g⁻¹*j)).tendsto g
  filter_upwards [ht.eventually (d.fixes_near_one y.val)] with j hj
  simp only [σ,WittVector.map_coeff,← hy,on_residue]
  apply congrArg (residue _)
  apply Subtype.ext
  change d.lift j y.val = d.lift g y.val
  have he := congrArg (d.lift g) hj
  change (d.lift g * d.lift (g⁻¹ * j)) y.val = _ at he
  rwa [← map_mul,mul_inv_cancel_left] at he

theorem locally_scalar (hc : Continuous (fun j => (χ j).val)) (g : decomp z.w) (i : ℕ) :
    ∀ᶠ j in 𝓝 g, (Constants.base p (χ j).val * x).coeff i =
      (Constants.base p (χ g).val * x).coeff i := by
  have ht : Continuous (fun j => ‖(χ j).val - (χ g).val‖) := (hc.sub continuous_const).norm
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb : ‖(χ g).val - (χ g).val‖ < (p:ℝ)^(-(↑(i+1):ℤ)) := by
    rw [sub_self,norm_zero]
    positivity
  filter_upwards [(ht.tendsto g).eventually_lt_const hb] with j hj
  have e := trunc_congr (i+1) (Constants.base p) (χ j).val (χ g).val
    ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp hj.le)
  have he : WittVector.truncate (i+1) (Constants.base p (χ j).val * x) =
      WittVector.truncate (i+1) (Constants.base p (χ g).val * x) := by
    rw [map_mul,map_mul,e]
  exact congrArg (TruncatedWittVector.coeff ⟨i,Nat.lt_succ_self i⟩) he

theorem on_all (hc : Continuous (fun j => (χ j).val))
    (hi : ∀ g : decomp z.w, InertiaAt z.w g.val → χ g = 1)
    {a : ℤ_[p]ˣ} (he : WittVector.frobenius x = Constants.base p a.val * x)
    (hp : χ ⟨z.φ,frob_decomp z.frob⟩ = a ^ Nat.log p (Primes.norm z.v))
    (g : decomp z.w) : σ (d.lift g) x = Constants.base p (χ g).val * x := by
  have hφ := on_phi d a.val x he
  rw [← Units.val_pow_eq_pow_val,← hp] at hφ
  ext i
  obtain ⟨U,hu,ho,hg⟩ := mem_nhds_iff.mp
    ((locally_residue d x g i).and (locally_scalar χ x hc g i))
  obtain ⟨j,hj,hU⟩ := approximate_weil z ho g hg
  obtain ⟨h₁,h₂⟩ := hu hU
  exact h₁.symm.trans ((congrArg (fun u : W₀ p => u.coeff i) (on_weil d χ x hi hφ j hj)).trans h₂)

end LocalFrobenius
end Ordinary
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes IsLocalRing Module
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational Crystalline.Rational.Logarithm.Change OverUnramified
open Ground.Radicals Ground.Radicals.Tilt
namespace Ordinary
namespace LocalFrobenius
variable {p : ℕ} [Fact p.Prime]

open PlaceRing.LocalWeil PlaceRing
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Primes
open RealCohomology
variable {K : Type u} [Field K] [NumberField K] {z : Primes.Frobenius K} {h : Primes.below z.v = p}
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 700000
open Filter Topology
open WittVector

variable (d : Position (localPoint z h)) (ψ : decomp z.w →* ℤ_[p]ˣ)

def characterAt (a : ℤ_[p]ˣ) : Prop :=
  Continuous (fun j => (ψ j).val) ∧
  (∀ g : decomp z.w, InertiaAt z.w g.val → ψ g = 1) ∧
  ψ ⟨z.φ,frob_decomp z.frob⟩ = a ^ Nat.log p (Primes.norm z.v)

theorem witt_line (a : ℤ_[p]ˣ) (hχ : characterAt ψ a) :
    ∃ b : (Witt p)ˣ, WittVector.frobenius b.val = scalars p a.val * b.val ∧
      ∀ g : decomp z.w, Tilt.action (d.lift g) b.val = scalars p (ψ g).val * b.val := by
  haveI : IsAlgClosed (residueClosure p) := residue_closed
  obtain ⟨b,hb⟩ := rotation (Units.map (Constants.base p).toMonoidHom a)
  refine ⟨Units.map (inclusion p).toMonoidHom b,?_,?_⟩
  · change WittVector.frobenius (inclusion p b.val) = scalars p a.val * inclusion p b.val
    rw [frob_natural,hb,map_mul]
    exact congrArg (· * inclusion p b.val) (scalars_eq a.val)
  intro g
  have hg := on_all d ψ b.val hχ.1 hχ.2.1 (a:=a) hb hχ.2.2 g
  change Tilt.action (d.lift g) (inclusion p b.val) = scalars p (ψ g).val * inclusion p b.val
  rw [natural,← scalars_eq,← map_mul]
  exact congrArg (inclusion p) hg

theorem crystal_line (C : Tilt.Crystal p) (a : ℤ_[p]ˣ) (hχ : characterAt ψ a) :
    ∃ b : C.Rˣ, C.φ b.val = algebraMap ℚ_[p] C.R (algebraMap ℤ_[p] ℚ_[p] a.val) * b.val ∧
      (∀ g : decomp z.w, C.σ (d.lift g) b.val =
        algebraMap ℚ_[p] C.R (algebraMap ℤ_[p] ℚ_[p] (ψ g).val) * b.val) ∧
      ∃ u : (Witt p)ˣ, b.val = C.j u.val := by
  obtain ⟨u,hu,hi⟩ := witt_line d ψ a hχ
  refine ⟨Units.map C.j.toMonoidHom u,?_,?_,u,rfl⟩
  · change C.φ (C.j u.val) = _ * C.j u.val
    rw [C.frob,hu,map_mul,C.scalar]
  intro g
  change C.σ (d.lift g) (C.j u.val) = _ * C.j u.val
  rw [C.galois,hi g,map_mul,C.scalar]

end LocalFrobenius
end Ordinary
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes IsLocalRing Module
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational Crystalline.Rational.Logarithm.Change OverUnramified
open Ground.Radicals Ground.Radicals.Tilt
namespace Ordinary
namespace LocalFrobenius
variable {p : ℕ} [Fact p.Prime]

open PlaceRing.LocalWeil PlaceRing
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Primes
open RealCohomology
variable {K : Type u} [Field K] [NumberField K] {z : Primes.Frobenius K} {h : Primes.below z.v = p}
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 700000
open Filter Topology
open WittVector

open LocalModel.ScalarPeriods.FieldData
variable (d : Position (localPoint z h))
    (ψ : decomp z.w →* ℤ_[p]ˣ)

def eigenLines (T : Ground.Rings.{u}) : Prop :=
  let Z := T.base.rings
  let H := T.atPrime p
  ∀ (ψ : decomp z.w →* ℤ_[p]ˣ) (a : ℤ_[p]ˣ), characterAt ψ a → ∃ b : (Z.cris p).Rˣ,
    Z.φ p b.val = algebraMap ℚ_[p] _ (algebraMap ℤ_[p] ℚ_[p] a.val) * b.val ∧
    (∀ g : decomp z.w, (Z.cris p).σ (d.lift g) b.val =
      algebraMap ℚ_[p] _ (algebraMap ℤ_[p] ℚ_[p] (ψ g).val) * b.val) ∧
    H.V.ι b.val ∈ H.O ∧ H.V.ι (b⁻¹).val ∈ H.O

theorem tilted_lines (C : Tilt.Package.{u}) (hs : RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p) (H : Tilt.input C) :
    eigenLines d (Tilt.full C hs hf H) := by
  intro ψ a hχ
  obtain ⟨b,hb,hg,u,hu⟩ := crystal_line d ψ (C.F.crystal p) a hχ
  refine ⟨b,hb,hg,?_⟩
  have hi : Tilt.integralAt C p := (H p).choose
  have hbu : b = Units.map (C.F.crystal p).j.toMonoidHom u := Units.ext hu
  rw [hbu]
  exact ⟨hi u.val,hi (u⁻¹).val⟩

def multiplier (n : ℕ) (g : decomp z.w) : ℚ_[p] :=
  algebraMap ℤ_[p] ℚ_[p] (ψ g).val * (localEpsilon d.lift g).val ^ n

theorem twisted_line (T : Ground.Rings.{u}) (ht : T.base.rings.TateFormula p)
    (he : eigenLines d T) (a : ℤ_[p]ˣ) (n : ℕ) (hψ : characterAt ψ a) :
    let Z := T.base.rings
    let H := T.atPrime p
    ∃ b : (Z.cris p).Rˣ,
      Z.φ p b.val = algebraMap ℚ_[p] _ (eigenvalue a n) * b.val ∧
      (∀ g : decomp z.w, (Z.cris p).σ (d.lift g) b.val =
        algebraMap ℚ_[p] _ (multiplier d ψ n g) * b.val) ∧
      ∃ u : (Z.cris p).Rˣ, b = u * Z.t p ^ n ∧ H.V.ι u.val ∈ H.O ∧ H.V.ι (u⁻¹).val ∈ H.O := by
  obtain ⟨u,hu,hi,ho⟩ := he ψ a hψ
  let Z := T.base.rings
  refine ⟨u * Z.t p ^ n,?_,?_,u,rfl,ho⟩
  · simp only [Units.val_mul,Units.val_pow_eq_pow_val,eigenvalue,_root_.map_mul,_root_.map_pow,
      _root_.map_natCast,hu,ht.frobenius,mul_pow,Z]
    ring
  intro g
  have hc : (localEpsilon d.lift g).val = (χ (d.lift g)).val.val := rfl
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,multiplier,_root_.map_mul,_root_.map_pow,
    hi,ht.galois,Kummer.CrystallineRings.inclusion,mul_pow,Z,hc,RingHom.comp_apply,PadicInt.algebraMap_apply]
  ring

end LocalFrobenius
end Ordinary
end BUFM.PoleProof
end



end


-- OriginOdd
section


/-! # From local Jacobi eigenlines to the comparison at the Fermat fibre. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

section Origin
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]
  (hc : Fintype.card J = m) (h₂ : 2 ≤ m) (hs : m ∣ p-1)

include hc in
theorem index_nonnegative (z : Characters J m) : 0 ≤ Ground.index z := by
  have hm : 0 < (m:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hsum : (∑ j, ((z.val j).val:ℤ)) ≤ ((m:ℤ)-1)*m := by
    calc
      _ ≤ ∑ _ : J, ((m:ℤ)-1) := Finset.sum_le_sum fun j _ => by
        have := (z.val j).val_lt
        omega
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,mul_comm]
  have h := Int.ediv_le_of_le_mul hm hsum
  unfold Ground.index
  omega

theorem centered_column {L : Type u} [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [NormedAlgebra ℚ_[p] L] (h₀ : ‖(0:L)‖ < 1) (s : Characters J m) :
    Taylor.column hc h₂ (splitPrime hs) h₀ s = Pi.single s 1 := by
  have he : Taylor.central L hc h₂ (Sand.purePower L (numerator s)) = Pi.single s 1 :=
    Sand.scan_monomial (0:L) hc h₂ (by rw [zero_pow (NeZero.ne m)]; exact zero_ne_one) s
  rw [← he]
  funext z
  change ∑' k, Taylor.terms hc h₂ (0:L) (Sand.purePower L (numerator s)) z k = _
  rw [tsum_eq_single 0, Taylor.terms_constant]
  intro n hn
  simp [Taylor.terms,zero_pow hn]

theorem origin_series {L : Type u} [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] [CharZero L]
    {x : L} (hx : letI := Taylor.nfield L p; ‖x‖ < 1)
    (hx₀ : x = 0) (s : Characters J m) :
    seriesColumn hc h₂ hs hx s = Pi.single s 1 := by
  subst x
  letI := Taylor.nfield L p
  letI := Taylor.nalgebra L p
  letI : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  exact centered_column hc h₂ hs hx s
end Origin

end HodgeColumn
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

namespace Columns
variable {I W : Type u} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {R : Type u} [CommRing R] [Algebra ℚ_[p] R]
    (e : I ≃ W) (Y : Matrix I I ℚ_[p]) (b : I → Rˣ)

def periods : Matrix I I R :=
  Y.map (algebraMap ℚ_[p] R) * Matrix.diagonal (fun i => (b i).val)

theorem entry (l i : I) :
    periods Y b l i = algebraMap ℚ_[p] R (Y l i) * (b i).val := by
  rw [periods, Matrix.mul_diagonal, Matrix.map_apply]

theorem invertible (hY : IsUnit Y.det) : IsUnit (periods Y b).det := by
  rw [periods, Matrix.det_mul, Matrix.det_diagonal]
  apply IsUnit.mul
  · change IsUnit ((algebraMap ℚ_[p] R).mapMatrix Y).det
    rw [← RingHom.map_det]
    exact hY.map _
  · exact ⟨∏ i, b i, by simp⟩

theorem frobenius (α : I → ℚ_[p]) (φ : R →ₐ[ℚ_[p]] R)
    (hf : ∀ i, φ (b i).val = algebraMap ℚ_[p] R (α i) * (b i).val) :
    (periods Y b).map φ = periods Y b * (Matrix.diagonal α).map (algebraMap ℚ_[p] R) := by
  have e : (Matrix.diagonal α).map (algebraMap ℚ_[p] R) =
      Matrix.diagonal (fun i => algebraMap ℚ_[p] R (α i)) := by
    ext l i
    by_cases h : l = i <;> simp [Matrix.diagonal_apply,h]
  rw [e]
  ext l i
  rw [Matrix.map_apply,Matrix.mul_diagonal,entry,map_mul,φ.commutes,hf]
  ring

theorem acted (A : Matrix W W ℚ_[p]) (σ : R ≃ₐ[ℚ_[p]] R) (χ : I → ℚ_[p])
    (hb : ∀ i, σ (b i).val = algebraMap ℚ_[p] R (χ i) * (b i).val)
    (l : W) (i : I) :
    (A.map (algebraMap ℚ_[p] R) * (rect e (periods Y b)).map σ) l i =
      algebraMap ℚ_[p] R ((A * Y.submatrix e.symm id) l i * χ i) * (b i).val := by
  simp only [Matrix.mul_apply,rect,Matrix.submatrix_apply,id_eq,Matrix.map_apply,entry,
    map_mul,σ.commutes,hb,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem galois (A : Matrix W W ℚ_[p]) (σ : R ≃ₐ[ℚ_[p]] R) (χ : I → ℚ_[p])
    (hb : ∀ i, σ (b i).val = algebraMap ℚ_[p] R (χ i) * (b i).val)
    (ha : ∀ l i, (A * Y.submatrix e.symm id) l i * χ i = Y (e.symm l) i) :
    A.map (algebraMap ℚ_[p] R) * (rect e (periods Y b)).map σ = rect e (periods Y b) := by
  ext l i
  rw [acted e Y b A σ χ hb,ha]
  exact (entry Y b (e.symm l) i).symm

end Columns

end HodgeColumn
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

namespace Columns
variable {I W : Type u} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {R : Type u} [CommRing R] [Algebra ℚ_[p] R]
    (e : I ≃ W) (Y : Matrix I I ℚ_[p]) (b : I → Rˣ)

theorem intertwines (A : Matrix W W ℚ_[p]) (α : I → ℚ_[p])
    (ha : ∀ l i, (A * Y.submatrix e.symm id) l i = Y (e.symm l) i * α i) :
    A.map (algebraMap ℚ_[p] R) * rect e (periods Y b) =
      rect e (periods Y b) * (Matrix.diagonal α).map (algebraMap ℚ_[p] R) := by
  have hd : (Matrix.diagonal α).map (algebraMap ℚ_[p] R) =
      Matrix.diagonal (fun i => algebraMap ℚ_[p] R (α i)) := by
    ext l i
    by_cases h : l = i <;> simp [Matrix.diagonal_apply,h]
  rw [hd]
  ext l i
  have h := acted e Y b A (AlgEquiv.refl) (fun _ => 1) (by intro i; simp) l i
  rw [Matrix.mul_diagonal]
  change _ = periods Y b (e.symm l) i * _
  rw [entry]
  rw [mul_one,ha,map_mul] at h
  exact h.trans (by ring)

theorem lifted_diagonal {S : Type u} [Field S] (i : S →+* ℚ_[p]) (α : I → S) :
    i.mapMatrix (Matrix.diagonal α) = Matrix.diagonal (fun t => i (α t)) := by
  ext l k
  change i (Matrix.diagonal α l k) = _
  by_cases h : l = k <;> simp [Matrix.diagonal_apply,h]

section Filtration
variable {F L : Type u} [Field F] [Algebra ℚ_[p] F] [Field L]
    (j : R →ₐ[ℚ_[p]] F) (f : L →+* F)
    (Λ : Subalgebra ℚ_[p] F) (t : Fˣ)

theorem filtered_at (s l : I) (n : ℕ)
    (hb : (t.val)^(-(n:ℤ)) * j (b s).val ∈ Λ) :
    (t.val)^(-(n:ℤ)) *
      ((periods Y b).map j *ᵥ (f ∘ (Pi.single s (1:L)))) l ∈ Λ := by
  have h : f ∘ (Pi.single s (1:L)) = Pi.single s 1 := by
    funext i
    by_cases e : i = s <;> simp [Pi.single_apply,e]
  rw [h,Matrix.mulVec_single_one,Matrix.transpose_apply,Matrix.map_apply,entry,map_mul,j.commutes,
    mul_left_comm]
  exact Λ.mul_mem (Λ.algebraMap_mem _) hb

end Filtration

end Columns

end HodgeColumn
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

open Ordinary Ordinary.LocalFrobenius
namespace Columns

section
variable {z : Primes.Frobenius K} {h : Primes.below z.v = p}
  (d : Position (localPoint z h)) (ψ : decomp z.w →* ℤ_[p]ˣ)

theorem lifted_line (T : Ground.Rings.{u}) (ht : T.base.rings.TateFormula p)
    (he : eigenLines d T) (a : ℤ_[p]ˣ) (n : ℕ) (hψ : characterAt ψ a) :
    let Z := T.base.rings
    let H := T.atPrime p
    ∃ b : (ULift.{u} (Z.cris p).R)ˣ,
      onPeriodRing (Z.periods.log p) b.val = algebraMap ℚ_[p] (ULift.{u} (Z.cris p).R) (eigenvalue a n) * b.val ∧
      (∀ g : decomp z.w, Crystalline.Rational.action (Z.cris p) (d.lift g) b.val =
        algebraMap ℚ_[p] (ULift.{u} (Z.cris p).R) (multiplier d ψ n g) * b.val) ∧
      (H.V.ι (Z.t p).val)^(-(n:ℤ)) * H.V.ι b.val.down ∈ H.O := by
  let Z := T.base.rings
  let H := T.atPrime p
  obtain ⟨b,hb,hg,u,e,hu,_⟩ := twisted_line d ψ T ht he a n hψ
  let F : (Z.cris p).R →+* ULift.{u} (Z.cris p).R := ULift.ringEquiv.symm.toRingHom
  refine ⟨Units.map F.toMonoidHom b,?_,?_,?_⟩
  · exact congrArg ULift.up hb
  · intro g
    exact congrArg ULift.up (hg g)
  · change (H.V.ι (Z.t p).val)^(-(n:ℤ)) * H.V.ι b.val ∈ H.O
    rw [e,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,_root_.zpow_neg,_root_.zpow_natCast,mul_left_comm]
    erw [inv_mul_cancel₀ (pow_ne_zero n ((Z.t p).isUnit.map H.V.ι).ne_zero),mul_one]
    exact hu
end
end Columns

end HodgeColumn
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

open Ordinary Ordinary.LocalFrobenius
namespace Columns
variable {z : Primes.Frobenius K} {h : Primes.below z.v = p}
    {I W Γ : Type u} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    (d : Position (localPoint z h))
    (r : decomp z.w → Matrix W W ℚ_[p]) (U : Γ → Matrix W W ℚ_[p])
    (μ₀ : I → ℚ_[p]) (α : Γ → I → ℚ_[p]) (n : I → ℕ)

/-- The arithmetic data at a split auxiliary prime, without period rings. -/
def splitLines : Prop :=
  ∃ (e : I ≃ W) (Y : Matrix I I ℚ_[p]) (a : I → ℤ_[p]ˣ)
    (ψ : I → decomp z.w →* ℤ_[p]ˣ), IsUnit Y.det ∧
    (∀ i, characterAt (ψ i) (a i)) ∧
    (∀ i, μ₀ i = Ordinary.eigenvalue (a i) (n i)) ∧
    (∀ g l i, (r g * Y.submatrix e.symm id) l i * multiplier d (ψ i) (n i) g = Y (e.symm l) i) ∧
    (∀ u l i, (U u * Y.submatrix e.symm id) l i = Y (e.symm l) i * α u i)

def periodFrame (T : Ground.Rings.{u}) : Prop :=
  let Z := T.base.rings
  let H := T.atPrime p
  let R := ULift.{u} (Z.cris p).R
  let i := algebraMap ℚ_[p] R
  let t := H.V.ι (Z.t p).val
  ∃ (e : I ≃ W) (M : Matrix I I R), IsUnit M.det ∧
    (∀ g, (r g).map i * (rect e M).map (Crystalline.Rational.action (Z.cris p) (d.lift g)) = rect e M) ∧
    M.map (onPeriodRing (Z.periods.log p)) = M * (Matrix.diagonal μ₀).map i ∧
    (∀ u, (U u).map i * rect e M = rect e M * (Matrix.diagonal (α u)).map i) ∧
    (∀ s l, t^(-(n s:ℤ)) * H.V.ι (M l s).down ∈ H.O)

theorem from_lines (T : Ground.Rings.{u}) (ht : T.base.rings.TateFormula p)
    (he : eigenLines d T) (h₁ : splitLines d r U μ₀ α n) :
    periodFrame d r U μ₀ α n T := by
  obtain ⟨e,Y,a,ψ,hy,hψ,hμ,hr,hu⟩ := h₁
  choose b hb hg hf using fun i => lifted_line d (ψ i) T ht he (a i) (n i) (hψ i)
  refine ⟨e,periods Y b,invertible Y b hy,?_,?_,?_,?_⟩
  · intro g
    exact galois e Y b _ _ (fun i => multiplier d (ψ i) (n i) g) (fun i => hg i g) (hr g)
  · exact frobenius Y b μ₀ _ (fun i => by rw [hμ]; exact hb i)
  · exact fun u => intertwines e Y b (U u) (α u) (hu u)
  intro s l
  let H := T.atPrime p
  let Z := T.base.rings
  rw [entry]
  change _ * H.V.ι (algebraMap ℚ_[p] (Z.cris p).R (Y l s) * (b s).val.down) ∈ H.O
  erw [map_mul, ← Ordinary.ground_scalar H (Y l s),mul_left_comm]
  exact H.O.mul_mem (H.O.algebraMap_mem _) (hf s)

end Columns

end HodgeColumn
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

open Ordinary Ordinary.LocalFrobenius
namespace Columns
variable {W : Type u} [Fintype W] [DecidableEq W]
  {z : Primes.Frobenius K} {h : Primes.below z.v = p}
  {T : Ground.Rings.{u}} {H : T.base.rings.BaseLaws} {h₀ : Valid T.base.rings.cris}
  {m₀ : Shared.Matches T.family}
  (P : Shared.Criteria T.family m₀ H h₀)
  (sen : senRational)
  (r : decomp z.w →* Matrix W W ℚ_[p])
  (U : symmetry (Matching.labels D e) N →* Matrix W W ℚ_[p])
  (hs : D.m ∣ p-1)
local notation "Pd" => AtCoefficient.PrimitiveDescent.down
local notation "Lab" => Slots (Matching.labels D e)

def jacobiAt (d : Position (localPoint z h)) {L : Type u} [Field L]
    (b : PrimeField.{u} p →+* L) (j : N →+* L)
    (hz : IsPrimitiveRoot ζ D.m) : Prop :=
  splitLines d r U
    (fun i : Characters Lab D.m => Pd p (splitScalar b j hs (splitData_exists b j hs hz).choose i))
    (fun g i => Pd p (Section.character b j hs i g.val).val)
    (fun i => (Ground.index i).toNat)

theorem jacobiFrame (d : Position (localPoint z h)) {L : Type u} [Field L]
    (b : PrimeField.{u} p →+* L) (j : N →+* L)
    (hz : IsPrimitiveRoot ζ D.m)
    (he : eigenLines d T)
    (hj : jacobiAt r U hs d b j hz)
    (ht : T.base.rings.TateFormula p) :
    let Z := T.base.rings
    let X := T.atPrime p
    let R := ULift.{u} (Z.cris p).R
    let i := algebraMap ℚ_[p] R
    let t := X.V.ι (Z.t p).val
    let I := Characters Lab D.m
    let Φ := canonicalDiagonal b j hs hz Lab
    let C : (Lab → rootsOfUnity D.m N) →* Matrix I I (PrimeField.{u} p) :=
      rep (Section.character b j hs)
    ∃ (a : I ≃ W) (M : Matrix I I R), IsUnit M.det ∧
      (∀ g, (r g).map i * (rect a M).map (Crystalline.Rational.action (Z.cris p) (d.lift g)) = rect a M) ∧
      M.map (onPeriodRing (Z.periods.log p)) = M * ((Pd p).toRingHom.mapMatrix Φ).map i ∧
      (∀ g, (U g).map i * rect a M = rect a M * ((Pd p).toRingHom.mapMatrix (C g.val)).map i) ∧
      (∀ s l, t^(-Ground.index s) * X.V.ι (M l s).down ∈ X.O) := by
  obtain ⟨a,M,hm,hg,hφ,hu,hf⟩ := from_lines d r U _ _ _ T ht he hj
  refine ⟨a,M,hm,hg,?_,?_,?_⟩
  · unfold canonicalDiagonal
    rw [lifted_diagonal]
    exact hφ
  · intro g
    have hrep := lifted_diagonal (Pd p).toRingHom
      (fun t : Characters Lab D.m => (Section.character b j hs t g.val).val)
    have hg' := hu g
    erw [← hrep] at hg'
    exact hg'
  · intro s l
    have Hs := hf s l
    rw [Int.toNat_of_nonneg (index_nonnegative (slot_count (admissible D e).injective) s)] at Hs
    exact Hs

end Columns

end HodgeColumn
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

namespace Columns
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]
  (hc : Fintype.card J = m) (h₂ : 2 ≤ m) (hs : m ∣ p-1)
  {L : Type u} [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] [CharZero L]
  {y : L} (hy : letI := Taylor.nfield L p; ‖y‖ < 1)

theorem filtration_at_center (hy₀ : y = 0) (f : L →+* X.period.Y)
    (M : Matrix (Characters J m) (Characters J m) (ULift.{u} B.R))
    (hf : ∀ i l, (X.V.ι t.val)^(-Ground.index i) * X.V.ι (M l i).down ∈ X.O)
    (i l : Characters J m) :
    (M.map (Shared.crystalline X.period) *ᵥ (f ∘ seriesColumn hc h₂ hs hy i)) l ∈
      Shared.step X.period X.parameter (Ground.index i) := by
  rw [origin_series hc h₂ hs hy hy₀]
  have hf' : f ∘ (Pi.single i (1:L)) = Pi.single i 1 := by
    funext k
    by_cases e : k = i <;> simp [Pi.single_apply,e]
  rw [hf',Matrix.mulVec_single_one,Matrix.transpose_apply,Matrix.map_apply]
  have hw : Shared.crystalline X.period (M l i) = X.V.ι (M l i).down :=
    X.V.constant_copy (M l i).down
  rw [hw]
  exact hf i l
end Columns

end HodgeColumn
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

open Ordinary Ordinary.LocalFrobenius
namespace Columns
variable {W : Type u} [Fintype W] [DecidableEq W]
  {z : Primes.Frobenius K} {h : Primes.below z.v = p}
  {T : Ground.Rings.{u}} {H : T.base.rings.BaseLaws} {h₀ : Valid T.base.rings.cris}
  {m₀ : Shared.Matches T.family}
  (P : Shared.Criteria T.family m₀ H h₀)
  (sen : senRational)
  (r : decomp z.w →* Matrix W W ℚ_[p])
  (U : symmetry (Matching.labels D e) N →* Matrix W W ℚ_[p])
  (hs : D.m ∣ p-1)

local notation "v₀" => localPoint z h
local notation "d₀" => position v₀
local instance originDomain : IsDomain (PlaceRing.O (v₀).v) := (integral v₀).domain
local instance originField : Field (localField v₀) := @FractionRing.field _ _ (integral v₀).domain
local instance originAlg : Algebra ℚ_[p] (localField v₀) := structureMap v₀
local instance originFinite : FiniteDimensional ℚ_[p] (localField v₀) := SinglePlace.OrdinaryGrading.finite v₀

def arithmeticAt (h : Primes.below z.v = p) (hz : IsPrimitiveRoot ζ D.m) : Prop :=
  let v := localPoint z h
  letI : IsDomain (PlaceRing.O v.v) := (integral v).domain
  letI : Field (localField v) := @FractionRing.field _ _ (integral v).domain
  letI := structureMap v
  jacobiAt r U hs (position v) ((algebraMap ℚ_[p] (localField v)).comp (AtCoefficient.PrimitiveDescent.down p).toRingHom)
    ((PlaceRing.atField z.v).comp (algebraMap N K)) hz

theorem arithmeticAt.center (hz : IsPrimitiveRoot ζ D.m)
    (hj : arithmeticAt (z:=z) r U hs h hz)
    (he : eigenLines d₀ T)
    (hc : Fintype.card (Slots (Matching.labels D e)) = D.m) (h₂ : 2 ≤ D.m)
    (hu : letI := Taylor.nfield (localField v₀) p; ‖(PlaceRing.atField z.v) (0:K)‖ < 1) :
    taylorFirst (localPeriods (h₀ p) d₀) r (completionOver d₀ (h₀ p))
      (constantOperator d₀ (h₀ p) (H.all.stable p)) (P.fields sen v₀)
      U (PlaceRing.atField z.v) 0 hs hz h₂ hc hu := by
  let b := via (completionOver d₀ (h₀ p))
  let j := (PlaceRing.atField z.v).comp (algebraMap N K)
  have eq : b = (algebraMap ℚ_[p] (localField v₀)).comp (AtCoefficient.PrimitiveDescent.down p).toRingHom := by
    ext1 i
    exact via_apply (completionOver d₀ (h₀ p)) i.down
  have hj' : jacobiAt r U hs d₀ b j hz := by rw [eq]; exact hj
  obtain ⟨a,M,hm,hg,hφ,hu',hf⟩ := jacobiFrame r U hs d₀ b j hz he hj' (H.tate p)
  refine ⟨a,M,hm,hg,hφ,hu',?_⟩
  intro s l
  let X := T.atPrime p
  letI : Field (localField v₀) := @FractionRing.field _ _ (integral v₀).domain
  letI := structureMap v₀
  letI := SinglePlace.OrdinaryGrading.finite v₀
  letI : CharZero (localField v₀) := charZero_of_injective_ringHom (PlaceRing.atField (v₀).v).injective
  exact filtration_at_center (L:=localField v₀) X hc h₂ hs hu (map_zero _) (Shared.atCompletion d₀ X.period).toRingHom M hf s l

end Columns

end HodgeColumn
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

open Ordinary.LocalFrobenius
namespace Columns

def arithmeticLines (hs : D.m ∣ p-1) : Prop :=
  ∀ (z : Primes.Frobenius K) (ha : Primes.below z.v = p),
    arithmeticAt (z:=z)
      (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix).toMonoidHom.comp (ρ.comp (decomp z.w).subtype))
      (originalAction p O) hs ha hz

variable {T : Ground.Rings.{u}} {H : T.base.rings.BaseLaws} {h₀ : Valid T.base.rings.cris}
    {m₀ : Shared.Matches T.family} (P : Shared.Criteria T.family m₀ H h₀) (sen : senRational)
    (hs : D.m ∣ p-1)

theorem arithmeticLines.point
    (he : ∀ (z : Primes.Frobenius K) (ha : Primes.below z.v = p),
       eigenLines (position (localPoint z ha)) T)
    (hj : arithmeticLines O ρ hs) :
    pointTaylor O ρ T.base.rings H h₀ (P.fields sen) 0 hs (oddDegree D).le
      (slot_count (admissible D e).injective) := by
  intro v a ha hm hu w hw
  obtain ⟨g,hg⟩ := IntegralLevels.frobenius v.val w hw
  let z : Primes.Frobenius K := ⟨v.val,w,g,hg⟩
  have hv : Primes.below z.v = p := (not_iff_not.mp Primes.below_ne).mpr v.property
  let b := localPoint z hv
  letI : IsDomain (PlaceRing.O b.v) := (integral b).domain
  letI : Field (localField b) := @FractionRing.field _ _ (integral b).domain
  letI := structureMap b
  letI := SinglePlace.OrdinaryGrading.finite b
  exact arithmeticAt.center P sen _ _ hs hz (hj z hv) (he z hv)
    (slot_count (admissible D e).injective) (oddDegree D).le
    (Taylor.small_section b 0 a ha hm)
end Columns

end HodgeColumn
end BUFM.PoleProof
end





end


-- JacLocal
section



/-! # Local reciprocity for a Jacobi character after removing the cyclotomic weight
At a prime above p the corrected infinity type vanishes on the whole fibre.
Comparison on a dense set of primes then identifies the unramified local character. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
/-- The sole relation between the principal part, the prime-to-modulus
ideals and the open subgroup is the ray principal relation. -/
theorem principal_relation (hq : q ≠ 0) (h : InfinityType q b ψ)
    (x : Kˣ) (I : RayAvatar.Id K q) {t : Ideles K} (ht : t ∈ rayBase K q)
    (he : Induction.diagonal K x * representative K I.val * t = 1) :
    monomial b x * ψ I.val = 1 := by
  obtain ⟨f,rfl⟩ := ((rayBase_iff K q t).mp ht).1
  have hx : integralUnits K f * representative K I.val = Induction.diagonal K x⁻¹ := by
    rw [map_inv,← mul_eq_one_iff_eq_inv,← he]
    ac_rfl
  obtain ⟨e,hi⟩ := principal_test hq I hx
  rw [← e,h x⁻¹ (hi.mp ht),map_inv,mul_inv_cancel]

theorem idelic_extension (hq : q ≠ 0) (h : InfinityType q b ψ) :
    ∃ φ : Ideles K →* Eˣ, IsLocallyConstant φ ∧
      (∀ x, φ (Induction.diagonal K x) = monomial b x) ∧
      (rayBase K q ≤ φ.ker) ∧
      ∀ v, v ∉ atPrime K q → φ (slot v (panel v).uniformizer) = ψ (primeIdeal v) := by
  let i := ((Induction.diagonal K).coprod
    ((representative K).comp (RayAvatar.Id K q).subtype)).coprod (rayBase K q).subtype
  let c := ((monomial b).coprod (ψ.comp (RayAvatar.Id K q).subtype)).coprod
    (1 : rayBase K q →* Eˣ)
  have hc : i.ker ≤ c.ker := by
    rintro ⟨⟨x,I⟩,t⟩ he
    change monomial b x * ψ I.val * 1 = 1
    rw [mul_one]
    exact principal_relation hq h x I t.prop he
  obtain ⟨φ,hφ⟩ := principal_extension i c hc
  have h₁ : rayBase K q ≤ φ.ker := by
    intro t ht
    rw [MonoidHom.mem_ker]
    simpa [i,c] using hφ ((1,1),⟨t,ht⟩)
  refine ⟨φ,at_idele_level h₁,fun x ↦ ?_,h₁,fun v hv ↦ ?_⟩
  · simpa [i,c] using hφ ((x,1),1)
  rw [← prime_representative]
  simpa [i,c] using hφ ((1,⟨_,prime_away hv⟩),1)


end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
variable [Algebra ℤ_[p] E] {P : AdicPlace p E} (B : LocalEmbeddings K P)
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R} (X : ArtinCompatibility W K)

/-- The correction by the local components in the coefficient field. -/
def correction (b : (K →ₐ[ℚ] E) → ℤ) : Ideles K →* Eˣ :=
  ∏ τ, B.eval τ ^ b τ

theorem correct_diagonal (x : Kˣ) :
    correction B b (Induction.diagonal K x) = monomial b x := by
  rw [correction,monomial,MonoidHom.finset_prod_apply,MonoidHom.finset_prod_apply]
  apply Finset.prod_congr rfl
  intro τ _
  exact congrArg (fun a => a ^ b τ) (B.on_principal τ x)

def flat (P : AdicPlace p E) (v : Place K) (b : (K →ₐ[ℚ] E) → ℤ) : Prop :=
  ∀ τ, P.atField τ.toRingHom = v → b τ = 0

theorem flat.off (hv : Primes.below v ≠ p) : flat P v b := by
  intro τ h
  exact False.elim (hv (h ▸ P.over_l τ.toRingHom))

theorem correct_slot (hv : flat P v b) (x : (panel v).Fˣ) :
    correction B b (slot v x) = 1 := by
  rw [correction,MonoidHom.finset_prod_apply]
  apply Finset.prod_eq_one
  intro τ _
  change (B.eval τ (slot v x)) ^ b τ = 1
  by_cases h : P.atField τ.toRingHom = v
  · rw [hv τ h,zpow_zero]
  rw [B.supported τ _ (slot_off v _ h x),one_zpow]

variable [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [Algebra.IsAlgebraic ℤ_[p] E]
    (A : AdicField (algebraMap ℤ_[p] E)) (hA : RayAvatar.SmallBalls A) (hB : Chosen P B)

include A hA hB in
theorem correct_continuous : Continuous (correction B b) := by
  haveI := top_units E
  have h : (correction B b : Ideles K → Eˣ) = fun t ↦ ∏ τ, (B.eval τ t)^b τ := by
    funext t
    rw [correction,MonoidHom.finset_prod_apply]
    exact Finset.prod_congr rfl (fun τ _ => rfl)
  rw [h]
  exact continuous_finset_prod _ fun τ _ ↦ (FiniteAvatar.eval_continuous A hA hB τ).zpow _

include X A hA hB in
theorem global_character (hq : q ≠ 0) (hψ : InfinityType q b ψ) :
    ∃ χ : GK K →* Eˣ, Continuous χ ∧ ∀ (v : Place K), v ∉ atPrime K q → flat P v b →
      (∀ (w : RootIdeal K), Above w v → ∀ g, InertiaAt w g → χ g = 1) ∧
      ∀ z : Primes.Frobenius K, z.v = v → χ z.φ⁻¹ = ψ (primeIdeal v) := by
  obtain ⟨f,hf,hd,hu,hv⟩ := idelic_extension hq hψ
  haveI := top_units E
  have h₁ : Continuous (f / correction B b : Ideles K →* Eˣ) :=
    hf.continuous.div' (correct_continuous B A hA hB)
  have h₂ : ∀ x, (f / correction B b) (Induction.diagonal K x) = 1 := by
    intro x
    rw [MonoidHom.div_apply,hd,correct_diagonal,div_self']
  obtain ⟨χ,hc,ha⟩ := (FiniteAvatar.relation X.toGlobalSymbol).descend _ h₁ h₂
  refine ⟨χ,hc,fun v h₀ hflat => ?_⟩
  have hi (w : RootIdeal K) (h : Above w v) (g : GK K) (hg : InertiaAt w g) : χ g = 1 := by
    let y := (R.units K v w h).δ ⟨g,hg⟩
    have ht := ha _ _ (X.inertia_eq h ⟨g,hg⟩)
    change χ g = (f / correction B b) (single v (onUnits v y)) at ht
    rw [ht,MonoidHom.div_apply,MonoidHom.mem_ker.mp (hu (off_level hq h₀ _)),
      ← slot_unit,correct_slot B hflat,div_one]
  refine ⟨hi,?_⟩
  intro z hz
  subst v
  obtain ⟨g,hg,hx⟩ := X.geometric z
  have h := ha _ _ hx
  rw [map_mul,hi z.w z.frob.1 g hg,one_mul,MonoidHom.div_apply,
    correct_slot B hflat,hv z.v h₀,div_one] at h
  exact h

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open ArtinCoordinates General
variable [Algebra ℤ_[p] E] {m : ℕ} [NeZero m] {J : Type w} [Fintype J]
    {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) {τ ξ : K →ₐ[ℚ] E}

theorem local_roots (v : PointAt K p) (s t : LocalEmb v E)
    (hs : m ∣ p-1) (x : K) (hx : x^m = 1) :
    OrdinaryGrading.restrict v s x = OrdinaryGrading.restrict v t x := by
  letI := structureMap v
  letI := (coeff (algebraMap ℤ_[p] E)).toAlgebra
  obtain ⟨a,ha⟩ := AtCoefficient.split_primitive hs
  have ha' := ha.map_of_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])
  have ha'' := ha'.map_of_injective (algebraMap ℚ_[p] (localField v)).injective
  obtain ⟨i,_,hi⟩ := ha''.eq_pow_of_pow_eq_one
    (show (PlaceRing.atField v.v x)^m = 1 by rw [← map_pow,hx,map_one])
  change s (PlaceRing.atField v.v x) = t (PlaceRing.atField v.v x)
  rw [← hi,map_pow,map_pow,s.commutes,t.commutes]

variable [Algebra.IsAlgebraic ℤ_[p] E] (P : AdicPlace p E)
theorem same_roots (hs : m ∣ p-1) (hv : P.atField τ.toRingHom = P.atField ξ.toRingHom)
    (x : K) (hx : x^m = 1) : τ x = ξ x := by
  obtain ⟨⟨v,s⟩,rfl⟩ := (bijective_restriction P).surjective τ
  obtain ⟨⟨w,t⟩,rfl⟩ := (bijective_restriction P).surjective ξ
  have h : v = w := Subtype.ext (((prime_restrict (atPlace v) P s).symm.trans hv).trans
    (prime_restrict (atPlace w) P t))
  subst w
  exact local_roots (atPlace v) s t hs x hx

include hz in
theorem index_one (hs : m ∣ p-1) (hv : P.atField τ.toRingHom = P.atField ξ.toRingHom) :
    indexAt hz τ ξ = 1 := by
  apply Units.ext
  apply Twist.unique hz (General.residue_injective ξ) (twistAt hz τ ξ)
  intro x hx
  erw [← Twist.self (m:=m) (extInt ξ) x hx]
  exact Subtype.ext (same_roots P hs hv (x:K) (by
    change (algebraMap (𝓞 K) K x)^m = 1
    rw [← map_pow,hx,map_one]))

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open ArtinCoordinates General
variable [Algebra ℤ_[p] E] {m : ℕ} [NeZero m] {J : Type w} [Fintype J]
    {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) {τ ξ : K →ₐ[ℚ] E}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
variable (hs : m ∣ p-1) (hc : Fintype.card J = m) (t : Characters J m)

include hc in
theorem degree_equals_index :
    (General.degree t.val 1 : ℤ) - 1 = Ground.index t := by
  have ht : General.count t.val = m := by
    simp [General.count,t.prop.1,hc]
  have hsum := General.complement t.prop.2 (isUnit_one (M:=ZMod m))
  rw [ht] at hsum
  have he : (General.degree t.val (-1) : ℤ) = (∑ i, ((t.val i).val:ℤ)) / (m:ℤ) := by
    simp only [General.degree,neg_neg,one_mul,Int.natCast_ediv,Nat.cast_sum]
  unfold Ground.index
  omega

variable [Algebra.IsAlgebraic ℤ_[p] E] (P : AdicPlace p E)
include hs hc in
theorem local_weight (hv : P.atField τ.toRingHom = P.atField ξ.toRingHom) :
    General.typeAt hz τ t.val ξ - 1 = Ground.index t := by
  rw [General.typeAt,index_one hz P hs hv]
  exact degree_equals_index hc t

include hs hc in
theorem corrected_flat :
    flat P (P.atField τ.toRingHom) (fun σ =>
      General.typeAt hz τ t.val σ - 1 - (Ground.index t).toNat) := by
  intro σ hv
  dsimp only
  rw [local_weight hz hs hc t P hv.symm,Int.toNat_of_nonneg (HodgeColumn.index_nonnegative hc t),sub_self]

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
open ArtinCoordinates General
variable [Algebra ℤ_[p] E] {m : ℕ} [NeZero m] {J : Type w} [Fintype J]
    {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) {τ ξ : K →ₐ[ℚ] E}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
variable (hs : m ∣ p-1) (hc : Fintype.card J = m) (t : Characters J m)

open FractionalIdeal

include hz in
theorem shift (hm : 2 < m) (hψ : InfinityType q b ψ) (n : ℕ) :
    InfinityType q (fun σ => b σ - n) (ψ * inverseNorm K E ^ n) := by
  intro x hr
  apply Units.ext
  rw [MonoidHom.mul_apply,MonoidHom.pow_apply,Units.val_mul,Units.val_pow_eq_pow_val,hψ x hr,
    inverseNorm_value,Dwork.Hecke.principal,coe_toPrincipalIdeal,
    FractionalIdeal.absNorm_span_singleton (𝓞 K),abs_of_nonneg (General.norm_positive hz hm _),
    Algebra.norm_eq_prod_embeddings ℚ E,monomial_eval,monomial_eval,
    ← Finset.prod_inv_distrib,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro σ _
  rw [zpow_sub₀ (show σ x.val ≠ 0 from (map_ne_zero_iff _ σ.injective).mpr x.ne_zero),
    zpow_natCast,div_eq_mul_inv,inv_pow]

theorem shifted_value (n : ℕ) (v : Place K) :
    ((ψ * inverseNorm K E ^ n) (primeIdeal v)).val =
      (ψ (primeIdeal v)).val * (Primes.norm v:E)⁻¹ ^ n := by
  rw [MonoidHom.mul_apply,MonoidHom.pow_apply,Units.val_mul,Units.val_pow_eq_pow_val,inverseNorm_prime]

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
variable [Algebra ℤ_[p] E] {P : AdicPlace p E} (B : LocalEmbeddings K P)
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R} (X : ArtinCompatibility W K)
variable [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [Algebra.IsAlgebraic ℤ_[p] E]
    (A : AdicField (algebraMap ℤ_[p] E)) (hA : RayAvatar.SmallBalls A) (hB : Chosen P B)

include X A hA hB in
theorem values_at_flat (D : Chebotarev K) (hq : q ≠ 0) (hψ : InfinityType q b ψ)
    {ρ : GK K →* Eˣ} (hc : Continuous ρ)
    {S : Set (Place K)} (hs : S.Finite)
    (hr : ∀ z : Primes.Frobenius K, z.v ∉ S → ρ z.φ⁻¹ = ψ (primeIdeal z.v))
    (z : Primes.Frobenius K) (hv : z.v ∉ atPrime K q) (hf : flat P z.v b) :
    (∀ g : GK K, InertiaAt z.w g → ρ g = 1) ∧ ρ z.φ⁻¹ = ψ (primeIdeal z.v) := by
  obtain ⟨χ,hχ,hx⟩ := global_character B X A hA hB hq hψ
  have eq : (ρ : GK K → Eˣ) = χ := by
    apply Continuous.ext_on (D.dense_outside ((hs.union (finite_modulus hq K)).union
      (finite_modulus (Fact.out : p.Prime).ne_zero K))) hc hχ
    rintro _ ⟨w,hw,rfl⟩
    have h₀ : w.v ∉ atPrime K q := fun h => hw (.inl (.inr h))
    have h₁ : Primes.below w.v ≠ p := Primes.below_ne.mpr fun h => hw (.inr h)
    exact (hr w (fun h => hw (.inl (.inl h)))).trans ((hx w.v h₀ (flat.off h₁)).2 w rfl).symm
  have e : ρ = χ := DFunLike.coe_injective eq
  rw [e]
  exact ⟨(hx _ hv hf).1 z.w z.frob.1,(hx _ hv hf).2 z rfl⟩

end Local
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 640000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6200
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology NumberField nonZeroDivisors
open Function Filter Set NumberField Module
open BUFM.PositiveBG BUFM.Primes BUFM.Reduction
open Dwork.Hecke
open Completions PlaceRing PlaceRing.LocalWeil
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open GlobalArtin CMNorm FiniteUnits
open GlobalArtin.RationalModulus
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors
open scoped SinglePlace.Induction.QuadraticData
open Coefficient Avoidance OrderedFlag
namespace Jacobi
namespace Local
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
  {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {q : ℕ} {v : Place K}
  {b : (K →ₐ[ℚ] E) → ℤ} {ψ : Ideals K →* Eˣ}
variable [Algebra ℤ_[p] E] {P : AdicPlace p E} (B : LocalEmbeddings K P)
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R} (X : ArtinCompatibility W K)
variable [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [Algebra.IsAlgebraic ℤ_[p] E]
    (A : AdicField (algebraMap ℤ_[p] E)) (hA : RayAvatar.SmallBalls A) (hB : Chosen P B)

include A hA in
theorem continuous_scalar : Continuous (algebraMap ℤ_[p] E) := by
  rw [continuous_def]
  intro U hu
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨n,hn⟩ := hA U hu _ hx
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb : ‖x-x‖ < (p:ℝ)^(-(n:ℤ)) := by
    rw [sub_self,norm_zero]
    positivity
  have ht : Continuous (fun y => ‖y - x‖) := (continuous_id.sub continuous_const).norm
  filter_upwards [(ht.tendsto x).eventually_lt_const hb] with y hy
  apply hn
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).mp hy.le)
  rw [← map_sub,hw,map_mul,map_pow,map_natCast,map_mul]
  exact mul_le_of_le_one_right zero_le' ((A.A.valuation_le_one_iff _).mpr (A.bounded w))

def scalar (p : ℕ) [Fact p.Prime] (E : Type u) [Field E] [Algebra ℤ_[p] E] : ℤ_[p]ˣ →* Eˣ :=
  Units.map (algebraMap ℤ_[p] E).toMonoidHom

theorem scalar_injective : Function.Injective (scalar p E) :=
  Units.map_injective (f:=(algebraMap ℤ_[p] E).toMonoidHom) (Coefficient.injective _)

include A hA in
theorem scalar_continuous : Continuous (scalar p E) :=
  Continuous.units_map _ (continuous_scalar A hA)

theorem eps_value (z : Primes.Frobenius K) (hv : z.v ∉ atPrime K p) :
    scalar p E (epsilon K p z.φ⁻¹) = inverseNorm K E (primeIdeal z.v) := by
  rw [map_inv,map_inv]
  apply Units.ext
  rw [Units.val_inv_eq_inv_val,inverseNorm_prime]
  change (algebraMap ℤ_[p] E (epsilon K p z.φ).val)⁻¹ = _
  rw [Primes.frobenius_law K p z (Primes.below_ne.mpr hv),map_natCast]

variable (μ : GK K →* ℤ_[p]ˣ) (n : ℕ)

def twisted : GK K →* ℤ_[p]ˣ := μ * epsilon K p ^ n

theorem twisted_continuous (hμ : Continuous μ) : Continuous (twisted μ n) := by
  haveI := top_units ℤ_[p]
  exact hμ.mul ((epsilon_continuous K).pow n)

def matching (ψ : Ideals K →* Eˣ) (μ : GK K →* ℤ_[p]ˣ) (S : Set (Place K)) : Prop :=
  ∀ z : Primes.Frobenius K, z.v ∉ S → ψ (primeIdeal z.v) = scalar p E (μ z.φ⁻¹)

theorem twists_on_primes {S : Set (Place K)} (hμ : matching ψ μ S) :
    ∀ z : Primes.Frobenius K, z.v ∉ S ∪ atPrime K p →
      (scalar p E).comp (twisted μ n) z.φ⁻¹ = (ψ * inverseNorm K E ^ n) (primeIdeal z.v) := by
  intro z hz
  have h₀ : z.v ∉ S := fun h => hz (.inl h)
  have h₁ : z.v ∉ atPrime K p := fun h => hz (.inr h)
  rw [MonoidHom.comp_apply,twisted, MonoidHom.mul_apply,MonoidHom.pow_apply,map_mul,map_pow,
    eps_value z h₁, MonoidHom.mul_apply,MonoidHom.pow_apply,hμ z h₀]

end Local
end Jacobi
end BUFM.PoleProof
end



end
