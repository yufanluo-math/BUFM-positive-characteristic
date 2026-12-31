import PencilKField

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open Specialization.RadicalCover.Generic.Splitting
local notation "Bₘ" => YCover L m
local notation "rₘ" => radical m (discRad L m)
open PowerSeries
open Plane Finset
local notation "Aₘ" => RingAt (AlgebraicClosure L) m
local notation "Tₘ" => Localization.Away (Plane.y (AlgebraicClosure L) m)
variable {G : Type u} [Group G] [Finite G] (ν : G → A.atZero)
    (N : Subgroup G) [Fintype N] (χ : N →* AlgebraicClosure L)
    (ρ : P.pr.ker →* G) (hν : Tangent.follows P A ρ ν)
    (hN : ∀ g : P.pr.ker, sheet P g = 1 → ρ g ∈ N)
    {n : ℕ} (hn : ∀ w : N, χ w ^ n = 1)

include hν hN hn in
theorem power_fixed (a : A.A) :
    ∃ d, localEmbed P d = eigen P A ν N χ 1 a ^n := by
  apply fixed_descend P ((eigen_integral P A ν N χ 1 a).pow _)
  intro s g hs h
  rw [map_pow,eigen_scalar P A ν N χ ρ hν s g hs ⟨ρ g,hN g h⟩ rfl,mul_pow,←map_pow,
    hn,map_one,one_mul]

include hν hN hn in
theorem prod_fixed (a : Fin n → A.A) :
    ∃ d, localEmbed P d = ∏ i, eigen P A ν N χ 1 (a i) := by
  apply fixed_descend P (IsIntegral.prod _ (fun i _ => eigen_integral P A ν N χ 1 (a i)))
  intro s g hs h
  simp only [map_prod,eigen_scalar P A ν N χ ρ hν s g hs ⟨ρ g,hN g h⟩ rfl,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←map_pow,hn,map_one,one_mul]

include hν hN in
theorem paired_fixed (a b : A.A) :
    ∃ d, localEmbed P d = eigen P A ν N χ 1 a * eigen P A ν N (dual N χ) 1 b := by
  apply fixed_descend P ((eigen_integral P A ν N χ 1 a).mul (eigen_integral P A ν N _ 1 b))
  intro s g hs h
  let w : N := ⟨ρ g,hN g h⟩
  rw [map_mul,eigen_scalar P A ν N χ ρ hν s g hs w rfl,
    eigen_scalar P A ν N (dual N χ) ρ hν s g hs w rfl,
    mul_mul_mul_comm,←map_mul,show dual N χ w = χ w⁻¹ from rfl,
    ←map_mul,mul_inv_cancel,map_one,map_one,one_mul]

end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open Specialization.RadicalCover.Generic.Splitting
local notation "Bₘ" => YCover L m
local notation "rₘ" => radical m (discRad L m)
open PowerSeries
open Plane Finset
local notation "Aₘ" => RingAt (AlgebraicClosure L) m
local notation "Tₘ" => Localization.Away (Plane.y (AlgebraicClosure L) m)
variable {G : Type u} [Group G] [Finite G] (ν : G → A.atZero)
    (N : Subgroup G) [Fintype N] (χ : N →* AlgebraicClosure L)
    (ρ : P.pr.ker →* G) (hν : Tangent.follows P A ρ ν)
    (hN : ∀ g : P.pr.ker, sheet P g = 1 → ρ g ∈ N)
    {n : ℕ} (hn : ∀ w : N, χ w ^ n = 1)

include hν hN hn in
theorem local_power (hi : Injective ν) :
    ∃ (a : A.A) (d : Tₘ), d ≠ 0 ∧ Power n d ∧ localEmbed P d = eigen P A ν N χ 1 a ^n := by
  let D := (OpenLine.diagonal Rₘ A.A).some
  let f := fun i : D.pairs => eigen P A ν N χ 1 i.val.1
  let g := fun i : D.pairs => eigen P A ν N (dual N χ) 1 i.val.2
  have h : ∑ i, f i*g i = (Fintype.card N : Ωₘ) := by
    rw [←pairing P A ν N χ hi D]
    exact Finset.sum_attach D.pairs (fun q =>
      eigen P A ν N χ 1 q.1 * eigen P A ν N (dual N χ) 1 q.2)
  have hc : IsUnit (Fintype.card N:Tₘ) := by
    let φ := (algebraMap Aₘ Tₘ).comp (Plane.base K m)
    have e : IsUnit (Fintype.card N:K) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    simpa only [map_natCast] using e.map φ
  have e : ∃ a, eigen P A ν N χ 1 a ≠ 0 := by
    apply Classical.byContradiction
    intro hu
    push_neg at hu
    have hu' := (hc.map (localEmbed P)).ne_zero
    rw [map_natCast,←h] at hu'
    apply hu'
    exact sum_eq_zero fun i _ => by rw [show f i = 0 from hu _,zero_mul]
  obtain ⟨a,ha⟩ := e
  obtain ⟨d,hd⟩ := power_fixed P A ν N χ ρ hν hN hn a
  have hd' : d ≠ 0 := fun e => pow_ne_zero _ ha (hd.symm.trans (by rw [e,map_zero]))
  refine ⟨a,d,hd',product_power (localEmbed P) (local_inj P) _ f g hc
    (by rw [h,map_natCast]) ?_ ?_ hd ?_,hd⟩
  · exact fun t => prod_fixed P A ν N χ ρ hν hN hn (fun i => (t i).val.1)
  · exact fun t => prod_fixed P A ν N (dual N χ) ρ hν hN (fun w => hn w⁻¹)
      (fun i => (t i).val.2)
  exact fun i => paired_fixed P A ν N χ ρ hν hN a i.val.2


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open Specialization.RadicalCover.Generic.Splitting
local notation "Bₘ" => YCover L m
local notation "rₘ" => radical m (discRad L m)
open PowerSeries
open Plane Finset
local notation "Aₘ" => RingAt (AlgebraicClosure L) m
local notation "Tₘ" => Localization.Away (Plane.y (AlgebraicClosure L) m)
variable {G : Type u} [Group G] [Finite G] (ν : G → A.atZero)
    (N : Subgroup G) [Fintype N] (χ : N →* AlgebraicClosure L)
    (ρ : P.pr.ker →* G) (hν : Tangent.follows P A ρ ν)
    (hN : ∀ g : P.pr.ker, sheet P g = 1 → ρ g ∈ N)
    {n : ℕ} (hn : ∀ w : N, χ w ^ n = 1)

theorem clear_local (d : Tₘ) (n : ℕ) (hn : n ≠ 0) :
    ∃ (k : ℕ) (f : Aₘ), algebraMap Aₘ Tₘ f = d*(algebraMap Aₘ Tₘ (Plane.y K m))^(k*n) := by
  obtain ⟨j,g,hg⟩ := IsLocalization.Away.surj (Plane.y K m) d
  have hj : j ≤ j*n := Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero hn)
  refine ⟨j,g * (Plane.y K m)^(j*n-j),?_⟩
  rw [map_mul,map_pow,←hg, mul_assoc,←pow_add,Nat.add_sub_of_le hj]

include hν hN hn in
theorem polynomial_power (hi : Injective ν) (hn' : n ≠ 0) :
    ∃ (a : A.A) (k : ℕ) (f : Aₘ), f ≠ 0 ∧ Power n (algebraMap Aₘ Tₘ f) ∧
      embed P f = (eigen P A ν N χ 1 a * y P ^k)^n := by
  obtain ⟨a,d,hd,hp,he⟩ := local_power P A ν N χ ρ hν hN hn hi
  obtain ⟨k,f,hf⟩ := clear_local d n hn'
  have hu := (IsLocalization.Away.algebraMap_isUnit (S:=Tₘ) (Plane.y K m)).pow (k*n)
  refine ⟨a,k,f,?_,hf.symm ▸ (Plane.power_mul hp (Plane.power_unit hu _)),?_⟩
  · intro h
    rw [h,map_zero] at hf
    exact hd (hu.mul_left_inj.mp (by rw [zero_mul];exact hf.symm))
  · rw [←local_embed,hf,map_mul,map_pow,local_embed,embed_y,he,mul_pow,pow_mul]


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open Plane
open scoped nonZeroDivisors
variable {R D : Type u} [CommRing R] [CommRing D] [IsDedekindDomain R] [Algebra R D]
    (c : R) [IsLocalization.Away c D]
    (τ : R →+* R) (hs : Surjective τ) (he : ∀ x, c ∣ τ x - x)
    {n : ℕ}

include hs he in
theorem fixed_factor (I : Ideal R) (hc : c ∈ I) : I.map τ = I := by
  have h (x) : τ x - x ∈ I := I.mem_of_dvd (he x) hc
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change τ x ∈ I
    exact (sub_add_cancel (τ x) x) ▸ I.add_mem (h x) hx
  intro y hy
  obtain ⟨x,rfl⟩ := hs y
  have hx := I.sub_mem hy (h x)
  rw [sub_sub_cancel] at hx
  exact Ideal.mem_map_of_mem τ hx

variable (D)
include hs he in
theorem split_ideals (I : Ideal R) (hi : I ≠ 0) :
    ∃ X Y : Ideal R, I=X*Y ∧ IsCoprime Y (Ideal.span {c}) ∧ X.map τ = X ∧
      X.map (algebraMap R D) = ⊤ := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hi rfl)
  | h₂ I h =>
    rw [Ideal.isUnit_iff.mp h]
    refine ⟨⊤,⊤,by simp [←Ideal.one_eq_top],?_,Ideal.map_top _,Ideal.map_top _⟩
    simp [Ideal.isCoprime_iff_sup_eq]
  | h₃ I P h₀ hp ih =>
    obtain ⟨T,V,rfl,hv,ht,ht'⟩ := ih h₀
    by_cases h : c ∈ P
    · have h' : P.map (algebraMap R D) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ h)
          (IsLocalization.Away.algebraMap_isUnit c)
      exact ⟨P*T,V,(mul_assoc ..).symm,hv,
        by rw [Ideal.map_mul,fixed_factor c τ hs he P h,ht],
        by rw [Ideal.map_mul,h',ht',←Ideal.one_eq_top,one_mul]⟩
    have hmax := ((Ideal.prime_iff_isPrime hp.ne_zero).mp hp).isMaximal hp.ne_zero
    have hco : IsCoprime P (Ideal.span {c}) := by
      rw [Ideal.isCoprime_iff_sup_eq]
      apply Classical.byContradiction
      intro hh
      apply h
      have hj := hmax.eq_of_le hh le_sup_left
      rw [hj]
      exact (show Ideal.span {c} ≤ P ⊔ Ideal.span {c} from le_sup_right) (Ideal.subset_span (Set.mem_singleton c))
    exact ⟨T,P*V,mul_left_comm ..,hco.mul_left hv,ht,ht'⟩


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open Plane
open scoped nonZeroDivisors
variable {R D : Type u} [CommRing R] [CommRing D] [IsDedekindDomain R] [Algebra R D]
    (c : R) [IsLocalization.Away c D]
    (τ : R →+* R) (hs : Surjective τ) (he : ∀ x, c ∣ τ x - x)
    {n : ℕ}

variable (D)
theorem clean_local (hc : c ≠ 0) (I : Ideal R) (hi : IsCoprime I (Ideal.span {c})) :
    (I.map (algebraMap R D)).comap (algebraMap R D) = I := by
  have hinj := IsLocalization.injective D (powers_le_nonZeroDivisors_of_noZeroDivisors hc)
  refine le_antisymm ?_ Ideal.le_comap_map
  intro z hz
  rw [Ideal.mem_comap,IsLocalization.mem_map_algebraMap_iff (Submonoid.powers c)] at hz
  obtain ⟨⟨a,⟨y,⟨k,rfl⟩⟩⟩,ha⟩ := hz
  rw [←map_mul] at ha
  have he : z*c^k ∈ I := (hinj ha).symm ▸ a.2
  have ht : IsCoprime I (Ideal.span {c^k}) := by
    rw [←Ideal.span_singleton_pow]
    exact hi.pow_right
  obtain ⟨u,hu,v,hv,h⟩ := Ideal.isCoprime_iff_exists.mp ht
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hv
  rw [←mul_one z,←h,mul_add,←mul_assoc z (c^k)]
  exact I.add_mem (I.mul_mem_left _ hu) (I.mul_mem_right _ he)

include hs he in
theorem separate_power (hn : n≠0) (hc : c ≠ 0) {f : R} (hf : f ≠ 0)
    (h : Plane.Power n (algebraMap R D f)) :
    ∃ X Y : Ideal R, Ideal.span {f} = X*Y^n ∧ X.map τ = X := by
  obtain ⟨I,hI⟩ := h
  have hinj := IsLocalization.injective D (powers_le_nonZeroDivisors_of_noZeroDivisors hc)
  have hI' : algebraMap R D f ∈ Ideal.span {algebraMap R D f} := Ideal.subset_span (Set.mem_singleton (algebraMap R D f))
  rw [←hI] at hI'
  obtain ⟨V,W,hvw,hw,hv,hv'⟩ :=
    split_ideals D c τ hs he (Ideal.span {f}) (Ideal.span_singleton_eq_bot.not.mpr hf)
  have e : W.map (algebraMap R D) = I^n := by
    have ht := congrArg (Ideal.map (algebraMap R D)) hvw
    rw [Ideal.map_span,Set.image_singleton,Ideal.map_mul,hv',←Ideal.one_eq_top,one_mul] at ht
    exact ht.symm.trans hI.symm
  have hI0 : I ≠ 0 := by
    intro h
    rw [h,zero_pow hn,Ideal.zero_eq_bot,Ideal.mem_bot] at hI'
    exact hf ((map_eq_zero_iff _ hinj).mp hI')
  have h₀ : I.comap (algebraMap R D) ≠ 0 := by
    intro h
    apply hI0
    rw [←IsLocalization.map_comap (Submonoid.powers c) D I,h,Ideal.zero_eq_bot,Ideal.map_bot]
    rfl
  obtain ⟨B,Z,hbz,hz,_,hb⟩ := split_ideals D c τ hs he _ h₀
  have e' : I = Z.map (algebraMap R D) := by
    rw [←IsLocalization.map_comap (Submonoid.powers c) D I,hbz,Ideal.map_mul,hb,
      ←Ideal.one_eq_top,one_mul]
  rw [e',←Ideal.map_pow] at e
  refine ⟨V,Z,hvw.trans (congrArg (V*·) ?_),hv⟩
  rw [←clean_local D c hc W hw,e,clean_local D c hc _ (hz.pow_left)]


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open Plane
open scoped nonZeroDivisors
variable {R D : Type u} [CommRing R] [CommRing D] [IsDedekindDomain R] [Algebra R D]
    (c : R) [IsLocalization.Away c D]
    (τ : R →+* R) (hs : Surjective τ) (he : ∀ x, c ∣ τ x - x)
    {n : ℕ}

variable (D)
include hs he in
theorem project_power (hn : n ≠ 0) (hc : c ≠ 0) {f : R} (hf : f ≠ 0)
    (h : Plane.Power n (algebraMap R D f)) :
    Plane.Power n (τ f * f^(n-1)) := by
  obtain ⟨B,V,e,hb⟩ := separate_power D c τ hs he hn hc hf h
  have em := congrArg (Ideal.map τ) e
  rw [Ideal.map_span,Set.image_singleton,Ideal.map_mul,hb,Ideal.map_pow] at em
  refine ⟨B*(V.map τ)*V^(n-1),?_⟩
  rw [←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_pow,em,e,mul_pow,mul_pow,
    mul_pow (B:Ideal R) (V^n),mul_mul_mul_comm B,←pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero hn),
    ←pow_mul,←pow_mul,mul_comm (n-1) n,mul_assoc]

variable {k : Type u} [Field k] {a b : k} (ha : a^m=1) (hb : b^m=1)

theorem inv_rot {a' b' : k} (ha' : a'^m=1) (hb' : b'^m=1) (ea : a*a'=1) (eb : b*b'=1)
    (x : RingAt k m) : Plane.rot ha hb (Plane.rot ha' hb' x) = x := by
  have e : (Plane.rot ha hb).comp (Plane.rot ha' hb') = RingHom.id _ := by
    apply Plane.plane_ext
    · intro t; simp
    · rw [RingHom.comp_apply,rot_x,map_mul,rot_base,rot_x,←mul_assoc,←map_mul,
        mul_comm a' a,ea,map_one,one_mul,RingHom.id_apply]
    · rw [RingHom.comp_apply,rot_y,map_mul,rot_base,rot_y,←mul_assoc,←map_mul,
        mul_comm b' b,eb,map_one,one_mul,RingHom.id_apply]
  exact DFunLike.congr_fun e x

theorem rot_bijective : Bijective (Plane.rot ha hb) := by
  have ea := (IsUnit.of_pow_eq_one ha (NeZero.ne m)).ne_zero
  have eb := (IsUnit.of_pow_eq_one hb (NeZero.ne m)).ne_zero
  have ha' : (a⁻¹)^m=1 := by rw [inv_pow,ha,inv_one]
  have hb' : (b⁻¹)^m=1 := by rw [inv_pow,hb,inv_one]
  exact ⟨(show LeftInverse (Plane.rot ha' hb') (Plane.rot ha hb) from
    inv_rot ha' hb' ha hb (inv_mul_cancel₀ ea) (inv_mul_cancel₀ eb)).injective,
    fun x => ⟨_,inv_rot ha hb ha' hb' (mul_inv_cancel₀ ea) (mul_inv_cancel₀ eb) x⟩⟩


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open Plane
open scoped nonZeroDivisors
variable {R D : Type u} [CommRing R] [CommRing D] [IsDedekindDomain R] [Algebra R D]
    (c : R) [IsLocalization.Away c D]
    (τ : R →+* R) (hs : Surjective τ) (he : ∀ x, c ∣ τ x - x)
    {n : ℕ}
variable {k : Type u} [Field k] [NeZero (m:k)]
    {a b : k} (ha : a^m=1) (hb : b^m=1)
    {f g : RingAt k m} {ζ : k} {M : ℕ}

theorem rot_mod {a b : k} (ha : a^m=1) (hb : b^m=1) (c : RingAt k m)
    (hx : c ∣ Plane.x k m ∨ a = 1) (hy : c ∣ Plane.y k m ∨ b = 1) (t : RingAt k m) :
    c ∣ Plane.rot ha hb t - t := by
  let v := Ideal.Quotient.mk (Ideal.span {c})
  have e : v.comp (Plane.rot ha hb) = v := by
    apply Plane.plane_ext
    · intro r; rw [RingHom.comp_apply,rot_base]
    · rw [RingHom.comp_apply,rot_x,map_mul]
      rcases hx with h|h
      · rw [show v (Plane.x k m)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr h),mul_zero]
      rw [h,map_one,map_one,one_mul]
    rw [RingHom.comp_apply,rot_y,map_mul]
    rcases hy with h|h
    · rw [show v (Plane.y k m)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr h),mul_zero]
    rw [h,map_one,map_one,one_mul]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (DFunLike.congr_fun e t))

theorem boundary_y (hn : n≠0) (hf : f ≠ 0)
    (h : Power n (algebraMap _ (Localization.Away (Plane.y k m)) f)) :
    Power n (Plane.rot (one_pow m) hb f * f^(n-1)) :=
  project_power _ _ _ (rot_bijective (one_pow m) hb).surjective
    (rot_mod (one_pow m) hb _ (.inr rfl) (.inl dvd_rfl)) hn (Plane.y_ne _ _) hf h

theorem boundary_x (hn : n≠0) (hf : f ≠ 0)
    (h : Power n (algebraMap _ (Localization.Away (Plane.x k m)) f)) :
    Power n (Plane.rot ha (one_pow m) f * f^(n-1)) :=
  project_power _ _ _ (rot_bijective ha (one_pow m)).surjective
    (rot_mod ha (one_pow m) _ (.inl dvd_rfl) (.inr rfl)) hn (Plane.x_ne _ _) hf h


end BUFM.PoleProof.Fox.Kummer
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3600
noncomputable section
namespace BUFM.PoleProof.Fox.Kummer
universe u v w
open scoped Classical TensorProduct Polynomial PowerSeries Topology
open Function Filter
open BUFM.PositiveBG
open LinePaths LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.ComplexPoints Meridians.Analytic
open IntegralLine IntegralLine.SeparateLevels Compass.PencilCharts
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open Realization Jacobi.General Jacobi.General.Tangent
variable {L : Type u} [Field L] [NumberField L] {m : ℕ} [NeZero m]
    (P : PointedLine L m) (A : CoverOn (chosen L m))
local notation "U" => chosen L m
local notation "K" => AlgebraicClosure L
local notation "Rₘ" => Base.R (chosen L m)
local notation "Ωₘ" => Base.Ω (chosen L m)
local notation "Sₘ" => PowerSeries (AlgebraicClosure L)
attribute [local instance] discAlg closedAlg
open Plane
open scoped nonZeroDivisors
variable {R D : Type u} [CommRing R] [CommRing D] [IsDedekindDomain R] [Algebra R D]
    (c : R) [IsLocalization.Away c D]
    (τ : R →+* R) (hs : Surjective τ) (he : ∀ x, c ∣ τ x - x)
    {n : ℕ}
variable {k : Type u} [Field k] [NeZero (m:k)]
    {a b : k} (ha : a^m=1) (hb : b^m=1)
    {f g : RingAt k m} {ζ : k} {M : ℕ}

theorem flip_power (hζ : ζ^m = -1) (h : Flip ζ M f g) (hf : Power n f) :
    Power n (algebraMap _ (Localization.Away (Plane.x k m)) g) := by
  let t := algebraMap (RingAt k m) (Localization.Away (Plane.x k m))
  have ht : IsUnit (t (Plane.x k m)) := IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨v,h₁,h₂,h₃⟩ := flip_chart hζ t ht
  change Power n (t g)
  rw [← h t v h₁ h₂ h₃]
  exact power_mul (power_unit (ht.pow _) _) (hf.map _)

def correction (f : RingAt k m) (n : ℕ) :=
  Plane.rot ha ha f * f^(n-1)

theorem boundary_window (hn : n ≠ 0) (hζ : ζ^m = -1) (hf : f ≠ 0) (h : Power n f) :
    Window ζ n (correction ha f n) := by
  obtain ⟨l,g,hg⟩ := flip_exists ζ 0 f
  let M := l + 0
  have hc : a⁻¹*a=1 := inv_mul_cancel₀ (IsUnit.of_pow_eq_one ha (NeZero.ne m)).ne_zero
  have ha' : (a⁻¹)^m=1 := by rw [inv_pow,ha,inv_one]
  have hb : a*a⁻¹=1 := (mul_comm ..).trans hc
  have e : Flip ζ (l+0) (Plane.rot ha ha f) _ := Flip.rotated ha ha hg ha' hc
  simp only [hb] at e
  have he : Flip ζ (l+0 + (l+0)*(n-1)) _ _ := e.mul (hg.pow (n-1))
  rw [show l+0 + (l+0)*(n-1) = (l+0)*n by
    rw [add_comm,←Nat.mul_succ,show (n-1).succ=n by omega]] at he
  refine ⟨power_mul (h.map _) (h.pow _),M,_,he,?_⟩
  rw [mul_assoc]
  exact power_mul (power_unit (((IsUnit.of_pow_eq_one ha (NeZero.ne m)).map _).pow _) _)
    (boundary_x ha' hn (hg.nonzero hζ hf) (flip_power hζ hg h))

def both (f : RingAt k m) (n : ℕ) :=
  correction ha (Plane.rot (one_pow m) ha f * f^(n-1)) n

theorem two_chart (hn : n ≠ 0) (hζ : ζ^m= -1) (hf : f ≠ 0)
    (h : Power n (algebraMap _ (Localization.Away (Plane.y k m)) f)) :
    Window ζ n (both ha f n) :=
  boundary_window ha hn hζ
    (mul_ne_zero ((map_ne_zero_iff _ (rot_bijective (one_pow m) ha).injective).mpr hf)
      (pow_ne_zero _ hf))
    (boundary_y ha hn hf h)


end BUFM.PoleProof.Fox.Kummer
end

#print axioms BUFM.PoleProof.Fox.Kummer.two_chart
