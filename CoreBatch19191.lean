import CoreBatch10684
import CoreBatch16111
import CoreBatch19189
import CoreBatch10564
import CoreBatch10663
import CoreBatch18210
import CoreBatch10687
import CoreBatch10622
import IExtend
import CoreBatch19180
import CoreBatch19188


-- CFExpansion
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical
open BUFM.Periods.SeriesRing Finset
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
variable {E : Type u} [Field E] [CharZero E] {W : Type v} [CommRing W]
    {k : W →+* E} {D : Subring E} {p n i m : ℕ} {q : W} {x y : E}

open BUFM.Periods BUFM.Periods.DividedPowers
variable [Fact p.Prime] (B : Base k D) (s : ℤ_[p] →+* W)
local notation "AA" => ring p q B
local notation "kk" => (k.codRestrict (ring p q B) (coefficient p B q))

theorem partial_witt
    (hc : IsAdicComplete (Ideal.span {(⟨k q,B.coef q⟩ : D)}) D)
    (x : AA) (m : ℕ) :
    ∃ (n : ℕ) (f : ℕ → W) (z : AA),
      x = ∑ i ∈ range n, (kk (f i) * (⟨k q^i/(i.factorial:E),gamma p B q i⟩:AA)) + (p:AA)^m*z := by
  obtain ⟨f,hf,he⟩ := (as_expansion B x.val).mp x.property
  obtain ⟨n,g,hg,h₀,h₁⟩ := DividedPowers.Null.extract hf m
  obtain ⟨y,hy⟩ := completed_sum k q B.coef B.denom hc g
  refine ⟨n,f,⟨y,g,hg,hy⟩,(AA).subtype_injective ?_⟩
  have hh := Expansion.compare (separated_powers (B.coef q) hc) (B.coef q) h₀ h₁ he hy
  rw [map_add,map_sum,map_mul,map_pow,map_natCast]
  exact hh

include s in
theorem expand_close
    (hc : IsAdicComplete (Ideal.span {(⟨k q,B.coef q⟩ : D)}) D)
    (φ : W →+* W) (F : AA →+* AA) (he : ∀ a, F (kk a)=kk (φ a))
    (hq : ∃ b : W, φ q=q^p+p*b) (x : AA) (m : ℕ) :
    ∃ (w : W) (z : AA), (m.factorial:AA)*F x = kk w + m.factorial*(p:AA)^m*z := by
  let σ := (AA).subtype.comp F
  have hf (a) : σ (kk a) = k (φ a) := by rw [show σ _ = (AA).subtype (F (kk a)) from rfl,he];rfl
  have hγ (n : ℕ) : σ (⟨k q^n/(n.factorial:E),gamma p B q n⟩:AA) =
      k (φ q)^n/(n.factorial:E) := by
    have hn : (n.factorial:E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have he' : (⟨k q^n/(n.factorial:E),gamma p B q n⟩:AA)*n.factorial=(kk q)^n := by
      apply (AA).subtype_injective
      rw [map_mul,map_natCast,map_pow]
      exact div_mul_cancel₀ _ hn
    apply (eq_div_iff hn).mpr
    have hh := congrArg σ he'
    rw [map_mul,map_natCast,map_pow,hf] at hh
    exact hh
  have h : Close k AA p m (σ x) := by
    obtain ⟨n,f,z,hz⟩ := partial_witt B hc x m
    rw [hz,map_add,map_sum,map_mul,map_pow,map_natCast]
    refine Close.add (Close.sum _ _ ?_) (Close.high (F z).property)
    intro j _
    rw [map_mul,hf,hγ]
    exact Close.mul (coefficient p B q) _ (frobenius_close B q s hq m j)
  obtain ⟨w,z,hz,h⟩ := h
  refine ⟨w,⟨z,hz⟩,(AA).subtype_injective ?_⟩
  rw [map_mul,map_natCast,map_add,map_mul,map_mul,map_natCast,map_pow,map_natCast]
  exact h


end BUFM.Periods.FilteredDescent
end

end


-- CFAS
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

open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing
attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image
attribute [local instance] wint aint

theorem witt_power (q : Witt p) : ∃ b, WittVector.frobenius q=q^p+p*b := by
  have hh : (p:Witt p) ∣ WittVector.frobenius q - q^p := by
    rw [←Ideal.mem_span_singleton,WittVector.mem_span_p_iff_coeff_zero_eq_zero,
      ←WittVector.constantCoeff_apply,map_sub,map_pow]
    exact sub_eq_zero.mpr (WittVector.coeff_frobenius_charP p q 0)
  obtain ⟨b,hb⟩ := hh
  exact ⟨b,by rw [←hb,add_sub_cancel]⟩

def denominator (p n : ℕ) := (n+1).factorial*p^n

theorem denominator_ne (p n : ℕ) [Fact p.Prime] : denominator p n ≠ 0 :=
  Nat.mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem integral_diff (F : Acris p →+* Acris p)
    (he : ∀ w, F (toA p w)=toA p (WittVector.frobenius w))
    (n : ℕ) (x : Acris p) :
    ∃ y : Acris p, F y - (p:Acris p)^n*y=(denominator p n:Acris p)*x := by
  have ht : Tails p (Acris p) :=
    complete_pd (dividedBase p) (integral_coordinates p) (witt_tails p)
  rw [denominator,Nat.cast_mul,Nat.cast_pow]
  apply clear_frobenius ht (separated_A p) F (toA p) WittVector.frobenius
    ((n+1).factorial:Acris p) (map_natCast _ _) n he (witt_difference n)
  exact fun x ↦ expand_close (dividedBase p) (scalars p) ((datum p).j_complete _)
    WittVector.frobenius F he (witt_power (ξ p)) x (n+1)


end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- CFCrystalline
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

open BUFM.Periods.FilteredDescent
attribute [local instance] fieldAlgebra char IntegralDatum.dvr_image IntegralDatum.complete_image
attribute [local instance] wint aint crystallineAlg

theorem crystalline_diff (Φ : Frobenius p) :
    ∀ x : Bcris p, ∃ y, Φ.φ y - y = x := by
  let j := Subring.inclusion (integral_le p)
  let F : Acris p →+* Acris p :=
    (((Bcris p).subtype.comp Φ.φ.toRingHom).comp j).codRestrict
      (Acris p) (fun x ↦ Φ.integral (j x) x.property)
  have e (x) : Φ.φ.toRingHom (j x) = j (F x) := rfl
  have he (w) : F (toA p w) = toA p (WittVector.frobenius w) :=
    Subtype.ext (congrArg (Bcris p).subtype (Φ.witt w))
  have hu (n : ℕ) (hn : n≠0) : IsUnit (n:Bcris p) := by
    have hh := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn : (n:ℚ_[p]) ≠ 0)).map
      (crystallineBase p)
    rwa [map_natCast] at hh
  apply localization_difference F Φ.φ.toRingHom j e p (hu _ (Fact.out : p.Prime).ne_zero)
    (j (integralT p)) (tUnit p).isUnit
  · rw [e,integral_eigen F he,map_mul,map_natCast]
  · intro x
    obtain ⟨n,hn⟩ := x.property
    refine ⟨n,⟨_,hn⟩,(Bcris p).subtype_injective ?_⟩
    rw [map_mul,map_pow]
    rfl
  intro n x
  obtain ⟨y,hy⟩ := integral_diff F he n x
  exact ⟨denominator p n,y,hu _ (denominator_ne p n),hy⟩


end Division.Fontaine.LT
end Radicals.Tilt
end BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground
end

end


-- TLattice
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

variable {F : ℤ → Submodule L (L ⊗[K] V)}
    {x : L ⊗[K] V} {q : (L ⊗[K] V) →ₗ[L] L} {d : D} {y : D ⊗[K] V}

theorem lattice_times (hd : d∈H) (hy : y∈lattice l t H f) : d • y ∈ lattice l t H f := by
  induction hy using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨n,c,hc,x,hx,rfl⟩ := hy
    rw [smul_smul]
    exact Submodule.subset_span ⟨n,d*c,by rw [mul_left_comm];exact H.mul_mem hd hc,x,hx,rfl⟩
  | zero => rw [smul_zero];exact Submodule.zero_mem _
  | add y w _ _ hy hw => rw [smul_add]; exact Submodule.add_mem _ hy hw
  | smul a y _ hy => rw [smul_comm];exact Submodule.smul_mem _ _ hy

def slot (l : L →ₐ[K] D) (t : D) (a : ℤ) (q : (L ⊗[K] V) →ₗ[L] L) :=
  t^a • contract l q

def pole (l : L →ₐ[K] D) (t : D) (a : ℤ) (x : L ⊗[K] V) :=
  t^(-a) • FilteredDescent.push l x

theorem pole_mem (ht : t ≠ 0) (hx : x∈f a) :
    pole l t a x ∈ lattice l t H f :=
  Submodule.subset_span ⟨a,t^(-a),by rw [←zpow_add₀ ht,add_neg_cancel,zpow_zero];exact H.one_mem,
    x,hx,rfl⟩

theorem pole_down (ht : t ≠ 0) (hx : x∈g (a-1)) :
    t • pole l t a x ∈ lattice l t H g := by
  rw [pole,smul_smul]
  refine Submodule.subset_span ⟨a-1,t*t^(-a),?_,x,hx,rfl⟩
  rw [←mul_assoc,←zpow_add_one₀ ht,sub_add_cancel,←zpow_add₀ ht,add_neg_cancel,zpow_zero]
  exact H.one_mem

theorem slot_pole (l : L →ₐ[K] D) (a : ℤ) (ht : t ≠ 0) (hq : q x=1) :
    slot l t a q (pole l t a x) = 1 := by
  rw [slot,pole,LinearMap.smul_apply,map_smul,contract_push,hq,map_one,smul_eq_mul,
    smul_eq_mul,mul_one,←zpow_add₀ ht,add_neg_cancel,zpow_zero]

theorem slot_subtract (hf : Antitone f) (ht : t ≠ 0)
    (hx : x∈f a) (hq : q x=1) (hk : f (a+1) ≤ LinearMap.ker q)
    (hy : y∈lattice l t H f) :
    y-slot l t a q y • pole l t a x∈lattice l t H (drop f a (LinearMap.ker q)) := by
  induction hy using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨n,c,hc,u,hu,rfl⟩ := hy
    by_cases hn : n≤a
    · have hm : u-q u • x ∈ drop f a (LinearMap.ker q) n := by
        have h := (f n).sub_mem hu ((f n).smul_mem (q u) (hf hn hx))
        rw [drop]
        split
        · exact ⟨h,LinearMap.mem_ker.mpr (by rw [map_sub,map_smul,hq,smul_eq_mul,mul_one,sub_self])⟩
        exact h
      refine Submodule.subset_span ⟨n,c,hc,_,hm,?_⟩
      rw [map_sub,smul_sub]
      change _ - c • Trivialization.push l (q u • x) = _
      rw [Canonical.push_smul,smul_smul,pole,smul_smul,slot,LinearMap.smul_apply,map_smul,
        contract_push,smul_eq_mul,smul_eq_mul,mul_comm (t^a),mul_assoc _ (t^a),
        ←zpow_add₀ ht,add_neg_cancel,zpow_zero,mul_one]
      rfl
    have he : q u=0 := hk (hf (by omega) hu)
    rw [slot,LinearMap.smul_apply,map_smul,contract_push,he,map_zero,smul_zero,smul_zero,
      zero_smul,sub_zero]
    exact Submodule.subset_span ⟨n,c,hc,u,by rw [drop,if_neg (show n≠a by omega)];exact hu,rfl⟩
  | zero => rw [map_zero,zero_smul,sub_zero];exact Submodule.zero_mem _
  | add y w _ _ hy hw =>
    rw [map_add,add_smul,add_sub_add_comm]
    exact Submodule.add_mem _ hy hw
  | smul c y _ hy =>
    rw [←IsScalarTower.algebraMap_smul D c y,map_smul,smul_eq_mul,←smul_smul,←smul_sub,
      IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ hy


end BUFM.Periods.FilteredDescent
end

end


-- IShift
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
namespace Enlargement
open TensorProduct
variable {K B L C V : Type u} [Field K] [Field B] [Field L] [Field C] [Algebra K B]
    [Algebra K L] [Algebra K C] [Algebra B C] [IsScalarTower K B C]
    [Algebra L C] [IsScalarTower K L C] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : ℤ → Submodule L (L ⊗[K] V)}
    {U : Submodule B (B ⊗[K] V)}

variable {D : Type u} [Field D] [Algebra K D] [Algebra B D] [IsScalarTower K B D]
    {l : L →ₐ[K] D} {t : D} {H : Subring D}
    {m : C →ₐ[K] D} {m' : C →ₐ[B] D}
    {g : ℤ → Submodule C (C ⊗[K] V)}

theorem enlarge_push {R : Type u} [CommRing R] [Algebra K R] [Algebra B R]
    [IsScalarTower K B R] {i : R →ₐ[K] D} {i' : R →ₐ[B] D}
    (hi : ∀ r, i' r = i r) (x : R ⊗[K] V) :
    (shrink K B D V).symm (push i x) = push i' ((shrink K B R V).symm x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a x => rw [push_tmul,expand_pure,expand_pure,push_tmul,hi]

theorem enlarge_lattice (hm : ∀ a, m' a=m a) {x : D ⊗[K] V}
    (hx : x ∈ lattice m t H g) :
    (shrink K B D V).symm x ∈ lattice m' t H (fun n ↦ expand B (g n)) := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n,c,hc,y,hy,rfl⟩ := hz
    rw [map_smul,enlarge_push hm]
    exact Submodule.subset_span ⟨n,c,hc,_,⟨_,hy,rfl⟩,rfl⟩
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [←IsScalarTower.algebraMap_smul D,map_smul,IsScalarTower.algebraMap_apply K B D,
      IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ hx

theorem shrink_lattice (hm : ∀ a, m' a=m a) (hb : ∀ a, algebraMap B D a ∈ H)
    {x : D ⊗[B] (B ⊗[K] V)} (hx : x ∈ lattice m' t H (fun n ↦ expand B (g n))) :
    shrink K B D V x ∈ lattice m t H g := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n,c,hc,_,⟨y,hy,rfl⟩,rfl⟩ := hz
    change shrink K B D V (c • push m' ((shrink K B C V).symm y)) ∈ _
    rw [map_smul,←enlarge_push hm,LinearEquiv.apply_symm_apply]
    exact Submodule.subset_span ⟨n,c,hc,y,hy,rfl⟩
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [←IsScalarTower.algebraMap_smul D,map_smul]
    exact lattice_times (hb a) hx

theorem prolong_push (hm : ∀ a, m (algebraMap L C a)=l a) (y : L ⊗[K] V) :
    push m (shrink K L C V ((1:C) ⊗ₜ[L] y)) = push l y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,tmul_add,hx,hy]
  | tmul a x => rw [shrink_pure,Algebra.smul_def,mul_one,push_tmul,push_tmul,hm]

theorem prolong_term (hm : ∀ a, m (algebraMap L C a)=l a) (hc : ∀ a, m a ∈ H)
    {n : ℤ} {b : D} (hb : t^n*b ∈ H) {y : C ⊗[K] V} (hy : y∈prolong C (f n)) :
    b • push m y ∈ lattice l t H f := by
  obtain ⟨z,hz,rfl⟩ := hy
  change b • push m (shrink K L C V z) ∈ _
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y,hy,rfl⟩ := hz
    change b • push m (shrink K L C V ((1:C) ⊗ₜ[L] y)) ∈ _
    rw [prolong_push hm]
    exact Submodule.subset_span ⟨n,b,hb,y,hy,rfl⟩
  | zero => rw [map_zero,map_zero,smul_zero];exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add,map_add,smul_add];exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have hp (z : C ⊗[K] V) : push m (a • z) = m a • push m z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add,smul_add,hx,hy]
      | tmul c v => rw [smul_tmul',smul_eq_mul,push_tmul,map_mul,push_tmul,smul_tmul',smul_eq_mul]
    rw [map_smul,hp,smul_comm]
    exact lattice_times (hc a) hx

theorem prolong_lattice (hm : ∀ a, m (algebraMap L C a)=l a) (hc : ∀ a, m a ∈ H) :
    lattice m t H (fun n ↦ prolong C (f n)) ≤ lattice l t H f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨n,b,hb,y,hy,rfl⟩
  exact prolong_term hm hc hb hy




end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- TVectors
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

variable {F : ℤ → Submodule L (L ⊗[K] V)}
    {x : L ⊗[K] V} {q : (L ⊗[K] V) →ₗ[L] L} {d : D} {y : D ⊗[K] V}

theorem Adjacent.polarized (s : Adjacent f g) (hf : Good f) (hg : Good g)
    (h : ¬f≤g) (hl : ∀ c, l c∈H) (ht : t≠0) (hp : t∈H) :
    Nonempty (Direction (lattice l t H f) (lattice l t H g) H t) := by
  obtain ⟨T,h₁,h₂⟩ := s
  obtain ⟨a,x,q,hx,hq,hk,he,hd⟩ := h₁.separate hf hg h₂.le h
  have h₀ := h₂.le (a-1) (h₁.down hf _ hx)
  have hy := pole_down (l:=l) (H:=H) ht h₀
  refine ⟨⟨pole l t a x,slot l t a q,slot_pole l a ht hq,pole_mem ht hx,hy,
    fun hm hn ↦ lattice_times hm hn,?_,?_,?_⟩⟩
  · intro y hy
    exact contract_filtered hl hf.decreasing ht hp hy (fun _ he ↦ hk he)
  · intro y hy
    obtain ⟨u,hu,hu'⟩ := lattice_depth hl hg.decreasing ht hp (q:=q) (fun _ hy ↦ he hy) hy
    exact ⟨⟨u,hu⟩,hu'⟩
  intro y hmem b hb
  have hv := slot_subtract hf.decreasing ht hx hq hk hmem
  rw [←hd,hb,mul_comm t b.val,←smul_smul] at hv
  apply lattice_mono h₂.le at hv
  have h' := (lattice l t H g).add_mem hv (lattice_times b.property hy)
  rwa [sub_add_cancel] at h'


end BUFM.Periods.FilteredDescent
end

end


-- IAcross
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
namespace Enlargement
open TensorProduct
variable {K B L C V : Type u} [Field K] [Field B] [Field L] [Field C] [Algebra K B]
    [Algebra K L] [Algebra K C] [Algebra B C] [IsScalarTower K B C]
    [Algebra L C] [IsScalarTower K L C] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : ℤ → Submodule L (L ⊗[K] V)}
    {U : Submodule B (B ⊗[K] V)}

variable {D : Type u} [Field D] [Algebra K D] [Algebra B D] [IsScalarTower K B D]
    {l : L →ₐ[K] D} {t : D} {H : Subring D}
    {m : C →ₐ[K] D} {m' : C →ₐ[B] D}
    {g : ℤ → Submodule C (C ⊗[K] V)}

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open FilteredTest FilteredTest.Operators
variable {k : Type v} [Field k] {R : Type u} [CommRing R] [Algebra K R] [Algebra B R]
    [IsScalarTower K B R] [Algebra k R] [Algebra k K] [Algebra k B]
    {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {τ : B ≃ₐ[k] B} {h : Compatible δ φ σ} {h' : Compatible δ φ τ}
    {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {e : ∀ a, τ.toRingEquiv (algebraMap K B a) = algebraMap K B (σ.toRingEquiv a)}
    {i : R →ₐ[K] D} {i' : R →ₐ[B] D}

theorem across_frob (x : R ⊗[K] V) :
    (shrink K B R V).symm (frob h ψ x) =
      frob h' (extend e ψ) ((shrink K B R V).symm x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a x => rw [frob_pure,expand_pure,expand_pure,frob_pure,extend_tmul,map_one]

theorem across_mono (x : R ⊗[K] V) :
    (shrink K B R V).symm (mono h (0 : V →ₗ[K] V) x) =
      mono h' (0 : B ⊗[K] V →ₗ[B] B ⊗[K] V) ((shrink K B R V).symm x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a x =>
    rw [mono_pure,LinearMap.zero_apply,tmul_zero,add_zero,expand_pure,expand_pure,
      mono_pure,LinearMap.zero_apply,tmul_zero,add_zero]

theorem across_solution (hi : ∀ r, i' r=i r) (hm : ∀ c, m' c=m c)
    {x : R ⊗[K] V} (hx : x≠0) (hx' : frob h ψ x=x)
    (hx'' : mono h (0 : V →ₗ[K] V) x=0)
    (hy : Filtered m t H g (FilteredDescent.push i x)) :
    ∃ z : R ⊗[B] (B ⊗[K] V), z≠0 ∧
      z ∈ space h' (extend e ψ) (0 : B ⊗[K] V →ₗ[B] B ⊗[K] V)
        i' m' (steps t H) (fun n ↦ expand B (g n)) := by
  refine ⟨(shrink K B R V).symm x,(map_ne_zero_iff _ (shrink K B R V).symm.injective).mpr hx,
    ?_,?_,?_⟩
  · rw [←across_frob (h:=h),hx']
  · rw [←across_mono (h:=h),hx'',map_zero]
  have ht := enlarge_lattice (g:=g) (t:=t) (H:=H) hm hy
  rw [enlarge_push hi] at ht
  exact (filtered_iff _).mpr ht

theorem across_cover (hi : ∀ r, i' r=i r) (hm : ∀ a, m' a=m a)
    (hl : ∀ a, m (algebraMap L C a)=l a) (hc : ∀ a, m a ∈ H)
    (hb : ∀ a, algebraMap B D a ∈ H)
    (hq : Cover h' (extend e ψ) (0 : B ⊗[K] V →ₗ[B] B ⊗[K] V) i' m' t H (ascend B C f) ⊤) :
    Cover h ψ (0 : V →ₗ[K] V) i l t H f ⊤ := by
  intro y _
  obtain ⟨z,_,hz,hz',hz''⟩ := hq ((shrink K B D V).symm y) (by rw [Submodule.baseChange_top];trivial)
  obtain ⟨x,rfl⟩ := (shrink K B R V).symm.surjective z
  refine ⟨x,by rw [Submodule.baseChange_top];trivial,?_,?_,?_⟩
  · apply (shrink K B R V).symm.injective
    rw [across_frob (h':=h') (e:=e),hz]
  · apply (shrink K B R V).symm.injective
    rw [across_mono (h':=h'),map_zero,hz']
  apply prolong_lattice (t:=t) hl hc
  have ha := shrink_lattice (g:=fun n ↦ prolong C (f n)) hm hb hz''
  rw [←enlarge_push hi,map_sub (shrink K B D V),LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at ha
  exact ha



end Enlargement
end BUFM.Periods.FilteredDescent
end

end


-- IDensity
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

attribute [local instance] Canonical.restricted Canonical.tower

def ScalarCover (δ : R →ₗ[k] R) (φ : R →ₐ[k] R) (i : R →ₐ[K] D) (H : Subring D) :=
  ∀ c : D, ∃ a : R, φ a=a ∧ δ a=0 ∧ i a - c ∈ H

theorem push_basis (i : R →ₐ[K] D) (b : Basis I R (R ⊗[K] V)) (x : D ⊗[K] V) :
    ∃ c : I → D, ∑ j, c j • FilteredDescent.push i (b j) = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨fun _ ↦ 0,by simp⟩
  | add x y hx hy =>
    obtain ⟨c,hc⟩ := hx
    obtain ⟨d,hd⟩ := hy
    exact ⟨fun j ↦ c j+d j,by simp only [add_smul,Finset.sum_add_distrib,hc,hd]⟩
  | tmul a v =>
    let q := b.repr (1 ⊗ₜ[K] v)
    refine ⟨fun j ↦ a*i (q j),?_⟩
    have he := b.sum_repr (1 ⊗ₜ[K] v)
    have hs (a : R) (x : R ⊗[K] V) :
        FilteredDescent.push i (a • x) = i a • FilteredDescent.push i x :=
      Canonical.push_smul _ _ _
    have ht := congrArg (fun z ↦ a • FilteredDescent.push i z) he
    simpa only [map_sum,hs,Finset.smul_sum,smul_smul,FilteredDescent.push_tmul,
      map_one,smul_tmul',smul_eq_mul,mul_one,q] using ht

theorem Framed.cover (hs : Framed h ψ A i l t H f) (hd : ScalarCover δ φ i H)
    (hl : ∀ x y, δ (x*y)=x*δ y+δ x*y) : Cover h ψ A i l t H f ⊤ := by
  obtain ⟨b,hb⟩ := hs
  intro y _
  obtain ⟨c,hc⟩ := push_basis i b y
  choose a hφ hδ ha using fun j ↦ hd (c j)
  refine ⟨∑ j, a j • b j,by rw [Submodule.baseChange_top];exact Submodule.mem_top,?_,?_,?_⟩
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [frob_coeff,hφ,(hb j).1]
  · rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [mono_coeff h A hl,hδ,(hb j).2.1,zero_smul,smul_zero,add_zero]
  rw [map_sum,←hc,←Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro j _
  have hh : FilteredDescent.push i (a j • b j) = i (a j) • FilteredDescent.push i (b j) :=
    Canonical.push_smul _ _ _
  rw [hh]
  have ht : FilteredDescent.push i (b j) ∈ lattice l t H f :=
    (filtered_iff _).mp (hb j).2.2
  have hr := lattice_times (ha j) ht
  have hsub (x z : D) (u : D ⊗[K] V) : (x-z) • u = x • u - z • u :=
    _root_.sub_smul x z u
  exact (congrArg (fun u ↦ u ∈ lattice l t H f)
    (hsub (i (a j)) (c j) (FilteredDescent.push i (b j)))).mp hr


end BUFM.Periods.FilteredDescent
end

end


-- KMLastRow
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

lemma level_C (j : Ix.{u} n) (x : Row K n) : level (C j x) = 0 := by
  have hx := (front j x).property j (le_refl _)
  have hc : Rankin.Pivot.Character (level (K:=K) (n:=n)) := ⟨level_add⟩
  convert hc.lower _ hx using 2
  apply Units.ext
  change _ = 1 + (Rankin.Pivot.spike j (front j x).val)ᵀ
  apply Matrix.ext;intro a b
  rw [C,col_entry,Matrix.add_apply,transpose_apply]
  by_cases hb : b = j <;> simp only [hb,front,Rankin.Pivot.spike,Matrix.of_apply,eq_self_iff_true,
    and_self,and_true,and_false,if_true,if_false]

variable {p : Ix.{u} n} {w : ℝ → ℂ}

def rowTest (T : Test K n) (p : Ix.{u} n) (w : ℝ → ℂ) (g : Ambient K n) :=
  w (level g) * T.eval (g.val p)

lemma rowTest_fixed (T : Test K n) (hp : idx p+1=n) (hw : Weight w) :
    Fixed (rowTest T p w) := by
  have hc : Continuous (fun g : Ambient K n ↦ g.val p) :=
    continuous_pi fun i ↦ Units.continuous_val.matrix_elem p i
  refine ⟨((hw.1.comp level_cont).mul (T.continuous_eval.comp hc)).measurable,
    fun j x g ↦ ?_,fun r hr g ↦ ?_⟩
  · have ht : idx j < n := j.down.isLt
    have he : (C j x*g).val p = g.val p := by
      funext i
      rw [C,col_left,if_neg (by omega),add_zero]
    rw [rowTest,rowTest,he,level_add,level_C,zero_add]
  have hr' (i : Ix.{u} n) : (diagonalEmbedding K n r).val p i =
      (1:Matrix (Ix.{u} n) (Ix.{u} n) (Adeles K)) p i := by
    change entire K (r.val p i) = _
    rw [(mira_iff.mp hr).line p i hp.ge]
    simp only [Matrix.one_apply,apply_ite (entire K),map_one,map_zero]
  rw [rowTest,rowTest,level_add,level_rational,zero_add,
    show (diagonalEmbedding K n r*g).val p = g.val p from funext fun i ↦ row_one hr']

lemma row_read (hp : idx p+1=n) (b : Face K n n) (g : Ambient K n) :
    (repr hp b*g).val p = move g (entire K ∘ b.val) := by
  funext i
  change ∑ k, entire K ((lift hp b).val p k) * g.val k i = ∑ k, entire K (b.val k) * g.val k i
  simp only [(lift_spec hp b).2]

lemma row_move (T : Test K n) (hp : idx p+1=n) (b : Face K n n) (g : Ambient K n) :
    rowTest T p w (repr hp b*g) = w (level g) * T.eval (move g (entire K ∘ b.val)) := by
  rw [rowTest,row_read hp,level_add,repr,level_rational,zero_add]

def complete (K : Type u) [Field K] (n : ℕ) : Face K n n ≃ Test.Nonzero K n :=
  ⟨fun b ↦ ⟨b.val,b.property.1⟩,fun b ↦ ⟨b.val,b.property,fun i hi ↦
    (not_le.mpr (show idx i<n from i.down.isLt) hi).elim⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩

lemma face_sum (T : Test K n) (g : Ambient K n) :
    (∑' b : Face K n n, T.eval (move g (entire K ∘ b.val))) = T.spike g :=
  ((complete K n).tsum_eq (fun x ↦ T.eval (move g (entire K ∘ x.val)))).trans (T.spike_rows g).symm

lemma face_bound (T : Test K n) (g : Ambient K n) :
    (∑' b : Face K n n, ‖T.eval (move g (entire K ∘ b.val))‖) ≤ ‖T.mass g‖ := by
  rw [T.mass_eq]
  exact Summable.tsum_subtype_le _ _ (fun _ ↦ norm_nonneg _) (T.rows_summable g).norm

def shifted (x : X.V) (a : Ambient K n) (g : Ambient K n) := sample x (g*a)

lemma shifted_auto (x : X.V) (a : Ambient K n) : Auto (Gamma K n) (shifted x a) :=
  test_auto (sample_auto _)

lemma shifted_stage (x : X.V) (a : Ambient K n) : Stage n (shifted x a) := by
  have hv : X.Vanishing := fun y ↦ X.ordinary.vanishing y.val y.property
  have he : shifted x a = Paired.translate x (split K n a) := by
    funext g;rw [shifted,sample,map_mul];rfl
  rw [he]
  exact ⟨continuous_translate x _,stable_translate x _,cusp_translate hv x _,Data.all_columns _ _⟩

lemma shifted_row (x : X.V) (a : Ambient K n) {m : ℕ} (hp : idx p+1=m)
    (b : Face K n m) (g : Ambient K n) : shifted x a (repr hp b*g) = shifted x a g :=
  shifted_auto x a ⟨_,lift hp b,rfl⟩ g

end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

variable (T : Test K n) {p : Ix.{u} n} (hp : idx p+1=n)
variable {w : ℝ → ℂ} (hw : Weight w)

lemma total_bound (T : Test K n) (g : Ambient K n) :
    (∑' b : Face K n n, ‖T.eval (move g (entire K ∘ b.val))‖ₑ) ≤ ‖T.mass g‖ₑ := by
  have hs : Summable (fun b : Face K n n ↦ ‖T.eval (move g (entire K ∘ b.val))‖) :=
    (T.rows_summable g).norm.subtype _
  simpa only [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs,ofReal_norm_eq_enorm]
    using ENNReal.ofReal_le_ofReal (face_bound T g)

lemma majorant (x : X.V) (a : Ambient K n) (g : Ambient K n)
    (R : ℝ) (hr : ‖shifted x a g‖ ≤ R) :
    (∑' b : Face K n n, ‖weighted (rowTest T p w) (shifted x a) (shifted x a) (repr hp b*g)‖ₑ) ≤
    ‖(w (level g) * T.mass g) * shifted x a g * (R:ℂ)‖ₑ := by
  have hh : ‖conj (shifted x a g)‖ₑ ≤ ‖(R:ℂ)‖ₑ := by
    rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,RCLike.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg ((norm_nonneg _).trans hr)]
    exact ENNReal.ofReal_le_ofReal hr
  simp only [weighted,pair,row_move T hp,shifted_row _ _ hp,enorm_mul,
    ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  rw [←mul_assoc]
  gcongr
  exact total_bound _ _

def summand (T : Test K n) (w : ℝ → ℂ) (x : X.V) (y : Y.V) (a b : Ambient K n)
    (g : Ambient K n) :=
  w (level g) * shifted x a g * (conj (shifted y b g) * T.spike g)

lemma sum_eq (hp : idx p+1=n) (x : X.V) (y : Y.V) (a b : Ambient K n) (g : Ambient K n) :
    (∑' z : Face K n n, weighted (rowTest T p w) (shifted x a) (shifted y b) (repr hp z*g)) =
      summand T w x y a b g := by
  simp only [weighted,pair,row_move T hp,shifted_row _ _ hp,tsum_mul_right,tsum_mul_left,face_sum,
    summand]
  ring

namespace Cell
variable (F : Cell K n)
include hw hp

theorem first_square (hx : OnUnitarySpectrum X) (x : X.V) (a : Ambient K n)
    (U : Rankin.Stages.Window (F.J n)) :
    Square (rowTest T p w) (shifted x a) (U.base (Periodic.haar K n)) := by
  let D := chart K n
  have ht := rowTest_fixed T hp hw
  have hf := shifted_stage x a
  apply (U.integrable_series (F.initial D) (F.G_rows hp) (F.law_G _).symmetric
    (ht.measurable hf hf) (ht.stationary hf hf F le_rfl)).mpr
  rw [F.base_initial]
  obtain ⟨R,_,hr⟩ := sample_cap hx x
  exact lt_of_le_of_lt (lintegral_mono (fun g ↦ majorant T hp x a g R (hr _)))
    ((T.mass_shift D hw hx x a).mul_const (R:ℂ)).hasFiniteIntegral

theorem first_pair (D : Chart K n)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (x : X.V) (y : Y.V)
    (a b : Ambient K n) (U : Rankin.Stages.Window (F.J n)) :
    (∫ g, summand T w x y a b g ∂D.μ) =
      ∫ g, weighted (rowTest T p w) (shifted x a) (shifted y b) g ∂U.base (Periodic.haar K n) := by
  have ht := rowTest_fixed T hp hw
  have hf := shifted_stage x a
  have hh := shifted_stage y b
  have he := U.series (μ:=Periodic.haar K n) (F.initial D) (F.G_rows hp) (F.law_G _).symmetric
    (ht.measurable hf hh) (ht.stationary hf hh F le_rfl)
      (Square.cross ht hf hh (F.first_square T hp hw hx x a U) (F.first_square T hp hw hy y b U))
  simp only [F.base_initial,sum_eq T hp] at he
  exact he

end Cell
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMWh
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

def wh (x : X.V) := terminal n (sample x)
def raw (x : X.V) (a : Ambient K n) := fun g ↦ wh x (g*a)

lemma raw_eq (x : X.V) (a : Ambient K n) : raw x a = terminal n (shifted x a) :=
  (terminal_translate _ _ _).symm

lemma sample_stage (x : X.V) : Stage n (sample x) := by
  simpa only [show shifted x 1 = sample x by funext g;rw [shifted,mul_one]] using shifted_stage x 1

lemma wh_stage (x : X.V) : Stage 1 (wh x) := (sample_stage x).terminal_stage X.positive le_rfl

lemma raw_stage (x : X.V) (a : Ambient K n) : Stage 1 (raw x a) := by
  rw [raw_eq]
  exact (shifted_stage x a).terminal_stage X.positive le_rfl

lemma wh_left (x : X.V) {u : Ambient K n} (hu : FormTests.UnitUpper u) (g : Ambient K n) :
    wh x (u*g) = (datum K).phase u * wh x g :=
  (wh_stage x).phase hu (agree_one hu) g

lemma wh_nonzero (hx : OnUnitarySpectrum X) {x : X.V} (h : x ≠ 0) :
    ∃ g : Ambient K n, level g = 0 ∧ wh x g ≠ 0 := by
  obtain ⟨g,hg,hu⟩ := sample_witness hx h
  obtain ⟨r,hr⟩ := (sample_stage x).terminal_nonzero X.positive le_rfl hu
  exact ⟨diagonalEmbedding K n r*g,by rw [level_add,level_rational,hg,add_zero],hr⟩

namespace Cell
variable (F : Cell K n) (T : Test K n) {p : Ix.{u} n} {w : ℝ → ℂ}

theorem unfolded (D : Chart K n) (hp : idx p + 1=n) (hw : Weight w)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (x : X.V) (y : Y.V)
    (a b : Ambient K n) (U : Rankin.Stages.Window (F.J 1)) :
    Square (rowTest T p w) (raw x a) (U.base (Periodic.haar K n)) ∧
    Square (rowTest T p w) (raw y b) (U.base (Periodic.haar K n)) ∧
    (∫ g, summand T w x y a b g ∂D.μ) =
      ∫ g, weighted (rowTest T p w) (raw x a) (raw y b) g ∂U.base (Periodic.haar K n) := by
  let V := F.cutJ n X.positive le_rfl
  have hi := F.first_square T hp hw hx x a V
  have hk := F.first_square T hp hw hy y b V
  rw [raw_eq,raw_eq,F.first_pair T hp hw D hx hy x y a b V]
  exact F.descend X.positive le_rfl (rowTest_fixed T hp hw) (shifted_stage x a)
    (shifted_stage y b) V U hi hk

theorem kernel (D : Chart K n) (hp : idx p + 1=n) (hw : Weight w)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y) (x : X.V) (y : Y.V)
    (b : Ambient K n) (U : Rankin.Stages.Window (F.J 1)) (t : ℝ) :
    (∫ g, T.kernel w x (fun h ↦ conj (shifted y b h)) t g ∂D.μ) =
      ∫ g, weighted (rowTest T p (fun s ↦ w (s-t))) (raw x 1) (raw y b) g
      ∂U.base (Periodic.haar K n) := by
  have hw' : Weight (fun s ↦ w (s-t)) := by simpa only [sub_eq_add_neg] using hw.translate (-t)
  refine Eq.trans ?_ (F.unfolded T D hp hw' hx hy x y 1 b U).2.2
  apply integral_congr_ae
  exact Eventually.of_forall fun g ↦ by simp only [Test.kernel,moment,summand,shifted,mul_one]

end Cell
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

variable {φ ψ : ℝ → ℂ}
def quotient (φ ψ : ℝ → ℂ) (t : ℝ) := φ t * conj (ψ t)

lemma phase_quotient (hφ : Phase φ) (hψ : Phase ψ) : Phase (quotient φ ψ) := by
  constructor
  · intro t;rw [quotient,norm_mul,Complex.norm_conj,hφ.unit,hψ.unit,one_mul]
  intro s t
  rw [quotient,quotient,quotient,hφ.add,hψ.add,map_mul,mul_mul_mul_comm]

lemma common_quotient (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (hφ : PhaseOf X φ) (hψ : PhaseOf Y ψ) (he : ∀ t, quotient φ ψ t = 1) : Common X Y := by
  have h : φ = ψ := by
    funext t
    have e := he t
    have hn : ψ t * conj (ψ t) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hψ.1.unit];simp
    exact mul_right_cancel₀ (right_ne_zero_of_mul (hn.trans_ne one_ne_zero)) (e.trans hn.symm)
  exact ⟨hx,hy,φ,hφ,h.symm ▸ hψ⟩

lemma bounded_conj (hy : OnUnitarySpectrum Y) (hψ : PhaseOf Y ψ)
    (y : Y.V) (b : Ambient K n) :
    Bounded (fun g ↦ conj (shifted y b g)) (fun t ↦ conj (ψ t)) := by
  obtain ⟨M,hm,h⟩ := sample_cap hy y
  refine ⟨fun r g ↦ congrArg _ (shifted_auto y b r g),
    Complex.continuous_conj.comp (shifted_stage y b).cont,
    ⟨M,hm,fun g ↦ (Complex.norm_conj _).trans_le (h _)⟩,
    ⟨fun t ↦ (Complex.norm_conj _).trans (hψ.1.unit _),fun s t ↦ by rw [hψ.1.add,map_mul]⟩,?_⟩
  intro g t
  rw [shifted,shifted,mul_assoc,←gauge_central,←mul_assoc,hψ.2,map_mul]

def chamber (T : Test K n) (W : Periodic.Window) (p : Ix.{u} n)
    (μ : Measure (Ambient K n)) (x : X.V) (y : Y.V) (b : Ambient K n) (t : ℝ) :=
  ∫ g, weighted (rowTest T p (fun s ↦ W.lifted (s-t))) (raw x 1) (raw y b) g ∂μ

namespace Cell
variable (F : Cell K n) (T : Test K n) (W : Periodic.Window) (D : Chart K n)
variable {p : Ix.{u} n} (hp : idx p + 1 = n) (U : Rankin.Stages.Window (F.J 1))

include hp in
theorem same_estimate (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (hφ : PhaseOf X φ) (hψ : PhaseOf Y ψ) (x : X.V) (y : Y.V) :
    ∃ (c : ℂ) (M : ℝ), 0 ≤ M ∧ ∀ b : Ambient K n, ∀ t : ℝ, 0 ≤ t →
      ‖chamber T W p (U.base (Periodic.haar K n)) x y b t -
        c * bracket D W.scaled x y b * Real.exp t * quotient φ ψ t‖ ≤ M := by
  obtain ⟨c,M,hM,h⟩ := T.kernel_estimate (χ:=fun t ↦ conj (ψ t)) D W.weight hx x hφ.1 (hφ.2 x)
  obtain ⟨R,hR,hr⟩ := sample_cap hy y
  refine ⟨c,M*R,mul_nonneg hM hR,fun b t ht ↦ ?_⟩
  have ha := (h _ (bounded_conj hy hψ y b) R hR (fun g ↦ (Complex.norm_conj _).trans_le
    (hr _)) t ht).2
  rw [F.kernel T D hp W.weight hx hy x y b U t] at ha
  have he : Test.residual W.lifted x (fun g ↦ conj (shifted y b g)) = density W.scaled x y b := by
    funext g; simp only [Test.residual,moment,shifted,density,Window.lifted,Window.scaled,Complex.ofReal_mul]
  rw [he] at ha
  exact ha

open CyclicForms CyclicForms.Journal

include hp in
theorem normalized_estimate (A B : IntegralSpace K n) (hg : growth A = growth B)
    (x : (Estimate.normalize A).V) (y : (Estimate.normalize B).V) :
    ∃ (φ : ℝ → ℂ) (c : Ambient K n → ℂ) (M : ℝ),
      Phase φ ∧ 0 ≤ M ∧ (¬ Isomorphic ⟨n,A⟩ ⟨n,B⟩ → (∀ t, φ t = 1) → ∀ b, c b = 0) ∧
      ∀ b : Ambient K n, ∀ t : ℝ, 0 ≤ t →
      ‖chamber T W p (U.base (Periodic.haar K n)) x y b t -
        c b * Real.exp t * φ t‖ ≤ M := by
  let hx := Estimate.norm_unitary A
  let hy := Estimate.norm_unitary B
  obtain ⟨φ,hφ,e⟩ := phase_exists hx
  obtain ⟨ψ,hψ,e'⟩ := phase_exists hy
  obtain ⟨c,M,hM,h⟩ := F.same_estimate T W (chart K n) hp U hx hy
    (φ:=φ) (ψ:=ψ) ⟨hφ,e⟩ ⟨hψ,e'⟩ x y
  refine ⟨quotient φ ψ,fun b ↦ c*bracket (chart K n) W.scaled x y b,M,phase_quotient hφ hψ,
    hM,fun hn he b ↦ ?_,h⟩
  dsimp only
  rw [orthogonal_full _ _ A B hg (common_quotient hx hy ⟨hφ,e⟩ ⟨hψ,e'⟩ he) hn,mul_zero]

end Cell
end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end


-- KMWhLinear
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
open Spectrum MeasureTheory TopologicalSpace
namespace Periodic
open AdditiveBox StandardRadical FormTests.Rectangle
open scoped ContDiff Pointwise
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {X : ClassicalSpace K n}
open Rankin.Scale Rankin.Scale.Lattice

open Rankin.Orbit Rankin.Tests.Line
open Unitarize
variable {Y : ClassicalSpace K n}
open Rankin.Stages
open scoped ENNReal
namespace Ascent
open BUFM.Fourier

variable {f h : Ambient K n → ℂ} {m : ℕ} {j : Ix.{u} n}

lemma down_add (hf : Stage (idx j+1) f) (hh : Stage (idx j+1) h) :
    down j (f+h) = down j f + down j h := by
  funext g
  let P := (datum K).segment j (idx j)
  have hf' : P.Allowed f := hf.stable.col hf.cont _
  have hh' : P.Allowed h := hh.stable.col hh.cont _
  have he := Data.avg_add (hf'.period g) (hh'.period g)
    ((hf.cont.comp (P.cont.mul continuous_const)).mul P.cθ)
    ((hh.cont.comp (P.cont.mul continuous_const)).mul P.cθ)
  refine Eq.trans ?_ he
  apply Data.avg_congr
  intro x;rw [Pi.add_apply,Pi.add_apply,add_mul]

lemma down_smul (j : Ix.{u} n) (c : ℂ) (f : Ambient K n → ℂ) :
    down j (fun g ↦ c*f g) = fun g ↦ c*down j f g := by
  funext g
  simp only [down,Data.projectColumn,Data.Flow.apply,mul_assoc,Data.avg_factor]

lemma terminal_add (hm : 0 < m) (hn : m ≤ n) (hf : Stage m f) (hh : Stage m h) :
    terminal m (f+h) = terminal m f + terminal m h := by
  induction m using Nat.strong_induction_on generalizing f h with
  | h m ih =>
    by_cases he : m = 1
    · subst m;simp only [terminal_one]
    let i := Cell.last.{u} hm hn
    have ht : idx i + 1 = m := Cell.last_spec.{u} hm hn
    have hi : 0 < idx i := by omega
    rw [←ht] at hf hh ⊢
    simp only [terminal_step hi,down_add hf hh]
    exact ih _ (by omega) hi i.down.isLt.le (hf.lower hi) (hh.lower hi)

lemma terminal_smul (m : ℕ) (c : ℂ) (f : Ambient K n → ℂ) :
    terminal m (fun g ↦ c*f g) = fun g ↦ c*terminal m f g := by
  induction m using Nat.strong_induction_on generalizing f with
  | h m ih =>
    conv_lhs => rw [terminal]
    conv_rhs => ext g;rw [terminal]
    by_cases hm : 1 < m ∧ m ≤ n
    · simp only [dif_pos hm,down_smul,ih (m-1) (by omega)]
    simp only [dif_neg hm]

lemma wh_add (x y : X.V) (g : Ambient K n) : wh (x+y) g = wh x g + wh y g :=
  congrFun (terminal_add X.positive le_rfl (sample_stage x) (sample_stage y)) g

lemma wh_smul (c : Coefficient.{u}) (x : X.V) (g : Ambient K n) :
    wh (c • x) g = c.down * wh x g := by
  unfold wh
  rw [show sample (c • x) = _ from funext (sample_smul c x),terminal_smul]

open FormTests
lemma finite_upper {a : FiniteGL K n} (ha : UnitUpper a) :
    UnitUpper (finitePart K n a) := by
  constructor
  · intro i k hk
    exact Prod.ext (Matrix.one_apply_ne (ne_of_gt hk)) (ha.below _ _ hk)
  exact fun i ↦ Prod.ext (Matrix.one_apply_eq _) (ha.diagonal i)

lemma finite_sum (a : FiniteGL K n) :
    simpleSum (finitePart K n a) = (0,simpleSum a) := by
  have h₁ : GeneralLinearGroup.map (RingHom.fst _ _) (finitePart K n a) = 1 := Units.ext rfl
  have h₂ : GeneralLinearGroup.map (RingHom.snd _ _) (finitePart K n a) = a := Units.ext rfl
  exact Prod.ext ((simpleSum_map _ _).symm.trans ((congrArg simpleSum h₁).trans simpleSum_one))
    ((simpleSum_map _ _).symm.trans (congrArg simpleSum h₂))

lemma finite_phase (a : FiniteGL K n) :
    (datum K).phase (finitePart K n a) = (traceCharacter K).ψ (simpleSum a) := by
  change (traceCharacter K).phase (simpleSum (finitePart K n a)) = _
  rw [finite_sum,FormTests.SplitPhase.phase,(traceCharacter K).zeroR,one_mul]

end Ascent
end Periodic
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

def entry (v : Place K) (n : ℕ) : Ambient K n →* LocalGL n v :=
  (projection v n).comp ((MonoidHom.snd _ _).comp (Periodic.split K n).toMonoidHom)

def placeIn (v : Place K) (n : ℕ) : LocalGL n v →* Ambient K n :=
  (Periodic.finitePart K n).comp (onePlace v n)

lemma split_finite (a : FiniteGL K n) :
    Periodic.split K n (Periodic.finitePart K n a) = (1,a) :=
  (Periodic.split K n).apply_symm_apply _

lemma entry_finite (v : Place K) (a : FiniteGL K n) :
    entry v n (Periodic.finitePart K n a) = projection v n a := by
  change projection v n (Periodic.split K n _).2 = _
  rw [split_finite]

lemma entry_here (v : Place K) (g : LocalGL n v) :
    entry v n (placeIn v n g) = g := by rw [placeIn,MonoidHom.comp_apply,entry_finite,projection_slot]

lemma entry_away {w : Place K} (h : w ≠ v) (g : LocalGL n v) :
    entry w n (placeIn v n g) = 1 := by
  rw [placeIn,MonoidHom.comp_apply,entry_finite]
  exact Units.ext (atOnePlace_ne h _)

lemma comm (v : Place K) {a : Ambient K n} (ha : entry v n a = 1) (g : LocalGL n v) :
    Commute a (placeIn v n g) := by
  apply (Periodic.split K n).injective
  rw [map_mul,map_mul,placeIn,MonoidHom.comp_apply,split_finite,Prod.mk_mul_mk]
  exact Prod.ext (by simp) (trivial_component _ ha g).eq

def atPoint (X : ClassicalSpace K n) (a : Ambient K n) : Functional X where
  toFun x := complexLift.{u} (wh x a)
  map_add' x y := by rw [wh_add,map_add]
  map_smul' c x := by
    rw [wh_smul,map_mul]
    rfl

lemma atPoint_apply (x : X.V) (a : Ambient K n) :
    evaluate (atPoint X a) x = wh x a := complexLift.{u}.symm_apply_apply _

lemma sample_action (x : X.V) (a : Ambient K n) (b : FiniteGL K n) :
    sample (X:=X) ((functions X).action b x) a = sample x (a*Periodic.finitePart K n b) := by
  rw [sample,sample,map_mul,split_finite]
  change Spectrum.ev _ _ = Spectrum.ev _ ((Periodic.split K n a).1*1,(Periodic.split K n a).2*b)
  rw [mul_one]
  rfl

lemma wh_action (x : X.V) (a : Ambient K n) (b : FiniteGL K n) :
    wh (X:=X) ((functions X).action b x) a = wh x (a*Periodic.finitePart K n b) := by
  have h : sample (X:=X) ((functions X).action b x) =
      fun g ↦ sample x (g*Periodic.finitePart K n b) := funext fun g ↦ sample_action x g b
  rw [wh,h,terminal_translate];rfl

lemma atPoint_local (x : X.V) (g : LocalGL n v) (a : Ambient K n) :
    atPoint X a ((functions X).localAt v g x) = atPoint X (a*placeIn v n g) x :=
  congrArg complexLift (wh_action x a (onePlace _ _ g))

lemma place_upper {g : LocalGL n v} (hg : UnitUpper g) : UnitUpper (placeIn v n g) := by
  apply finite_upper
  constructor
  · intro i k hk
    rw [after_off v g i k (ne_of_gt hk), hg.below i k hk,map_zero]
  exact fun i ↦ after_diag _ _ _ (hg.diagonal _)

lemma place_phase (v : Place K) (g : LocalGL n v) :
    complexLift.{u} ((AdditiveBox.datum K).phase (placeIn v n g)) = (psi (spike v (simpleSum g))).val := by
  rw [placeIn,MonoidHom.comp_apply,finite_phase]
  change (psi (firstSuperdiagonal (onePlace v n g).val)).val = _
  rw [after_super]
  rfl

lemma law (X : ClassicalSpace K n) {a : Ambient K n} (ha : entry v n a = 1) :
    LocalLaw X (atPoint X a) v 1 := by
  intro g hg x
  rw [atPoint_local,(comm v ha g).eq,Units.val_one,one_mul]
  change complexLift (wh x (placeIn v n g*a)) = _
  rw [wh_left _ (place_upper hg),map_mul,place_phase]
  rfl

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- KMCalibrate
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

variable {S : Set (Place K)} {a b : Ambient K n}

def Pure (b : Ambient K n) := (Periodic.split K n b).2 = 1

lemma Pure.entry_eq (h : Pure b) (v : Place K) : entry v n b = 1 := by
  change projection v n (Periodic.split K n b).2 = _
  unfold Pure at h;rw [h,map_one]

lemma assemble (n : ℕ) (f : ∀ v : Place K, LocalGL n v) (s : Finset (Place K))
    (h : ∀ v ∉ s, f v = 1) :
    ∃ a : Ambient K n, (Periodic.split K n a).1 = 1 ∧ ∀ v, entry v n a = f v := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨1,by simp,fun v ↦ by rw [map_one,h v (by simp)]⟩
  | @insert v s hv ih =>
    let f' := fun w ↦ if w = v then (1:LocalGL n w) else f w
    have he (w : Place K) (hw : w ∉ s) : f' w = 1 := by
      unfold f';split
      · rfl
      next e => exact h w (by simp [hw,e])
    obtain ⟨r,hr,e⟩ := ih f' he
    refine ⟨placeIn v n (f v)*r,?_,fun w ↦ ?_⟩
    · rw [map_mul,placeIn,MonoidHom.comp_apply,split_finite,Prod.fst_mul,hr,mul_one]
    rw [map_mul,e];by_cases hw : w=v
    · subst w;rw [entry_here,he v hv,mul_one]
    rw [entry_away hw,one_mul]
    exact if_neg hw

def Tuned (S : Set (Place K)) (a : Ambient K n) :=
  ∀ v : Good S, ∃ c : (panel v.val).Fˣ, PrimitiveAt v.val c ∧
    entry v.val n a = dilation (panel v.val) c n

lemma tuned_exists (S : Set (Place K)) (n : ℕ) :
    ∃ a : Ambient K n, Tuned S a ∧ (Periodic.split K n a).1 = 1 ∧
      ∀ v ∈ S, entry v n a = 1 := by
  obtain ⟨s,c,hc,h⟩ := conductor_family K
  let f := fun v ↦ if v ∈ S then (1:LocalGL n v) else dilation (panel v) (c v) n
  have he (v : Place K) (hv : v ∉ s) : f v = 1 := by
    have hd : (fun i : Ix.{u} n ↦ (c v)^i.down.rev.val) = 1 := funext fun i ↦ by rw [h v hv,one_pow];rfl
    simp only [f,dilation,hd,map_one,ite_self]
  obtain ⟨a,ha,hv⟩ := assemble n f s he
  refine ⟨a,fun v ↦ ⟨_,hc v.val,(hv v.val).trans (if_neg v.property)⟩,ha,fun v he ↦ ?_⟩
  exact (hv v).trans (if_pos he)

lemma Tuned.pure (h : Tuned S a) (e : Pure b) : Tuned S (a*b) := by
  intro v
  obtain ⟨c,hc,hv⟩ := h v
  exact ⟨c,hc,by rw [map_mul,e.entry_eq v.val,mul_one,hv]⟩

lemma primitive_here (X : ClassicalSpace K n) {c : (panel v).Fˣ} (hc : PrimitiveAt v c)
    (ha : entry v n a = dilation (panel v) c n) : Primitive X v (atPoint X a) := by
  let d := dilation (panel v) c n
  let z := placeIn v n d
  have he : entry v n (a*z⁻¹) = 1 := by
    rw [map_mul,map_inv,entry_here,ha]
    exact mul_inv_cancel _
  have hi : pull X v c (atPoint X (a*z⁻¹)) = atPoint X a := by
    apply LinearMap.ext;intro x
    change atPoint X (a*z⁻¹) ((functions X).localAt v d x) = _
    rw [atPoint_local,show placeIn v n d = z from rfl,inv_mul_cancel_right]
  rw [←hi]
  exact (pull_here c (law X he)).primitive hc

lemma Tuned.primitive (ha : Tuned S a) (X : ClassicalSpace K n) (v : Good S) :
    Primitive X v.val (atPoint X a) := by
  obtain ⟨c,hc,e⟩ := ha v
  exact primitive_here X hc e

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

variable {S : Set (Place K)} {a b : Ambient K n}

lemma wh_gauge {φ : ℝ → ℂ} (h : PhaseOf X φ) (x : X.V) (g : Ambient K n) (t : ℝ) :
    wh x (g * Periodic.gauge K n t) = φ t * wh x g := by
  have he : (fun a ↦ sample x (a*Periodic.gauge K n t)) = (fun a ↦ φ t * sample x a) :=
    funext fun a ↦ h.2 x a t
  have e := congrFun (terminal_translate n (sample x) (Periodic.gauge K n t)) g
  rw [he,terminal_smul] at e;exact e.symm

lemma pure_finite (g : Ambient K n) :
    ∃ (b : Ambient K n) (z : FiniteGL K n), Pure b ∧ b * Periodic.finitePart K n z = g := by
  let p := Periodic.split K n g
  let b := (Periodic.split K n).symm (p.1,1)
  have e : Periodic.split K n b = (p.1,1) := (Periodic.split K n).apply_symm_apply _
  refine ⟨b,p.2,by rw [Pure,e],?_⟩
  apply (Periodic.split K n).injective
  rw [map_mul,e,split_finite,Prod.mk_mul_mk,mul_one,one_mul]

lemma witness (a : Ambient K n) (hx : OnUnitarySpectrum X) :
    ∃ b : Ambient K n, Pure b ∧ Periodic.level b = 0 ∧ atPoint X (a*b) ≠ 0 := by
  obtain ⟨x,hx',h0⟩ := (Submodule.ne_bot_iff _).mp X.discrete.nonzero
  let y : X.V := ⟨x,hx'⟩
  obtain ⟨g,_,hg⟩ := wh_nonzero hx (x:=y) (fun h ↦ h0 (congrArg Subtype.val h))
  obtain ⟨b,z,hb,e⟩ := pure_finite (a⁻¹*g)
  obtain ⟨φ,hφ,hf⟩ := phase_exists hx
  let t := -Periodic.level b
  let r := Periodic.gauge K n t
  have he : a*(b*r)*Periodic.finitePart K n z = g*r := by
    rw [mul_assoc a,mul_assoc b,←gauge_central,←mul_assoc b,e,←mul_assoc a,mul_inv_cancel_left]
  refine ⟨b*r,?_,?_,fun h ↦ ?_⟩
  · unfold Pure at hb ⊢
    rw [map_mul,show r = Periodic.gauge K n t from rfl,gauge_scalar,Prod.snd_mul,hb,one_mul]
  · rw [level_add,show r = Periodic.gauge K n t from rfl,gauge_level K X.positive];exact add_neg_cancel _
  have hn := DFunLike.congr_fun h ((functions X).action z y)
  change complexLift.{u} (wh (X:=X) ((functions X).action z y) (a*(b*r))) = 0 at hn
  rw [wh_action,he,show r = Periodic.gauge K n t from rfl,wh_gauge (φ:=φ) ⟨hφ,hf⟩] at hn
  exact mul_ne_zero (norm_pos_iff.mp (show 0 < ‖φ t‖ by rw [hφ.unit];norm_num)) hg
    (complexLift.{u}.injective (hn.trans (map_zero _).symm))

structure Anchor (X : ClassicalSpace K n) (S : Set (Place K)) (a : Ambient K n) where
  x : X.V
  b : Ambient K n
  pure : Pure b
  balanced : Periodic.level b = 0
  fixed : ∀ v : Good S, PrimeEval.Fixed X v.val x
  nonzero : wh x (a*b) ≠ 0

theorem anchor (ha : Tuned S a) (hx : OnUnitarySpectrum X) (hX : Admissibility X.discrete.toMinimal)
    (hz : Spherical X S) : Nonempty (Anchor X S a) := by
  obtain ⟨b,hb,he,hn⟩ := witness a hx
  obtain ⟨x,hx',hf⟩ := selection hX hz ((ha.pure hb).primitive X) hn
  exact ⟨⟨x,b,hb,he,hf,by rw [←atPoint_apply];exact evaluate_ne hx'⟩⟩

def Anchor.seed (A : Anchor X S a) (h : Tuned S a) : Seed X S where
  test := atPoint X (a*A.b)
  vector := A.x
  primitive := (h.pure A.pure).primitive X
  fixed := A.fixed
  nonzero := fun e ↦ A.nonzero (by rw [←atPoint_apply,evaluate,e,map_zero])

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end
