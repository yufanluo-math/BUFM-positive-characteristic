import CoreBatch00352
import CoreBatch00741
import CoreBatch00375
import CoreBatch00739
import CoreBatch00748
import CoreBatch00743
import CoreBatch00726
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field


-- Positive.UnipotentPolynomialAfterExtension
section



/-! # Preservation of the full unipotent minimal polynomial under scalar extension -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Specialization SingleBlock SinglePlace
namespace RealCohomology
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
set_option maxHeartbeats 3600000


open Polynomial

variable {E F : Type u} [Field E] [Field F]

theorem block_polynomial {t : GL ι E} (h : SingleBlock.Block t) :
    minpoly E (action t) = (X - 1)^Fintype.card ι := by
  let n := Fintype.card ι
  have hp : Prime (X - 1 : E[X]) := by simpa using prime_X_sub_C (1:E)
  have hm : Monic (X - 1 : E[X]) := by simpa using monic_X_sub_C (1:E)
  have hz : aeval (action t) ((X - 1:E[X])^n) = 0 := by
    rw [map_pow,map_sub,aeval_X,map_one]
    simpa only [n,finrank_pi] using h.zero
  have hi : IsIntegral E (action t) := ⟨_,hm.pow n,hz⟩
  obtain ⟨i,hle,ha⟩ := (dvd_prime_pow hp n).mp (minpoly.dvd _ _ hz)
  have he := eq_of_monic_of_associated (minpoly.monic hi) (hm.pow i) ha
  rw [he]
  suffices i = n by rw [this]
  refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
  have h₀ := minpoly.aeval E (action t)
  rw [he,map_pow,map_sub,aeval_X,map_one] at h₀
  exact h.lower i (by rw [finrank_pi];exact hlt) h₀

theorem extend_polynomial (j : E →+* F) {t : GL ι E}
    (h : minpoly E (action t) = (X - 1)^Fintype.card ι) :
    minpoly F (action (GeneralLinearGroup.map j t)) = (X - 1)^Fintype.card ι := by
  have he := Dwork.extend_single_block (A:=t) j 1 (m:=1) (by rw [pow_one];exact minimum_block h)
  rw [one_mul,inv_one,mul_one,pow_one] at he
  exact block_polynomial he

end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.WindingAtInfinity
section



/-! # An exact uniformizer expression for the inverse of a large parameter -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

theorem integral_order {R : Type u} [CommRing R] [IsDedekindDomain R]
    {I : Ideal R} [I.IsMaximal] {t π : R} (hp : π ∈ I) (hu : π ∉ I^2)
    (hm : t ∈ I) (hn : t ≠ 0) :
    ∃ (d : ℕ) (b c : R), 0 < d ∧ b ∉ I ∧ c ∉ I ∧ t*b = π^d*c := by
  obtain ⟨d,hd,ht,h₀⟩ := positive_order hm hn
  obtain ⟨J,b,hJ,hb,hb'⟩ := complementary_factor hp hu
  have hh : t*b^d ∈ Ideal.span {π^d} := by
    rw [← Ideal.span_singleton_pow,hJ,mul_pow]
    exact Ideal.mul_mem_mul ht (Ideal.pow_mem_pow hb d)
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hh
  have h₁ : b^d ∉ I := fun h ↦ hb' (Ideal.IsPrime.mem_of_pow_mem inferInstance d h)
  refine ⟨d,b^d,c,hd,h₁,fun h ↦ remove_unit ht h₀ h₁ ?_,hc⟩
  rw [hc,pow_succ]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hp d) h

open Specialization

theorem winding {t : K} {π : OK K} (hp : π ∈ v.val) (hu : π ∉ v.val^2)
    (ht : Small v 1 t) :
    ∃ (d : ℕ) (b c : OK K), 0 < d ∧ b ∉ v.val ∧ c ∉ v.val ∧
      t⁻¹ * b.val = π.val ^ d * c.val := by
  haveI := res_max v
  haveI : IsDedekindDomain (OK K) := inferInstanceAs (IsDedekindDomain (𝓞 K))
  obtain ⟨h₀,a,b,ha,hb,h⟩ := ht
  rw [one_mul] at h
  have hn : a ≠ 0 := by
    intro e
    exact hb ((show b = 0 by apply Subtype.ext;simpa [e] using h).symm ▸ v.val.zero_mem)
  obtain ⟨d,u,c,hd,hu',hc,he⟩ := integral_order hp hu ha hn
  refine ⟨d,b*u,c,hd,?_,hc,?_⟩
  · exact fun e ↦ (v.property.1.mem_or_mem e).elim hb hu'
  change t⁻¹ * (b.val * u.val) = _
  rw [h,mul_assoc t,inv_mul_cancel_left₀ h₀]
  exact congrArg Subtype.val he

end Radical

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.KummerUnitFactorization
section


/-! # Removing the unit factor of a parameter on a Kummer cover -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

omit [NumberField K] in
theorem scalar_action (hw : Above w v) (i : Level w) {c : OK K}
    (hc : c ∉ v.val) (a : inertia w)
    {z : AlgebraicClosure K} (hz : z ^ i.degree = (emb K c).val) : actOn a.val z = z := by
  let y : AInt K := ⟨z,IsIntegral.of_pow (NeZero.pos i.degree) (hz.symm ▸ (emb K c).property)⟩
  have he : y ^ i.degree = emb K c := Subtype.ext hz
  have hn : y ∉ w := by
    intro h
    apply hc
    rw [← over hw,← he]
    exact (hw.1.pow_mem_iff_mem i.degree (NeZero.pos _)).mpr h
  have h := fixes_root (m:=i.degree) hw.1 a i.property hn
    (by rw [he,fixed_scalar])
  exact congrArg Subtype.val h

omit [NumberField K] in
theorem unit_factorization {b c π : OK K} (i : Level w) (d : ℕ)
    (hp : π ≠ 0) (hx : x ^ i.degree = emb K π) (hy : y ^ i.degree = emb K b)
    {z t : AlgebraicClosure K} (hz : z ^ i.degree = t)
    (h : t * (emb K b).val = (emb K π).val ^ d * (emb K c).val) :
    ∃ u : AlgebraicClosure K, u ^ i.degree = (emb K c).val ∧
      z * y.val = x.val ^ d * u := by
  have hn : x.val ≠ 0 := fun he ↦ scalar_nonzero hp hx (Subtype.ext he)
  refine ⟨(z*y.val) / x.val^d,?_,(mul_div_cancel₀ _ (pow_ne_zero d hn)).symm⟩
  rw [div_pow,mul_pow,hz,pow_right_comm,div_eq_iff (pow_ne_zero d (pow_ne_zero i.degree hn)),
    show y.val ^ i.degree = (emb K b).val from congrArg Subtype.val hy,
    show x.val ^ i.degree = (emb K π).val from congrArg Subtype.val hx,h,mul_comm]

end Radical

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.TameParameterAction
section


/-! # Action of inertia on every tame radical of a local parameter -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

def ActsOnRoots (t : K) (a : inertia w) (z : Deck w) : Prop :=
  ∀ (i : Level w) (r : AlgebraicClosure K), r ^ i.degree = algebraMap K _ t →
    actOn a.val r = r * (z.val i).val.val.val

omit [NumberField K] in
theorem acts_on_roots {t : K} {π b c : OK K} (d : ℕ) (hw : Above w v)
    (hp : π ≠ 0) (hb : b ∉ v.val) (hc : c ∉ v.val)
    (h : t * b.val = π.val^d * c.val) (a : inertia w) :
    ActsOnRoots t a (tame hw.1 hp a ^ d) := by
  intro i r hr
  obtain ⟨x,hx⟩ := root_int (m:=i.degree) π
  obtain ⟨y,hy⟩ := root_int (m:=i.degree) b
  have hn : y.val ≠ 0 := fun he ↦ scalar_nonzero
    (show b ≠ 0 from fun e ↦ hb (e.symm ▸ v.val.zero_mem)) hy (Subtype.ext he)
  have he := congrArg (algebraMap K (AlgebraicClosure K)) h
  rw [_root_.map_mul,_root_.map_mul,_root_.map_pow] at he
  obtain ⟨u,hu,he⟩ := unit_factorization i d hp hx hy hr he
  have h₁ := scalar_action hw i hc a hu
  have h₂ := scalar_action hw i hb a (z:=y.val) (congrArg Subtype.val hy)
  let z := (component hw.1 hp i a).val.val.val
  have h₃ : actOn a.val x.val = x.val * z := congrArg Subtype.val (component_at hp hw.1 i hx a)
  change actOn a.val r = r * z^d
  apply mul_right_cancel₀ hn
  conv_lhs => rhs; rw [← h₂]
  rw [← _root_.map_mul,he,_root_.map_mul,_root_.map_pow,h₃,h₁,mul_pow,
    mul_right_comm r,he,mul_right_comm]

end Radical

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.TameWindingFormula
section


/-! # The winding formula at the puncture without a restriction on the residue prime -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

open Specialization

theorem description {t : K} (hw : Above w v) (ht : Small v 1 t) :
    ∃ (τ : inertia w →* Deck w) (d : ℕ), Function.Surjective τ ∧
      0 < d ∧ ∀ a : inertia w, ActsOnRoots t⁻¹ a (τ a ^ d) := by
  haveI : IsDedekindDomain (OK K) := inferInstanceAs (IsDedekindDomain (𝓞 K))
  obtain ⟨π,hπ,hu⟩ := Ideal.exists_mem_pow_not_mem_pow_succ v.val
    v.property.2 v.property.1.ne_top 1
  rw [pow_one] at hπ
  have hp : π ≠ 0 := fun e ↦ hu (e.symm ▸ Ideal.zero_mem _)
  obtain ⟨d,b,c,hd,hb,hc,h⟩ := winding hπ hu ht
  exact ⟨_,d,tame_onto hw hp hπ hu,hd,acts_on_roots d hw hp hb hc h⟩

omit [NumberField K] in
theorem ActsOnRoots.unique {t : K} (ht : t ≠ 0) {a : inertia w} {y z : Deck w}
    (hy : ActsOnRoots t a y) (hz : ActsOnRoots t a z) : y = z := by
  apply Subtype.ext
  funext i
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) t)
    (NeZero.pos i.degree)
  have hn : x ≠ 0 := by
    intro h
    rw [h,zero_pow (NeZero.ne _)] at hx
    exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr ht hx.symm
  exact rootsOfUnity.coe_injective (Subtype.ext
    (mul_left_cancel₀ hn ((hy i x hx).symm.trans (hz i x hx))))

end Radical

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.FlagDeterminant
section



/-! # The determinant on an ordered flag and comparison of its common shift -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {κ : ℤ_[p] →+* D.D} {r : decomp w →* GL ι D.D} {o : Index ι}

open Pattern

def weights {R : Type u} [CommRing R] (n : ℕ) (t : R) := ∏ i : Fin n, t ^ i.val

theorem ordered_determinant {R : Type u} [CommRing R] {M : Matrix ι ι R} {a t : R}
    (h : On (upper (rankOf o)) M) (hd : ∀ i, M i i = a * t ^ (o i).val) :
    M.det = a ^ Fintype.card ι * weights (Fintype.card ι) t := by
  rw [← det_submatrix_equiv_self o.symm,det_of_upperTriangular]
  · simp only [submatrix_apply,hd,Equiv.apply_symm_apply,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,weights]
  intro i j he
  apply h
  change ¬(o (o.symm i)).val ≤ (o (o.symm j)).val
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact not_le.mpr he

variable {A : AtP p (decomp w)}

omit [NumberField K] in
theorem Frame.det (h : Frame A κ r o) (z : inertia w) :
    (r (incl w z)).val.det = (h.c z).val ^ Fintype.card ι *
      weights (Fintype.card ι) (inverseWeight κ w z).val := by
  have hd := ordered_determinant (a := (h.c z).val) (t := (inverseWeight κ w z).val)
    (h.initial.some.stable (incl w z)) (fun i ↦ by rw [h.read,Units.val_mul,Units.val_pow_eq_pow_val])
  rwa [transport_apply,Units.val_mul,Units.val_mul,det_units_conj] at hd

omit [NumberField K] in
theorem Frame.compare [Nonempty ι] (h : Frame A κ r o) {d : inertia w → D.Dˣ} (hd : Shift κ w d)
    (hw : ∀ t, residue D.D (inverseWeight κ w t).val = 1)
    {z : inertia w} (hz : ¬ IsOfFinOrder (inverseWeight κ w z))
    (he : (r (incl w z)).val.det = (d z).val ^ Fintype.card ι *
      weights (Fintype.card ι) (inverseWeight κ w z).val) : h.c = d := by
  apply h.shift.rigid hd hw hz (Fintype.card_pos (α := ι))
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
  have hn : weights (Fintype.card ι) (inverseWeight κ w z).val ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (Units.ne_zero _)
  exact mul_right_cancel₀ hn ((h.det z).symm.trans he)

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.SteinbergDeterminant
section



/-! # The determinant on an open inertia subgroup from the Steinberg comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {κ : ℤ_[p] →+* D.D} {r : decomp w →* GL ι D.D} {o : Index ι}

variable {q : GK K →* GL ι D.D} {H H' : OpenNormalSubgroup (GK K)}

open Pattern
variable {E : Type u} [Field E] {j : FractionRing D.D →+* E}

open Periods Jacquet Dwork.Correction
variable {δ : GK K →* D.Dˣ}

theorem weights.map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (t : R) :
    f (weights n t) = weights n (f t) := by simp only [weights,map_prod,map_pow]

theorem SteinbergInput.determinant [Nonempty ι] (h : SteinbergInput j κ q w δ) :
    ∃ H : OpenNormalSubgroup (GK K), ∀ t : inertia w, t.val ∈ H.toSubgroup →
      (q t.val).val.det = (δ t.val).val ^ Fintype.card ι *
        weights (Fintype.card ι) (weight κ t.val).val := by
  letI := h.fin
  have hs := split_steinberg Fintype.card_pos h.start h.step h.sum
  have he := h.periods.flag hs h.weil h.classField
  obtain ⟨H,hH⟩ := inertia_kernel h.finite h.identity
  refine ⟨H,fun t ht ↦ ?_⟩
  let o := Fintype.equivFin ι
  let ξ := fun g : decomp w ↦ j (inc D (δ g.val).val)
  obtain ⟨P,hP,hd⟩ := he.twisted o ξ
  let x := incl w t
  have hd' := ordered_determinant (o := o) (a := ξ x) (t := weightIn j κ w t) (hP x)
    (fun i ↦ (hd t i).trans (by rw [hH t ht,one_mul]))
  rw [det_mul_comm,← mul_assoc,P.val_inv,one_mul] at hd'
  apply IsFractionRing.injective D.D (FractionRing D.D)
  apply j.injective
  have hu := h.realization x
  change j.mapMatrix ((inc D).mapMatrix (q t.val).val) = ξ x • h.r x at hu
  change j (inc D _) = j (inc D _)
  rw [RingHom.map_det,RingHom.map_det,hu,hd',map_mul,map_mul,map_pow,map_pow,
    weights.map,weights.map]
  rfl

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.FrameFromPeriods
section


/-! # Identifying the common factor of an integral frame by local comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {κ : ℤ_[p] →+* D.D} {r : decomp w →* GL ι D.D} {o : Index ι}

variable {q : GK K →* GL ι D.D} {H H' : OpenNormalSubgroup (GK K)}

open Pattern
variable {E : Type u} [Field E] {j : FractionRing D.D →+* E}

open Periods Jacquet Dwork.Correction
variable {δ : GK K →* D.Dˣ}

variable {N : Type u} [Field N] [NumberField N] {w₀ : RootIdeal N}
    {u : GK N →* GL ι D.D} {ξ : GK N →* D.Dˣ}
    {φ : inertia w →* GK N} {A : AtP p (decomp w)}

omit [NumberField K] in
theorem deeper_weight (φ : inertia w →* GK N) (H : OpenNormalSubgroup (GK N))
    (he : ∃ z, ¬ IsOfFinOrder (inverseWeight κ w z)) :
    ∃ z, φ z ∈ H.toSubgroup ∧ ¬ IsOfFinOrder (inverseWeight κ w z) := by
  obtain ⟨z,hz⟩ := he
  haveI := top_group (K := N)
  haveI := compact_galois (K := N)
  haveI : H.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hi : H.toSubgroup.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  refine ⟨z ^ H.toSubgroup.index,by rw [map_pow];exact H.toSubgroup.pow_index_mem _,?_⟩
  have he : inverseWeight κ w (z ^ H.toSubgroup.index) =
      (inverseWeight κ w z) ^ H.toSubgroup.index := by
    rw [inverseWeight,inverseWeight,Subgroup.coe_pow,map_pow,← inv_pow,map_pow]
  rw [he]
  exact fun h ↦ hz (h.of_pow hi)

omit [NumberField K] in
theorem Frame.compare_periods [Nonempty ι] (h : Frame A κ r o)
    (hh : SteinbergInput j κ (twist u ξ⁻¹) w₀ 1)
    (hi : ∀ z, InertiaAt w₀ (φ z)) (hr : ∀ z, r (incl w z) = u (φ z))
    (hp : ∀ z, weight κ (φ z) = inverseWeight κ w z)
    (hs : Shift κ w (fun z ↦ ξ (φ z)))
    (hw : ∀ t, residue D.D (inverseWeight κ w t).val = 1)
    (he : ∃ z, ¬ IsOfFinOrder (inverseWeight κ w z)) :
    ∀ z, h.c z = ξ (φ z) := by
  obtain ⟨H,hH⟩ := hh.determinant
  obtain ⟨z,hz,hz'⟩ := deeper_weight φ H he
  apply congrFun (h.compare hs hw hz' ?_)
  have he' := hH ⟨φ z,hi z⟩ hz
  change ((ξ⁻¹ (φ z)).val • (u (φ z)).val).det =
    (1 : D.Dˣ).val ^ Fintype.card ι * weights (Fintype.card ι) (weight κ (φ z)).val at he'
  rw [det_smul,MonoidHom.inv_apply,Units.val_one,one_pow,one_mul,hp] at he'
  rw [hr,← he',← mul_assoc,← mul_pow,← Units.val_mul,mul_inv_cancel,Units.val_one,one_pow,one_mul]

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.LocalResidue
section



/-! # Triviality of the first digit of the local weight -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {κ : ℤ_[p] →+* D.D} {r : decomp w →* GL ι D.D} {o : Index ι}

variable {q : GK K →* GL ι D.D} {H H' : OpenNormalSubgroup (GK K)}

omit [NumberField K] in
theorem unit_weight [CharZero K] {S : Set (Place K)} {T : Type u}
    {U : Catalogue S T} {i : T} (d : PrimePlace U p i)
    (κ : ℤ_[p] →+* D.D) (z : inertia (U.w i)) :
    residue D.D (inverseWeight κ (U.w i) z).val = 1 := by
  have h : toZModPow 1 (epsilon K p (z.val)⁻¹).val = 1 :=
    congrArg Units.val (d.tame (incl _ z)⁻¹)
  rw [map_inv] at h
  obtain ⟨a,ha⟩ := CyclicUnits.one_iff.mp h
  have he := congrArg ((residue D.D).comp κ) ha
  rw [pow_one,map_sub,map_one,map_mul,map_natCast,CharP.cast_eq_zero _ p,zero_mul] at he
  exact sub_eq_zero.mp he

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.GenericFibreCoordinates
section



/-! # Coordinates of the generic fibre after extension of constants -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths
open scoped TensorProduct
open Reduction Primes
universe u
variable {R D A Ω Y : Type u} [CommRing R] [CommRing D] [CommRing A] [Field Ω]
    [Algebra R D] [Algebra R Ω] [Algebra D Ω] [IsScalarTower R D Ω] [Algebra R A]
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 330000

/-- First tensor with the enlarged constant ring, then pass to a field
containing its fraction field. -/
def genericMap (R D A Ω : Type u) [CommRing R] [CommRing D] [CommRing A] [Field Ω]
    [Algebra R D] [Algebra R Ω] [Algebra D Ω] [IsScalarTower R D Ω] [Algebra R A] :
    D ⊗[R] A →ₐ[R] Ω ⊗[R] A :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom R D Ω) (AlgHom.id R A)

theorem genericMap_injective [FaithfulSMul D Ω] [Module.Flat R A] :
    Function.Injective (genericMap R D A Ω) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := A)
    (IsScalarTower.toAlgHom R D Ω).toLinearMap (FaithfulSMul.algebraMap_injective D Ω)

theorem generic_coordinate (e : Ω ⊗[R] A ≃ₐ[Ω] (Y → Ω))
    (s : Ω ≃ₐ[D] Ω) (x y : Y)
    (h : ∀ a : A, s (e (1 ⊗ₜ[R] a) x) = e (1 ⊗ₜ[R] a) y) (b : D ⊗[R] A) :
    s (e (genericMap R D A Ω b) x) = e (genericMap R D A Ω b) y := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add b b' h₁ h₂ => simp only [map_add,Pi.add_apply,h₁,h₂]
  | tmul d a =>
    have ht : genericMap R D A Ω (d ⊗ₜ[R] a) =
        algebraMap D Ω d • ((1 : Ω) ⊗ₜ[R] a) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rfl
    rw [ht,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,s.commutes,h]

end BUFM.PositiveBG.LinePaths

end
end


-- Positive.DomainFromGeometricTransitivity
section


/-! # Geometric integrality from the orbit of one generic point -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths
open scoped TensorProduct
open Reduction Primes
universe u
variable {R D A Ω Y : Type u} [CommRing R] [CommRing D] [CommRing A] [Field Ω]
    [Algebra R D] [Algebra R Ω] [Algebra D Ω] [IsScalarTower R D Ω] [Algebra R A]
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 330000

/-- By flatness one can test equations at the generic fibre. Transitivity
then shows that even a single coordinate suffices. -/
theorem domain_of_orbit [FaithfulSMul D Ω] [Module.Flat R A] [Nonempty Y]
    (e : Ω ⊗[R] A ≃ₐ[Ω] (Y → Ω))
    (h : ∀ x y : Y, ∃ s : Ω ≃ₐ[D] Ω, ∀ a : A,
      s (e (1 ⊗ₜ[R] a) x) = e (1 ⊗ₜ[R] a) y) : IsDomain (D ⊗[R] A) := by
  obtain ⟨x⟩ := ‹Nonempty Y›
  let f := ((Pi.evalRingHom (fun _ : Y ↦ Ω) x).comp e.toRingEquiv.toRingHom).comp
    (genericMap R D A Ω).toRingHom
  apply Function.Injective.isDomain f
  intro b c hbc
  change e (genericMap R D A Ω b) x = e (genericMap R D A Ω c) x at hbc
  apply genericMap_injective (Ω := Ω)
  apply e.injective
  funext y
  obtain ⟨s,hs⟩ := h x y
  rw [← generic_coordinate e s x y hs,← generic_coordinate e s x y hs c,hbc]

theorem geometric_domain {K k : Type u} [Field K] [Field k] [Algebra K k]
    [Algebra K R] [Algebra K A] [IsScalarTower K R A]
    [Algebra (R ⊗[K] k) Ω] [IsScalarTower R (R ⊗[K] k) Ω]
    [FaithfulSMul (R ⊗[K] k) Ω] [Module.Flat R A] [Nonempty Y]
    (e : Ω ⊗[R] A ≃ₐ[Ω] (Y → Ω))
    (h : ∀ x y : Y, ∃ s : Ω ≃ₐ[R ⊗[K] k] Ω, ∀ a : A,
      s (e (1 ⊗ₜ[R] a) x) = e (1 ⊗ₜ[R] a) y) : IsDomain (A ⊗[K] k) := by
  haveI := domain_of_orbit e h
  let g := (Algebra.TensorProduct.cancelBaseChange K R R A k).symm.trans
    (Algebra.TensorProduct.comm R A (R ⊗[K] k))
  exact Function.Injective.isDomain g g.injective

end BUFM.PositiveBG.LinePaths

end
end


-- Positive.FibreAtAnAlgebraicParameter
section


/-! # Realizing each algebraic parameter over the field it generates -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths
open scoped TensorProduct Polynomial
open Reduction Primes
universe u
variable {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]
    {Y Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK K}
    {ρ : Γ →* Equiv.Perm Y} {m : ℕ} {P : LinePaths pr m}
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

/-- A path identifies a fibre of the algebra before any assertion of
geometric connectedness. -/
structure Transport {H : Type u} [Field H] [Algebra K H] (ρ : Γ →* Equiv.Perm Y)
    (T : A) (j : GK H →* Γ) (t : H) where
  e : Y ≃ {f : A →ₐ[K] AlgebraicClosure H // f T = algebraMap H _ t}
  equivariant : ∀ (g : GK H) (y : Y) (a : A),
    actOn g ((e y).val a) = (e (ρ (j g) y)).val a

theorem all_parameters [NumberField K] [Nonempty Y] {T : A}
    (fibre : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
      (W : FieldView K H) (t : H) (ht : t^m ≠ 1), Transport (K := K) ρ T (P.path W t ht) t)
    (z : AlgebraicClosure K) (hz : z^m ≠ 1) :
    ∃ f : A →ₐ[K] AlgebraicClosure K, f T = z := by
  let H := IntermediateField.adjoin K {z}
  haveI : FiniteDimensional K H :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  haveI : NumberField H := NumberField.of_module_finite K H
  let t : H := ⟨z,IntermediateField.mem_adjoin_simple_self K z⟩
  have ht : t^m ≠ 1 := fun he ↦ hz (congrArg Subtype.val he)
  obtain ⟨y⟩ := ‹Nonempty Y›
  let f := (fibre (FieldView.choose K H) t ht).e y
  let i : AlgebraicClosure H →ₐ[H] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨(i.restrictScalars K).comp f.val,?_⟩
  change i (f.val T) = z
  rw [f.property,i.commutes]
  rfl

end BUFM.PositiveBG.LinePaths

end
end


-- Positive.SmoothOverThePuncturedLine
section



/-! # Smoothness after localization and the omitted divisor -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths
open scoped TensorProduct Polynomial
open Reduction Primes
universe u
variable {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]
    {Y Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK K}
    {ρ : Γ →* Equiv.Perm Y} {m : ℕ} {P : LinePaths pr m}
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

variable {R : Type u} [CommRing R] [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    [Algebra R A] [IsScalarTower K R A]

theorem smooth_over_line (m : ℕ) [IsLocalization.Away ((Polynomial.X : K[X]) ^ m - 1) R]
    [Algebra.Etale R A] : Algebra.Smooth K A := by
  haveI : Algebra.Smooth K K[X] := {}
  haveI : Algebra.Smooth K[X] R :=
    Algebra.Smooth.of_isLocalization_Away ((Polynomial.X : K[X]) ^ m - 1)
  haveI : Algebra.Smooth K R := Algebra.Smooth.comp K K[X] R
  haveI : Algebra.Smooth R A := {
    formallySmooth :=
      (Algebra.FormallyEtale.iff_unramified_and_smooth.mp
        (inferInstance : Algebra.FormallyEtale R A)).2 }
  exact Algebra.Smooth.comp K R A

omit [Algebra K A] [Algebra K R] [IsScalarTower K K[X] R] [IsScalarTower K R A] in
theorem line_omits_roots (m : ℕ) [IsLocalization.Away ((Polynomial.X : K[X]) ^ m - 1) R] :
    IsUnit (algebraMap R A (algebraMap K[X] R Polynomial.X) ^ m - 1) := by
  have h := (IsLocalization.Away.algebraMap_isUnit
    (S := R) ((Polynomial.X : K[X]) ^ m - 1)).map (algebraMap R A)
  simpa only [map_sub,map_pow,map_one] using h

end BUFM.PositiveBG.LinePaths

end
end


-- Positive.GenericPointOfTheOpenLine
section




/-! # Geometric generic points and the fibre functor on all finite sets -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths
open scoped TensorProduct Polynomial
open Reduction Primes
universe u
variable {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]
    {Y Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK K}
    {ρ : Γ →* Equiv.Perm Y} {m : ℕ} {P : LinePaths pr m}
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

/-- R is the coordinate ring of the open line. Take Ω to be a separable
closure of the fraction field after extending the constants. A path from
the generic point gives the displayed action on the fibre functor. -/
structure GenericPoint (pr : Γ →* GK K) (m : ℕ) where
  R : Type u
  [ring : CommRing R]
  [ka : Algebra K R]
  [pol : Algebra K[X] R]
  [tower : IsScalarTower K K[X] R]
  [away : IsLocalization.Away ((Polynomial.X : K[X]) ^ m - 1) R]
  Ω : Type u
  [field : Field Ω]
  [ra : Algebra R Ω]
  [base : Algebra (R ⊗[K] AlgebraicClosure K) Ω]
  [scalar : IsScalarTower R (R ⊗[K] AlgebraicClosure K) Ω]
  [faithful : FaithfulSMul (R ⊗[K] AlgebraicClosure K) Ω]
  monodromy : (Ω ≃ₐ[R ⊗[K] AlgebraicClosure K] Ω) →* Γ
  range_eq : monodromy.range = pr.ker

attribute [instance] GenericPoint.ring GenericPoint.ka GenericPoint.pol GenericPoint.tower
  GenericPoint.away GenericPoint.field GenericPoint.ra GenericPoint.base GenericPoint.scalar
  GenericPoint.faithful

namespace GenericPoint
variable (U : GenericPoint pr m)

def parameter (A : Type u) [CommRing A] [Algebra U.R A] :=
  algebraMap U.R A (algebraMap K[X] U.R Polynomial.X)

/-- Geometric and algebraic fibres of an arbitrary finite étale algebra.
No integrality or connectedness is imposed on the total space. -/
structure Cover (P : LinePaths pr m) (ρ : Γ →* Equiv.Perm Y) where
  A : Type u
  [ring : CommRing A]
  [base : Algebra K A]
  [alg : Algebra U.R A]
  [tower : IsScalarTower K U.R A]
  [finite : Module.Finite U.R A]
  [flat : Module.Flat U.R A]
  [etale : Algebra.Etale U.R A]
  generic : U.Ω ⊗[U.R] A ≃ₐ[U.Ω] (Y → U.Ω)
  act : ∀ (s : U.Ω ≃ₐ[U.R ⊗[K] AlgebraicClosure K] U.Ω) (a : A) y, s (generic (1 ⊗ₜ[U.R] a) y) =
    generic (1 ⊗ₜ[U.R] a) (ρ (U.monodromy s) y)
  zero : Transport (K := K) ρ (U.parameter A) P.zero (0 : K)
  fibre : ∀ {H : Type u} [Field H] [NumberField H] [Algebra K H]
    (W : FieldView K H) (t : H) (ht : t^m ≠ 1),
    Transport (K := K) ρ (U.parameter A) (P.path W t ht) t

attribute [instance] Cover.ring Cover.base Cover.alg Cover.tower Cover.finite Cover.flat Cover.etale

end GenericPoint

def FiniteEtale (P : LinePaths pr m) : Prop :=
  ∃ U : GenericPoint pr m, ∀ (Y : Type u) [Finite Y] [Nonempty Y]
    (ρ : Γ →* Equiv.Perm Y), IsLocallyConstant ρ → Nonempty (U.Cover P ρ)

end BUFM.PositiveBG.LinePaths

end
end


-- Positive.EvaluationAtAllThePointsOfAFiniteEtaleAlgebra
section



/-! # Evaluation at all geometric points of an étale algebra -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 380000
namespace GeometricPoints
variable {R A B Ω Y : Type u} [CommRing R] [CommRing A] [CommRing B] [Field Ω]
    [Algebra R Ω] [Algebra R A] [Algebra Ω B]

theorem separates [IsAlgClosed Ω] [Algebra.Etale Ω B]
    {a b : B} (h : ∀ f : B →ₐ[Ω] Ω, f a = f b) : a = b := by
  obtain ⟨ι,_,L,fields,algs,e,hL⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod Ω B).mp inferInstance
  apply e.injective
  funext i
  letI := (hL i).1
  let j : L i →ₐ[Ω] Ω := IsAlgClosed.lift
  exact j.injective (h (j.comp ((Pi.evalAlgHom Ω L i).comp e.toAlgHom)))

theorem separator (f g : B →ₐ[Ω] Ω) (h : f ≠ g) :
    ∃ b : B, f b = 1 ∧ g b = 0 := by
  obtain ⟨a,ha⟩ : ∃ a, f a ≠ g a := by
    by_contra! he
    exact h (AlgHom.ext he)
  refine ⟨(a - algebraMap Ω B (g a))*algebraMap Ω B (f a - g a)⁻¹,?_,?_⟩
  · rw [map_mul,map_sub,f.commutes,f.commutes]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr ha)
  · rw [map_mul,map_sub,g.commutes]
    exact (congrArg (· * g (algebraMap Ω B (f a - g a)⁻¹)) (sub_self (g a))).trans (zero_mul _)

theorem indicator [Fintype Y] {f : Y → B →ₐ[Ω] Ω} (hf : Function.Injective f) (y : Y) :
    ∃ b : B, f y b = 1 ∧ ∀ z, z ≠ y → f z b = 0 := by
  have h (z : Y) : ∃ b : B, f y b = 1 ∧ (z ≠ y → f z b = 0) := by
    by_cases hzy : z = y
    · exact ⟨1,map_one _,fun hn ↦ (hn hzy).elim⟩
    obtain ⟨b,hb,hz⟩ := separator (f y) (f z) (hf.ne (Ne.symm hzy))
    exact ⟨b,hb,fun _ ↦ hz⟩
  choose b h₁ h₀ using h
  refine ⟨∏ z, b z,?_,fun z hz ↦ ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun z _ ↦ h₁ z
  · rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ z) (h₀ z hz)

theorem interpolate [Finite Y] {f : Y → B →ₐ[Ω] Ω} (hf : Function.Injective f) (v : Y → Ω) :
    ∃ a : B, ∀ y, f y a = v y := by
  letI := Fintype.ofFinite Y
  choose b h₁ h₀ using indicator hf
  refine ⟨∑ y, algebraMap Ω B (v y) * b y, fun y ↦ ?_⟩
  rw [map_sum, Finset.sum_eq_single y]
  · rw [map_mul,(f y).commutes,h₁,mul_one]
    rfl
  · intro z _ hz
    rw [map_mul,h₀ z y hz.symm,mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim
end GeometricPoints
end BUFM.PositiveBG.LinePaths

end
end


-- Positive.TheGeometricGenericFibreAsAFunctionAlgebra
section


/-! # The geometric generic fibre as the function algebra of its points -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 380000
namespace GeometricPoints
variable {R A B Ω Y : Type u} [CommRing R] [CommRing A] [CommRing B] [Field Ω]
    [Algebra R Ω] [Algebra R A] [Algebra Ω B]

open Algebra.TensorProduct

def extend (f : A →ₐ[R] Ω) : Ω ⊗[R] A →ₐ[Ω] Ω :=
  Algebra.TensorProduct.lift (AlgHom.id Ω Ω) f (fun _ _ ↦ Commute.all _ _)

theorem extend_on (f : A →ₐ[R] Ω) (a : A) :
    extend f (1 ⊗ₜ[R] a) = f a := by
  rw [extend,lift_tmul,map_one,one_mul]

def points : (A →ₐ[R] Ω) ≃ (Ω ⊗[R] A →ₐ[Ω] Ω) where
  toFun := extend
  invFun f := (f.restrictScalars R).comp includeRight
  left_inv f := AlgHom.ext (extend_on f)
  right_inv f := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro x
      exact (AlgHom.commutes _ x).trans (AlgHom.commutes _ x).symm
    · exact AlgHom.ext (extend_on ((f.restrictScalars R).comp includeRight))

variable [IsAlgClosed Ω] [Algebra.Etale R A] [Finite Y]

def functions (e : Y ≃ (A →ₐ[R] Ω)) : Ω ⊗[R] A ≃ₐ[Ω] (Y → Ω) := by
  let E := e.trans points
  refine AlgEquiv.ofBijective (Pi.algHom Ω (fun _ : Y ↦ Ω) E) ⟨?_,?_⟩
  · intro a b h
    refine separates (Ω := Ω) fun g ↦ ?_
    obtain ⟨y,rfl⟩ := E.surjective g
    exact congrFun h y
  · intro v
    obtain ⟨a,ha⟩ := interpolate E.injective v
    exact ⟨a,funext ha⟩

theorem eval_on_section (e : Y ≃ (A →ₐ[R] Ω)) (a : A) (y : Y) :
    functions e (1 ⊗ₜ[R] a) y = e y a :=
  extend_on (e y) a
end GeometricPoints
end BUFM.PositiveBG.LinePaths

end
end
