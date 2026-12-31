import CoreBatch00503
import CoreBatch00505
import CoreBatch00197
import CoreBatch00190
import CoreBatch00118
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.FieldTheory.Galois.GaloisClosure
import CoreBatch00504
import BUFM.ClosedSeries
import CoreBatch00497
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic


-- Positive.CommutativityOfTheLinearSphericalAlgebraOverAValuedField
section



/-! # The spherical algebra for the full integral linear group -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {P : Panel.Place.{u}} {I J : Finset ι} {i l : ι} {j : ℕ} {a b : Chart ι P.K j}
    {g h : P.hyp ι} {s t : GL ι P.F}

variable {a₀ b₀ c₀ : P.F} {m n : ι} {D : Matrix ι ι P.F}


open scoped Classical
set_option maxHeartbeats 3600000
theorem linear_reversal (d : P.Valuation) :
    Jacquet.CosetSpace.Reversal (P.hyp ι) (invTr P ι) :=
  ⟨invTr_twice P,fun s ↦ transpose_preserves_double_cosets d s⟩

theorem linear_commutativity (d : P.Valuation) {F : Type u} [Field F]
    (a : Jacquet.CosetSpace.Spheres F (P.hyp ι)) :
    Jacquet.CosetSpace.Central a := (linear_reversal d).central a

end BUFM.Isobaric.Chamber

end
end


-- Positive.FinitenessOverTheBaseFromTheImageOfTheUniversalClosedFibre
section




/-! # The image of the special fibre detects finiteness of the universal ring -/
noncomputable section
namespace BUFM.PositiveBG.Deformation
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

variable {k W R B : Type u} [Field k] [CommRing W] [CommRing R] [CommRing B]
    {n p : ℕ} {G : Type u} [Group G] {ρ : G →* GLn n R}

open Patch Primes TameGeometry Series
set_option maxHeartbeats 3600000


variable [IsLocalRing W] [IsLocalRing R] {w : W →+* R} [IsLocalHom w]
  [IsNoetherianRing W] [IsAdicComplete (maximalIdeal W) W]
  [Finite (ResidueField W)] [Fact p.Prime] [CharP (ResidueField W) p]

include p in
theorem base_finite_of_image (h : OverRing w) (hn : 0 < n)
    (hi : ResiduallyAbsolutelyIrreducible ρ) (hl : UniqueOnFinite w ρ)
    (hf : (Set.range (change (Ideal.Quotient.mk (Ideal.map w (maximalIdeal W))) ρ)).Finite) :
    w.Finite := by
  haveI := h.complete
  haveI := h.noeth
  let I := Ideal.map w (maximalIdeal W)
  let q := Ideal.Quotient.mk I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hm : I ≤ maximalIdeal R :=
    Ideal.map_le_iff_le_comap.mpr fun a ha ↦ map_nonunit _ a ha
  haveI := Ideal.Quotient.nontrivial (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hm)
  haveI := IsLocalRing.of_surjective' q hq
  have hk : ∀ a ∈ maximalIdeal W, q (w a) = 0 := fun a ha ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem w ha)
  let j : ResidueField W →+* R ⧸ I :=
    Ideal.Quotient.lift (maximalIdeal W) (q.comp w) hk
  have hj : ∀ a, q (w a) ∈ Set.range j := fun a ↦ ⟨residue W a,rfl⟩
  obtain ⟨hno,hco,hfin,_⟩ := h.quotient hq
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hr := closed_fibre (n:=n) (p:=p) (ρ:=ρ) (q:=q) (j:=j) (w:=w)
    (@Density.absolute) hi hl.complete hq hj hf
  have hiq : RingHom.ker q = I := Ideal.mk_ker
  rw [hiq] at hr
  obtain ⟨s,hs⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  haveI : Finite (R ⧸ maximalIdeal R) := h.finite
  haveI := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) s
  exact Series.finite_fibre (Finite.of_surjective _ (Ideal.Quotient.factor_surjective hs))

end BUFM.PositiveBG.Deformation

end
end


-- Positive.TheCoefficientFormulaForSubstitutionByAPower
section




/-! # Substitution by a power of the parameter -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open PowerSeries Finset
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 390000
variable {k : Type u} [Field k] {d : ℕ} [NeZero d]
def spread (d : ℕ) (f : k⟦X⟧) : k⟦X⟧ :=
  PowerSeries.mk fun n ↦ if d ∣ n then coeff k (n / d) f else 0

omit [NeZero d] in
theorem spread_coeff (d n : ℕ) (f : k⟦X⟧) :
    coeff k n (spread d f) = if d ∣ n then coeff k (n/d) f else 0 := by
  rw [spread, coeff_mk]

theorem spread_multiple (f : k⟦X⟧) (n : ℕ) :
    coeff k (d*n) (spread d f) = coeff k n f := by
  rw [spread_coeff, if_pos (dvd_mul_right d n), Nat.mul_div_cancel_left n (NeZero.pos d)]

theorem spread_inj : Function.Injective (spread (k := k) d) := by
  intro f g h
  ext i
  rw [← spread_multiple (d:=d) f i, ← spread_multiple (d:=d) g i, h]

theorem spread_mul (f g : k⟦X⟧) :
    spread d (f*g) = spread d f * spread d g := by
  ext n
  by_cases hn : d ∣ n
  · obtain ⟨n,rfl⟩ := hn
    rw [spread_multiple, coeff_mul, coeff_mul]
    refine Finset.sum_of_injOn (fun p : ℕ × ℕ ↦ (d*p.1,d*p.2)) ?_ ?_ ?_ ?_
    · intro p _ q _ h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos d) (congrArg Prod.fst h))
        (Nat.eq_of_mul_eq_mul_left (NeZero.pos d) (congrArg Prod.snd h))
    · intro p h
      exact mem_antidiagonal.mpr ((mul_add d p.1 p.2).symm.trans
        (congrArg (d * ·) (mem_antidiagonal.mp h)))
    · rintro ⟨i,j⟩ h hnew
      by_cases hi : d ∣ i
      · by_cases hj : d ∣ j
        · obtain ⟨i,rfl⟩ := hi
          obtain ⟨j,rfl⟩ := hj
          have h₁ : d*i+d*j = d*n := mem_antidiagonal.mp h
          exfalso
          exact hnew ⟨(i,j),mem_antidiagonal.mpr
            (Nat.eq_of_mul_eq_mul_left (NeZero.pos d) ((mul_add _ _ _).trans h₁)),rfl⟩
        · simp [spread_coeff,hj]
      · simp [spread_coeff,hi]
    · intro p _
      simp only [spread_multiple]
  · rw [spread_coeff, if_neg hn, coeff_mul]
    symm
    apply sum_eq_zero
    intro p h
    by_cases hi : d ∣ p.1
    · have hj : ¬ d ∣ p.2 := fun hd ↦ hn ((mem_antidiagonal.mp h) ▸ dvd_add hi hd)
      simp [spread_coeff,hj]
    · simp [spread_coeff,hi]
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.GroupingAFormalSeriesByCongruenceClassesOfExponents
section


/-! # Separation of exponents and invariance under scaling by a root of unity -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open PowerSeries Finset
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 390000
variable {k : Type u} [Field k] {d : ℕ} [NeZero d]
theorem spread_C (a : k) : spread d (C k a) = C k a := by
  ext n
  by_cases hn : d ∣ n
  · obtain ⟨n,rfl⟩ := hn
    rw [spread_multiple, coeff_C, coeff_C]
    simp [NeZero.ne d]
  · have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero d)
    rw [spread_coeff, if_neg hn, coeff_C, if_neg hn0]

def spreadHom (k : Type u) [Field k] (d : ℕ) [NeZero d] : k⟦X⟧ →+* k⟦X⟧ where
  toFun := spread d
  map_one' := by simpa using spread_C (d:=d) (1:k)
  map_zero' := by simpa using spread_C (d:=d) (0:k)
  map_add' f g := by
    ext n
    by_cases hn : d ∣ n <;> simp [spread_coeff,hn]
  map_mul' := spread_mul

theorem spread_X : spreadHom k d X = X ^ d := by
  change spread d (X : k⟦X⟧) = X ^ d
  ext n
  by_cases hn : d ∣ n
  · obtain ⟨n,rfl⟩ := hn
    rw [spread_multiple, coeff_X, coeff_X_pow]
    simp [NeZero.ne d, eq_comm]
  · have hn0 : n ≠ d := by rintro rfl; exact hn (dvd_refl _)
    simp [spread_coeff,hn,coeff_X_pow,hn0,Ne.symm hn0]

omit [NeZero d] in
theorem scaled_fixed {ξ : k} (h : ξ ^ d = 1) (f : k⟦X⟧) :
    rescale ξ (spread d f) = spread d f := by
  ext n
  rw [coeff_rescale]
  by_cases hn : d ∣ n
  · obtain ⟨i,rfl⟩ := hn
    rw [pow_mul,h,one_pow,one_mul]
  · rw [spread_coeff,if_neg hn,mul_zero]

def part (d i : ℕ) (f : k⟦X⟧) := PowerSeries.mk fun n ↦ coeff k (d*n+i) f

theorem spread_part (f : k⟦X⟧) (n : ℕ) :
    coeff k n (spread d (part d (n % d) f) * X^(n%d)) = coeff k n f := by
  have h : n - n%d = d*(n/d) := by
    have a := Nat.mod_add_div n d
    omega
  rw [coeff_mul_X_pow', if_pos (Nat.mod_le _ _), h, spread_multiple,
    part, coeff_mk, add_comm, Nat.mod_add_div]

theorem by_residues (d : ℕ) [NeZero d] (f : k⟦X⟧) :
    ∑ i ∈ range d, spreadHom k d (part d i f) * X^i = f := by
  ext n
  rw [map_sum, Finset.sum_eq_single_of_mem (n%d) (mem_range.mpr (Nat.mod_lt n (NeZero.pos d)))]
  · exact spread_part f n
  · intro i hi he
    rw [coeff_mul_X_pow']
    split_ifs with h
    · change coeff k (n-i) (spread d _) = _
      rw [spread_coeff, if_neg]
      rintro ⟨a,ha⟩
      have hk : n = i + d*a := by omega
      exact he (by rw [hk,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hi)])
    · rfl
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.TheConstantsSurjectOntoTheResidueAtAClosedPoint
section








/-! # The constants give the full residue field at a closed point -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]
/-- At a closed point the residue map already takes all its values
on the global coordinate ring. -/
theorem onto_residue (P : Ideal S) [P.IsMaximal] :
    Function.Surjective ((residue (Localization.AtPrime P)).comp
      (algebraMap S (Localization.AtPrime P))) := by
  let A := Localization.AtPrime P
  let f := (residue A).comp (algebraMap S A)
  have ha (x : S) : f x = 0 ↔ x ∈ P :=
    (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff A P x)
  letI := Ideal.Quotient.field P
  let g := Ideal.Quotient.lift P f (fun a h ↦ (ha a).mpr h)
  intro y
  obtain ⟨y,rfl⟩ := residue_surjective (R:=A) y
  obtain ⟨a,b,rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
  obtain ⟨s,hs⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk P a / Ideal.Quotient.mk P b.val)
  refine ⟨s,?_⟩
  change g (Ideal.Quotient.mk P s) = residue A (IsLocalization.mk' A a b)
  rw [hs,map_div₀]
  change f a / f b.val = _
  rw [div_eq_iff ((ha b.val).not.mpr b.prop)]
  change _ = residue A _ * residue A _
  rw [← map_mul,IsLocalization.mk'_spec]
  rfl

theorem residue_of_constants [IsAlgClosed k] [Algebra k[X] S] [Module.Finite k[X] S]
    (P : Ideal S) [P.IsMaximal] :
    Function.Surjective ((residue (Localization.AtPrime P)).comp
      ((algebraMap S (Localization.AtPrime P)).comp ((algebraMap k[X] S).comp C))) := by
  have h₁ : (C : k →+* k[X]).FiniteType :=
    (algebraMap_finiteType_iff_algebra_finiteType (R:=k) (A:=k[X])).mpr inferInstance
  have h₂ : (algebraMap k[X] S).FiniteType :=
    algebraMap_finiteType_iff_algebra_finiteType.mpr inferInstance
  have h₃ := (h₂.comp h₁).comp_surjective (onto_residue P)
  exact (IsAlgClosed.ringHom_bijective_of_isIntegral _
    (RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr h₃).to_isIntegral).surjective

end BUFM.PoleInertia

end
end


-- Positive.TheStabilizerActsOnTheLocalRingAndItsFieldOfFractions
section








/-! # The stabilizer action at a point and on its function field -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]
theorem action_at_prime (P : Ideal S) [P.IsPrime] (a : S ≃+* S)
    (h : ∀ x, a x ∈ P ↔ x ∈ P) :
    ∃ e : Localization.AtPrime P ≃+* Localization.AtPrime P,
      ∀ x, e (algebraMap S _ x) = algebraMap S _ (a x) := by
  have he : P.primeCompl.map a.toMonoidHom = P.primeCompl := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact (h t).not.mpr ht
    · intro hx
      obtain ⟨t,rfl⟩ := a.surjective x
      exact ⟨t,(h t).not.mp hx,rfl⟩
  let A := Localization.AtPrime P
  refine ⟨IsLocalization.ringEquivOfRingEquiv A A a he,fun x ↦ ?_⟩
  exact IsLocalization.map_eq (P.primeCompl.le_comap_of_map_le he.le) x

/-- The fraction field of the local ring is the original function field. -/
theorem field_after_localization [IsDomain S] [Algebra S L] [IsFractionRing S L]
    (P : Ideal S) [P.IsPrime] :
    ∃ j : L ≃+* FractionRing (Localization.AtPrime P),
      ∀ x, j (algebraMap S L x) =
        algebraMap (Localization.AtPrime P) _ (algebraMap S _ x) := by
  let A := Localization.AtPrime P
  let i := IsFractionRing.ringEquivOfRingEquiv (K:=L) (L:=FractionRing S) (RingEquiv.refl S)
  let j := IsFractionRing.ringEquivOfRingEquiv (K:=FractionRing S) (L:=FractionRing A)
    (RingEquiv.refl A)
  refine ⟨i.trans j,fun x ↦ ?_⟩
  have hi : i (algebraMap S L x) = algebraMap S _ x :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
  rw [RingEquiv.trans_apply,hi,IsScalarTower.algebraMap_apply S A (FractionRing S)]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

theorem action_on_fractions [IsDomain S] [Algebra S L] [IsFractionRing S L]
    (P : Ideal S) [P.IsPrime] (a : S ≃+* S) (h : ∀ x, a x ∈ P ↔ x ∈ P)
    (g : L ≃+* L) (hg : ∀ s, g (algebraMap S L s) = algebraMap S L (a s)) :
    ∃ (e : Localization.AtPrime P ≃+* Localization.AtPrime P)
      (j : L ≃+* FractionRing (Localization.AtPrime P)),
      (∀ x, e (algebraMap S _ x) = algebraMap S _ (a x)) ∧
      (∀ x, j (algebraMap S L x) =
        algebraMap (Localization.AtPrime P) _ (algebraMap S _ x)) ∧
      ∀ y, j (g y) = IsFractionRing.ringEquivOfRingEquiv
        (K:=FractionRing (Localization.AtPrime P)) (L:=FractionRing (Localization.AtPrime P)) e
          (j y) := by
  obtain ⟨e,he⟩ := action_at_prime P a h
  obtain ⟨j,hj⟩ := field_after_localization (L:=L) P
  let E' := IsFractionRing.ringEquivOfRingEquiv (K:=FractionRing (Localization.AtPrime P))
    (L:=FractionRing (Localization.AtPrime P)) e
  have hc : j.toRingHom.comp g.toRingHom = E'.toRingHom.comp j.toRingHom := by
    apply IsFractionRing.ringHom_ext (A:=S)
    intro x
    change j (g (algebraMap S L x)) = E' (j (algebraMap S L x))
    rw [hg,hj,hj]
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=FractionRing (Localization.AtPrime P))
      e (algebraMap S _ x) |>.trans (congrArg (algebraMap _ _) (he x))).symm
  exact ⟨e,j,he,hj,fun y ↦ DFunLike.congr_fun hc y⟩

end BUFM.PoleInertia

end
end


-- Positive.TheLocalRingOfTheFiniteModelWithItsAction
section



/-! # The local ring of the finite model and its action -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]
/-- A branch over the origin of the inverse coordinate. -/
structure Chart (k L : Type u) [Field k] [Field L] [Algebra k[X] L] (a : L ≃ₐ[k[X]] L) where
  A : Type u
  [ring : CommRing A]
  [domain : IsDomain A]
  [dvr : IsDiscreteValuationRing A]
  c : k →+* A
  full : Function.Surjective ((residue A).comp c)
  action : A ≃+* A
  fixes : ∀ w, action (c w) = c w
  j : L ≃+* FractionRing A
  constant : ∀ w, j (algebraMap k[X] L (C w)) = algebraMap A _ (c w)
  inverse : A
  vanishes : inverse ∈ maximalIdeal A
  parameter : j (algebraMap k[X] L X) = algebraMap A _ inverse
  continued : ∀ y, j (a y) =
    IsFractionRing.ringEquivOfRingEquiv (K:=FractionRing A) (L:=FractionRing A) action (j y)

attribute [instance] Chart.ring Chart.domain Chart.dvr

theorem make_chart [IsAlgClosed k] [Algebra k[X] L] [Algebra k[X] S] [Algebra S L]
    [IsScalarTower k[X] S L] [Module.Finite k[X] S] [IsDomain S] [IsDedekindDomain S]
    [IsFractionRing S L] (P : Ideal S) [P.IsPrime] (hp : P ≠ ⊥)
    (hx : algebraMap k[X] S X ∈ P) (a : L ≃ₐ[k[X]] L) (b : S ≃ₐ[k[X]] S)
    (hb : ∀ x, b x ∈ P ↔ x ∈ P)
    (hab : ∀ x, a (algebraMap S L x) = algebraMap S L (b x)) :
    Nonempty (Chart k L a) := by
  letI : IsDiscreteValuationRing (Localization.AtPrime P) :=
    @IsDedekindDomainDvr.is_dvr_at_nonzero_prime S _ (inferInstance : IsDomain S) _ P hp inferInstance
  letI : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp
  obtain ⟨e,j,he,hj,hg⟩ := action_on_fractions P b.toRingEquiv hb a.toRingEquiv hab
  let A := Localization.AtPrime P
  let f := (algebraMap S A).comp (algebraMap k[X] S)
  have hf (x : k[X]) : e (f x) = f x :=
    (he _).trans (congrArg (algebraMap S A) (b.commutes x))
  have hi (x : k[X]) : j (algebraMap k[X] L x) = algebraMap A _ (f x) := by
    rw [IsScalarTower.algebraMap_apply k[X] S L]
    exact hj _
  exact ⟨{ A := A
           c := f.comp C
           full := residue_of_constants P
           action := e
           fixes := fun x ↦ hf _
           j := j
           constant := fun x ↦ hi _
           inverse := f X
           vanishes := (IsLocalization.AtPrime.to_map_mem_maximal_iff A P _).mpr hx
           parameter := hi X
           continued := hg }⟩

end BUFM.PoleInertia

end
end


-- Positive.ThePointOfTheNormalizationOverTheInverseCoordinate
section


/-! # Contracting a fixed prime to the normalization in a finite extension -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]
/-- Finite normalization of the affine chart in a separable extension
of the rational function field gives a discrete valuation ring. -/
theorem normalized_chart [IsAlgClosed k]
    [Algebra k[X] K] [IsFractionRing k[X] K] [Algebra k[X] L]
    [Algebra K L] [IsScalarTower k[X] K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (a : L ≃ₐ[k[X]] L)
    (P : Ideal (integralClosure k[X] L)) [P.IsPrime]
    (hx : algebraMap k[X] (integralClosure k[X] L) X ∈ P)
    (ha : ∀ x, a.mapIntegralClosure x ∈ P ↔ x ∈ P) :
    Nonempty (Chart k L a) := by
  let S := integralClosure k[X] L
  letI : Module.Finite k[X] S := IsIntegralClosure.finite k[X] K L S
  letI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain k[X] K L S
  letI : IsFractionRing S L :=
    IsIntegralClosure.isFractionRing_of_finite_extension k[X] K L S
  have hp : P ≠ ⊥ := by
    intro hh
    rw [hh] at hx
    have hz : algebraMap k[X] S X = 0 := hx
    have h : algebraMap k[X] L X = 0 := by
      rw [IsScalarTower.algebraMap_apply k[X] S L,hz,map_zero]
    rw [IsScalarTower.algebraMap_apply k[X] K L] at h
    exact X_ne_zero ((IsFractionRing.injective k[X] K)
      ((algebraMap K L).injective (h.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  exact make_chart P hp hx a a.mapIntegralClosure ha (fun _ ↦ rfl)

/-- Contract a single fixed prime to the normalized ring of any finite
Galois subextension. -/
theorem chart_over_tower [IsAlgClosed k] [Algebra k[X] K] [IsFractionRing k[X] K]
    [Algebra k[X] E] [Algebra K E] [IsScalarTower k[X] K E]
    (a : E ≃ₐ[K] E) (P : Ideal (integralClosure k[X] E)) [P.IsPrime]
    (hx : algebraMap k[X] (integralClosure k[X] E) X ∈ P)
    (ha : ∀ x, (a.restrictScalars k[X]).mapIntegralClosure x ∈ P ↔ x ∈ P)
    (L : Type u) [Field L] [Algebra K L] [Algebra k[X] L] [IsScalarTower k[X] K L]
    [Algebra L E] [IsScalarTower K L E] [FiniteDimensional K L] [IsGalois K L] :
    Nonempty (Chart k L ((a.restrictNormal L).restrictScalars k[X])) := by
  let u := (IsScalarTower.toAlgHom K L E).restrictScalars k[X]
  let f := u.mapIntegralClosure
  let Q := Ideal.comap f P
  have hq : algebraMap k[X] _ X ∈ Q := by
    change f (algebraMap k[X] _ X) ∈ P
    rwa [f.commutes]
  apply normalized_chart (K:=K) _ Q hq
  intro x
  change f _ ∈ P ↔ f x ∈ P
  rw [← ha (f x)]
  have he : f (((a.restrictNormal L).restrictScalars k[X]).mapIntegralClosure x) =
      (a.restrictScalars k[X]).mapIntegralClosure (f x) :=
    Subtype.ext (a.restrictNormal_commutes L x.val)
  rw [he]

end BUFM.PoleInertia

end
end


-- Positive.ClosedImageForContinuousMapsFromTheCompletedTensorProduct
section



/-! # Closed image in a separated target -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.LocalTensor
open AdicCompletion IsLocalRing Patch Filter
universe u
set_option maxHeartbeats 1200000

variable {B R : Type u} [CommRing B] [CommRing R] {J : Ideal B} {M : Ideal R}
    {f : B →+* R} {g : AdicCompletion J B →+* R}

theorem Extends.closed [Finite (B ⧸ J)] [IsLocalRing R] [IsHausdorff (maximalIdeal R) R]
    (h : Extends (maximalIdeal R) f g) (hj : J.FG) :
    Series.ClosedAt g.range.toAddSubgroup := by
  intro r hr
  have hs (n : ℕ) : ∃ x, r - g x ∈ maximalIdeal R ^ n := by
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := hr n
    exact ⟨a,ha⟩
  choose x hx using hs
  obtain ⟨y,hy⟩ := compact hj x
  refine ⟨y,eq_of_precisions (maximalIdeal R) fun n ↦ ?_⟩
  obtain ⟨t,ht,hn⟩ := ((hy n).and ((eventually_ge_atTop n).filter_mono track_le)).exists
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (evalₐ J n y)
  rw [h n y a ha.symm,← h n (x t) a (ht.trans ha.symm)]
  exact (Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right hn (hx t))).symm

end BUFM.PositiveBG.Deformation.LocalTensor

end
end


-- Positive.FiniteGenerationDescendsToAnyMapContainingTheCoefficients
section



/-! # Passing from a closed coefficient subring to the image of a homomorphism -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.LocalTensor
open AdicCompletion IsLocalRing Patch Filter
universe u
set_option maxHeartbeats 1200000

variable {B R : Type u} [CommRing B] [CommRing R] {J : Ideal B} {M : Ideal R}
    {f : B →+* R} {g : AdicCompletion J B →+* R}

theorem finite_if_larger (l : B →+* R) (V : Subring R) [Module.Finite V R]
    (h : V ≤ l.range) : l.Finite := by
  letI := l.toAlgebra
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := V) (M := R)
  refine Module.Finite.mk ⟨s,top_unique ?_⟩
  intro x htop
  clear htop
  have hx : x ∈ Submodule.span V (s : Set R) := hs.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a y _ hy =>
    obtain ⟨b,hb⟩ := h a.property
    change a.val * y ∈ _
    rw [← hb]
    exact (Submodule.span B (s : Set R)).smul_mem b hy

theorem contains_closure [IsLocalRing R] {s : Set R} {V : Subring R}
    (hc : Series.ClosedAt V.toAddSubgroup) (h : s ⊆ V) : closedSubring s ≤ V := by
  let I := maximalIdeal R
  letI := I.adicTopology
  letI := I.nonarchimedean
  intro x hx
  apply hc
  intro n
  have hu := (I.hasBasis_nhds_adic x).mem_of_mem (i := n) trivial
  obtain ⟨y,⟨a,ha,rfl⟩,hy⟩ := mem_closure_iff_nhds.mp
    (show x ∈ closure (Subring.closure s : Set R) from hx) _ hu
  refine ⟨x+a,Subring.closure_le.mpr h hy,?_⟩
  change x - (x+a) ∈ I^n
  simpa using (I^n).neg_mem ha

end BUFM.PositiveBG.Deformation.LocalTensor

end
end


-- Positive.AllSheetValuesLieInOneFiniteGaloisExtension
section








/-! # All values on the sheets of a cover lie in one finite Galois extension -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]
/-- One finite Galois subextension contains the values on every
element of a finite algebra of a finite family of sheets. -/
theorem all_sheet_values [Algebra K E] [IsGalois K E] [Algebra R S] [Module.Finite R S]
    {I : Type*} [Finite I] (f : I → S →+* E)
    (hc : ∀ i r, f i (algebraMap R S r) ∈ (algebraMap K E).range) :
    ∃ M : IntermediateField K E, FiniteDimensional K M ∧ IsGalois K M ∧
      ∀ i y, f i y ∈ M := by
  obtain ⟨n,x,hx⟩ := Module.Finite.exists_fin (R:=R) (M:=S)
  let u : I × Fin n → E := fun p ↦ f p.1 (x p.2)
  let B := FiniteGaloisIntermediateField.adjoin K (Set.range u)
  let M := B.toIntermediateField
  refine ⟨M,B.finiteDimensional,B.isGalois,?_⟩
  intro i y
  have hy : y ∈ Submodule.span R (Set.range x) := by rw [hx]; exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a,rfl⟩ := ht
    exact FiniteGaloisIntermediateField.subset_adjoin K (Set.range u)
      (show f i (x a) ∈ Set.range u from ⟨(i,a),rfl⟩)
  | zero => rw [map_zero]; exact M.zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact M.add_mem ha hb
  | smul r t _ ht =>
    obtain ⟨c,hc'⟩ := hc i r
    rw [Algebra.smul_def,map_mul,← hc']
    exact M.mul_mem (M.algebraMap_mem c) ht

/-- A map out of a principal open of the line has values in the
ground function field if it does so on constants and on the variable. -/
theorem ground_values [Algebra K E] [Algebra L[X] R]
    (s : L[X]) [IsLocalization.Away s R] (f : R →+* E)
    (hC : ∀ t, f (algebraMap L[X] R (C t)) ∈ (⊥ : IntermediateField K E))
    (hX : f (algebraMap L[X] R X) ∈ (⊥ : IntermediateField K E)) (r : R) :
    f r ∈ (algebraMap K E).range := by
  let M : IntermediateField K E := ⊥
  have h (x : L[X]) : f (algebraMap L[X] R x) ∈ M := by
    induction x using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add,map_add]
      exact M.add_mem ha hb
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow]
      exact M.mul_mem (hC a) (M.toSubalgebra.pow_mem hX n)
  obtain ⟨⟨x,y⟩,he⟩ := IsLocalization.surj (Submonoid.powers s) r
  have hn : f (algebraMap L[X] R y.val) ≠ 0 := ((IsLocalization.map_units R y).map f).ne_zero
  have he' : f r * f (algebraMap L[X] R y.val) = f (algebraMap L[X] R x) :=
    (map_mul _ _ _).symm.trans (congrArg f he)
  have hm : f r ∈ M := by
    rw [← mul_div_cancel_right₀ (f r) hn,he']
    exact M.div_mem (h x) (h _)
  exact IntermediateField.mem_bot.mp hm

end BUFM.PoleInertia

end
end


-- Positive.OnePrimeAndItsDecompositionGroupAtInfinity
section



/-! # One prime over infinity and its decomposition group -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]
abbrev FunctionFieldAt (k : Type u) [Field k] := FractionRing k[X]
abbrev ClosedAt (k : Type u) [Field k] := AlgebraicClosure (FunctionFieldAt k)

/-- A choice of a pole and one element of its decomposition group
over the algebraically closed constants. -/
structure Pole (k L : Type u) [Field k] [Field L] where
  i : L →+* ClosedAt k
  a : ClosedAt k ≃ₐ[FunctionFieldAt k] ClosedAt k
  P : Ideal (integralClosure k[X] (ClosedAt k))
  prime : P.IsPrime
  above : algebraMap k[X] (integralClosure k[X] (ClosedAt k)) X ∈ P
  fixed : ∀ x, (a.restrictScalars k[X]).mapIntegralClosure x ∈ P ↔ x ∈ P

variable (Z : Pole k L)

def Pole.preimage (M : IntermediateField (FunctionFieldAt k) (ClosedAt k)) :=
  M.toSubfield.comap Z.i

def Pole.onField (M : IntermediateField (FunctionFieldAt k) (ClosedAt k)) :
    Z.preimage M →+* M where
  toFun x := ⟨Z.i x.val,x.prop⟩
  map_one' := Subtype.ext (map_one Z.i)
  map_mul' x y := Subtype.ext (map_mul Z.i x.val y.val)
  map_zero' := Subtype.ext (map_zero Z.i)
  map_add' x y := Subtype.ext (map_add Z.i x.val y.val)

theorem Pole.base_mem (M : IntermediateField (FunctionFieldAt k) (ClosedAt k)) (f : k[X]) :
    algebraMap k[X] (ClosedAt k) f ∈ M := by
  rw [IsScalarTower.algebraMap_apply k[X] (FunctionFieldAt k) (ClosedAt k)]
  exact M.algebraMap_mem _

theorem Pole.above_mem (M : IntermediateField (FunctionFieldAt k) (ClosedAt k))
    (x : L) (h : algebraMap k[X] (ClosedAt k) X * Z.i x = 1) :
    x ∈ Z.preimage M := by
  change Z.i x ∈ M
  rw [eq_inv_of_mul_eq_one_right h]
  exact M.inv_mem (Pole.base_mem M _)

end BUFM.PoleInertia

end
end


-- Positive.TheFunctionFieldAndActionAboveThePoleForEachFiniteNormalSubextension
section


/-! # Constants, parameter and continuation on finite subextensions -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]
variable (Z : Pole k L) (M : IntermediateField (FunctionFieldAt k) (ClosedAt k))

theorem Pole.constant_mem (x : L) (w : k)
    (h : Z.i x = algebraMap k[X] (ClosedAt k) (C w)) : x ∈ Z.preimage M := by
  change Z.i x ∈ M
  rw [h]
  exact Pole.base_mem M _

theorem Pole.on_constant (x : Z.preimage M) (w : k)
    (h : Z.i x.val = algebraMap k[X] (ClosedAt k) (C w)) :
    Z.onField M x = algebraMap k[X] M (C w) := by
  apply Subtype.ext
  rw [IsScalarTower.algebraMap_apply k[X] (FunctionFieldAt k) M]
  exact h.trans (IsScalarTower.algebraMap_apply k[X] (FunctionFieldAt k) (ClosedAt k) _)

theorem Pole.on_parameter (x : Z.preimage M)
    (h : algebraMap k[X] (ClosedAt k) X * Z.i x.val = 1) :
    algebraMap k[X] M X * Z.onField M x = 1 := by
  apply Subtype.ext
  rw [IsScalarTower.algebraMap_apply k[X] (FunctionFieldAt k) M]
  rw [IsScalarTower.algebraMap_apply k[X] (FunctionFieldAt k) (ClosedAt k)] at h
  exact h

theorem Pole.on_sheet [Normal (FunctionFieldAt k) M] (x y : Z.preimage M)
    (h : Z.i y.val = Z.a (Z.i x.val)) :
    Z.onField M y = ((Z.a.restrictNormal M).restrictScalars k[X]) (Z.onField M x) := by
  apply Subtype.ext
  exact h.trans (Z.a.restrictNormal_commutes M (Z.onField M x)).symm

theorem Pole.has_chart [IsAlgClosed k] [FiniteDimensional (FunctionFieldAt k) M]
    [IsGalois (FunctionFieldAt k) M] :
    Nonempty (Chart k M ((Z.a.restrictNormal M).restrictScalars k[X])) := by
  letI := Z.prime
  exact chart_over_tower Z.a Z.P Z.above Z.fixed M

end BUFM.PoleInertia

end
end


-- Positive.TestingVanishingOnTwoBranchesOfTheSameFunction
section


/-! # Preservation of zeros on two branches implies field conjugacy -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open scoped BigOperators
variable {G : Type u} [Group G]
variable [Algebra K E] [Algebra R E]

/-- The scalar test at a point. Evaluate the same rational-coefficient
polynomial on two branches and compare zeros whenever both values are integral. -/
def PreservesZeros (K : Type u) [Field K] [Algebra K E]
    (P : Ideal (integralClosure R E)) (α β : E) : Prop :=
  ∀ (p : K[X]) (x y : integralClosure R E), aeval α p = x.val →
    aeval β p = y.val → x ∈ P → y ∈ P

theorem PreservesZeros.conjugate [Normal K E]
    {P : Ideal (integralClosure R E)} [P.IsPrime] {α β : E}
    (h : PreservesZeros K P α β) : ∃ τ : E ≃ₐ[K] E, τ α = β := by
  apply minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic (R:=K) β)
  by_contra hne
  have hc : IsCoprime (minpoly K β) (minpoly K α) := by
    rw [isCoprime_comm,(minpoly.irreducible (Algebra.IsIntegral.isIntegral (R:=K) α)).coprime_iff_not_dvd]
    rintro ⟨q,hq⟩
    exact hne (by rw [hq,map_mul,minpoly.aeval,zero_mul])
  obtain ⟨p,q,he⟩ := hc
  have hq := congrArg (aeval β) he
  simp only [map_add,map_mul,minpoly.aeval,mul_zero,zero_add,map_one] at hq
  exact (Ideal.ne_top_iff_one P).mp (Ideal.IsPrime.ne_top inferInstance)
    (h (q * minpoly K α) 0 1 (by rw [map_mul,minpoly.aeval,mul_zero]; rfl)
      (by rw [map_mul]; exact hq) (zero_mem _))

end BUFM.PoleInertia

end
end


-- Positive.UniformExclusionOfRootsNearASeparatingSphere
section






/-! # Separation by a sphere missing the roots in the special fibre -/
noncomputable section
namespace BUFM.PoleInertia
open Polynomial IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 450000
variable {k S L E R K : Type u} [Field k] [CommRing S] [Field L] [Field E] [CommRing R] [Field K]

open Filter Topology
/-- The value of a polynomial in two variables, with the parameter first. -/
def planeValue (P : k[X][X]) (z w : k) : k := (P.map (evalRingHom z)).eval w

theorem planeValue.cont [TopologicalSpace k] [IsTopologicalRing k] (P : k[X][X])
    {T : Type*} [TopologicalSpace T] {z w : T → k} (hz : Continuous z) (hw : Continuous w) :
    Continuous (fun t ↦ planeValue P (z t) (w t)) := by
  unfold planeValue
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add,Polynomial.eval_add]
    exact hp.add hq
  | monomial n p =>
    simp only [Polynomial.map_monomial,Polynomial.eval_monomial]
    have hc : Continuous (fun x : k ↦ evalRingHom x p) := by
      exact p.continuous_eval₂ (RingHom.id k)
    exact (hc.comp hz).mul (hw.pow n)

theorem radius_missing_the_roots (P : k[X][X]) (hp : P.Monic)
    [MetricSpace k] (x y : k) (hne : x ≠ y) :
    ∃ r : ℝ, 0 < r ∧ r < dist y x ∧
      ∀ w ∈ Metric.sphere x r, planeValue P 0 w ≠ 0 := by
  let q := P.map (evalRingHom (0 : k))
  let S := q.roots.toFinset.image (fun w ↦ dist w x)
  have h : ¬ Set.Ioo (0 : ℝ) (dist y x) ⊆ (S : Set ℝ) :=
    fun h ↦ (Set.Ioo_infinite (dist_pos.mpr hne.symm)) (S.finite_toSet.subset h)
  obtain ⟨r,hr,hout⟩ := Set.not_subset.mp h
  refine ⟨r,hr.1,hr.2,fun w hw he ↦ hout ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨w,?_,Metric.mem_sphere.mp hw⟩
  rw [Multiset.mem_toFinset,mem_roots (hp.map _).ne_zero]
  exact he

/-- A compact sphere missing the special roots still misses the roots
over every sufficiently small parameter. -/
theorem no_roots_near_the_sphere [MetricSpace k] [ProperSpace k] [IsTopologicalRing k]
    (P : k[X][X]) (x : k) (r : ℝ)
    (h : ∀ w ∈ Metric.sphere x r, planeValue P 0 w ≠ 0) :
    ∃ U ∈ 𝓝 (0 : k), ∀ z ∈ U, ∀ w ∈ Metric.sphere x r, planeValue P z w ≠ 0 := by
  let S := Metric.sphere x r
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere x r)
  let A : Set (k × S) := {t | planeValue P t.1 t.2.val = 0}
  have hc : IsClosed A := isClosed_eq
    (planeValue.cont P continuous_fst (continuous_subtype_val.comp continuous_snd)) continuous_const
  have ho : IsOpen (Prod.fst '' A)ᶜ := (isClosedMap_fst_of_compactSpace A hc).isOpen_compl
  have hn : (0 : k) ∈ (Prod.fst '' A)ᶜ := by
    rintro ⟨⟨z,w⟩,hw,hz⟩
    change z = 0 at hz
    subst z
    exact h w.val w.prop hw
  exact ⟨_,ho.mem_nhds hn,fun z hz w hw he ↦ hz ⟨(z,⟨w,hw⟩),he,rfl⟩⟩

end BUFM.PoleInertia

end
end
