import BUFM.CompactDecomposition
import BUFM.ConjugateInertia
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Invariant
import BUFM.ViewCyclotomy
import Mathlib.FieldTheory.Finite.Basic
import BUFM.DecompositionFlags
import BUFM.FiniteInertiaSupport
import BUFM.ConjugatedPrime
import Mathlib.NumberTheory.PrimesCongruentOne
import CoreBatch00106


-- Positive.IntegralFiniteLevels
section





/-! # Each finite family of algebraic integers descends to a finite Galois extension -/
noncomputable section
namespace BUFM.Primes.IntegralLevels
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField IntermediateField
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {l w : RootIdeal K}
set_option synthInstance.maxHeartbeats 160000


abbrev Layer (K : Type u) [Field K] := IntermediateField K (AlgebraicClosure K)

variable (E : Layer K)

omit [NumberField K] in
def embed : 𝓞 E →+* AInt K where
  toFun x := ⟨x.val.val,(isIntegral_algebraMap_iff (algebraMap E (AlgebraicClosure K)).injective).mpr
    x.property⟩
  map_one' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem layer_of_finset (s : Finset (AInt K)) :
    ∃ E : Layer K, FiniteDimensional K E ∧ IsGalois K E ∧
      ∀ x ∈ s, ∃ y : 𝓞 E, embed E y = x := by
  let S := Subtype.val '' (s : Set (AInt K))
  haveI : Finite S := (s.finite_toSet.image Subtype.val).to_subtype
  let F := IntermediateField.adjoin K S
  haveI : FiniteDimensional K F :=
    IntermediateField.finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  let E := normalClosure K F (AlgebraicClosure K)
  haveI : FiniteDimensional K E := by unfold E; infer_instance
  haveI : IsGalois K E := by unfold E; infer_instance
  refine ⟨E,inferInstance,inferInstance,?_⟩
  intro x hx
  have hx' : x.val ∈ F := IntermediateField.subset_adjoin K S ⟨x,hx,rfl⟩
  let y : E := ⟨x.val,le_normalClosure F hx'⟩
  have hy : IsIntegral ℤ y :=
    (isIntegral_algebraMap_iff (algebraMap E (AlgebraicClosure K)).injective).mp x.property
  exact ⟨⟨y,hy⟩,Subtype.ext rfl⟩

end BUFM.Primes.IntegralLevels

end
end


-- Positive.IntegralTransport
section


/-! # Lifting compatible finite tests at all prolongations -/
noncomputable section
namespace BUFM.Primes.IntegralLevels
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField IntermediateField
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {l w : RootIdeal K}
set_option synthInstance.maxHeartbeats 160000


variable {E : Layer K} [IsGalois K E]

theorem lift_automorphism (a : 𝓞 E ≃ₐ[𝓞 K] 𝓞 E) :
    ∃ g : GK K, ∀ x : 𝓞 E, applyInt g (embed E x) = embed E (a x) := by
  obtain ⟨b,rfl⟩ := (galRestrict (𝓞 K) K E (𝓞 E)).surjective a
  obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K) b
  refine ⟨g,fun x ↦ Subtype.ext ?_⟩
  change g (x.val : AlgebraicClosure K) = algebraMap E (AlgebraicClosure K)
    (algebraMap (𝓞 E) E (galRestrict (𝓞 K) K E (𝓞 E) b x))
  rw [algebraMap_galRestrict_apply,← hg]
  exact (AlgEquiv.restrictNormalHom_apply E g x.val).symm

theorem simultaneous (P : AInt K → AInt K → Prop)
    (h : ∀ (E : Layer K) [FiniteDimensional K E] [IsGalois K E],
      ∃ a : 𝓞 E ≃ₐ[𝓞 K] 𝓞 E, ∀ x, P (embed E x) (embed E (a x))) :
    ∃ g : GK K, ∀ x, P x (applyInt g x) := by
  haveI := Reduction.compact_galois (K := K)
  let U (x : AInt K) := {g : GK K | P x (applyInt g x)}
  have hc (x) : IsClosed (U x) := by
    apply isClosed_of_closure_subset
    intro g hg
    obtain ⟨T,ht,hi,he⟩ := open_apply g x
    obtain ⟨a,ha,hm⟩ := mem_closure_iff.mp hg T ht hi
    change P _ _
    rw [← he _ ha]
    exact hm
  suffices ∀ s : Finset (AInt K), ((Set.univ : Set (GK K)) ∩ ⋂ x ∈ s, U x).Nonempty by
    obtain ⟨g,_,hg⟩ := isCompact_univ.inter_iInter_nonempty U hc this
    exact ⟨g,Set.mem_iInter.mp hg⟩
  intro s
  obtain ⟨E,he,hg,hx⟩ := layer_of_finset s
  obtain ⟨a,ha⟩ := h E
  obtain ⟨g,hg⟩ := lift_automorphism a
  refine ⟨g,Set.mem_univ _,Set.mem_iInter₂.mpr ?_⟩
  intro x hi
  obtain ⟨y,rfl⟩ := hx x hi
  change P _ _
  rw [hg]
  exact ha _

end BUFM.Primes.IntegralLevels

end
end


-- Positive.MoveProlongation
section



/-! # Transitivity on primes in the algebraic closure from the finite Galois action -/
noncomputable section
namespace BUFM.Primes.IntegralLevels
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField IntermediateField
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {l w : RootIdeal K}
set_option synthInstance.maxHeartbeats 160000


open scoped Pointwise
variable (E : Layer K)

abbrev atFinite (w : RootIdeal K) := Ideal.comap (embed E) w

omit [NumberField K] in
theorem under (h : Above w v) : Ideal.under (𝓞 K) (atFinite E w) = v.val := by
  ext x
  change embed E (algebraMap (𝓞 K) (𝓞 E) x) ∈ w ↔ x ∈ v.val
  rw [h.2]
  constructor
  · intro hx
    exact ⟨_,hx,rfl⟩
  rintro ⟨y,hy,he⟩
  exact (show y = embed E (algebraMap (𝓞 K) (𝓞 E) x) from Subtype.ext he) ▸ hy

theorem finite_coefficient [FiniteDimensional K E] (h : Above w v) :
    Finite (𝓞 E ⧸ atFinite E w) := by
  haveI := NumberField.of_module_finite K E
  apply Ideal.finiteQuotientOfFreeOfNeBot
  intro he
  have hu := under E h
  rw [he, Ideal.under_bot] at hu
  exact v.property.2 hu.symm

theorem finite_aut [FiniteDimensional K E] : Finite (𝓞 E ≃ₐ[𝓞 K] 𝓞 E) :=
  Finite.of_surjective _ (galRestrict (𝓞 K) K E (𝓞 E)).surjective

theorem transitive : TransitivePrimes K := by
  intro v l w hl hw
  apply simultaneous (P := fun x y ↦ y ∈ w ↔ x ∈ l)
  intro E hE hG
  haveI := NumberField.of_module_finite K E
  haveI := finite_aut E
  haveI := Algebra.isInvariant_of_isGalois' (𝓞 K) K E (𝓞 E)
  haveI : (atFinite E l).IsPrime := hl.1.comap _
  haveI : (atFinite E w).IsPrime := hw.1.comap _
  obtain ⟨a,ha⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 E)
    (𝓞 E ≃ₐ[𝓞 K] 𝓞 E) (atFinite E l) (atFinite E w) ((under E hl).trans (under E hw).symm)
  refine ⟨a,fun x ↦ ?_⟩
  change a • x ∈ atFinite E w ↔ x ∈ atFinite E l
  rw [ha, Ideal.smul_mem_pointwise_smul_iff]

end BUFM.Primes.IntegralLevels

end
end


-- Positive.ConjugateReductions
section



/-! # Conjugacy of reductions via a characteristic polynomial in two variables -/
noncomputable section
namespace BUFM.Primes.Rational
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField IntermediateField
set_option synthInstance.maxHeartbeats 180000

open Polynomial MulSemiringAction
variable {R : Type u} [CommRing R] {D : Type v} [CommRing D] [IsDomain D]
    (G : Type w) [Group G] [Finite G] [MulSemiringAction G R]

/-- Encode a possible witness against each group element as a different
coefficient. A single characteristic polynomial then tests all witnesses. -/
theorem conjugate (f h : R →+* D) (H : ∀ x : R, (∀ g : G, g • x = x) → f x = h x) :
    ∃ g : G, ∀ x, f (g • x) = h x := by
  classical
  letI := Fintype.ofFinite G
  by_contra! bad
  choose x hx using bad
  let e := Fintype.equivFin G
  let b : R[X] := ∑ g, monomial (e g).val (x g)
  have hb (g : G) : b.coeff (e g).val = x g := by
    simp only [b, finset_sum_coeff, coeff_monomial, Fin.val_inj, e.injective.eq_iff]
    simp
  let P := MulSemiringAction.charpoly G b
  have hm : P.map (mapRingHom f) = P.map (mapRingHom h) := by
    apply Polynomial.ext
    intro i
    rw [coeff_map, coeff_map]
    change (P.coeff i).map f = (P.coeff i).map h
    apply Polynomial.ext
    intro j
    rw [coeff_map, coeff_map]
    apply H
    intro g
    rw [← coeff_smul, smul_coeff_charpoly]
  have hp : eval (b.map h) (P.map (mapRingHom f)) = 0 := by
    rw [hm]
    simp only [P, charpoly_eq, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
      eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero_iff.mpr ⟨1, Finset.mem_univ _, by rw [one_smul]; exact sub_self _⟩
  simp only [P, charpoly_eq, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    eval_prod, eval_sub, eval_X, eval_C] at hp
  obtain ⟨g,_,hg⟩ := Finset.prod_eq_zero_iff.mp hp
  have he : (g • b).map f = b.map h := (sub_eq_zero.mp hg).symm
  have hc := congrArg (fun a : D[X] ↦ a.coeff (e g).val) he
  exact hx g (by simpa only [coeff_map, coeff_smul, hb] using hc)

end BUFM.Primes.Rational

end
end


-- Positive.AbsoluteConjugacy
section



/-! # Conjugacy on the integral closure over a field with unique reduction -/
noncomputable section
namespace BUFM.Primes.Rational
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField IntermediateField
set_option synthInstance.maxHeartbeats 180000

open IntegralLevels
variable {K : Type u} [Field K] [NumberField K] {D : Type v} [CommRing D] [IsDomain D]

/-- A common target, including a fixed algebraic extension of the residue field,
lets us make a simultaneous choice without separately matching residue degrees. -/
theorem absolute (f h : AInt K →+* D) (H : ∀ a b : 𝓞 K →+* D, a = b) :
    ∃ g : GK K, ∀ x, f (applyInt g x) = h x := by
  apply simultaneous (P := fun x y ↦ f y = h x)
  intro E hE hG
  haveI := NumberField.of_module_finite K E
  haveI := finite_aut E
  haveI := Algebra.isInvariant_of_isGalois' (𝓞 K) K E (𝓞 E)
  let i := algebraMap (𝓞 K) (𝓞 E)
  let a := f.comp (embed E)
  let b := h.comp (embed E)
  apply conjugate (𝓞 E ≃ₐ[𝓞 K] 𝓞 E) a b
  intro x hx
  obtain ⟨y,rfl⟩ := Algebra.IsInvariant.isInvariant (A := 𝓞 K) x hx
  exact DFunLike.congr_fun (H (a.comp i) (b.comp i)) y

end BUFM.Primes.Rational

end
end


-- Positive.InertialCorrection
section



/-! # Correcting an absolute automorphism on integral reductions -/
noncomputable section
namespace BUFM.Primes.Rational
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField IntermediateField
set_option synthInstance.maxHeartbeats 180000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [NumberField K]
    {w : RootIdeal F}

theorem correct (V : FieldView F K) (hw : w.IsPrime)
    (H : ∀ a b : 𝓞 K →+* AInt F ⧸ w, a = b) (r : GK F) :
    ∃ s ∈ inertia w, ∀ x : K, actOn s (V.subfield x) = actOn r (V.subfield x) := by
  let q := Ideal.Quotient.mk w
  let i := V.integers.symm.toRingHom
  obtain ⟨b,hb⟩ := absolute ((q.comp (ringAt r)).comp i) (q.comp i) H
  refine ⟨r * V.emb b, inert_eq.mpr ?_, fun x ↦ ?_⟩
  · intro y
    rw [apply_mul]
    specialize hb (V.integers y)
    change q (applyInt r (V.integers.symm (applyInt b (V.integers y)))) =
      q (V.integers.symm (V.integers y)) at hb
    rwa [← V.integral_compat, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at hb
  · change actOn r (actOn (V.emb b) _) = _
    rw [(V.mem_range _).mp ⟨b,rfl⟩]

end BUFM.Primes.Rational

end
end


-- Positive.ResidueActions
section



/-! # Stabilizers commute on the finite residue fields -/
noncomputable section
namespace BUFM.Primes.IntegralLevels
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField IntermediateField
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {l w : RootIdeal K}
set_option synthInstance.maxHeartbeats 160000


open scoped Pointwise
open MulAction

section
variable {A B G : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [MulSemiringAction G B]

theorem fixes (q : Ideal B) (g : G) (h : ∀ x : B, g • x ∈ q ↔ x ∈ q) :
    g ∈ stabilizer G q := by
  apply inv_mem_iff.mp
  rw [mem_stabilizer_iff]
  ext x
  rw [Ideal.mem_inv_pointwise_smul_iff,h]

theorem commutes (p : Ideal A) (q : Ideal B) [p.IsMaximal] [q.IsPrime] [q.LiesOver p]
    [Finite (B ⧸ q)] [SMulCommClass G A B] (g h : G)
    (hg : ∀ x : B, g • x ∈ q ↔ x ∈ q) (hh : ∀ x : B, h • x ∈ q ↔ x ∈ q)
    (x : B) : g • (h • x) - h • (g • x) ∈ q := by
  haveI := Ideal.Quotient.maximal_of_isField q (Finite.isField_of_domain _)
  letI := Ideal.Quotient.field q
  letI := Ideal.Quotient.field p
  let f := Ideal.Quotient.stabilizerHom q p G
  let a : stabilizer G q := ⟨g,fixes q g hg⟩
  let b : stabilizer G q := ⟨h,fixes q h hh⟩
  have hc := (IsCyclic.commGroup (α := (B ⧸ q) ≃ₐ[A ⧸ p] B ⧸ q)).mul_comm (f a) (f b)
  have he := DFunLike.congr_fun hc (Ideal.Quotient.mk q x)
  change f a (f b (Ideal.Quotient.mk q x)) = f b (f a (Ideal.Quotient.mk q x)) at he
  unfold f at he
  simp only [Ideal.Quotient.stabilizerHom_apply] at he
  exact Ideal.Quotient.eq.mp he

end

end BUFM.Primes.IntegralLevels

end
end


-- Positive.ResidueCommutators
section



/-! # The unramified quotient of every decomposition group is abelian -/
noncomputable section
namespace BUFM.Primes.IntegralLevels
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField IntermediateField
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {l w : RootIdeal K}
set_option synthInstance.maxHeartbeats 160000


open Reduction
variable (E : Layer K) [FiniteDimensional K E] [IsGalois K E]

def down (g : GK K) : 𝓞 E ≃ₐ[𝓞 K] 𝓞 E :=
  galRestrict (𝓞 K) K E (𝓞 E) (AlgEquiv.restrictNormalHom E g)

omit [FiniteDimensional K E] in
theorem down_apply (g : GK K) (x : 𝓞 E) :
    applyInt g (embed E x) = embed E (down E g x) := by
  let a : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := g
  apply Subtype.ext
  change a (x.val : AlgebraicClosure K) =
    algebraMap E (AlgebraicClosure K) (algebraMap (𝓞 E) E (down E g x))
  unfold down
  rw [algebraMap_galRestrict_apply]
  exact (AlgEquiv.restrictNormalHom_apply E a x.val).symm

omit [FiniteDimensional K E] in
theorem stabilizes (g : decomp w) (x : 𝓞 E) :
    down E g.val • x ∈ atFinite E w ↔ x ∈ atFinite E w := by
  change embed E (down E g.val x) ∈ w ↔ embed E x ∈ w
  rw [← down_apply]
  exact g.property _

theorem commutes_at (h : Above w v) (g k : decomp w) (x : 𝓞 E) :
    applyInt (g.val*k.val) (embed E x) - applyInt (k.val*g.val) (embed E x) ∈ w := by
  let p : Ideal (𝓞 K) := v.val
  haveI : p.IsMaximal := Ideal.IsPrime.isMaximal (R := 𝓞 K) v.property.1 v.property.2
  haveI : (atFinite E w).IsPrime := h.1.comap _
  haveI : (atFinite E w).LiesOver p := ⟨(under E h).symm⟩
  haveI := finite_coefficient E h
  rw [apply_mul,apply_mul,down_apply,down_apply,down_apply,down_apply,← map_sub]
  exact commutes p (atFinite E w) _ _ (stabilizes E g) (stabilizes E k) x

theorem residue_abelian : ResidueAbelian K := by
  intro v w h g k
  apply inert_sub.mpr
  intro x
  obtain ⟨E,_,_,hx⟩ := layer_of_finset {x}
  obtain ⟨y,rfl⟩ := hx x (Finset.mem_singleton_self _)
  rw [← (k*g).property,apply_sub,← apply_mul]
  change applyInt ((k.val * g.val) * ((k.val * g.val)⁻¹ * (g.val * k.val))) _ - _ ∈ w
  rw [mul_inv_cancel_left]
  exact commutes_at E h g k y

end BUFM.Primes.IntegralLevels

end
end


-- Positive.UniformIntegralWitnessesForMovingElementsOfAGaloisGroup
section



/-! # Integral tests outside a finite set of primes -/
noncomputable section
namespace BUFM.Primes.IntegralLevels
open NumberField IntermediateField Reduction Marked InertialSupport
open scoped Classical
universe u
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w l : RootIdeal K}
    {D : Type u} [Group D] {f : GK K →* D} {g h : GK K}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 240000

/-- One finite set of algebraic integers detects a compact family
away from the identity, even after reduction outside finitely many places. -/
theorem detects_away {S : Set (GK K)} (hc : IsCompact S) (h : (1 : GK K) ∉ S) :
    ∃ (s : Finset (AInt K)) (T : Set (Place K)), T.Finite ∧
      ∀ g ∈ S, ∀ v ∉ T, ∀ w, Above w v → ∃ x ∈ s, applyInt g x - x ∉ w := by
  refine hc.induction_on (p := fun B ↦ ∃ (s : Finset (AInt K)) (T : Set (Place K)), T.Finite ∧
    ∀ g ∈ B, ∀ v ∉ T, ∀ w, Above w v → ∃ x ∈ s, applyInt g x - x ∉ w) ?_ ?_ ?_ ?_
  · exact ⟨∅,∅,Set.finite_empty,fun _ hg ↦ False.elim hg⟩
  · rintro A B hab ⟨s,T,ht,hs⟩
    exact ⟨s,T,ht,fun g hg ↦ hs g (hab hg)⟩
  · rintro A B ⟨r,T,ht,hr⟩ ⟨s,U,hu,hs⟩
    refine ⟨r ∪ s,T ∪ U,ht.union hu,?_⟩
    intro g hg v hv w hw
    rcases hg with hg|hg
    · obtain ⟨x,hx,he⟩ := hr g hg v (fun h₀ ↦ hv (.inl h₀)) w hw
      exact ⟨x,Finset.mem_union.mpr (.inl hx),he⟩
    · obtain ⟨x,hx,he⟩ := hs g hg v (fun h₀ ↦ hv (.inr h₀)) w hw
      exact ⟨x,Finset.mem_union.mpr (.inr hx),he⟩
  intro g hg
  obtain ⟨x,hx⟩ := moves (show g ≠ 1 from fun e ↦ h (e ▸ hg))
  obtain ⟨n,hn,hd⟩ := divides_nat (K:=K) (a:=applyInt g x - x) (sub_ne_zero.mpr hx)
  obtain ⟨U,ho,hm,he⟩ := open_apply g x
  refine ⟨U,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm),{x},_,finite_at K n hn,?_⟩
  intro a ha v hv w hw
  refine ⟨x,Finset.mem_singleton_self _,fun hs ↦ hv ((above_nat hw n).mpr ?_)⟩
  apply Ideal.mem_of_dvd _ hd
  rwa [← he a ha]

end BUFM.Primes.IntegralLevels

end
end


-- Positive.OneFiniteExtensionDetectsTheQuotientEvenAfterReduction
section




/-! # One finite extension detecting a locally constant quotient away from finitely many places -/
noncomputable section
namespace BUFM.Primes.IntegralLevels
open NumberField IntermediateField Reduction Marked InertialSupport
open scoped Classical
universe u
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w l : RootIdeal K}
    {D : Type u} [Group D] {f : GK K →* D} {g h : GK K}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 240000

def Detects (f : GK K →* D) (E : Layer K) (v : Place K) : Prop :=
  ∀ w, Above w v → ∀ g : GK K,
    (∀ y : 𝓞 E, applyInt g (embed E y) - embed E y ∈ w) → f g = 1

theorem extension_for_quotient (hf : IsLocallyConstant f) :
    ∃ (E : Layer K) (T : Set (Place K)), FiniteDimensional K E ∧ IsGalois K E ∧
      T.Finite ∧ ∀ v ∉ T, Detects f E v := by
  haveI := compact_galois (K:=K)
  obtain ⟨s,T,hT,hs⟩ := detects_away (hf.isOpen_fiber 1).isClosed_compl.isCompact
    (fun h ↦ h (map_one f))
  obtain ⟨E,hE,hG,he⟩ := layer_of_finset s
  refine ⟨E,T,hE,hG,hT,?_⟩
  intro v hv w hw g hg
  by_contra h
  obtain ⟨x,hx,h₀⟩ := hs g h v hv w hw
  obtain ⟨y,rfl⟩ := he x hx
  exact h₀ (hg y)

omit [NumberField K] in
theorem Detects.unramified {E : Layer K} (h : Detects f E v) : Unramified f v := by
  intro w hw g hg
  exact h w hw g (fun y ↦ inert_sub.mp hg _)

end BUFM.Primes.IntegralLevels

end
end


-- Positive.PrimeInValue
section


/-! # A prime dividing a cyclotomic value -/
noncomputable section
namespace BUFM.Dwork.Primitive
open Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {p n q r d : ℕ}

theorem value (hp : 1 < p) (hn : 1 < n) :
    ∃ q : ℕ, q.Prime ∧ IsRoot (cyclotomic n (ZMod q)) (p : ZMod q) := by
  have h : 1 < (eval (p : ℤ) (cyclotomic n ℤ)).natAbs :=
    lt_of_le_of_lt (by omega) (sub_one_lt_natAbs_cyclotomic_eval hn hp.ne')
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h.ne'
  refine ⟨q,hq,?_⟩
  rw [IsRoot.def,← map_cyclotomic_int n (ZMod q),eval_map]
  have he : (p : ZMod q) = Int.castRingHom (ZMod q) (p : ℤ) := by simp
  rw [he,eval₂_hom,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply Int.dvd_natAbs.mp
  exact_mod_cast hd

theorem geometric (R : Type*) [CommRing R] [IsDomain R] (hd : 0 < d) (hr : 1 < r) :
    cyclotomic (d*r) R ∣ ∑ i ∈ Finset.range r, (X^d : R[X])^i := by
  have hz : (X^d - 1 : R[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero hd (1 : R)
  rw [← mul_dvd_mul_iff_left hz,mul_geom_sum,← pow_mul]
  exact X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd R
    (Nat.mem_properDivisors.mpr ⟨dvd_mul_right d r,by simpa using Nat.mul_lt_mul_of_pos_left hr hd⟩)

theorem smaller [Fact r.Prime] [Fact q.Prime] (hd : 0 < d)
    (h : IsRoot (cyclotomic (d*r) (ZMod q)) (p : ZMod q)) :
    IsRoot (cyclotomic r (ZMod q)) ((p : ZMod q)^d) := by
  obtain ⟨b,hb⟩ := geometric (ZMod q) hd (Fact.out : r.Prime).one_lt
  have e := congrArg (eval (p : ZMod q)) hb
  rw [eval_finset_sum,eval_mul,IsRoot.def.mp h,zero_mul] at e
  simpa only [IsRoot.def,cyclotomic_prime,eval_geom_sum,eval_pow,eval_X] using e

end BUFM.Dwork.Primitive

end
end


-- Positive.LargeCyclotomicFactor
section


/-! # Separating the extra prime from every divisor of the cyclotomic value -/
noncomputable section
namespace BUFM.Dwork.Primitive
open Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {p n q r d : ℕ}

theorem away [Fact r.Prime] (hd : 0 < d) (hp : 1 < p) (hr : p^d < r)
    (h : IsRoot (cyclotomic (d*r) (ZMod r)) (p : ZMod r)) : False := by
  obtain ⟨b,hb⟩ := cyclotomic.dvd_X_pow_sub_one (d*r) (ZMod r)
  have e := congrArg (eval (p : ZMod r)) hb
  rw [eval_sub,eval_pow,eval_X,eval_one,eval_mul,IsRoot.def.mp h,zero_mul,sub_eq_zero,
    pow_mul,ZMod.pow_card,← Nat.cast_pow] at e
  haveI : Fact (1 < r) := ⟨(Fact.out : r.Prime).one_lt⟩
  have he := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt hr,ZMod.val_one] at he
  exact (one_lt_pow₀ hp hd.ne').ne' he

theorem greater [Fact r.Prime] [Fact q.Prime] (hd : 0 < d) (hp : 1 < p) (hr : p^d < r)
    (h : IsRoot (cyclotomic (d*r) (ZMod q)) (p : ZMod q)) : r < q := by
  have hne : q ≠ r := by rintro rfl; exact away hd hp hr h
  have hq : q.Prime := Fact.out
  have hrp : r.Prime := Fact.out
  haveI : NeZero (r : ZMod q) := NeZero.of_not_dvd _ (hq.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes hq hrp).mpr hne))
  have hz := isRoot_cyclotomic_iff.mp (smaller hd h)
  have hs := ZMod.orderOf_dvd_card_sub_one (hz.ne_zero hrp.ne_zero)
  rw [← hz.eq_orderOf] at hs
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hs).trans_lt
    (Nat.sub_lt hq.pos (by decide))

theorem large (hp : 1 < p) (hd : 0 < d) (hr : r.Prime) (h : p^d < r) :
    ∃ q : ℕ, q.Prime ∧ r < q ∧ orderOf (p : ZMod q) = d*r := by
  haveI : Fact r.Prime := ⟨hr⟩
  obtain ⟨q,hq,hv⟩ := value hp (hr.one_lt.trans_le (Nat.le_mul_of_pos_left r hd))
  haveI : Fact q.Prime := ⟨hq⟩
  have hb := greater hd hp h hv
  have hd' : d < q := (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left hp d)).trans (h.trans hb)
  haveI : NeZero ((d*r : ℕ) : ZMod q) :=
    NeZero.of_not_dvd _ (fun e ↦ (hq.dvd_mul.mp e).elim
      (fun a ↦ not_le.mpr hd' (Nat.le_of_dvd hd a))
      (fun a ↦ not_le.mpr hb (Nat.le_of_dvd hr.pos a)))
  exact ⟨q,hq,hb,(isRoot_cyclotomic_iff.mp hv).eq_orderOf.symm⟩

end BUFM.Dwork.Primitive

end
end


-- Positive.PrimitivePair
section


/-! # Simultaneous primitive prime divisors for two exponents -/
noncomputable section
namespace BUFM.Dwork.Primitive
open Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {p n q r d : ℕ}

theorem pair (hp : 1 < p) (hd : 0 < d) (B : ℕ) :
    ∃ D q t : ℕ, d ∣ D ∧ B < D ∧ B < q ∧ B < t ∧ q.Prime ∧ t.Prime ∧
      orderOf (p : ZMod q) = D ∧ orderOf (p : ZMod t) = 2*D := by
  obtain ⟨r,hr,h⟩ := Nat.exists_infinite_primes (p^d + p^(2*d) + B + 1)
  obtain ⟨q,hq,h₁,he⟩ := large hp hd h (by omega)
  obtain ⟨t,ht,h₂,hf⟩ := large hp (show 0 < 2*d by omega) h (by omega)
  refine ⟨d*r,q,t,dvd_mul_right _ _,lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_left r hd),
    by omega,by omega,hq,ht,he,?_⟩
  · omega
  rw [hf,mul_assoc]

theorem multiple (hp : 1 < p) (hd : 0 < d) (B : ℕ) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ d ∣ orderOf (p : ZMod q) := by
  obtain ⟨D,q,t,h₀,_,hb,_,hq,_,he,_⟩ := pair hp hd B
  exact ⟨q,hq,hb,he.symm ▸ h₀⟩

end BUFM.Dwork.Primitive

end
end


-- Positive.ChooseDegree
section



/-! # Exponents avoiding finitely many residue characteristics -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


theorem choose_degree (r s B : ℕ) (hs : 0 < s) :
    ∃ D : Numbers, D.r = r ∧ Even D.d ∧ s ∣ D.d ∧ B < D.q ∧ B < D.t ∧
      D.q ≠ D.t ∧ D.n*(2^s - 1) ∣ 2^D.d - 1 := by
  obtain ⟨a,ha,he,hs',hm⟩ := even_exponent r s (B + 100*(2*r+5) + 100) hs
  obtain ⟨d,q,t,had,hd,hb,hc,hq,ht,h₀,h₁⟩ :=
    Primitive.pair (by decide : 1 < 2) (show 0 < a by omega) (B + 100*(2*r+5) + 100)
  have he' := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans had)
  have hm' : (2*r+5)*(2^s-1) ∣ 2^d-1 := by
    apply hm.trans
    obtain ⟨j,hj⟩ := had
    rw [hj,pow_mul]
    simpa only [one_pow] using nat_sub_dvd_pow_sub_pow (2^a) 1 j
  have htq := Nat.le_mul_of_pos_right q ht.pos
  refine ⟨⟨r,d,q,t,by omega,hq,ht,by omega,by omega,by omega,h₀,h₁⟩,
    rfl,he',hs'.trans had,show B < q by omega,show B < t by omega,?_,hm'⟩
  change q ≠ t
  rintro rfl
  omega

theorem divisible_power {G : Type v} [Group G] [Finite G] [IsCyclic G]
    {e n : ℕ} (hn : 0 < n) (h : e*n ∣ Nat.card G) (x : G) (hx : x^n = 1) :
    ∃ y : G, y^e = x := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_monoid_generator (α := G)
  have ho : orderOf a = Nat.card G := by
    apply orderOf_eq_card_of_forall_mem_zpowers
    intro z
    obtain ⟨m,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (ha z)
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _
  obtain ⟨m,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (ha x)
  rw [← pow_mul,← orderOf_dvd_iff_pow_eq_one,ho] at hx
  obtain ⟨t,ht⟩ := Nat.dvd_of_mul_dvd_mul_right hn (h.trans hx)
  exact ⟨a^t,by rw [← pow_mul,Nat.mul_comm t,← ht]⟩

end BUFM.Dwork

end
end


-- Positive.OrderProduct
section


/-! # The order of two at the composite degree and inclusion of the old scalars -/
noncomputable section
namespace BUFM.Dwork
open Matrix SingleBlock Module Polynomial
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B C P : GL ι k} {H S : Subgroup (GL ι k)} {W : Submodule k (ι → k)}
    {j : ι} {m d p : ℕ} {b : ι → k}


theorem power_mod (d m : ℕ) :
    m ∣ 2^d - 1 ↔ (2 : ZMod m)^d = 1 := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow d 2 (by decide)),← ZMod.natCast_eq_natCast_iff]
  simp [eq_comm]

namespace Numbers
variable (D : Numbers)

theorem different : D.q ≠ D.t := by
  intro h
  have he := D.first
  rw [h,D.second] at he
  have := D.degree
  omega

theorem divides : D.m ∣ 2^(2*D.d) - 1 := by
  apply ((Nat.coprime_primes D.q_prime D.t_prime).mpr D.different).mul_dvd_of_dvd_of_dvd
  · rw [power_mod,← orderOf_dvd_iff_pow_eq_one,D.first]
    exact dvd_mul_left _ _
  rw [power_mod,← orderOf_dvd_iff_pow_eq_one,D.second]

theorem order : orderOf (2 : ZMod D.m) = 2*D.d := by
  have h := (power_mod _ _).mp D.divides
  have hp : 0 < 2*D.d := by have := D.degree;omega
  have hl := orderOf_le_of_pow_eq_one hp h
  have ht := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hp,h⟩)
  exact le_antisymm hl (le_of_not_gt (fun he ↦ D.primitive ht he (pow_orderOf_eq_one _)))

theorem old_scalars [Finite k] {F : Type u} [Field F] [Finite F] {s : ℕ} (hs : 0 < s)
    (hF : Nat.card F = 2^s) (hk : Nat.card k = 2^(2*D.d))
    (h : D.n*(2^s - 1) ∣ 2^D.d - 1) (f : F →+* k) (x : Fˣ) :
    ∃ y : kˣ, y^D.n = Units.map f.toMonoidHom x := by
  have hd : D.n*(2^s - 1) ∣ Nat.card kˣ := by
    rw [Nat.card_units,hk,power_mod,show 2*D.d = D.d*2 by omega,pow_mul,
      (power_mod _ _).mp h,one_pow]
  apply divisible_power (n := 2^s - 1) (by have := Nat.lt_two_pow_self (n := s);omega) hd
  rw [← map_pow,← hF,← Nat.card_units,pow_card_eq_one',map_one]

end Numbers

end BUFM.Dwork

end
end


-- Positive.EveryPrimeDivisorOfTheChosenCyclotomicValue
section


/-! # The order at every prime divisor of the cyclotomic value -/
noncomputable section
namespace BUFM.Dwork.Primitive
open Polynomial
universe u v
set_option maxHeartbeats 1800000

variable {p n q r d : ℕ}
theorem divisor_iff_root (n p q : ℕ) :
    (q : ℤ) ∣ eval (p : ℤ) (cyclotomic n ℤ) ↔
      IsRoot (cyclotomic n (ZMod q)) (p : ZMod q) := by
  rw [IsRoot.def,← map_cyclotomic_int n (ZMod q),eval_map]
  have he : (p : ZMod q) = Int.castRingHom (ZMod q) (p : ℤ) := by simp
  rw [he,eval₂_hom,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Every prime divisor in the first assertion of Lemma 3.5. -/
theorem every_prime_divisor (hp : 1 < p) (hd : 0 < d)
    (hr : r.Prime) (h : p^d < r) (hq : q.Prime)
    (ha : (q : ℤ) ∣ eval (p : ℤ) (cyclotomic (d*r) ℤ)) :
    r < q ∧ orderOf (p : ZMod q) = d*r := by
  have hv := (divisor_iff_root _ _ _).mp ha
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hb := greater hd hp h hv
  have hd' : d < q := (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left hp d)).trans (h.trans hb)
  haveI : NeZero ((d*r : ℕ) : ZMod q) :=
    NeZero.of_not_dvd _ (fun e ↦ (hq.dvd_mul.mp e).elim
      (fun a ↦ not_le.mpr hd' (Nat.le_of_dvd hd a))
      (fun a ↦ not_le.mpr hb (Nat.le_of_dvd hr.pos a)))
  exact ⟨hb,(isRoot_cyclotomic_iff.mp hv).eq_orderOf.symm⟩

theorem has_prime_divisor (hp : 1 < p) (hd : 0 < d) (hr : r.Prime) :
    ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ eval (p : ℤ) (cyclotomic (d*r) ℤ) := by
  obtain ⟨q,hq,hv⟩ := value hp (hr.one_lt.trans_le (Nat.le_mul_of_pos_left r hd))
  exact ⟨q,hq,(divisor_iff_root _ _ _).mpr hv⟩

end BUFM.Dwork.Primitive

end
end
