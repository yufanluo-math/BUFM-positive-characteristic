import BUFM.CompletedPairs
import Mathlib.RingTheory.PiTensorProduct
import BUFM.AdicLimit
import CoreBatch00349
import BUFM.GaugeGenerators
import BUFM.RatioGenerators
import BUFM.HeightGenerators
import BUFM.TraceHeight
import BUFM.TraceDimension
import BUFM.PieceDimension
import BUFM.SupportDimension
import BUFM.ProfiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp


-- Positive.TheOrdinaryTensorMapFromAFiniteSystemOfLocalFrames
section



/-! # The map from a finite tensor product, including the empty family -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.LocalTensor
open scoped TensorProduct
open IsLocalRing PiTensorProduct
universe u
set_option maxHeartbeats 1000000

variable {W R : Type u} [CommRing W] [CommRing R] [Algebra W R]
    {ι : Type u} {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra W (A i)]
    [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
def assemble (f : ∀ i, A i →ₐ[W] R) : (⨂[W] i, A i) →ₐ[W] R :=
  liftAlgHom ((MultilinearMap.mkPiAlgebra W ι R).compLinearMap fun i ↦ (f i).toLinearMap)
    (by change (∏ i, f i 1) = 1; simp)
    (by
      intro x y
      change (∏ i, f i (x i * y i)) = (∏ i, f i (x i)) * ∏ i, f i (y i)
      simp [Finset.prod_mul_distrib])

omit [DecidableEq ι] in
theorem assemble_pure (f : ∀ i, A i →ₐ[W] R) (x : ∀ i, A i) :
    assemble f (tprod W x) = ∏ i, f i (x i) := by
  rw [assemble, liftAlgHom_apply, lift.tprod]
  rfl

theorem assemble_single (f : ∀ i, A i →ₐ[W] R) (i : ι) (x : A i) :
    assemble f (singleAlgHom i x) = f i x := by
  rw [singleAlgHom_apply, assemble_pure, Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [h,Ne.symm h]
  · simp

end BUFM.PositiveBG.Deformation.LocalTensor

end
end


-- Positive.TheTensorRingIsGeneratedByItsMarkedLocalFactors
section


/-! # Reduction of a tensor morphism to its marked factors -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.LocalTensor
open scoped TensorProduct
open IsLocalRing PiTensorProduct
universe u
set_option maxHeartbeats 1000000

variable {W R : Type u} [CommRing W] [CommRing R] [Algebra W R]
    {ι : Type u} {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra W (A i)]
    [Fintype ι] [DecidableEq ι]

theorem pure_prod (x : ∀ i, A i) :
    tprod W x = ∏ i, (singleAlgHom (R := W) i) (x i) := by
  have e := map_prod (tprodMonoidHom (A := A) W)
    (fun i ↦ Pi.mulSingle i (x i)) Finset.univ
  rw [Finset.univ_prod_mulSingle] at e
  exact e

omit [Algebra W R] in
theorem all_from_base (q : (⨂[W] i, A i) →+* R)
    (h : ∀ i (x : A i), ∃ a, q (algebraMap W _ a) = q (singleAlgHom i x)) (y : ⨂[W] i, A i) :
    ∃ a, q (algebraMap W _ a) = q y := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    choose a ha using fun i ↦ h i (x i)
    refine ⟨r * ∏ i, a i, ?_⟩
    rw [Algebra.smul_def, pure_prod, map_mul, map_mul, map_mul, map_prod, map_prod, map_prod]
    exact congrArg (_ * ·) (Finset.prod_congr rfl (fun i _ ↦ ha i))
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a + b, by rw [map_add, map_add, ha, hb, map_add]⟩

end BUFM.PositiveBG.Deformation.LocalTensor

end
end


-- Positive.TheDefiningIdealForTheCompletedTensorOfLocalAlgebras
section


/-! # The ideal of definition and finite generation -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.LocalTensor
open scoped TensorProduct
open IsLocalRing PiTensorProduct
universe u
set_option maxHeartbeats 1000000

variable {W R : Type u} [CommRing W] [CommRing R] [Algebra W R]
    {ι : Type u} {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra W (A i)]
    [Fintype ι] [DecidableEq ι]

variable [IsLocalRing W] [∀ i, IsLocalRing (A i)]

def defining (W : Type u) [CommRing W] [IsLocalRing W] (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)] [∀ i, Algebra W (A i)] :
    Ideal (⨂[W] i, A i) :=
  Ideal.map (algebraMap W _) (maximalIdeal W) ⊔
    ⨆ i, Ideal.map (singleAlgHom (A := A) (R := W) i).toRingHom (maximalIdeal (A i))

omit [Fintype ι] in
theorem defining_single (i : ι) {x : A i} (h : x ∈ maximalIdeal (A i)) :
    singleAlgHom i x ∈ defining W A := by
  apply (le_sup_right.trans_eq (rfl : _ = defining W A))
  exact (le_iSup (fun j ↦ Ideal.map (singleAlgHom (A := A) (R := W) j).toRingHom
    (maximalIdeal (A j))) i) (Ideal.mem_map_of_mem _ h)

theorem defining_fg [IsNoetherianRing W] [∀ i, IsNoetherianRing (A i)] :
    (defining W A).FG :=
  Submodule.FG.sup (Ideal.FG.map (IsNoetherian.noetherian _) _)
    (Submodule.fg_iSup _ fun _ ↦ Ideal.FG.map (IsNoetherian.noetherian _) _)

end BUFM.PositiveBG.Deformation.LocalTensor

end
end


-- Positive.TheResidueOfTheTensorProductAtTheIdealOfDefinition
section



/-! # The ordinary tensor ring has finite quotients at every precision -/
noncomputable section
namespace BUFM.PositiveBG.Deformation.LocalTensor
open scoped TensorProduct
open IsLocalRing PiTensorProduct
universe u
set_option maxHeartbeats 1000000

variable {W R : Type u} [CommRing W] [CommRing R] [Algebra W R]
    {ι : Type u} {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra W (A i)]
    [Fintype ι] [DecidableEq ι]

variable [IsLocalRing W] [∀ i, IsLocalRing (A i)]

theorem residue_finite [Finite (ResidueField W)]
    (h : ∀ i, Function.Surjective ((residue (A i)).comp (algebraMap W (A i)))) :
    Finite ((⨂[W] i, A i) ⧸ defining W A) := by
  let q := Ideal.Quotient.mk (defining W A)
  let a := algebraMap W (⨂[W] i, A i)
  have hq : ∀ x ∈ maximalIdeal W, (q.comp a) x = 0 := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (le_sup_left : Ideal.map a (maximalIdeal W) ≤ defining W A) (Ideal.mem_map_of_mem a hx)
  haveI : Finite (W ⧸ maximalIdeal W) := ‹Finite (ResidueField W)›
  apply Finite.of_surjective (Ideal.Quotient.lift _ _ hq)
  intro z
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
  have e : ∀ i (x : A i), ∃ c, q (a c) = q (singleAlgHom i x) := by
    intro i x
    obtain ⟨c,hc⟩ := h i (residue (A i) x)
    have hd : algebraMap W (A i) c - x ∈ maximalIdeal (A i) :=
      (residue_eq_zero_iff _).mp (by rw [map_sub]; exact sub_eq_zero.mpr hc)
    have hd' := defining_single (W := W) i hd
    rw [map_sub, AlgHom.commutes] at hd'
    exact ⟨c, Ideal.Quotient.eq.mpr hd'⟩
  obtain ⟨c,hc⟩ := all_from_base q e y
  exact ⟨Ideal.Quotient.mk _ c,hc⟩

end BUFM.PositiveBG.Deformation.LocalTensor

end
end


-- Positive.RecoveringTheWholePermutationActionFromTheMonomialModel
section


/-! # The projection of the monomial model onto every permutation -/
noncomputable section
namespace BUFM.Dwork.Transvections
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H : Subgroup (GL ι k)} {B g h : GL ι k} {σ τ : Equiv.Perm ι} {p d : ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

namespace Monomial

def realization (H : Subgroup (GL ι k)) : Prop :=
  CharP k 2 ∧ ∃ a : ℕ, 1 < a ∧ a ∣ Nat.card k - 1 ∧
    ∃ B : GL ι k, ∀ g : GL ι k, g ∈ H ↔ standard a (B * g * B⁻¹)

theorem permutation [Finite k] (h : realization H) : MonomialCase H := by
  obtain ⟨h₂,a,_,_,B,hB⟩ := h
  letI := Fintype.ofFinite k
  obtain ⟨b,_,hb⟩ := FiniteField.card k 2
  refine ⟨b,by rw [Nat.card_eq_fintype_card]; exact hb,B,
    fun g hg ↦ support ((hB g).mp hg),fun σ ↦ ?_⟩
  let g := B⁻¹ * lift k σ * B
  have eq : B * g * B⁻¹ = lift k σ := by simp [g,← mul_assoc]
  refine ⟨g,(hB _).mpr ?_,?_⟩
  · rw [eq]
    exact contains a σ
  rw [eq]
  exact permuted k σ

end Monomial
end BUFM.Dwork.Transvections

end
end


-- Positive.DeletingAllOfTheGaugePivotsInTheTraceComparison
section


/-! # Removing the chosen pivots from the list of discrepancies -/
noncomputable section
namespace BUFM.Patch
open Matrix
open Polar (Point Symmetry twist)
universe u v w
variable {B : Type u} {ι : Type w} [CommRing B] [Fintype ι] [DecidableEq ι]
    {U : Type v} [Group U] {Z : Type*} [Group Z] {Q : ι → ι → Prop}
    {d : Symmetry Q Z} {ω : Z →* Bˣ} {τ : U →* Z} {c : U}
    [IsNoetherianRing B]

variable {σ E : U →* Point d ω} {M : Z → Matrix ι ι B}
    {ξ : Type*} {u : ξ → U}

variable {X Y : Matrix ι ι B} {b : B}

variable {A : Type*} [CommRing A] {q : B →+* A}
    {Y₁ Y₂ : Matrix ι ι B} {o : ι}


open IsLocalRing

omit [IsNoetherianRing B] in
theorem remaining_entries {I J : Type*} [Fintype I] [Fintype J] (v : J ↪ I)
    {r : I → B} (hr : ∀ i, q (r i) = 0) (hv : ∀ j, r (v j) = 0)
    {m : ℕ} (hc : Fintype.card I - Fintype.card J = m) :
    ∃ a : Fin m → B, (∀ i, q (a i) = 0) ∧ (∀ i, r i ∈ Ideal.span (Set.range a)) := by
  classical
  have he : Fintype.card ↥((Set.range v)ᶜ) = m := by
    rw [Fintype.card_compl_set, Fintype.card_range v, hc]
  let e := Fintype.equivFinOfCardEq he
  refine ⟨fun i ↦ r (e.symm i).val, fun i ↦ hr _, fun i ↦ ?_⟩
  by_cases h : i ∈ Set.range v
  · obtain ⟨j,rfl⟩ := h
    rw [hv]
    exact Ideal.zero_mem _
  let j : ↥((Set.range v)ᶜ) := ⟨i,h⟩
  exact Ideal.subset_span ⟨e j, congrArg (fun x ↦ r x.val) (e.symm_apply_apply j)⟩


theorem gauge_after_deleting_the_pivots [Fintype ξ] [Nontrivial A] [IsLocalRing B] [Nonempty ι]
    (h : ∀ x, (σ x).tag = τ x) (e : ∀ x, (E x).tag = τ x)
    (hu : Subgroup.closure (Set.range u) = ⊤) (hc : d.δ (τ c) = -1)
    (hs : Spans (evenMat σ h)) (hq : RingHom.ker q ^ 2 = ⊥)
    (he : ∀ x, q.mapMatrix (E x).mat.val = q.mapMatrix (σ x).mat.val) :
    ∃ a : Fin ((Fintype.card ξ - 1) * Fintype.card ι ^ 2) → B, (∀ i, q (a i) = 0) ∧
      (∀ g, (evenMat σ h g).trace - (evenMat E e g).trace ∈ Ideal.span (Set.range a)) := by
  obtain ⟨o⟩ := (inferInstance : Nonempty ι)
  obtain ⟨v,Y,hy,hv⟩ := frame_pivot h hu hc hs he o
  let D (i : ξ × ι × ι) := discrepancy σ E τ o Y (u i.1) i.2.1 i.2.2
  have hd (i) : q (D i) = 0 :=
    congrArg (fun M ↦ M i.2.1 i.2.2) (discrepancy_mod (he (u i.1)) hy o τ)
  have hc' : Fintype.card (ξ × ι × ι) - Fintype.card (ι × ι) =
      (Fintype.card ξ - 1) * Fintype.card ι ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, Nat.sub_mul, one_mul, sq]
  obtain ⟨a,ha,hd'⟩ := remaining_entries v hd hv hc'
  refine ⟨a,ha,fun g ↦ ?_⟩
  let f := Ideal.Quotient.mk (Ideal.span (Set.range a))
  have hh (i) : f.mapMatrix (discrepancy σ E τ o Y (u i)) = 0 := by
    ext j k
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hd' (i,j,k))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,sub_eq_zero]
  exact discrepancy_trace h e hu hq hy he hh g

end BUFM.Patch

end
end


-- Positive.GeneratorsOfThePureTraceIdealInASquareZeroThickening
section



/-! # Generators of the proportionality ideal without any extra equations -/
noncomputable section
namespace BUFM.Patch
open Matrix
open Polar (Point Symmetry twist)
universe u v w
variable {B : Type u} {ι : Type w} [CommRing B] [Fintype ι] [DecidableEq ι]
    {U : Type v} [Group U] {Z : Type*} [Group Z] {Q : ι → ι → Prop}
    {d : Symmetry Q Z} {ω : Z →* Bˣ} {τ : U →* Z} {c : U}
    [IsNoetherianRing B]

variable {σ E : U →* Point d ω} {M : Z → Matrix ι ι B}
    {ξ : Type*} {u : ξ → U}

variable [Nonempty ι] {t : (d.δ.comp τ).ker → B}
    {A : Type*} [CommRing A] [IsNoetherianRing A] {q : B →+* A}
    {J : Type*} [IsEmpty J] {p : J → B}

open IsLocalRing
namespace PolarTrace
variable (H : PolarTrace σ τ c t) [IsLocalRing B] [Fintype ξ]


theorem square_trace_generators [Nontrivial A] [IsLocalHom q]
    (hu : Subgroup.closure (Set.range u) = ⊤)
    (hs : Spans (evenMat σ H.tag)) (hq : RingHom.ker q ^ 2 = ⊥)
    (hi : ratios p H.read t = RingHom.ker q)
    {a : (d.δ.comp τ).ker} (hr : IsUnit (H.read a)) (ht : IsUnit (t a)) :
    ∃ y : Fin ((Fintype.card ξ - 1) * Fintype.card ι ^ 2) → B, ratios p H.read t = Ideal.span (Set.range y) := by
  obtain ⟨w,he⟩ := ratios_scale hi.le hr ht
  obtain ⟨E,e,v,hm,hv⟩ := H.bound.polarized H.sign H.degree H.full H.value H.tag hs hq
    he H.cyclic H.real H.dual
  obtain ⟨y,hy,hy₂⟩ := gauge_after_deleting_the_pivots H.tag e hu H.sign hs hq hm
  refine ⟨y,le_antisymm (ratios_of_scale (b := v.val) (fun j ↦ isEmptyElim j) fun g ↦ ?_) ?_⟩
  · rw [← hv]
    exact hy₂ g
  rw [hi,list_le]
  exact fun i ↦ RingHom.mem_ker.mpr (hy i)


theorem trace_generators (hu : Subgroup.closure (Set.range u) = ⊤)
    (hs : Spans (evenMat σ H.tag)) (hi : ratios p H.read t ≠ ⊤)
    {a : (d.δ.comp τ).ker} (hr : IsUnit (H.read a)) (ht : IsUnit (t a)) :
    ∃ z : Fin ((Fintype.card ξ - 1) * Fintype.card ι ^ 2) → B, ratios p H.read t = Ideal.span (Set.range z) := by
  let I := ratios p H.read t
  have he : I^2 ≤ I := Ideal.pow_le_self (by decide)
  let π := Ideal.Quotient.mk (I^2)
  let f := Ideal.Quotient.factor he
  haveI := Ideal.Quotient.nontrivial hi
  haveI := Ideal.Quotient.nontrivial (ne_top_of_le_ne_top hi he)
  haveI := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  haveI := IsLocalHom.of_surjective π Ideal.Quotient.mk_surjective
  haveI := IsLocalHom.of_surjective f (Ideal.Quotient.factor_surjective _)
  have hk : RingHom.ker f = Ideal.map π I := Ideal.Quotient.factor_ker he
  have hq : RingHom.ker f ^ 2 = ⊥ := by
    rw [hk,← Ideal.map_pow,Ideal.map_quotient_self]
  have hp : ratios (π ∘ p) (H.change π).read (π ∘ t) = RingHom.ker f := by
    rw [hk,H.read_change,← ratios_map]
  obtain ⟨y,hy⟩ := (H.change π).square_trace_generators hu (H.spans_change hs) hq hp
    (a := a) (by rw [H.read_change]; exact hr.map π) (ht.map π)
  exact generators_lift hi y (hk.symm.trans (hp.symm.trans hy))

end PolarTrace
end BUFM.Patch

end
end


-- Positive.TheProportionalityIdealAtOnePositiveWord
section


/-! # Proportionality at a single positive word on the trace open -/
noncomputable section
namespace BUFM.Patch
universe u v w
variable {B : Type u} {G : Type v} {J : Type w} [CommRing B]
    {p : J → B} {r t : G → B} {I : Ideal B}
    {A : Type*} [CommRing A] {q : B →+* A}


def oneWord (p : J → B) (r t : G → B) (a : G) : Ideal B :=
  Ideal.span (Set.range p) ⊔ Ideal.span (Set.range fun g ↦ t a * r g - t g * r a)

theorem oneWord_le {a : G} : oneWord p r t a ≤ I ↔
    (∀ j, p j ∈ I) ∧ ∀ g, t a * r g - t g * r a ∈ I := by
  rw [oneWord,sup_le_iff,list_le,list_le]

theorem oneWord_map (q : B →+* A) (a : G) :
    Ideal.map q (oneWord p r t a) = oneWord (q ∘ p) (q ∘ r) (q ∘ t) a := by
  rw [oneWord, oneWord, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
    ← Set.range_comp, ← Set.range_comp]
  simp only [Function.comp_def, map_sub, map_mul]

theorem oneWord_eq {a : G} (ha : IsUnit (r a)) :
    oneWord p r t a = ratios p r t := by
  apply le_antisymm
  · obtain ⟨hp,hh⟩ := (ratios_le (p := p) (r := r) (t := t)).mp le_rfl
    exact oneWord_le.mpr ⟨hp,fun g ↦ by rw [mul_comm, mul_comm (t g)]; exact hh g a⟩
  obtain ⟨hp,hh⟩ := (oneWord_le (p := p) (r := r) (t := t) (a := a)).mp le_rfl
  refine ratios_le.mpr ⟨hp, fun g h ↦ ?_⟩
  rw [← Ideal.mul_unit_mem_iff_mem _ ha,
    show (r g * t h - r h * t g) * r a =
      r h * (t a * r g - t g * r a) - r g * (t a * r h - t h * r a) by ring]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (hh g)) (Ideal.mul_mem_left _ _ (hh h))


open Geometry

theorem oneWord_at_prime {P : Ideal B} [P.IsPrime] {a : G} (ha : r a ∉ P) :
    Ideal.map (localMap P) (oneWord p r t a) = Ideal.map (localMap P) (ratios p r t) := by
  rw [oneWord_map, ratios_map, oneWord_eq]
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mpr ha

theorem oneWord_minimal [Monoid G] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : G →* Matrix ι ι B} {P : Ideal B} (hp : P ∈ (equalizer p r t).minimalPrimes)
    (hr : ∀ g, r g = (M g).trace) (ho : t 1 = (Fintype.card ι : B))
    (ht : TracePowers t) {a : G} (ha : r a ∉ P) :
    P ∈ (oneWord p r t a).minimalPrimes := by
  haveI := hp.1.1
  exact prime_local_minimal (ratios_minimal hp hr ho ht ha) (oneWord_at_prime ha).symm

end BUFM.Patch

end
end


-- Positive.HeightOfTheIdealGeneratedByTheDifferencesOfTraces
section




/-! # The height bound from one word with nonvanishing trace -/
noncomputable section
namespace BUFM.Patch
open Matrix
open Polar (Point Symmetry twist)
universe u v w
variable {B : Type u} {ι : Type w} [CommRing B] [Fintype ι] [DecidableEq ι]
    {U : Type v} [Group U] {Z : Type*} [Group Z] {Q : ι → ι → Prop}
    {d : Symmetry Q Z} {ω : Z →* Bˣ} {τ : U →* Z} {c : U}
    [IsNoetherianRing B]

variable {σ E : U →* Point d ω} {M : Z → Matrix ι ι B}
    {ξ : Type*} {u : ξ → U}

variable [Nonempty ι] {t : (d.δ.comp τ).ker → B}
    {A : Type*} [CommRing A] [IsNoetherianRing A] {q : B →+* A}
    {J : Type*} [IsEmpty J] {p : J → B}

open Geometry IsLocalRing

namespace PolarTrace
variable (H : PolarTrace σ τ c t) [Fintype ξ] {P : Ideal B} [P.IsPrime]

theorem localized_trace_ideal (hu : Subgroup.closure (Set.range u) = ⊤)
    (hp : P ∈ (equalizer p H.read t).minimalPrimes)
    (hs : H.SpanningAt P) (ho : t 1 = (Fintype.card ι : B)) (ht : TracePowers t) :
    ∃ a, H.read a ∉ P ∧ P ∈ (oneWord p H.read t a).minimalPrimes ∧
      ∃ z : Fin ((Fintype.card ξ - 1) * Fintype.card ι ^ 2) → Localization.AtPrime P,
        Ideal.map (localMap P) (oneWord p H.read t a) = Ideal.span (Set.range z) := by
  let j := localMap P
  haveI := IsLocalization.isNoetherianRing P.primeCompl (Localization.AtPrime P) inferInstance
  obtain ⟨a,ha⟩ := Spans.trace_unit hs
  have ha' : IsUnit (j (H.read a)) := by
    change IsUnit ((H.change j).read a) at ha
    rw [H.read_change] at ha
    exact ha
  have hr : H.read a ∉ P := (IsLocalization.AtPrime.isUnit_to_map_iff _ _ _).mp ha'
  have hv : t a ∉ P := fun h ↦ hr (by
    have h₀ := (equalizer_le.mp hp.1.2).2 a
    simpa using P.add_mem h₀ h)
  have hm := oneWord_minimal (M := evenMat σ H.tag) hp (fun _ ↦ rfl) ho ht hr
  have h₁ : Ideal.map j (ratios p H.read t) ≤ maximalIdeal _ :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P x).mpr (hp.1.2 (ratios_small hx))
  have h₂ : ratios (j ∘ p) (H.change j).read (j ∘ t) ≠ ⊤ := by
    rw [H.read_change,← ratios_map]
    exact ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top h₁
  refine ⟨a,hr,hm,?_⟩
  rw [oneWord_at_prime hr,ratios_map,← H.read_change]
  exact (H.change j).trace_generators hu hs h₂ (a := a)
    (by rw [H.read_change]; exact ha') ((IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mpr hv)


omit [IsEmpty J] in
theorem trace_height (CA : Heights.{u}) (hu : Subgroup.closure (Set.range u) = ⊤)
    (hp : P ∈ (Ideal.span (Set.range fun g ↦ t g - H.read g)).minimalPrimes)
    (hs : H.SpanningAt P) (ho : t 1 = (Fintype.card ι : B)) (ht : TracePowers t) :
    ringKrullDim (Localization.AtPrime P) ≤
      (((Fintype.card ξ - 1) * Fintype.card ι ^ 2 : ℕ) : WithBot ℕ∞) := by
  have he : equalizer (0 : Empty → B) H.read t = Ideal.span (Set.range fun g ↦ t g - H.read g) := by
    apply le_antisymm
    · refine equalizer_le.mpr ⟨fun i ↦ isEmptyElim i, fun g ↦ ?_⟩
      rw [← neg_sub]
      exact Submodule.neg_mem _ (Ideal.subset_span ⟨g,rfl⟩)
    apply list_le.mpr
    intro g
    change t g - H.read g ∈ _
    rw [← neg_sub]
    exact Submodule.neg_mem _ ((equalizer_le.mp le_rfl).2 g)
  rw [← he] at hp
  obtain ⟨a,_,hm,hh⟩ := H.localized_trace_ideal hu hp hs ho ht
  exact local_height CA hm (Fintype.card_fin _) hh

end PolarTrace
end BUFM.Patch

end
end


-- Positive.DimensionOnACompleteComponentUsingOnlyDifferenceTraces
section



/-! # Dimension for a complete integral component cut out by differences of traces -/
noncomputable section
namespace BUFM.Patch
open Matrix
open Polar (Point Symmetry twist)
universe u v w
variable {B : Type u} {ι : Type w} [CommRing B] [Fintype ι] [DecidableEq ι]
    {U : Type v} [Group U] {Z : Type*} [Group Z] {Q : ι → ι → Prop}
    {d : Symmetry Q Z} {ω : Z →* Bˣ} {τ : U →* Z} {c : U}
    [IsNoetherianRing B]

variable {σ E : U →* Point d ω} {M : Z → Matrix ι ι B}
    {ξ : Type*} {u : ξ → U}

variable [Nonempty ι] {t : (d.δ.comp τ).ker → B}
    {A : Type*} [CommRing A] [IsNoetherianRing A] {q : B →+* A}
    {J : Type*} [IsEmpty J] {p : J → B}


open Geometry IsLocalRing

namespace PolarTrace
variable (H : PolarTrace σ τ c t) [Fintype ξ] {P : Ideal B} [P.IsPrime]
    [IsDomain B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]

omit [Nonempty ι] [IsDomain B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] in
theorem no_extra_equations (p : J → B) :
    equalizer p H.read t = Ideal.span (Set.range fun g ↦ t g - H.read g) := by
  apply le_antisymm
  · refine equalizer_le.mpr ⟨fun i ↦ isEmptyElim i, fun g ↦ ?_⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ (Ideal.subset_span ⟨g,rfl⟩)
  apply list_le.mpr
  intro g
  change t g - H.read g ∈ _
  rw [← neg_sub]
  exact Submodule.neg_mem _ ((equalizer_le.mp le_rfl).2 g)


theorem trace_only_lower (CA : Heights.{u}) (hu : Subgroup.closure (Set.range u) = ⊤)
    (hp : P ∈ (equalizer p H.read t).minimalPrimes)
    (hs : H.SpanningAt P) (ho : t 1 = (Fintype.card ι : B)) (ht : TracePowers t)
    {d₀ : ℕ} (hd : ringKrullDim B = ((d₀ + (Fintype.card ξ - 1) * Fintype.card ι ^ 2 : ℕ) :
      WithBot ℕ∞)) : (d₀ : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ P) := by
  rw [H.no_extra_equations] at hp
  have hv := H.trace_height CA hu hp hs ho ht
  obtain ⟨a,b,ha,hb,_⟩ := CA.chain P
  have hh := CA.complete P
  rw [ha] at hv
  rw [ha,hb,hd] at hh
  have he : d₀ + (Fintype.card ξ - 1) * Fintype.card ι ^ 2 = a+b := by exact_mod_cast hh
  have hx : a ≤ (Fintype.card ξ - 1) * Fintype.card ι ^ 2 := by exact_mod_cast hv
  rw [hb]
  exact_mod_cast (by omega : d₀ ≤ b)

end PolarTrace
end BUFM.Patch

end
end


-- Positive.DimensionOnOneIntegralPieceOfTheTraceAlgebra
section



/-! # The dimension bound on a finite integral piece of the operator algebra -/
noncomputable section
namespace BUFM.Patch
open Matrix IsLocalRing
open Polar (Symmetry Point)
universe u
variable {R S V D : Type u} [CommRing R] [CommRing S] [CommRing V] [CommRing D]
    {U Z ι ξ : Type u} [Group U] [Group Z] [Fintype ι] [DecidableEq ι]
    {Q : ι → ι → Prop} {d : Symmetry Q Z} {τ : U →* Z} {c : U}
    {ω : Z →* Sˣ} {t : (d.δ.comp τ).ker → D} {u : ξ → U}

variable [Algebra S R] [Algebra S V] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {a : V →+* Matrix κ κ S} {P : Ideal R} {j : V →+* R}
    {z : (d.δ.comp τ).ker → V} {J : Type u} [IsEmpty J] {p : J → V}
    {ν : Z →* Rˣ}

open Geometry
variable [IsNoetherianRing R] {σ : U →* Point d ν}
    [IsLocalRing R] [Nonempty ι] [Fintype ξ]


namespace Piece
variable (N : Piece a j P D)
    [IsNoetherianRing D] [IsLocalRing D] [IsDomain D] [IsAdicComplete (maximalIdeal D) D]

include N in
theorem trace_only_lower (CA : Heights.{u}) (h : OpLaws a d τ c ω z)
    (hν : ∀ l, algebraMap S R (ω l).val = (ν l).val)
    (he : ∀ x, (σ x).tag = τ x) (hu : Subgroup.closure (Set.range u) = ⊤)
    (hp : P ∈ (Ideal.map j (RingHom.ker a)).minimalPrimes)
    (ht : Determines a j p z)
    (hz : ∀ g, j (z g) = (evenMat σ he g).trace)
    (hs : SpansAt (evenMat σ he) P)
    {n : ℕ} (hd : ringKrullDim R = ((n + (Fintype.card ξ - 1) * Fintype.card ι ^ 2 : ℕ) :
      WithBot ℕ∞)) : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
  have hm := N.compare_minimal hp ht (fun i ↦ isEmptyElim i)
  haveI := hm.1.1
  rw [← N.quotient_dimension]
  have hh := N.polar h hν he
  have h₁ : RingHom.ker N.out ∈
      (equalizer ((N.base.comp j) ∘ p) hh.read (N.val ∘ z)).minimalPrimes := by
    rw [N.read_eq h hν he hz]
    exact hm
  exact hh.trace_only_lower CA hu h₁ (N.spans h hν he hs) (N.laws h).size
    (N.laws h).powers (N.dimension.trans hd)

end Piece
end BUFM.Patch

end
end


-- Positive.ThePureTraceBoundForTheOperatorSupport
section



/-! # The trace bound and comparison with a pure closed subset -/
noncomputable section
namespace BUFM.Patch
open Matrix IsLocalRing
open Polar (Symmetry Point)
universe u
variable {R S V D : Type u} [CommRing R] [CommRing S] [CommRing V] [CommRing D]
    {U Z ι ξ : Type u} [Group U] [Group Z] [Fintype ι] [DecidableEq ι]
    {Q : ι → ι → Prop} {d : Symmetry Q Z} {τ : U →* Z} {c : U}
    {ω : Z →* Sˣ} {t : (d.δ.comp τ).ker → D} {u : ξ → U}

variable [Algebra S R] [Algebra S V] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {a : V →+* Matrix κ κ S} {P : Ideal R} {j : V →+* R}
    {z : (d.δ.comp τ).ker → V} {J : Type u} [IsEmpty J] {p : J → V}
    {ν : Z →* Rˣ}

open Geometry
variable [IsNoetherianRing R] {σ : U →* Point d ν}
    [IsLocalRing R] [Nonempty ι] [Fintype ξ]

variable [IsAdicComplete (maximalIdeal R) R] [IsDomain R]
    [IsNoetherianRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [Module.Flat S R] [IsDomain S]
    {I : ℕ → Ideal S} {T : System V κ I}
    {Ω : Ideal R → Prop} {n b : ℕ}


omit [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S] [Finite (ResidueField S)] [IsDomain S] in
theorem pure_trace_operator_lower (CA : Heights.{u}) (CF : CompleteFinite.{u})
    (ha : OverBase a) (h : OpLaws a d τ c ω z)
    (hν : ∀ l, algebraMap S R (ω l).val = (ν l).val)
    (he : ∀ x, (σ x).tag = τ x) (hu : Subgroup.closure (Set.range u) = ⊤)
    (hj : ∀ s, j (algebraMap S V s) = algebraMap S R s)
    (hp : P ∈ (Ideal.map j (RingHom.ker a)).minimalPrimes)
    (ht : Determines a j p z)
    (hz : ∀ g, j (z g) = (evenMat σ he g).trace)
    (hs : SpansAt (evenMat σ he) P)
    (hd : ringKrullDim R = ((n + (Fintype.card ξ - 1) * Fintype.card ι ^ 2 : ℕ) :
      WithBot ℕ∞)) : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
  haveI := hp.1.1
  obtain ⟨D,_,_,⟨N⟩⟩ := choose_piece ha hj hp.1.2
  haveI := N.noetherian
  obtain ⟨_,_⟩ := N.complete CF
  exact N.trace_only_lower CA h hν he hu hp ht hz hs hd



theorem System.trace_only_dimension (CA : Heights.{u}) (CF : CompleteFinite.{u})
    (h : OpLaws T.op d τ c ω z)
    (hν : ∀ l, algebraMap S R (ω l).val = (ν l).val)
    (he : ∀ x, (σ x).tag = τ x) (hu : Subgroup.closure (Set.range u) = ⊤)
    (hj : ∀ s, j (algebraMap S V s) = algebraMap S R s)
    (ht : Determines T.op j p z)
    (hz : ∀ g, j (z g) = (evenMat σ he g).trace)
    (hs : ∀ P, P.IsPrime → Ω P → SpansAt (evenMat σ he) P)
    (hd : ringKrullDim R = ((n+b + (Fintype.card ξ - 1) * Fintype.card ι ^ 2 : ℕ) :
      WithBot ℕ∞))
    {Z' : Ideal R}
    (up : ∀ ⦃P Q : Ideal R⦄, P.IsPrime → P ≤ Q → Ω Q → Ω P)
    (pure : PureOn Z' Ω (n+b)) (hn : ringKrullDim S = n)
    (inc : ∀ P : Ideal R, P.IsPrime → Ω P → T.support j ≤ P → Z' ≤ P) :
    T.RelativeDimension j Ω b :=
  dimension_by_lower up pure hn inc fun _ hp hΩ ↦
    pure_trace_operator_lower CA CF T.over_base h hν he hu hj hp ht hz (hs _ hp.1.1 hΩ) hd

end BUFM.Patch

end
end


-- Positive.TheTraceBoundAfterRestrictingToTheAbstractWords
section



/-! # Restriction of the trace comparison to the subgroup of abstract words -/
noncomputable section
namespace BUFM.Patch
open Matrix IsLocalRing
open Polar (Symmetry Point)
universe u
variable {R S V D : Type u} [CommRing R] [CommRing S] [CommRing V] [CommRing D]
    {U Z ι ξ : Type u} [Group U] [Group Z] [Fintype ι] [DecidableEq ι]
    {Q : ι → ι → Prop} {d : Symmetry Q Z} {τ : U →* Z} {c : U}
    {ω : Z →* Sˣ} {t : (d.δ.comp τ).ker → D} {u : ξ → U}

variable [Algebra S R] [Algebra S V] {κ : Type u} [Fintype κ] [DecidableEq κ]
    {a : V →+* Matrix κ κ S} {P : Ideal R} {j : V →+* R}
    {z : (d.δ.comp τ).ker → V} {J : Type u} [IsEmpty J] {p : J → V}
    {ν : Z →* Rˣ}

open Geometry
variable [IsNoetherianRing R] {σ : U →* Point d ν}
    [IsLocalRing R] [Nonempty ι] [Fintype ξ]

variable [IsAdicComplete (maximalIdeal R) R] [IsDomain R]
    [IsNoetherianRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [Module.Flat S R] [IsDomain S]
    {I : ℕ → Ideal S} {T : System V κ I}
    {Ω : Ideal R → Prop} {n b : ℕ}

variable [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [TotallyDisconnectedSpace U]
    [IsLocalHom (algebraMap S R)] {h₀ : ξ}


theorem System.profinite_trace_only_dimension (CA : Heights.{u}) (CF : CompleteFinite.{u})
    (RB : RestrictedBurnside.{u}) (h : OpLaws T.op d τ (u h₀) ω z)
    (hν : ∀ l, algebraMap S R (ω l).val = (ν l).val)
    (he : ∀ x, (σ x).tag = τ x) (hc : Polar.AdicPoints σ) (hu : Marked.Generates u)
    (hj : ∀ s, j (algebraMap S V s) = algebraMap S R s)
    (ht : Determines T.op j p z)
    (hw : T.Traces z (Fintype.card ι))
    (hz : ∀ g, j (z g) = (evenMat σ he g).trace)
    (hs : ∀ P, P.IsPrime → Ω P → SpansAt (evenMat σ he) P)
    (hd : ringKrullDim R = ((n+b + (Fintype.card ξ - 1) * Fintype.card ι ^ 2 : ℕ) :
      WithBot ℕ∞))
    {Z' : Ideal R}
    (up : ∀ ⦃P Q : Ideal R⦄, P.IsPrime → P ≤ Q → Ω Q → Ω P)
    (pure : PureOn Z' Ω (n+b)) (hn : ringKrullDim S = n)
    (inc : ∀ P : Ideal R, P.IsPrime → Ω P → T.support j ≤ P → Z' ≤ P) :
    T.RelativeDimension j Ω b := by
  let i := (abstractWords u).subtype
  let D := d.δ.comp τ
  let f := onEven D i
  have hD := sign_lc he hc
  haveI := compact_even he hc
  have hd' : DenseRange f := dense_even (abstract_dense hu) hD
  obtain ⟨L,hL,w,hl⟩ := finite_even hu hD
  have hj' (k) : IsLocallyConstant (fun g ↦ Polar.πn (maximalIdeal R) k (j (z g))) := by
    simp only [hz]; exact trace_lc he hc k
  have ht' : Determines T.op j p (z ∘ f) := by
    intro C _ _ _ b' _
    exact ht.dense T.over_base hd' (hw.locally_constant RB hl) hj' b'
  have he' (x) : ((σ.comp i) x).tag = (τ.comp i) x := he _
  have h' : OpLaws T.op d (τ.comp i) (abstractLetters u h₀) ω (z ∘ f) :=
    h.restrict i rfl f (fun _ ↦ rfl)
  exact T.trace_only_dimension CA CF h' hν he' (abstract_generates u) hj ht'
    (fun g ↦ hz (f g)) (fun P hp ho ↦ abstract_spans he hc hu (hs P hp ho))
    hd up pure hn inc


omit [IsDomain S] in
theorem System.profinite_trace_lower (CA : Heights.{u}) (CF : CompleteFinite.{u})
    (RB : RestrictedBurnside.{u}) (h : OpLaws T.op d τ (u h₀) ω z)
    (hν : ∀ l, algebraMap S R (ω l).val = (ν l).val)
    (he : ∀ x, (σ x).tag = τ x) (hc : Polar.AdicPoints σ) (hu : Marked.Generates u)
    (hj : ∀ s, j (algebraMap S V s) = algebraMap S R s)
    (ht : Determines T.op j p z)
    (hw : T.Traces z (Fintype.card ι))
    (hz : ∀ g, j (z g) = (evenMat σ he g).trace)
    (hp : P ∈ (Ideal.map j (RingHom.ker T.op)).minimalPrimes)
    (hs : SpansAt (evenMat σ he) P)
    (hd : ringKrullDim R = ((n + (Fintype.card ξ - 1) * Fintype.card ι ^ 2 : ℕ) :
      WithBot ℕ∞)) : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
  let i := (abstractWords u).subtype
  let D := d.δ.comp τ
  let f := onEven D i
  have hD := sign_lc he hc
  haveI := compact_even he hc
  have hd' : DenseRange f := dense_even (abstract_dense hu) hD
  obtain ⟨L,hL,w,hl⟩ := finite_even hu hD
  have hj' (k) : IsLocallyConstant (fun g ↦ Polar.πn (maximalIdeal R) k (j (z g))) := by
    simp only [hz]; exact trace_lc he hc k
  have ht' : Determines T.op j p (z ∘ f) := by
    intro C _ _ _ b' _
    exact ht.dense T.over_base hd' (hw.locally_constant RB hl) hj' b'
  have he' (x) : ((σ.comp i) x).tag = (τ.comp i) x := he _
  have h' : OpLaws T.op d (τ.comp i) (abstractLetters u h₀) ω (z ∘ f) :=
    h.restrict i rfl f (fun _ ↦ rfl)
  exact pure_trace_operator_lower CA CF T.over_base h' hν he' (abstract_generates u)
    hj hp ht' (fun g ↦ hz (f g)) (abstract_spans he hc hu hs) hd

end BUFM.Patch

end
end


-- Extended755.E181
section










/-! # A simultaneous count on two arrays with one omitted coordinate. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open scoped BigOperators
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
set_option maxHeartbeats 2700000

/-- Integer differences of two arrays of nonnegative integers. -/
def diff {J : Type u} (a b : J → ℕ) (i : J) : ℤ := a i - (b i : ℤ)

theorem same_interval {C a b d : ℕ} (hd : 0 < d) (h : C * a / d = C * b / d) :
    C * ((a:ℤ) - (b:ℤ)).natAbs < d := by
  have ha := Nat.mod_add_div (C*a) d
  have hb := Nat.mod_add_div (C*b) d
  have ha' := Nat.mod_lt (C*a) hd
  have hb' := Nat.mod_lt (C*b) hd
  rw [h] at ha
  have e : (C:ℤ) * ((a:ℤ) - b) = ((C*a % d : ℕ):ℤ) - ((C*b % d : ℕ):ℤ) := by
    rw [mul_sub, ← Nat.cast_mul, ← Nat.cast_mul]
    omega
  have k : ((C*a % d : ℕ):ℤ) - ((C*b % d : ℕ):ℤ) < (d:ℤ) := by omega
  have g : -((d:ℤ)) < ((C*a % d : ℕ):ℤ) - ((C*b % d : ℕ):ℤ) := by omega
  have r := abs_lt.mpr ⟨g,k⟩
  rw [← e, abs_mul, abs_of_nonneg (Int.natCast_nonneg C), ← Int.natCast_natAbs,
    ← Nat.cast_mul] at r
  exact_mod_cast r

def bound (N C : ℕ) := C^N * (N*C)^(N-1) + 1

theorem fewer_labels {N C d : ℕ} (hn : 0 < N) (hd : 0 < d) :
    (C*d)^N * (N*C * bound N C)^(N-1) < (bound N C*d)^N := by
  let B := bound N C
  have hb : 0 < B := Nat.succ_pos _
  have h : C^N * (N*C)^(N-1) < B := Nat.lt_succ_self _
  calc
    _ = (C^N * (N*C)^(N-1)) * (B^(N-1)*d^N) := by
      rw [mul_pow, mul_pow]
      unfold B
      ring
    _ < B * (B^(N-1)*d^N) := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, mul_pow]

end BUFM.PositiveBG.LatticeCount

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open scoped BigOperators
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
set_option maxHeartbeats 2700000

/-- The first array of labels records an integral representative modulo
the square of the denominator. The second omits one coordinate. -/
theorem collision (j : I) {C d : ℕ} (hc : 0 < C) (hd : 0 < d)
    (red : (I → ℕ) → I → ℕ) (hr : ∀ a i, red a i < d*d) :
    ∃ a b : I → ℕ, a ≠ b ∧ (∀ i, (diff a b i).natAbs < bound (Fintype.card I) C * d) ∧
      (∀ i, C * (diff (red a) (red b) i).natAbs < d) ∧
      (∀ i, i ≠ j → Fintype.card I * C * (diff a b i).natAbs < d) := by
  let N := Fintype.card I
  let B := bound N C
  let T := {i : I // i ≠ j}
  have hn : 0 < N := Fintype.card_pos
  have ht : Fintype.card T = N - 1 := by
    change Fintype.card {i : I // ¬ i = j} = _
    rw [Fintype.card_subtype_compl (fun i ↦ i = j)]
    simp [N]
  let castbox (x : I → Fin (B*d)) : I → ℕ := fun i ↦ (x i).val
  let key (x : I → Fin (B*d)) : (I → Fin (C*d)) × (T → Fin (N*C*B)) :=
    (fun i ↦ ⟨C * red (castbox x) i / d, by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (hr _ _) hc⟩,
     fun i ↦ ⟨N*C * castbox x i.val / d, by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rw [mul_assoc (N*C) B d]
      exact Nat.mul_lt_mul_of_pos_left (x i.val).isLt (Nat.mul_pos hn hc)⟩)
  have hcard : Fintype.card ((I → Fin (C*d)) × (T → Fin (N*C*B))) <
      Fintype.card (I → Fin (B*d)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ht]
    exact fewer_labels hn hd
  obtain ⟨x,y,hne,hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt key hcard
  refine ⟨castbox x,castbox y,fun h ↦ hne (funext (fun i ↦ Fin.ext (congrFun h i))),
    fun i ↦ ?_, fun i ↦ same_interval hd ?_, fun i hi ↦ same_interval hd ?_⟩
  · have hx := (x i).isLt
    have hy := (y i).isLt
    change ((↑(x i).val:ℤ) - ↑(y i).val).natAbs < B*d
    omega
  · exact congrArg Fin.val (congrFun (congrArg Prod.fst hxy) i)
  · exact congrArg Fin.val (congrFun (congrArg Prod.snd hxy) ⟨i,hi⟩)

end BUFM.PositiveBG.LatticeCount

end
end
