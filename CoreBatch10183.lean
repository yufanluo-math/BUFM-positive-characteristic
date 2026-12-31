import CoreBatch10177
import BUFM.DvrOrder
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular


-- Positive.IntegralProximity
section



/-! # Integral neighbourhoods and separation in the algebraic closure -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set Topology
universe u v w
set_option maxHeartbeats 1200000

variable {O K E L : Type u} [CommRing O] [IsDomain O]
    [Field K] [Field E] [Field L]

open Polynomial
variable [Algebra O E] {x y z : E} {π : O} {m n : ℕ}

omit [IsDomain O] in
theorem no_inverse [IsLocalRing O] (hp : π ∈ maximalIdeal O) (hx : IsIntegral O x) :
    algebraMap O E π * x ≠ 1 := by
  let A := integralClosure O E
  obtain ⟨P,hP⟩ := Ideal.exists_maximal A
  have he : Ideal.comap (algebraMap O A) P = maximalIdeal O :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
  rw [← he] at hp
  intro h
  have ht : algebraMap O A π * (⟨x,hx⟩ : A) = 1 := Subtype.ext h
  exact hP.ne_top (P.eq_top_iff_one.mpr (ht ▸ P.mul_mem_right (⟨x,hx⟩ : A) hp))

def Near (π : O) (n : ℕ) (x y : E) : Prop :=
  ∃ z, IsIntegral O z ∧ x-y = algebraMap O E π ^ n * z

omit [IsDomain O] in
theorem Near.weaken (h : Near π n x y) (hle : m ≤ n) : Near π m x y := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨algebraMap O E π ^ (n-m) * z,(isIntegral_algebraMap.pow _).mul hz,?_⟩
  rw [he,← mul_assoc,← pow_add,Nat.add_sub_of_le hle]

omit [IsDomain O] in
theorem Near.common (h : Near π n x z) (h' : Near π n y z) : Near π n x y := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := h'
  exact ⟨a-b,ha.sub hb,by rw [mul_sub,← he,← hf,sub_sub_sub_cancel_right]⟩

theorem separated [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O E] (hπ : Irreducible π)
    (hf : Function.Injective (algebraMap O E)) (hne : x ≠ y) :
    ∃ n, ¬Near π n x y := by
  obtain ⟨d,hd,hi⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := O) (x-y)⁻¹).exists_integral_multiple
  rw [Algebra.smul_def] at hi
  obtain ⟨n,he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (mt (Ideal.span_singleton_eq_bot (x := d)).mp hd) hπ
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp
    (show π^n ∈ Ideal.span {d} by rw [he];exact Ideal.subset_span (Set.mem_singleton _))
  refine ⟨n+1,?_⟩
  rintro ⟨z,hz,ha⟩
  apply no_inverse (π := π) (by rw [hπ.maximalIdeal_eq]; exact Ideal.subset_span (Set.mem_singleton _))
    (hz.mul ((isIntegral_algebraMap (x := c)).mul hi))
  have hh : (algebraMap O E π)^n = algebraMap O E d * algebraMap O E c := by
    rw [← map_pow,hc,map_mul]
  apply mul_left_cancel₀ (pow_ne_zero n ((map_ne_zero_iff _ hf).mpr hπ.ne_zero))
  rw [← mul_assoc,← pow_succ,← mul_assoc,← ha,mul_one,hh]
  rw [show algebraMap O E c * (algebraMap O E d * (x-y)⁻¹) =
      (x-y)⁻¹ * (algebraMap O E d * algebraMap O E c) by ac_rfl,
    ← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hne),one_mul]

end BUFM.Primes.Scaling

end
end


-- Positive.ConjugateSeparation
section



/-! # Separating conjugates by an integral congruence -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set Topology
universe u v w
set_option maxHeartbeats 1200000

variable {O K E L : Type u} [CommRing O] [IsDomain O]
    [Field K] [Field E] [Field L]

open Polynomial
variable [Algebra O E] {x y z : E} {π : O} {m n : ℕ}

omit [IsDomain O] in
theorem Near.algebra (σ : E ≃ₐ[O] E) (h : Near π n x y) :
    Near π n (σ x) (σ y) := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨σ z,hz.map σ,?_⟩
  rw [← map_sub,he,map_mul,map_pow,σ.commutes]

theorem finite_separation [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O E]
    (hπ : Irreducible π) (hf : Function.Injective (algebraMap O E))
    (x : E) (S : Finset E) : ∃ n, ∀ y ∈ S, Near π n x y → x = y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert y S _ h =>
    obtain ⟨n,h₀⟩ := h
    by_cases he : x = y
    · refine ⟨n,?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact fun _ ↦ he
      exact h₀ z hz
    obtain ⟨m,hm⟩ := separated hπ hf he
    refine ⟨max n m,?_⟩
    intro z hz hn
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact (hm (hn.weaken (le_max_right _ _))).elim
    exact h₀ _ hz (hn.weaken (le_max_left _ _))

theorem local_generation [IsDiscreteValuationRing O] [Algebra.IsAlgebraic O E]
    (K : Type u) [Field K] [Algebra O K] [Algebra K E] [IsScalarTower O K E]
    [IsGalois K E] (hπ : Irreducible π) (hf : Function.Injective (algebraMap O E))
    (x : E) : ∃ n, ∀ y, Near π n x y → x ∈ IntermediateField.adjoin K {y} := by
  classical
  let f := minpoly K x
  have hm := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := K) x)
  obtain ⟨n,hn⟩ := finite_separation hπ hf x (f.aroots E).toFinset
  refine ⟨n,?_⟩
  intro y hy
  let M := IntermediateField.adjoin K {y}
  change x ∈ M
  rw [← InfiniteGalois.fixedField_fixingSubgroup M,IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have he : σ y = y := (IntermediateField.mem_fixingSubgroup_iff M σ).mp hσ _
    (IntermediateField.subset_adjoin K _ (Set.mem_singleton _))
  have ht : Near π n (σ x) (σ y) := Near.algebra (σ.restrictScalars O) hy
  rw [he] at ht
  symm
  apply hn _ _ (hy.common ht)
  rw [Multiset.mem_toFinset,mem_aroots,aeval_algHom_apply]
  exact ⟨hm,by rw [show aeval x f = 0 from minpoly.aeval K x,map_zero]⟩

end BUFM.Primes.Scaling

end
end


-- Positive.ApproximationProduct
section


/-! # Proximity to a factor from a congruence of the product -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set Topology
universe u v w
set_option maxHeartbeats 1200000

variable {O K E L : Type u} [CommRing O] [IsDomain O]
    [Field K] [Field E] [Field L]

open Polynomial
variable [Algebra O E] {x y z : E} {π : O} {m n : ℕ}

variable {a : O} {s : Multiset E} {f g : O[X]}

omit [IsDomain O]
theorem integral_evaluation (hx : IsIntegral O x) (f : O[X]) : IsIntegral O (aeval x f) := by
  let A := integralClosure O E
  let a : A := ⟨x,hx⟩
  change IsIntegral O (aeval (A.val a) f)
  rw [aeval_algHom_apply]
  exact (aeval a f).property

theorem product_divides_power
    (ht : ∀ z : E, IsIntegral O z ∨ IsIntegral O z⁻¹)
    (h : ∀ y ∈ s, ¬Near π n x y) (hp : algebraMap O E π ≠ 0) :
    ∃ z, IsIntegral O z ∧ algebraMap O E π ^ (n*s.card) =
      (s.map fun y ↦ x-y).prod * z := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,isIntegral_one,by simp⟩
  | @cons y s ih =>
    obtain ⟨z,hz,he⟩ := ih (fun a ha ↦ h a (Multiset.mem_cons_of_mem ha))
    have hn := h y (Multiset.mem_cons_self y s)
    have hxy : x-y ≠ 0 := fun hx ↦ hn ⟨0,isIntegral_zero,by rw [hx,mul_zero]⟩
    let u := algebraMap O E π ^ n
    have hu : u ≠ 0 := pow_ne_zero _ hp
    have hv : IsIntegral O (u / (x-y)) := by
      rcases ht ((x-y) / u) with hv|hv
      · exact (hn ⟨_,hv,(mul_div_cancel₀ _ hu).symm⟩).elim
      rwa [inv_div] at hv
    refine ⟨(u/(x-y))*z,hv.mul hz,?_⟩
    rw [Multiset.card_cons,Nat.mul_succ,pow_add,he,Multiset.map_cons,Multiset.prod_cons,
      mul_mul_mul_comm,mul_div_cancel₀ _ hxy,mul_comm]

end BUFM.Primes.Scaling

end
end


-- Positive.ApproximationRoot
section


/-! # Congruent monic polynomials and the field generated by a nearby root -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set Topology
universe u v w
set_option maxHeartbeats 1200000

variable {O K E L : Type u} [CommRing O] [IsDomain O]
    [Field K] [Field E] [Field L]

open Polynomial
variable [Algebra O E] {x y z : E} {π : O} {m n : ℕ}

variable {a : O} {s : Multiset E} {f g : O[X]}

variable [IsDiscreteValuationRing O]

theorem root_evaluation (hπ : Irreducible π) (h : aeval x f = 0)
    (hg : g.map (Ideal.Quotient.mk (maximalIdeal O ^ n)) =
      f.map (Ideal.Quotient.mk (maximalIdeal O ^ n))) (hx : IsIntegral O x) :
    ∃ z, IsIntegral O z ∧ aeval x g = algebraMap O E π ^ n * z := by
  have hd : C (π^n) ∣ g-f := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have he := congrArg (fun p ↦ Polynomial.coeff p i) hg
    dsimp only at he
    rw [coeff_map,coeff_map,Ideal.Quotient.eq,hπ.maximalIdeal_eq,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton] at he
    rwa [coeff_sub]
  obtain ⟨t,ht⟩ := hd
  refine ⟨_,integral_evaluation hx t,?_⟩
  have he := congrArg (aeval x) ht
  rwa [map_sub,h,sub_zero,map_mul,aeval_C,map_pow] at he

theorem nearby_root [IsAlgClosed E] (hπ : Irreducible π)
    (hf : Function.Injective (algebraMap O E))
    (ht : ∀ z : E, IsIntegral O z ∨ IsIntegral O z⁻¹)
    (hx : IsIntegral O x) (h : aeval x f = 0) (hm : g.Monic)
    (hg : g.map (Ideal.Quotient.mk (maximalIdeal O ^ (n*g.natDegree+1))) =
      f.map (Ideal.Quotient.mk (maximalIdeal O ^ (n*g.natDegree+1)))) :
    ∃ y ∈ (g.map (algebraMap O E)).roots, Near π n x y := by
  by_contra! hn
  have hp := (map_ne_zero_iff _ hf).mpr hπ.ne_zero
  obtain ⟨z,hz,he⟩ := product_divides_power ht hn hp
  have hs := IsAlgClosed.splits (g.map (algebraMap O E))
  have hd := natDegree_eq_card_roots' ((splits_id_iff_splits _).mp hs)
  rw [hm.natDegree_map] at hd
  obtain ⟨a,ha,hd'⟩ := root_evaluation hπ h hg hx
  rw [← hd,← eval_eq_prod_roots_sub_of_monic_of_splits_id (hm.map _) hs,
    eval_map_algebraMap,hd',pow_succ] at he
  apply no_inverse (π := π) (by rw [hπ.maximalIdeal_eq];exact Ideal.subset_span (Set.mem_singleton _))
    (ha.mul hz)
  apply mul_left_cancel₀ (pow_ne_zero (n*g.natDegree) hp)
  rw [mul_one,← mul_assoc,← mul_assoc,← he]

end BUFM.Primes.Scaling

end
end


-- Positive.CountableMonic
section



/-! # Countably many monic representatives at all integral precisions -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set Topology
universe u v w
set_option maxHeartbeats 1200000

variable {O K E L : Type u} [CommRing O] [IsDomain O]
    [Field K] [Field E] [Field L]

open Polynomial
variable [Algebra O E] {x y z : E} {π : O} {m n : ℕ}

variable {a : O} {s : Multiset E} {f g : O[X]}

theorem monic_representatives (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)] :
    ∃ S : Set O[X], S.Countable ∧ ∀ f : O[X], f.Monic → ∀ m : ℕ,
      ∃ g ∈ S, g.Monic ∧ g.natDegree = f.natDegree ∧
        g.map (Ideal.Quotient.mk (maximalIdeal O ^ m)) =
        f.map (Ideal.Quotient.mk (maximalIdeal O ^ m)) := by
  classical
  let T := fun m : ℕ ↦ O ⧸ maximalIdeal O ^ m
  let C := fun m (g : O[X]) ↦ (g.natDegree,g.map (Ideal.Quotient.mk (maximalIdeal O ^ m)))
  have hc (m) (a : ℕ × (T m)[X]) : ∃ g : O[X],
      (∃ f : O[X], f.Monic ∧ C m f = a) → g.Monic ∧ C m g = a := by
    by_cases h : ∃ f : O[X], f.Monic ∧ C m f = a
    · exact ⟨h.choose,fun _ ↦ h.choose_spec⟩
    exact ⟨0,fun he ↦ False.elim (h he)⟩
  choose a ha using hc
  refine ⟨⋃ m, Set.range (a m),Set.countable_iUnion ?_,?_⟩
  · intro m
    haveI : Finite (T m) := KernelSize.finite_pow O m
    haveI : Countable (AddMonoidAlgebra (T m) ℕ) :=
      inferInstanceAs (Countable (ℕ →₀ T m))
    haveI : Countable (T m)[X] := Polynomial.toFinsupp_injective.countable
    exact Set.countable_range _
  intro f hf m
  obtain ⟨hm,he⟩ := ha m (C m f) ⟨f,hf,rfl⟩
  exact ⟨_,Set.mem_iUnion.mpr ⟨m,Set.mem_range_self _⟩,hm,
    congrArg Prod.fst he,congrArg Prod.snd he⟩

end BUFM.Primes.Scaling

end
end


-- Positive.CountableGenerators
section


/-! # A countable family of finite fields covering the coefficient closure -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set Topology
universe u v w
set_option maxHeartbeats 1200000

variable {O K E L : Type u} [CommRing O] [IsDomain O]
    [Field K] [Field E] [Field L]

variable [IsDiscreteValuationRing O] [TopologicalSpace O] [CompactSpace O]
    [Algebra O E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    {R : Type u} [CommRing R] [Algebra O R] [Module.Finite O R]

variable [Algebra O K] [IsFractionRing O K] [CharZero K] [Algebra K E]
    [IsScalarTower O K E] (M : IntermediateField K E)
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 2600000

variable [IsAlgClosed E] [Algebra.IsAlgebraic O E] [Finite (ResidueField O)]
    (hf : Function.Injective (algebraMap O E)) (hc : Continuous (algebraMap O E))

open Polynomial
include hf hc in
theorem countable_generators (K : Type u) [Field K] [CharZero K] [Algebra O K]
    [IsFractionRing O K] [Algebra K E] [IsScalarTower O K E] :
    ∃ S : Set E, S.Countable ∧ ∀ x : E, ∃ y ∈ S, x ∈ IntermediateField.adjoin K {y} := by
  classical
  haveI : Algebra.IsAlgebraic K E :=
    ⟨fun x ↦ (Algebra.IsAlgebraic.isAlgebraic (R := O) x).extendScalars
      (IsFractionRing.injective O K)⟩
  haveI : Normal K E := ⟨fun _ ↦ IsAlgClosed.splits_codomain _⟩
  haveI : IsGalois K E := {}
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨T,ht,ha⟩ := monic_representatives O
  let roots (f : O[X]) := (f.map (algebraMap O E)).roots.toFinset
  let S := ⋃ f ∈ T, (↑(roots f) : Set E)
  have hs : S.Countable := ht.biUnion (fun f _ ↦ (roots f).finite_toSet.countable)
  have h (x : E) (hx : IsIntegral O x) : ∃ y ∈ S, x ∈ IntermediateField.adjoin K {y} := by
    obtain ⟨n,hn⟩ := local_generation K hπ hf x
    obtain ⟨f,hm,he⟩ := hx
    obtain ⟨g,hg,hm',hd,hu⟩ := ha f hm (n*f.natDegree+1)
    rw [← hd] at hu
    obtain ⟨y,hy,hy'⟩ := nearby_root hπ hf (integral_or_inv K hf hc) ⟨f,hm,he⟩ he hm' hu
    exact ⟨y,mem_iUnion₂.mpr ⟨g,hg,Multiset.mem_toFinset.mpr hy⟩,hn y hy'⟩
  refine ⟨S,hs,?_⟩
  intro x
  rcases integral_or_inv K hf hc x with hx|hx
  · exact h x hx
  obtain ⟨y,hy,he⟩ := h _ hx
  exact ⟨y,hy,by simpa only [inv_inv] using (IntermediateField.adjoin K {y}).inv_mem he⟩

end BUFM.Primes.Scaling

end
end


-- Positive.BaireCoordinates
section



/-! # An open piece of the representation has a finite field of definition -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set Topology
universe u v w
set_option maxHeartbeats 1200000

variable {O K E L : Type u} [CommRing O] [IsDomain O]
    [Field K] [Field E] [Field L]

variable [IsDiscreteValuationRing O] [TopologicalSpace O] [CompactSpace O]
    [Algebra O E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    {R : Type u} [CommRing R] [Algebra O R] [Module.Finite O R]

variable [Algebra O K] [IsFractionRing O K] [CharZero K] [Algebra K E]
    [IsScalarTower O K E] (M : IntermediateField K E)
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 2600000

variable [IsAlgClosed E] [Algebra.IsAlgebraic O E] [Finite (ResidueField O)]
    (hf : Function.Injective (algebraMap O E)) (hc : Continuous (algebraMap O E))

variable {G ι : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    [T2Space G] [IsTopologicalGroup G] [Fintype ι] [DecidableEq ι] {r : G →* Matrix ι ι E}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
include hf hc in
theorem finite_piece [BaireSpace G] (K : Type u) [Field K] [CharZero K] [Algebra O K]
    [IsFractionRing O K] [Algebra K E] [IsScalarTower O K E]
    (hr : ∀ a b, Continuous fun g ↦ r g a b) :
    ∃ (T : Set E) (U : Set G), T.Finite ∧ IsOpen U ∧ U.Nonempty ∧
      ∀ g ∈ U, ∀ a b, r g a b ∈ IntermediateField.adjoin K T := by
  classical
  haveI : Algebra.IsAlgebraic K E :=
    ⟨fun x ↦ (Algebra.IsAlgebraic.isAlgebraic (R := O) x).extendScalars
      (IsFractionRing.injective O K)⟩
  obtain ⟨S,hs,he⟩ := countable_generators hf hc K
  haveI := hs.to_subtype
  let T := fun J : Finset S ↦ Subtype.val '' (↑J : Set S)
  have ht (J) : (T J).Finite := J.finite_toSet.image _
  let F := fun J ↦ IntermediateField.adjoin K (T J)
  let U := fun J ↦ ⋂ a, ⋂ b, (fun g ↦ r g a b) ⁻¹' (F J : Set E)
  have hu (J) : IsClosed (U J) := by
    haveI := (ht J).to_subtype
    haveI : FiniteDimensional K (F J) := IntermediateField.finiteDimensional_adjoin
      (fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
    exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      (finite_closed hf hc (F J)).preimage (hr a b)
  have hU : ⋃ J, U J = univ := by
    apply eq_univ_of_forall
    intro g
    have h (p : ι × ι) : ∃ y : S, r g p.1 p.2 ∈ IntermediateField.adjoin K {y.val} := by
      obtain ⟨y,hy,hg⟩ := he (r g p.1 p.2)
      exact ⟨⟨y,hy⟩,hg⟩
    choose y hy using h
    let J := (finite_range y).toFinset
    refine mem_iUnion.mpr ⟨J,mem_iInter.mpr fun a ↦ mem_iInter.mpr fun b ↦ ?_⟩
    apply IntermediateField.adjoin.mono K _ (T J) _ (hy (a,b))
    exact singleton_subset_iff.mpr ⟨_,(finite_range y).mem_toFinset.mpr (mem_range_self _),rfl⟩
  obtain ⟨J,hJ⟩ := nonempty_interior_of_iUnion_of_closed hu hU
  exact ⟨T J,_,ht J,isOpen_interior,hJ,fun _ hg a b ↦
    mem_iInter.mp (mem_iInter.mp (interior_subset hg) a) b⟩

end BUFM.Primes.Scaling

end
end


-- Positive.TranslateCoordinates
section


/-! # Translates of the open piece determine the whole compact representation -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set
universe u v w
set_option maxHeartbeats 1200000

variable {D E G ι : Type u} [CommRing D] [Field E]
    [Fintype ι] [DecidableEq ι] [Group G] (i : D →+* E)
    (r : G →* Matrix ι ι E) {d : D}

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    (K : Type u) [Field K] [Algebra K E] {U : Set G} {T : Set E}

theorem translates (ht : T.Finite) (hu : IsOpen U) (hne : U.Nonempty)
    (he : ∀ g ∈ U, ∀ a b, r g a b ∈ IntermediateField.adjoin K T) :
    ∃ S : Set E, S.Finite ∧ ∀ g a b, r g a b ∈ IntermediateField.adjoin K S := by
  classical
  let V := fun h : G ↦ (fun g ↦ h⁻¹ * g) ⁻¹' U
  have hv : ∀ h, IsOpen (V h) := fun h ↦ hu.preimage (continuous_const.mul continuous_id)
  have hc : univ ⊆ ⋃ h, V h := by
    intro g _
    obtain ⟨y,hy⟩ := hne
    refine mem_iUnion.mpr ⟨g*y⁻¹,?_⟩
    change (g*y⁻¹)⁻¹*g ∈ U
    simpa only [_root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] using hy
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover V hv hc
  let W : Set E := ⋃ h ∈ (↑J : Set G), range fun p : ι × ι ↦ r h p.1 p.2
  have hw : W.Finite := J.finite_toSet.biUnion fun _ _ ↦ finite_range _
  let M := IntermediateField.adjoin K (T ∪ W)
  refine ⟨T ∪ W,ht.union hw,?_⟩
  intro g a b
  obtain ⟨h,hj,hg⟩ := mem_iUnion₂.mp (hJ (mem_univ g))
  rw [show r g = r h * r (h⁻¹*g) by rw [← map_mul,mul_inv_cancel_left],Matrix.mul_apply]
  apply M.sum_mem
  intro c _
  apply M.mul_mem
  · apply IntermediateField.subset_adjoin
    exact Or.inr (mem_iUnion₂.mpr ⟨h,hj,(a,c),rfl⟩)
  exact IntermediateField.adjoin.mono K T _ Set.subset_union_left (he _ hg c b)

end BUFM.Primes.Scaling

end
end


-- Positive.FiniteDefinition
section



/-! # Field of definition of a continuous representation of a compact group -/
noncomputable section
namespace BUFM.Primes.Scaling
open Matrix Module IsLocalRing Set Topology
universe u v w
set_option maxHeartbeats 1200000

variable {O K E L : Type u} [CommRing O] [IsDomain O]
    [Field K] [Field E] [Field L]

variable [IsDiscreteValuationRing O] [TopologicalSpace O] [CompactSpace O]
    [Algebra O E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    {R : Type u} [CommRing R] [Algebra O R] [Module.Finite O R]

variable [Algebra O K] [IsFractionRing O K] [CharZero K] [Algebra K E]
    [IsScalarTower O K E] (M : IntermediateField K E)
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 2600000

variable [IsAlgClosed E] [Algebra.IsAlgebraic O E] [Finite (ResidueField O)]
    (hf : Function.Injective (algebraMap O E)) (hc : Continuous (algebraMap O E))

variable {G ι : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [Fintype ι] [DecidableEq ι] {r : G →* Matrix ι ι E}

include hf hc in
theorem finite_definition [CharZero O] (hr : ∀ a b, Continuous fun g ↦ r g a b) :
    ∃ (L : Set E) (B : RingIn O E L),
      ∀ g a b, ∃ x y, B.i y ≠ 0 ∧ r g a b * B.i y = B.i x := by
  let K := FractionRing O
  let i : K →+* E := IsFractionRing.lift hf
  letI : Algebra K E := i.toAlgebra
  letI : IsScalarTower O K E := IsScalarTower.of_algebraMap_eq
    fun x ↦ (IsFractionRing.lift_algebraMap (K := K) hf x).symm
  haveI : Algebra.IsAlgebraic K E :=
    ⟨fun x ↦ (Algebra.IsAlgebraic.isAlgebraic (R := O) x).extendScalars
      (IsFractionRing.injective O K)⟩
  obtain ⟨T,U,ht,hu,hne,he⟩ := finite_piece hf hc K hr
  obtain ⟨S,hs,hm⟩ := translates r K ht hu hne he
  let M := IntermediateField.adjoin K S
  haveI := hs.to_subtype
  haveI : FiniteDimensional K M := IntermediateField.finiteDimensional_adjoin
    (fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
  obtain ⟨B⟩ := ring_in M hf hc
  exact ⟨M,B,fun g a b ↦ B.frac hf (hm g a b)⟩

end BUFM.Primes.Scaling

end
end
