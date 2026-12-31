import BUFM.FiniteWords
import CoreBatch00364
import CoreBatch00198
import CoreBatch00737
import CoreBatch10528
import Mathlib.Algebra.TrivSqZeroExt
import CoreBatch10225


-- RedGAcross
section



/-! # Descending a generating triple through a degree one extension across universes -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open scoped Classical
open Reduction Reduction.FiniteExtension
universe u v
set_option maxHeartbeats 360000

theorem triple_image {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (f : G →* H) (hf : Continuous f)
    (hs : Function.Surjective f) {b : Fin 3 → G} (h : Marked.Generates b) :
    Marked.Generates (f ∘ b) := by
  have hd : Dense (f '' (Subgroup.closure (Set.range b) : Set G)) :=
    hs.denseRange.dense_image hf h
  change Dense (↑((Subgroup.closure (Set.range b)).map f) : Set H) at hd
  rw [MonoidHom.map_closure, ← Set.range_comp] at hd
  exact hd

theorem across (F : Type v) {K : Type u} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (h : Module.finrank F K = 1)
    {b : Fin 3 → GK K} (hb : Marked.Generates b) : ∃ a : Fin 3 → GK F, Marked.Generates a := by
  haveI := IsAlgClosure.ofAlgebraic F K (AlgebraicClosure K)
  let e := IsAlgClosure.equiv F (AlgebraicClosure F) (AlgebraicClosure K)
  refine ⟨_,triple_image (emb e) (FiniteExtension.continuous e) ?_ hb⟩
  intro g
  change g ∈ (emb e).range
  apply (mem_range e g).mpr
  intro x
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' (1:K) one_ne_zero).mp h x
  rw [Algebra.smul_def,mul_one] at hr
  rw [← hr,AlgHom.commutes,AlgEquiv.commutes]

end BUFM.PositiveBG.LocalRank
end

end


-- RedGDegree
section




/-! # Archimedean and finite-place degrees of the lifted rational field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open scoped Classical NumberField
open NumberField Primes Completions Sites UniqueFactorizationMonoid
universe u
set_option maxHeartbeats 400000
variable {K : Type u} [Field K] [NumberField K]

theorem real_of_rank_one (h : Module.finrank ℚ K = 1) : RealBase K := by
  have hc : Fintype.card (K →+* ℂ) = 1 := (Embeddings.card K ℂ).trans h
  obtain ⟨φ,hφ⟩ := Fintype.card_eq_one_iff.mp hc
  intro ψ x
  exact RingHom.congr_fun ((hφ (ComplexEmbedding.conjugate ψ)).trans (hφ ψ).symm) x

theorem degree_of_rank_one (h : Module.finrank ℚ K = 1) (v : Place K) : degree v = 1 := by
  apply le_antisymm _ (degree_positive v)
  let p := Primes.below v
  letI : Fact p.Prime := ⟨RationalSet.prime v⟩
  haveI := rational_max p
  have hm : (p : 𝓞 K) ∈ (v.val:Ideal (𝓞 K)) :=
    (not_iff_not.mp (Primes.below_ne (v:=v) (p:=p))).mp rfl
  have hv := Multiset.mem_toFinset.mpr ((fibre_factor (p:=p) v.val).mpr
    ⟨v.property.1,v.property.2,hm⟩)
  rw [← h,← Ideal.sum_ramification_inertia (𝓞 K) (rational p) ℚ K (rational_ne p)]
  exact Finset.single_le_sum (f:=fun P : Ideal (𝓞 K) ↦
    Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (rational p) P * (rational p).inertiaDeg P)
    (fun _ _ ↦ Nat.zero_le _) hv

end BUFM.PositiveBG.LocalRank
end

end


-- RedGFormalNil
section

/-! # Unique generic point of the completed special nilpotent cone -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Geometry.Arbitrary
variable [IsDomain A] [IsDiscreteValuationRing A] {a : A}
    {P Q : Ideal (AmbientRing ι A)}

theorem affineNil_dilates (g : OnePoly ι A →+* R) (hg : affineNil ι a ≤ RingHom.ker g) :
    affineNil ι a ≤ RingHom.ker (dilated g) := by
  obtain ⟨hn,ha⟩ := (nil_test _).mp hg
  rw [affineNil,nil_test,dilated_polyX,smul_pow,← map_pow,hn,map_zero,smul_zero]
  rw [scalar,dilated_C,show g (MvPolynomial.C a) = 0 from ha,map_zero]
  exact ⟨rfl,rfl⟩

variable [IsAdicComplete (maximalIdeal A) A]

theorem affineNil_noSplit (ha : Irreducible a) :
    NoSplit (includePolys (ι × ι) A) (affineNil ι a) := by
  intro W hw hn
  haveI := (commutative.complete A (ι × ι)).1
  have h : scalar (ι × ι) a ∈ W :=
    (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans hw.1.2)
  refine scaling_prime (matrix_jets (ι × ι) (span_uniform ha)) le_rfl hw ?_
    (affineNil_dilates _ (by rw [Ideal.mk_ker];exact hw.1.2)) hn
  rw [center,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,
    Ideal.Quotient.eq_zero_iff_mem.mpr h,Ideal.span_singleton_eq_bot.mpr rfl,sup_bot_eq,
    ← Set.range_comp,vertex]

theorem specialNil_only [Nonempty ι] (ha : Irreducible a)
    {T : Ideal (Single ι A)} (ht : T ∈ (specialNil ι a).minimalPrimes) :
    T = (RingHom.ker (nilMap ι A)).map (includePolys (ι × ι) A) := by
  rw [← map_affineNil] at ht
  have h := contract (flat_polys ha) ht
  rw [← nilMap_generic ha h]
  exact ((affineNil_noSplit ha).above ht h le_rfl).symm

end BUFM.TameGeometry.Direct
end


end


-- RedGRegularNil
section

/-! # A cyclic vector at the generic point of the completed nilpotent cone -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open JordanLabel
def orbitMatrix (N : Matrix ι ι R) (s : ι) : Matrix ι ι R :=
  Matrix.of fun i j ↦ (N ^ (Fintype.equivFin ι j).val) i s

theorem map_orbit (f : R →+* B) (N : Matrix ι ι R) (s : ι) :
    f.mapMatrix (orbitMatrix N s) = orbitMatrix (f.mapMatrix N) s := by
  ext i j
  change f ((N ^ (Fintype.equivFin ι j).val) i s) = (f.mapMatrix N ^ (Fintype.equivFin ι j).val) i s
  rw [← map_pow]
  rfl

theorem exists_regular_nil (ι k : Type u) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field k] :
    ∃ (N : Matrix ι ι k) (s : ι), N ^ Fintype.card ι = 0 ∧ orbitMatrix N s = 1 := by
  let e := Fintype.equivFin ι
  let n := Fintype.card ι
  let E := Matrix.reindexAlgEquiv k k e.symm
  let z : Fin n := ⟨0,Fintype.card_pos⟩
  refine ⟨E (Cyclic.shift k n),e.symm z,?_,?_⟩
  · have hh : Cyclic.shift k n ^ n = 0 := by
      ext i j
      rw [JordanLabel.shift_power,if_neg (by omega),Matrix.zero_apply]
    change E _ ^ n = 0
    rw [← map_pow,hh,map_zero]
  ext i j
  rw [orbitMatrix,Matrix.of_apply,← map_pow,Matrix.one_apply]
  change (Cyclic.shift k n ^ (e j).val) (e i) (e (e.symm z)) = _
  rw [e.apply_symm_apply,JordanLabel.shift_power]
  simp only [z,zero_add,Fin.val_inj,e.injective.eq_iff]

open Geometry.Arbitrary
variable [IsDomain A] [IsDiscreteValuationRing A] {a : A}
    {P Q : Ideal (AmbientRing ι A)}

variable [IsAdicComplete (maximalIdeal A) A] [Nonempty ι]
theorem regular_at_special (ha : Irreducible a)
    {f : Single ι A →+* k} (hf : RingHom.ker f ∈ (specialNil ι a).minimalPrimes) :
    ∃ s, IsUnit (orbitMatrix (f.mapMatrix (singleX ι A)) s) := by
  let j := includePolys (ι × ι) A
  let g := f.comp j
  have he : g.mapMatrix (polyX ι A) = f.mapMatrix (singleX ι A) :=
    Matrix.ext fun i j ↦ congrArg f (include_var (i,j))
  have hm : RingHom.ker g ∈ (affineNil ι a).minimalPrimes := by
    rw [← map_affineNil] at hf
    exact contract (P:=RingHom.ker f) (f:=j) (flat_polys ha) hf
  obtain ⟨N,s,hn,hs⟩ := exists_regular_nil ι (ResidueField A)
  let h := polyPoint (residue A) N
  have hh : affineNil ι a ≤ RingHom.ker h := by
    dsimp only [h]
    rw [affineNil,nil_test,polyPoint_eval]
    refine ⟨hn,?_⟩
    rw [polyPoint,scalar,MvPolynomial.eval₂Hom_C,residue_eq_zero_iff,span_uniform ha]
    exact Ideal.subset_span (Set.mem_singleton _)

  have hk : RingHom.ker g ≤ RingHom.ker h := by
    rw [nilMap_generic ha hm]
    exact nilMap_specialize ha hh
  refine ⟨s,?_⟩
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← he,← map_orbit,← RingHom.map_det]
  intro h'
  have hz := RingHom.mem_ker.mp (hk (RingHom.mem_ker.mpr h'))
  rw [RingHom.map_det,map_orbit] at hz
  dsimp only [h] at hz
  rw [polyPoint_eval,hs,det_one] at hz
  exact one_ne_zero hz

end BUFM.TameGeometry.Direct
end


end


-- RedGCharDerivative
section


/-! # Cayley–Hamilton over the dual numbers at a special fibre point -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Conormal
variable {N : Matrix ι ι R} {b : A →+* R} {α : ι → A} {f : R →+* k}

def dualPoint (D : Differential b f) : R →+* TrivSqZeroExt k k where
  toFun x := (f x,D.d x)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_one' := TrivSqZeroExt.ext (map_one _) (deriv_one D)
  map_add' x y := TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _)
  map_mul' x y := TrivSqZeroExt.ext (map_mul _ _ _) (by
    change D.d (x*y) = f x * D.d y + D.d x * f y
    rw [D.leibniz,mul_comm (f y)])

def charType (b : A →+* R) (N : Matrix ι ι R) (α : ι → A) :=
  charIdeal (1+N) (typePolynomial (b ∘ α))

theorem char_special_test [Nontrivial R] (g : R →+* B) (N : Matrix ι ι R)
    (h : ∀ i, g (b (α i)) = 1) : charType b N α ≤ RingHom.ker g ↔
      (1 + g.mapMatrix N).charpoly = (Polynomial.X-1)^Fintype.card ι := by
  rw [charType,charIdeal_test,map_add,map_one,typePolynomial_map]
  simp only [typePolynomial,Function.comp_apply,h,Polynomial.C_1,Finset.prod_const,Finset.card_univ]

theorem char_nil_derivative [Nontrivial R] (D : Differential b f)
    (h : ∀ i, f (b (α i)) = 1) (hi : charType b N α ≤ RingHom.ker f)
    (hd : Vanishes D (charType b N α)) :
    D.d.mapMatrix (N ^ Fintype.card ι) = 0 := by
  have hg : charType b N α ≤ RingHom.ker (dualPoint D) :=
    fun x hx ↦ TrivSqZeroExt.ext (RingHom.mem_ker.mp (hi hx)) (hd _ hx)
  have hα (i) : dualPoint D (b (α i)) = 1 := TrivSqZeroExt.ext (h i) (D.base _)
  rw [char_special_test _ _ hα] at hg
  have hh := deviation _ hg
  rw [← map_pow] at hh
  exact Matrix.ext fun i j ↦ congrArg TrivSqZeroExt.snd (Matrix.ext_iff.mpr hh i j)

end BUFM.TameGeometry.Direct
end


end


-- RedGLastVariation
section

/-! # n independent tangent constraints from a single cyclic vector -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Conormal

theorem last_row {N : Matrix ι ι k} {s : ι} [Nonempty ι]
    (h : IsUnit (orbitMatrix N s)) :
    ∃ l : ι → k, ∀ j : ℕ, j < Fintype.card ι →
      (∑ t, l t * (N ^ j) t s) = if j+1 = Fintype.card ι then 1 else 0 := by
  let e := Fintype.equivFin ι
  let z := e.symm ⟨Fintype.card ι-1,by have := Fintype.card_pos (α:=ι);omega⟩
  let G := orbitMatrix N s
  refine ⟨fun t ↦ G⁻¹ z t,?_⟩
  intro j hj
  have h' := Matrix.ext_iff.mpr (Matrix.nonsing_inv_mul G
    ((Matrix.isUnit_iff_isUnit_det _).mp h)) z (e.symm ⟨j,hj⟩)
  rw [Matrix.mul_apply,Matrix.one_apply] at h'
  change (∑ t, G⁻¹ z t * (N ^ (e (e.symm ⟨j,hj⟩)).val) t s) = _ at h'
  rw [e.apply_symm_apply] at h'
  rw [h']
  have hz : z = e.symm ⟨j,hj⟩ ↔ j+1 = Fintype.card ι := by
    simp only [z,e.symm.injective.eq_iff,Fin.mk.injEq]
    omega
  simp only [hz]

variable {N : Matrix ι ι R} {b : A →+* R} {f : R →+* k} {s : ι} {l w : ι → k}

theorem last_variation [Nonempty ι] (D : Differential b f)
    (hl : ∀ j : ℕ, j < Fintype.card ι →
      (∑ t, l t * (f.mapMatrix N ^ j) t s) = if j+1 = Fintype.card ι then 1 else 0)
    (hd : ∀ i j, D.d (N i j) = w i * l j)
    (hz : D.d.mapMatrix (N ^ Fintype.card ι) = 0) : w = 0 := by
  have he (j : ℕ) (hj : j ≤ Fintype.card ι) (i : ι) :
      D.d ((N ^ j) i s) = if j = Fintype.card ι then w i else 0 := by
    induction j generalizing i with
    | zero =>
      rw [pow_zero,if_neg (Fintype.card_pos (α:=ι)).ne,Matrix.one_apply]
      split
      · exact deriv_one D
      exact map_zero _
    | succ j ih =>
      rw [pow_succ',Matrix.mul_apply,map_sum]
      simp_rw [D.leibniz,hd,fun t ↦ ih (by omega) t, if_neg (show j ≠ Fintype.card ι by omega),
        mul_zero,zero_add]
      have h' := hl j hj
      rw [← map_pow] at h'
      have h'' := congrArg (fun c ↦ w i * c) h'
      dsimp only at h''
      rw [Finset.mul_sum,mul_ite,mul_one,mul_zero] at h''
      exact (Finset.sum_congr rfl (fun t _ ↦ show f ((N^j) t s) * (w i * l t) =
        w i * (l t * f ((N^j) t s)) by ring)).trans h''
  funext i
  have h := he _ le_rfl i
  rw [if_pos rfl] at h
  exact h.symm.trans (Matrix.ext_iff.mpr hz i s)

end BUFM.TameGeometry.Direct
end


end


-- RedGSingleTangent
section

/-! # The relative tangent codimension of the single prescribed matrix -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Conormal Series

omit [DecidableEq ι] in
theorem transverse_rank {V : Submodule k (ι × ι → k)} (l : ι → k)
    (h : ∀ v ∈ V, ∀ w : ι → k, (∀ i j, v (i,j) = w i * l j) → w = 0) :
    finrank k V + Fintype.card ι ≤ Fintype.card (ι × ι) := by
  let L : V × (ι → k) →ₗ[k] (ι × ι → k) :=
    { toFun z := fun c ↦ z.1.val c - z.2 c.1 * l c.2
      map_add' := by
        intro u v
        funext c
        simp [add_mul]
        ring
      map_smul' := by
        intro x u
        funext c
        simp [mul_sub,mul_assoc] }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨v,w⟩ hw
    have he (i j) : v.val (i,j) = w i * l j := sub_eq_zero.mp (congrFun hw (i,j))
    have h0 := h _ v.property w he
    subst w
    have hv : v = 0 := by
      apply Subtype.ext
      funext ⟨i,j⟩
      exact (he i j).trans (zero_mul _)
    rw [hv]
    rfl
  simpa only [finrank_prod,finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

abbrev coefficient (ι A : Type u) [CommRing A] := MvPowerSeries.C (ι × ι) A
abbrev prescribed (α : ι → A) := charType (coefficient ι A) (singleX ι A) α

theorem single_tangent [Nontrivial A] [Nonempty ι] {f : Single ι A →+* k}
    {α : ι → A} {s : ι} (hs : IsUnit (orbitMatrix (f.mapMatrix (singleX ι A)) s))
    (hα : ∀ i, f (coefficient ι A (α i)) = 1)
    (hi : prescribed α ≤ RingHom.ker f) :
    TangentBound (prescribed α) f (Fintype.card (ι × ι) - Fintype.card ι) := by
  obtain ⟨l,hl⟩ := last_row hs
  intro V hv
  apply Nat.le_sub_of_add_le
  apply transverse_rank (V:=V) l
  intro v h w he
  apply last_variation (N:=singleX ι A) (gradient f v) hl
  · intro i j
    exact (Series.at_variable (t:=f) v (i,j)).trans (he i j)
  exact char_nil_derivative _ hα hi (hv v h)

end BUFM.TameGeometry.Direct
end


end


-- RedGSingleCommon
section

/-! # A unique horizontal generalization at the generic nilpotent matrix -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Geometry.Arbitrary
variable [IsDomain A] [IsDiscreteValuationRing A] {a : A}
    {P Q : Ideal (AmbientRing ι A)}

variable [IsAdicComplete (maximalIdeal A) A] [Nonempty ι] {α : ι → A}

theorem residual_constants (ha : Irreducible a) (hr : ∀ i, residue A (α i) = 1)
    {b : A →+* k} (hb : b a = 0) : ∀ i, b (α i) = 1 := by
  intro i
  have hc : Ideal.span {a} ≤ RingHom.ker b :=
    (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hb)
  have e := RingHom.mem_ker.mp (hc (split_special ha hr i))
  rwa [map_sub,map_one,sub_eq_zero] at e

theorem special_criterion (ha : Irreducible a) (hr : ∀ i, residue A (α i) = 1)
    {T : Ideal (Single ι A)} (ht : T.IsPrime) :
    specialNil ι a ≤ T ↔ prescribed α ≤ T ∧ coefficient ι A a ∈ T := by
  obtain ⟨k,_,_,f,hf⟩ := closed_point_at ht
  rw [← hf,specialNil,nil_test,RingHom.mem_ker]
  refine and_congr_left fun h ↦ ?_
  have e := residual_constants ha hr (b:=f.comp (coefficient ι A)) h
  rw [prescribed,char_special_test f _ (show ∀ i, f (coefficient ι A (α i)) = 1 from e)]
  exact ⟨fun h ↦ unipotent ⟨_,h⟩,deviation _⟩

theorem common_single (ha : Irreducible a) (hr : ∀ i, residue A (α i) = 1)
    {T : Ideal (Single ι A)} (ht : T ∈ (specialNil ι a).minimalPrimes) :
    Common (coefficient ι A) (prescribed α) T (Fintype.card ι) := by
  haveI := ht.1.1
  obtain ⟨k,_,_,f,hf⟩ := closed_point_at ht.1.1
  obtain ⟨hi,h⟩ := (special_criterion ha hr ht.1.1).mp ht.1.2
  have h0 : f (coefficient ι A a) = 0 := RingHom.mem_ker.mp (hf.ge h)
  have e := residual_constants ha hr (b:=f.comp (coefficient ι A)) h0
  obtain ⟨s,hs⟩ := regular_at_special (f:=f) ha (by rw [hf];exact ht)
  have hi' : Fintype.card ι ≤ Fintype.card (ι × ι) :=
    Fintype.card_le_of_injective (fun i ↦ (i,i)) (fun i j e ↦ congrArg Prod.fst e)
  exact (single_tangent (f:=f) (α:=α) hs e (hi.trans hf.ge)).common
    (normal_dvr A) hf hi (by omega)

theorem special_lower (ha : Irreducible a) (hr : ∀ i, residue A (α i) = 1)
    {T : Ideal (Single ι A)} [T.IsPrime] (ht : T ∈ (specialNil ι a).minimalPrimes) :
    ↑(Fintype.card ι) + 1 ≤ T.primeHeight := by
  obtain ⟨U,hU,hl,hi,hu⟩ := common_single ha hr ht
  obtain ⟨hj,hz⟩ := (special_criterion ha hr ht.1.1).mp ht.1.2
  have hne : U ≠ T := by
    rintro rfl
    exact ha.ne_zero (hi (by rw [map_zero,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem];exact hz))
  exact (add_le_add_right hl 1).trans (Ideal.primeHeight_add_one_le_of_lt
    (lt_of_le_of_ne (hu T ht.1.1 hj le_rfl) hne))

end BUFM.TameGeometry.Direct
end


end


-- RedGSingleHeight
section


/-! # Every prescribed-characteristic-polynomial component meets the generic special point -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Geometry.PrincipalConnected

theorem height_of_near [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    [IsAdicComplete (maximalIdeal R) R] {T : Ideal R} [T.IsPrime] (h : Near T n) :
    T.primeHeight ≤ n := by
  haveI := IsLocalRing.of_surjective' (Ideal.Quotient.mk T) Ideal.Quotient.mk_surjective
  haveI : IsNoetherianRing (Localization.AtPrime T) :=
    IsLocalization.isNoetherianRing T.primeCompl _ inferInstance
  obtain ⟨a,ha⟩ := Parameters.HeightBound.finite_dimension (R:=Localization.AtPrime T)
  obtain ⟨b,hb⟩ := Parameters.HeightBound.finite_dimension (R:=R ⧸ T)
  unfold Near at h
  rw [Unrestricted.domain_formula (Q:=T),ha,hb] at h
  have he : a+b ≤ n+b := by exact_mod_cast h
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height T,Ideal.height_eq_primeHeight] at ha
  have he' : T.primeHeight = ↑a := by exact_mod_cast ha
  rw [he']
  exact_mod_cast (show a ≤ n by omega)

open Geometry.Arbitrary
variable [IsDomain A] [IsDiscreteValuationRing A] {a : A}
    {P Q : Ideal (AmbientRing ι A)}

variable [IsAdicComplete (maximalIdeal A) A] [Nonempty ι] {α : ι → A}
    {T U : Ideal (Single ι A)}

theorem single_meets (ha : Irreducible a) (hr : ∀ i, residue A (α i) = 1)
    (ht : T ∈ (prescribed α).minimalPrimes) :
    ∃ Q ∈ (specialNil ι a).minimalPrimes, T ≤ Q := by
  haveI := ht.1.1
  obtain ⟨_,_⟩ := commutative.complete A (ι × ι)
  haveI : IsDomain (Single ι A) := NoZeroDivisors.to_isDomain _
  have hn : Near T (Fintype.card ι) := Unrestricted.near_minimal
    (y:=coeffEq _ _) ht
  let y := fun _ : Fin 1 ↦ coefficient ι A a
  have he : equations y ≤ maximalIdeal (Single ι A) := by
    rw [equations,show y = (fun _ ↦ coefficient ι A a) from rfl,Set.range_const,
      Ideal.span_singleton_le_iff_mem]
    intro hu
    exact ha.not_isUnit (by simpa only [coefficient,MvPowerSeries.constantCoeff_C] using
      MvPowerSeries.isUnit_iff_constantCoeff.mp hu)
  obtain ⟨W,hW,hT,h,hw⟩ := Unrestricted.near_section hn he
  have hi : specialNil ι a ≤ W := by
    apply (special_criterion ha hr hW).mpr
    exact ⟨ht.1.2.trans hT,h (Ideal.subset_span ⟨0,rfl⟩)⟩
  obtain ⟨Q,hQ,hq⟩ := Ideal.exists_minimalPrimes_le hi
  haveI := hQ.1.1
  have e : Q = W := by
    by_contra hne
    have h1 := (add_le_add_right (special_lower ha hr hQ) 1).trans
      ((Ideal.primeHeight_add_one_le_of_lt (lt_of_le_of_ne hq hne)).trans (height_of_near hw))
    exact (Nat.not_succ_le_self (Fintype.card ι+1)) (by exact_mod_cast h1)
  exact ⟨W,e ▸ hQ,hT⟩

end BUFM.TameGeometry.Direct
end


end


-- RedGSingleOnly
section

/-! # Irreducibility of the formal scheme of one prescribed matrix -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Geometry.Arbitrary
variable [IsDomain A] [IsDiscreteValuationRing A] {a : A}
    {P Q : Ideal (AmbientRing ι A)}

variable [IsAdicComplete (maximalIdeal A) A] [Nonempty ι] {α : ι → A}
    {T U : Ideal (Single ι A)}

theorem single_only (ha : Irreducible a) (hr : ∀ i, residue A (α i) = 1)
    (ht : T ∈ (prescribed α).minimalPrimes) (hu : U ∈ (prescribed α).minimalPrimes) :
    T = U := by
  haveI := ht.1.1
  obtain ⟨_,_⟩ := commutative.complete A (ι × ι)
  haveI : IsDomain (Single ι A) := NoZeroDivisors.to_isDomain _
  obtain ⟨Q,hQ,h⟩ := single_meets ha hr ht
  obtain ⟨Q',hQ',h'⟩ := single_meets ha hr hu
  have he : Q' = Q := (specialNil_only ha hQ').trans (specialNil_only ha hQ).symm
  have hh : T.primeHeight ≤ ↑(Fintype.card ι) := height_of_near
    (PrincipalConnected.Unrestricted.near_minimal (y:=coeffEq _ _) ht)
  have hc := (common_single ha hr hQ).rigid ht.1.2 h hh
  have hl := hc.2.2 U hu.1.1 hu.1.2 (h'.trans he.le)
  exact le_antisymm hl (hu.2 ht.1 hl)

#print axioms single_only

end BUFM.TameGeometry.Direct
end


end


-- RedGProject
section

/-! # Relative polynomial projectors without denominators -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Polynomial

def factors (β : ι → R) (i : ι) := ∏ j ∈ Finset.univ.erase i, (X-C (β j))

def project (M : Matrix ι ι R) (β : ι → R) (i : ι) := aeval M (factors β i)

theorem project_commutes (M : Matrix ι ι R) (β : ι → R) (i : ι) :
    Commute (project M β i) M := by
  have e := (Commute.all (factors β i) X).map (aeval M)
  rw [aeval_X] at e
  exact e

theorem map_project (f : R →+* B) (M : Matrix ι ι R) (β : ι → R) (i : ι) :
    f.mapMatrix (project M β i) = project (f.mapMatrix M) (f ∘ β) i := by
  have h : (algebraMap B (Matrix ι ι B)).comp f =
      f.mapMatrix.comp (algebraMap R (Matrix ι ι R)) := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply,RingHom.comp_apply,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    ext i j
    change f x * (1 : Matrix ι ι B) i j = f (x * (1 : Matrix ι ι R) i j)
    rw [Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  rw [project,project,map_aeval_eq_aeval_map h]
  simp only [factors,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Function.comp_apply]

theorem factors_self {β : ι → k} (hi : Function.Injective β) (i : ι) :
    (factors β i).eval (β i) ≠ 0 := by
  rw [factors,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (hi.ne (Finset.mem_erase.mp hj).1.symm)

theorem factors_other {β : ι → k} {i j : ι} (h : j ≠ i) :
    (factors β i).eval (β j) = 0 :=
  dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem (fun t ↦ X-C (β t))
    (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩))

end BUFM.TameGeometry.Direct
end


end


-- RedGProjectEigen
section

/-! # The split centralizer acts by scalars on each eigenspace -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open Polynomial
variable {β : ι → k} {M Y : Matrix ι ι k} {v : Basis ι k (ι → k)}

theorem eigen_coordinates (hv : ∀ i, M *ᵥ v i = β i • v i) (w : ι → k) (i : ι) :
    v.repr (M *ᵥ w) i = β i * v.repr w i := by
  conv_lhs => rw [← v.sum_repr w]
  rw [← Matrix.mulVecLin_apply,_root_.map_sum]
  simp only [Matrix.mulVecLin_apply,mulVec_smul,hv,_root_.map_sum,map_smul,Finsupp.finset_sum_apply,
    Finsupp.smul_apply,Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hj
    simp [hj,hj.symm]
  · simp

theorem diagonalizes (hi : Function.Injective β) (hv : ∀ i, M *ᵥ v i = β i • v i)
    (hc : Commute Y M) (i : ι) : ∃ z : k, Y *ᵥ v i = z • v i := by
  let w := Y *ᵥ v i
  have he : M *ᵥ w = β i • w := by
    unfold w
    rw [mulVec_mulVec,← hc.eq,← mulVec_mulVec,hv,mulVec_smul]
  refine ⟨v.repr w i,v.repr.injective ?_⟩
  ext j
  rw [map_smul,Finsupp.smul_apply,Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp [w]
  rw [if_neg h,mul_zero]
  have hh := eigen_coordinates hv w j
  rw [he,map_smul,Finsupp.smul_apply,smul_eq_mul] at hh
  exact (mul_eq_zero.mp (show (β i - β j) * v.repr w j = 0 by
    rw [sub_mul,hh,sub_self])).resolve_left (sub_ne_zero.mpr (hi.ne h))

theorem project_eigen (hv : ∀ i, M *ᵥ v i = β i • v i) (i j : ι) :
    project M β i *ᵥ v j = (factors β i).eval (β j) • v j := by
  have he : Module.End.HasEigenvector (Matrix.toLinAlgEquiv' M) (β j) (v j) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (hv j),v.ne_zero j⟩
  have h := Module.End.aeval_apply_of_hasEigenvector (p:=factors β i) he
  rw [aeval_algHom_apply] at h
  exact h

end BUFM.TameGeometry.Direct
end


end


-- RedGCentralizerFamily
section

/-! # One polynomial family parametrizes all commuting matrices on the split locus -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

def family (M : Matrix ι ι R) (β z : ι → R) :=
  ∑ i, z i • project M β i

theorem family_commutes (M : Matrix ι ι R) (β z : ι → R) :
    family M β z * M = M * family M β z := by
  rw [family,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc,mul_smul_comm,(project_commutes M β i).eq]

theorem map_family (g : R →+* B) (M : Matrix ι ι R) (β z : ι → R) :
    g.mapMatrix (family M β z) = family (g.mapMatrix M) (g ∘ β) (g ∘ z) := by
  rw [family,family,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_project]
  ext a b
  exact map_mul g (z i) ((project M β i) a b)

theorem all_in_family {β : ι → k} {M Y : Matrix ι ι k}
    (hi : Function.Injective β) (he : M.charpoly = typePolynomial β) (hc : Commute Y M) :
    ∃ z, family M β z = Y := by
  obtain ⟨v,hv⟩ := eigenbasis hi he
  choose u hu using diagonalizes hi hv hc
  let z : ι → k := fun i ↦ u i / (factors β i).eval (β i)
  refine ⟨z,Matrix.toLin'.injective ?_⟩
  apply v.ext
  intro j
  rw [family,map_sum,LinearMap.sum_apply,Finset.sum_eq_single j]
  · rw [Matrix.toLin'_apply,smul_mulVec_assoc,project_eigen hv,smul_smul,Matrix.toLin'_apply,hu,
      div_mul_cancel₀ _ (factors_self hi j)]
  · intro i _ hij
    rw [Matrix.toLin'_apply,smul_mulVec_assoc,project_eigen hv,factors_other hij.symm,
      zero_smul,smul_zero]
  · simp

end BUFM.TameGeometry.Direct
end


end


-- RedGLinearEquations
section

/-! # The universal linear component over a single coefficient component -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

def linearEquations (I : Ideal R) (M : Matrix ι ι R) : Ideal (OnePoly ι R) :=
  I.map MvPolynomial.C ⊔ commuteIdeal (polyX ι R) (MvPolynomial.C.mapMatrix M)

theorem linear_test {I : Ideal R} {M : Matrix ι ι R} (g : OnePoly ι R →+* B) :
    linearEquations I M ≤ RingHom.ker g ↔
      I ≤ RingHom.ker (g.comp MvPolynomial.C) ∧
      Commute (g.mapMatrix (polyX ι R)) ((g.comp MvPolynomial.C).mapMatrix M) := by
  rw [linearEquations,sup_le_iff,Ideal.map_le_iff_le_comap,commuteIdeal_test]
  rfl

def centralPoint (b : R →+* B) (M : Matrix ι ι R) (β : ι → R) :
    OnePoly ι R →+* MvPolynomial ι B :=
  let c := (MvPolynomial.C (σ:=ι)).comp b
  polyPoint c (family (c.mapMatrix M) (c ∘ β) MvPolynomial.X)

theorem central_zeros {I : Ideal R} {b : R →+* B} (M : Matrix ι ι R) (β : ι → R)
    (h : I ≤ RingHom.ker b) : linearEquations I M ≤ RingHom.ker (centralPoint b M β) := by
  let c := (MvPolynomial.C (σ:=ι)).comp b
  have he : (centralPoint b M β).comp MvPolynomial.C = c :=
    RingHom.ext (fun _ ↦ MvPolynomial.eval₂Hom_C _ _ _)
  rw [linear_test,he,centralPoint,polyPoint_eval]
  exact ⟨fun x hx ↦ (congrArg MvPolynomial.C (RingHom.mem_ker.mp (h hx))).trans (map_zero _),
    family_commutes _ _ _⟩

theorem central_specialize {M : Matrix ι ι R} {β : ι → R} {b : R →+* B}
    {f : OnePoly ι R →+* k} {h : B →+* k}
    (hc : h.comp b = f.comp MvPolynomial.C)
    (hi : Function.Injective ((f.comp MvPolynomial.C) ∘ β))
    (he : ((f.comp MvPolynomial.C).mapMatrix M).charpoly =
      typePolynomial ((f.comp MvPolynomial.C) ∘ β))
    (hm : Commute (f.mapMatrix (polyX ι R)) ((f.comp MvPolynomial.C).mapMatrix M)) :
    RingHom.ker (centralPoint b M β) ≤ RingHom.ker f := by
  obtain ⟨z,hz⟩ := all_in_family hi he hm
  let c := (MvPolynomial.C (σ:=ι)).comp b
  let g := MvPolynomial.eval₂Hom h z
  have hg : g.comp c = f.comp MvPolynomial.C := by
    rw [← hc]
    ext x
    exact MvPolynomial.eval₂Hom_C h z (b x)
  have hx : g ∘ MvPolynomial.X = z := funext (MvPolynomial.eval₂Hom_X' h z)
  have e : g.comp (centralPoint b M β) = f := by
    apply polyPoint_eq _ _ _ _ hg
    rw [map_family,hx]
    change family ((g.comp c).mapMatrix M) ((g.comp c) ∘ β) z = _
    rw [hg,hz]
  intro x h'
  rw [RingHom.mem_ker,← e,RingHom.comp_apply,RingHom.mem_ker.mp h',map_zero]

end BUFM.TameGeometry.Direct
end


end


-- RedGLinearMinimal
section

/-! # Exactly one possible horizontal component before completing the Frobenius variables -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {I T : Ideal R} {M : Matrix ι ι R} {β : ι → R}

theorem central_minimal [Nontrivial R] {f : OnePoly ι R →+* k}
    (hf : RingHom.ker f ∈ (linearEquations I M).minimalPrimes)
    (hi : Function.Injective ((f.comp MvPolynomial.C) ∘ β))
    (he : charIdeal M (typePolynomial β) ≤ I)
    (ht : T ∈ I.minimalPrimes) (h : T ≤ RingHom.ker (f.comp MvPolynomial.C)) :
    RingHom.ker f = RingHom.ker (centralPoint (Ideal.Quotient.mk T) M β) := by
  haveI := ht.1.1
  obtain ⟨hI,hM⟩ := (linear_test f).mp hf.1.2
  have hc := he.trans hI
  rw [charIdeal_test,typePolynomial_map] at hc
  let g := Ideal.Quotient.lift T (f.comp MvPolynomial.C) h
  have hk := central_specialize (h:=g) (b:=Ideal.Quotient.mk T) (f:=f) rfl hi hc hM
  exact le_antisymm (hf.2 ⟨RingHom.ker_isPrime _,
    central_zeros _ _ (by rw [Ideal.mk_ker]; exact ht.1.2)⟩ hk) hk

abbrev pairIdeal (α : ι → A) :=
  linearEquations (prescribed α) (1 + singleX ι A)

variable [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A]
    [Nonempty ι] {α : ι → A} {a : A}

theorem pair_only (ha : Irreducible a) (hr : ∀ i, residue A (α i) = 1)
    {f : OnePoly ι (Single ι A) →+* k} {g : OnePoly ι (Single ι A) →+* K}
    (hf : RingHom.ker f ∈ (pairIdeal α).minimalPrimes)
    (hg : RingHom.ker g ∈ (pairIdeal α).minimalPrimes)
    (hi : Function.Injective ((f.comp MvPolynomial.C) ∘ coefficient ι A ∘ α))
    (hj : Function.Injective ((g.comp MvPolynomial.C) ∘ coefficient ι A ∘ α)) :
    RingHom.ker f = RingHom.ker g := by
  haveI := RingHom.ker_isPrime (f.comp MvPolynomial.C)
  haveI := RingHom.ker_isPrime (g.comp MvPolynomial.C)
  obtain ⟨T,hT,h⟩ := Ideal.exists_minimalPrimes_le ((linear_test f).mp hf.1.2).1
  obtain ⟨U,hU,h'⟩ := Ideal.exists_minimalPrimes_le ((linear_test g).mp hg.1.2).1
  have he := single_only ha hr hT hU
  subst U
  exact (central_minimal hf hi le_rfl hT h).trans (central_minimal hg hj le_rfl hT h').symm

#print axioms pair_only

end BUFM.TameGeometry.Direct
end


end


-- RedGAllJets
section

/-! # Polynomial jets for arbitrary ideals containing the indeterminates -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.Direct
open Module IsLocalRing Geometry Matrix
open scoped Classical
universe u
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p q m n : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

open MvPowerSeries Series
variable {σ : Type u} [Fintype σ]
theorem approximation {I : Ideal (MvPowerSeries σ A)} (hi : ∀ i, X i ∈ I)
    (g : MvPowerSeries σ A) (n : ℕ) :
    ∃ y, g - includePolys σ A y ∈ I ^ n := by
  induction n generalizing g with
  | zero => exact ⟨0,by rw [pow_zero,Ideal.one_eq_top]; trivial⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := Series.expand g
    choose p hp using fun i ↦ ih (v i)
    refine ⟨scalar σ (constantCoeff σ A g) + ∑ i, MvPolynomial.X i * p i,?_⟩
    rw [map_add,include_scalar,map_sum]
    nth_rw 1 [hv]
    rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,pow_succ']
    apply Ideal.sum_mem
    intro i _
    rw [map_mul,include_var,← mul_sub]
    exact Ideal.mul_mem_mul (hi i) (hp i)


theorem all_jets {m : Ideal (MvPolynomial σ A)} {I : Ideal (MvPowerSeries σ A)}
    (hv : ∀ i, MvPolynomial.X i ∈ m) (hm : m.map (includePolys σ A) = I) :
    SameJets (includePolys σ A) m I := by
  intro n
  have hi (i : σ) : X i ∈ I := by
    rw [← hm,← include_var]
    exact Ideal.mem_map_of_mem _ (hv i)
  let π := Ideal.Quotient.mk (m ^ n)
  have small (i : σ) : IsNilpotent (π (MvPolynomial.X i)) :=
    ⟨n,by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (hv i) _)⟩
  obtain ⟨q,hc,hx⟩ := at_nilpotents (π.comp MvPolynomial.C) _ small
  have hq : q.comp (includePolys σ A) = π := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [RingHom.comp_apply,includePolys,MvPolynomial.eval₂Hom_C,hc]
      rfl
    intro i
    rw [RingHom.comp_apply,include_var,hx]
  refine ⟨q,hq,?_⟩
  unfold π at hq
  have hk : I ^ n ≤ RingHom.ker q := by
    rw [← hm,← Ideal.map_pow,← Ideal.map_eq_bot_iff_le_ker,Ideal.map_map,hq,
      Ideal.map_eq_bot_iff_le_ker,Ideal.mk_ker]
  refine le_antisymm ?_ hk
  intro g hg
  obtain ⟨a,ha⟩ := approximation hi g n
  have he : a ∈ m^n := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← hq,RingHom.comp_apply]
    have hv := RingHom.mem_ker.mp (hk ha)
    rwa [map_sub,RingHom.mem_ker.mp hg,zero_sub,neg_eq_zero] at hv
  have hy := Ideal.mem_map_of_mem (includePolys σ A) he
  rw [Ideal.map_pow,hm] at hy
  simpa using Ideal.add_mem _ ha hy


end BUFM.TameGeometry.Direct
end


end
