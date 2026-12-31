import CoreBatch10506
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Fintype.Sort


-- RedGFixedRanks
section

/-! # Jordan ranks are constant in every generalization of a generic special branch -/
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

open JordanLabel
variable [Fact p.Prime] [CharP (ResidueField A) p] [Nonempty ι]

theorem rigid_affine [Infinite k] {f : Polys ι A →+* k} {g : Polys ι A →+* K}
    (ha : Irreducible a) (hq : q ≡ 1 [MOD p])
    (hf : RingHom.ker f ∈ (closed ι a q).minimalPrimes)
    (hg : alg ι A q ≤ RingHom.ker g) (ht : RingHom.ker g ≤ RingHom.ker f) :
    ∀ j, (g.mapMatrix (raw ι A true) ^ j).rank = (f.mapMatrix (raw ι A true) ^ j).rank := by
  have h : scalar (Cells ι) a ∈ RingHom.ker f :=
    (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans hf.1.2)
  haveI := vertical_char (p:=p) (f:=f.comp MvPolynomial.C) ha (RingHom.mem_ker.mp h)
  obtain ⟨_,hn⟩ := (alg_at_point f).mp (le_sup_left.trans hf.1.2)
  obtain ⟨D,hD⟩ := partition_of_nilpotent hn
  have hl : Fintype.card ι ≤ p ^ Fintype.card ι :=
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨F,N,hF,hN,hd,hr⟩ := detector k D hq hl
  obtain ⟨w,hw,hx,hy⟩ := specialize_pair hf hF hN (fun j ↦ (hD j).trans (hr j).symm)
  rw [← hx,← hy] at hd
  obtain ⟨ht',hz⟩ := (alg_at_point g).mp hg
  intro j
  have e := ranks_of_tame_detection (ht.trans hw) _ _ ht' (pow_eq_zero_of_le hl hz)
    (cast_one hq) hd j
  rw [hy,hr] at e
  exact e.trans (hD j).symm

omit [Nonempty ι] [IsDomain A] [IsDiscreteValuationRing A] in
theorem incl_raw (f : AmbientRing ι A →+* k) (b : Bool) :
    (f.comp (incl ι A)).mapMatrix (raw ι A b) = f.mapMatrix (mat (coords ι A) b) := by
  ext i j
  exact congrArg f (include_var (b,i,j))

variable [IsAdicComplete (maximalIdeal A) A]

theorem closed_affine {f : AmbientRing ι A →+* k} (ha : Irreducible a)
    (hf : RingHom.ker f ∈ (closedType ι a q).minimalPrimes) :
    RingHom.ker (f.comp (incl ι A)) ∈ (closed ι a q).minimalPrimes := by
  rw [← extends_closed] at hf
  change (RingHom.ker f).comap (incl ι A) ∈ _
  exact contract (flat_polys ha) hf

theorem rigid_formal [Infinite k] {f : AmbientRing ι A →+* k} {g : AmbientRing ι A →+* K}
    (ha : Irreducible a) (hq : q ≡ 1 [MOD p])
    (hf : RingHom.ker f ∈ (closedType ι a q).minimalPrimes)
    (hg : unitType ι A q ≤ RingHom.ker g) (ht : RingHom.ker g ≤ RingHom.ker f) :
    ∀ j, (g.mapMatrix (dev (coords ι A) ^ j)).rank =
      (f.mapMatrix (dev (coords ι A) ^ j)).rank := by
  rw [← extends_type] at hg
  have e := rigid_affine (g:=g.comp (incl ι A)) ha hq (closed_affine ha hf)
    (show alg ι A q ≤ (RingHom.ker g).comap (incl ι A) from Ideal.map_le_iff_le_comap.mp hg)
    (show (RingHom.ker g).comap (incl ι A) ≤ (RingHom.ker f).comap (incl ι A) from
      Ideal.comap_mono ht)
  rw [incl_raw,incl_raw] at e
  intro j
  rw [map_pow,map_pow]
  exact e j

end BUFM.TameGeometry.Direct
end


end


-- RedGUniqueUnit
section

/-! # Two unipotent branches above a generic special component are identical -/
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

variable [Fact p.Prime] [CharP (ResidueField A) p] [Nonempty ι]
    [IsAdicComplete (maximalIdeal A) A]

theorem rank_tests_at {f : AmbientRing ι A →+* k} [Infinite k] (ha : Irreducible a)
    (hq : q ≡ 1 [MOD p]) (hf : RingHom.ker f ∈ (closedType ι a q).minimalPrimes)
    (hp : P.IsPrime) (hi : unitType ι A q ≤ P) (ht : P ≤ RingHom.ker f) (j : ℕ) :
    RankTests f P (dev (coords ι A) ^ j) := by
  obtain ⟨K,_,_,g,hg⟩ := closed_point_at hp
  rw [← hg] at hi ht ⊢
  intro x hx
  exact hx g ht (rigid_formal ha hq hf hi ht j).le

theorem common_pair {U : Ideal (AmbientRing ι A)} (ha : Irreducible a)
    (hq : q ≡ 1 [MOD p]) (hQ : Q ∈ (closedType ι a q).minimalPrimes)
    (hp : P.IsPrime) (hu : U.IsPrime)
    (hi : unitType ι A q ≤ P) (hj : unitType ι A q ≤ U)
    (ht : P ≤ Q) (ht' : U ≤ Q) :
    Common (base ι A) (P ⊓ U) Q (Fintype.card ι ^ 2) := by
  haveI := hQ.1.1
  obtain ⟨k,_,_,f,hf⟩ := closed_point_at hQ.1.1
  have hf' : RingHom.ker f ∈ (closedType ι a q).minimalPrimes := by rw [hf]; exact hQ
  have hs (j) : RankTests f (P ⊓ U) (dev (coords ι A) ^ j) :=
    fun x h ↦ ⟨rank_tests_at ha hq hf' hp hi (ht.trans hf.ge) j x h,
      rank_tests_at ha hq hf' hu hj (ht'.trans hf.ge) j x h⟩

  have hr : relation q (coords ι A) ≤ P ⊓ U :=
    (relation_le _).trans (le_inf hi hj)
  have hn : f.mapMatrix (dev (coords ι A)) ^ Fintype.card ι = 0 :=
    nilpotent_at (hi.trans (ht.trans hf.ge))
  have he : P ⊓ U ≤ Q := inf_le_left.trans ht
  exact matrix_common hf he (tangent_orbit (he.trans hf.ge) hr
    (nilpotent_orbit hn hs).add_one)

open MatrixTheorem

theorem unique_unit {U : Ideal (AmbientRing ι A)} (ha : Irreducible a)
    (hq : q ≡ 1 [MOD p]) (hq' : 1 < q) (hQ : Q ∈ (closedType ι a q).minimalPrimes)
    (hp : P ∈ (unitType ι A q).minimalPrimes) (ht : P ≤ Q)
    (hu : U ∈ (unitType ι A q).minimalPrimes) (ht' : U ≤ Q) : P = U := by
  haveI := hp.1.1
  have h := common_pair ha hq hQ hp.1.1 hu.1.1 hp.1.2 hu.1.2 ht ht'
  have hz := horizontal_unit ha hq hp
  have hh : P.primeHeight ≤ ↑(Fintype.card ι ^ 2) := by
    rw [← all_trivial,all_as_type] at hp
    exact horizontal_height hq' ha hp hz
  have hl := (h.rigid inf_le_left ht hh).2.2 U hu.1.1 inf_le_right ht'
  exact le_antisymm hl (hu.2 hp.1 hl)

#print axioms unique_unit

end BUFM.TameGeometry.Direct
end


end


-- RedGCaseOne
section

/-! # The entire unipotent case of the completed lifting theorem -/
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

open MatrixTheorem
variable {I : Ideal R} {π : R}

theorem fibre_comap {W : Ideal (R ⧸ I)}
    (hw : W ∈ (Ideal.span {Ideal.Quotient.mk I π}).minimalPrimes) :
    W.comap (Ideal.Quotient.mk I) ∈ (I ⊔ Ideal.span {π}).minimalPrimes := by
  haveI := hw.1.1
  have hi : I ≤ W.comap (Ideal.Quotient.mk I) := by
    intro x hx
    rw [Ideal.mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact W.zero_mem
  have hj : I ⊔ Ideal.span {π} ≤ W.comap (Ideal.Quotient.mk I) :=
    sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr
      ((Ideal.span_singleton_le_iff_mem W).mp hw.1.2))
  obtain ⟨P,hp,h⟩ := Ideal.exists_minimalPrimes_le hj
  have he : W = P.map (Ideal.Quotient.mk I) :=
    le_antisymm (hw.2 (fibre_min hp).1 (Ideal.map_le_iff_le_comap.mpr h))
      (Ideal.map_le_iff_le_comap.mpr h)
  rw [he,MatrixTheorem.contract (le_sup_left.trans hp.1.2)]
  exact hp

theorem lift_on_quotient (h : ∀ Q ∈ (I ⊔ Ideal.span {π}).minimalPrimes,
    ∀ P ∈ I.minimalPrimes, P ≤ Q → ∀ U ∈ I.minimalPrimes, U ≤ Q → P = U) :
    UniqueLift (R ⧸ I) (Ideal.Quotient.mk I π) := by
  intro W hw
  haveI := hw.1.1
  obtain ⟨P,hp,hP⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal (R ⧸ I)) ≤ W)
  refine ⟨P,⟨hp,hP⟩,?_⟩
  rintro U ⟨hu,hU⟩
  have e := h _ (fibre_comap hw) _ (from_quotient hu) (Ideal.comap_mono hU)
    _ (from_quotient hp) (Ideal.comap_mono hP)
  exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective e

theorem single_on_quotient (h : ∃! P, P ∈ I.minimalPrimes) :
    IrreducibleSpectrum (R ⧸ I) := by
  obtain ⟨P,hp,he⟩ := h
  refine ⟨_,whole_min hp,?_⟩
  intro W hw
  rw [← he _ (from_quotient hw),Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]


open Geometry.Arbitrary
variable [IsDomain A] [IsDiscreteValuationRing A] {a : A}
    {P Q : Ideal (AmbientRing ι A)}

variable [Fact p.Prime] [CharP (ResidueField A) p] [Nonempty ι]
    [IsAdicComplete (maximalIdeal A) A]

theorem whole_type {α : ι → A} (ha : Irreducible a) (hq : 1 < q)
    (ht : (∀ i, α i = 1) ∨ Function.Injective α)
    (h : ∀ P ∈ (allEquations q α).minimalPrimes, base ι A a ∉ P) :
    MatrixTheorem.Whole (AmbientRing ι A ⧸ allEquations q α)
      (Ideal.Quotient.mk _ (base ι A a)) (Fintype.card ι ^ 2) := by
  intro W hw
  have hp := from_quotient hw
  have hz := h _ hp
  refine ⟨?_,hz⟩
  have e := ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hp.1.2)
  rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at e
  rw [e,horizontal_dimension hq ha ht hp hz]

theorem case_one (ha : Irreducible a) (hq' : 1 < q) (hq : q ≡ 1 [MOD p]) :
    CaseOne (allEquations q (fun _ : ι ↦ (1:A))) (base ι A a) (Fintype.card ι ^ 2) := by
  refine ⟨whole_type ha hq' (Or.inl fun _ ↦ rfl) ?_,?_⟩
  · rw [all_trivial]
    exact fun _ hp ↦ horizontal_unit ha hq hp
  rw [all_trivial]
  exact lift_on_quotient fun _ hQ _ hp ht _ hu ht' ↦ unique_unit ha hq hq' hQ hp ht hu ht'

#print axioms case_one

end BUFM.TameGeometry.Direct
end


end


-- RedGSplitFixed
section

/-! # Splitting characters force the matrix equation of finite order -/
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
variable {α : ι → A} {M F : Matrix ι ι R} {f : R →+* B}

theorem roots_divide [IsDomain A] (hi : Function.Injective α) (s : Finset ι)
    {P : A[X]} (hp : ∀ i ∈ s, P.eval (α i) = 0) : (∏ i ∈ s, (X-C (α i))) ∣ P := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i s hs ih =>
    obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr (show P.IsRoot (α i) from hp i (by simp))
    rw [Finset.prod_insert hs]
    apply mul_dvd_mul_left
    apply ih
    intro j hj
    have h := hp j (Finset.mem_insert_of_mem hj)
    rw [eval_mul,eval_sub,eval_X,eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left
      (sub_ne_zero.mpr (fun e ↦ hs ((hi e) ▸ hj)))

theorem split_fixed [IsDomain A] (hq : 1 ≤ q) (hi : Function.Injective α)
    (hu : ∀ i, α i ^ (q-1) = 1) {b : A →+* R}
    (hm : M.charpoly = (typePolynomial α).map b) : M ^ q = M := by
  have hh : typePolynomial α ∣ X^q-X := by
    apply roots_divide hi
    intro i _
    rw [eval_sub,eval_pow,eval_X,← Nat.sub_add_cancel hq,pow_succ,hu,one_mul,sub_self]
  have hc := Polynomial.map_dvd b hh
  rw [← hm,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X] at hc
  have he := _root_.map_dvd (aeval M) hc
  rw [Matrix.aeval_self_charpoly,_root_.map_sub,_root_.map_pow,aeval_X,zero_dvd_iff,
    sub_eq_zero] at he
  exact he

def coeffEq (M : Matrix ι ι R) (χ : R[X]) (i : Fin (Fintype.card ι)) :=
  (M.charpoly - χ).coeff i.val

def charIdeal (M : Matrix ι ι R) (χ : R[X]) := Ideal.span (Set.range (coeffEq M χ))

theorem type_degree [Nontrivial A] (α : ι → A) :
    (typePolynomial α).natDegree = Fintype.card ι := by
  rw [typePolynomial,natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp

theorem type_monic (α : ι → A) : (typePolynomial α).Monic :=
  monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)

end BUFM.TameGeometry.Direct
end


end


-- RedGCharIdeal
section

/-! # The split type is cut out by commutation and n characteristic coefficients -/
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
variable {α : ι → A} {M F : Matrix ι ι R} {f : R →+* B}

theorem charIdeal_test [Nontrivial R] (f : R →+* B) (β : ι → R) :
    charIdeal M (typePolynomial β) ≤ RingHom.ker f ↔
      (f.mapMatrix M).charpoly = (typePolynomial β).map f := by
  rw [RingHom.mapMatrix_apply,Matrix.charpoly_map,← sub_eq_zero,← Polynomial.map_sub,
    charIdeal,Ideal.span_le,Set.range_subset_iff]
  constructor
  · intro h
    ext i
    rw [coeff_map,coeff_zero]
    rcases lt_trichotomy i (Fintype.card ι) with hi|rfl|hi
    · exact h ⟨i,hi⟩
    · rw [coeff_sub,← Matrix.charpoly_natDegree_eq_dim M,
        (Matrix.charpoly_monic M).coeff_natDegree,Matrix.charpoly_natDegree_eq_dim M,
        ← type_degree β,(type_monic β).coeff_natDegree,sub_self,_root_.map_zero]
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt
      (show M.charpoly.natDegree < i by rwa [Matrix.charpoly_natDegree_eq_dim]),
      coeff_eq_zero_of_natDegree_lt (show (typePolynomial β).natDegree < i by rwa [type_degree]),
      sub_self,_root_.map_zero]
  intro h i
  change f (coeffEq M (typePolynomial β) i) = 0
  rw [coeffEq,← coeff_map,h,coeff_zero]

def commEntry (F M : Matrix ι ι R) (c : ι × ι) : R :=
  (F * M - M * F) c.1 c.2

def commuteIdeal (F M : Matrix ι ι R) := Ideal.span (Set.range (commEntry F M))

theorem commuteIdeal_test (f : R →+* B) : commuteIdeal F M ≤ RingHom.ker f ↔
    f.mapMatrix F * f.mapMatrix M = f.mapMatrix M * f.mapMatrix F := by
  rw [← _root_.map_mul,← _root_.map_mul,← sub_eq_zero,← _root_.map_sub,commuteIdeal,
    Ideal.span_le,Set.range_subset_iff]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ h (i,j),fun h c ↦
    congrArg (fun z : Matrix ι ι B ↦ z c.1 c.2) h⟩

theorem split_test [IsDomain A] (hq : 1 ≤ q) (hi : Function.Injective α)
    (hu : ∀ i, α i ^ (q-1) = 1) (f : AmbientRing ι A →+* B) :
    splitType q α ≤ RingHom.ker f ↔
      charIdeal (inertia (coords ι A)) (typePolynomial (base ι A ∘ α)) ≤ RingHom.ker f ∧
      commuteIdeal (phi (coords ι A)) (inertia (coords ι A)) ≤ RingHom.ker f := by
  rw [splitType,presentation_test,relation_test,charIdeal_test,commuteIdeal_test]
  refine and_congr_right fun h ↦ ?_
  have hz := h
  rw [← typePolynomial_map,Polynomial.map_map] at hz
  rw [split_fixed hq hi hu hz]

end BUFM.TameGeometry.Direct
end


end


-- RedGBlockEigen
section


/-! # Multiplicity of each block in the minimal polynomial of a cyclic Frobenius -/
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
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}

open Polynomial
def cyclicF (d : J → ℕ) (x : J → k) := blockScalars d x + blocks k d

theorem diagonal_shift (hd : ∀ i, 0 < d i) (x : J → k) (i : J) (a : ℕ) :
    (cyclicF d x - algebraMap k _ (x i)) *ᵥ ((blocks k d ^ a) *ᵥ headV k hd i) =
      (blocks k d ^ (a+1)) *ᵥ headV k hd i := by
  rw [cyclicF,Algebra.algebraMap_eq_smul_one,sub_mulVec,add_mulVec,smul_mulVec_assoc,
    one_mulVec,mulVec_mulVec _ (blockScalars d x),((scalar_commutes d x).pow_right _).eq,
    ← mulVec_mulVec,block_scalar_head,mulVec_smul,mulVec_mulVec,← pow_succ',add_sub_cancel_left]

theorem cyclic_power (hd : ∀ i, 0 < d i) (x : J → k) (i : J) (a b : ℕ) :
    ((cyclicF d x - algebraMap k _ (x i)) ^ a) *ᵥ ((blocks k d ^ b) *ᵥ headV k hd i) =
      (blocks k d ^ (b+a)) *ᵥ headV k hd i := by
  induction a with
  | zero => rw [pow_zero,one_mulVec,add_zero]
  | succ a ih => rw [pow_succ',← mulVec_mulVec,ih,diagonal_shift,Nat.add_assoc]

theorem bottom_eigen (hd : ∀ i, 0 < d i) (x : J → k) (i : J) :
    let v := (blocks k d ^ (d i - 1)) *ᵥ headV k hd i
    Module.End.HasEigenvector (Matrix.toLinAlgEquiv' (cyclicF d x)) (x i) v := by
  dsimp only
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
  constructor
  · have he := diagonal_shift hd x i (d i - 1)
    rw [Nat.sub_add_cancel (hd i),shift_end,sub_mulVec,Algebra.algebraMap_eq_smul_one,
      smul_mulVec_assoc,one_mulVec,sub_eq_zero] at he
    exact he
  let t : Fin (d i) := ⟨d i-1,by have := hd i;omega⟩
  rw [shift_head k hd i t]
  intro h
  have he := congrFun h (⟨i,t⟩ : Row d)
  simpa using he

theorem cyclic_root_dvd (hd : ∀ i, 0 < d i) (x : J → k) (i : J) {P : k[X]}
    (hp : aeval (cyclicF d x) P = 0) (a : ℕ) (ha : a ≤ d i) :
    (X - C (x i)) ^ a ∣ P := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨Q,hQ⟩ := ih (by omega)
    rw [pow_succ,hQ]
    apply mul_dvd_mul_left
    rw [dvd_iff_isRoot,IsRoot]
    let w := (blocks k d ^ (d i - 1 - a)) *ᵥ headV k hd i
    let v := (blocks k d ^ (d i - 1)) *ᵥ headV k hd i
    have h : aeval (cyclicF d x) Q *ᵥ v = 0 := by
      rw [hQ,mul_comm,_root_.map_mul,_root_.map_pow,_root_.map_sub,aeval_X,aeval_C] at hp
      have hm := congrArg (fun M : Matrix (Row d) (Row d) k ↦ M *ᵥ w) hp
      dsimp only [w] at hm
      rw [← mulVec_mulVec,cyclic_power,show d i - 1 - a + a = d i - 1 by omega,zero_mulVec] at hm
      exact hm
    have he := Module.End.aeval_apply_of_hasEigenvector (p:=Q) (bottom_eigen hd x i)
    rw [Polynomial.aeval_algHom_apply,Matrix.toLinAlgEquiv'_apply] at he
    exact (smul_eq_zero.mp (he.symm.trans h)).resolve_right (bottom_eigen hd x i).2

end BUFM.TameGeometry.Direct
end


end


-- RedGCyclicPair
section


/-! # A commuting cyclic Frobenius in each nilpotent conjugacy class -/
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
variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ}

open Polynomial
theorem cyclic_independent (hd : ∀ i, 0 < d i) {x : J → k} (hx : Function.Injective x) :
    LinearIndependent k (fun i : Fin (Fintype.card (Row d)) ↦ (cyclicF d x) ^ i.val) := by
  let P := minpoly k (cyclicF d x)
  have hdvd : (∏ i, (X-C (x i)) ^ d i) ∣ P :=
    Fintype.prod_dvd_of_coprime
      (fun i j h ↦ (pairwise_coprime_X_sub_C hx h).pow)
      (fun i ↦ cyclic_root_dvd hd x i (minpoly.aeval _ _) _ le_rfl)
  have hle := Polynomial.natDegree_le_of_dvd hdvd (minpoly.ne_zero (Matrix.isIntegral _))
  rw [natDegree_prod_of_monic _ _ (fun i _ ↦ (monic_X_sub_C _).pow _)] at hle
  have h : Fintype.card (Row d) ≤ P.natDegree := by
    simpa only [natDegree_pow,natDegree_X_sub_C,mul_one,Row,Fintype.card_sigma,
      Fintype.card_fin] using hle
  exact (linearIndependent_pow (K:=k) (cyclicF d x)).comp (Fin.castLE h) (Fin.castLE_injective h)

theorem cyclic_pair (k : Type u) [Field k] [Infinite k]
    (D : Nat.Partition (Fintype.card ι)) :
    ∃ F N : Matrix ι ι k, Commute F N ∧ N ^ Fintype.card ι = 0 ∧
      LinearIndependent k (fun i : Fin (Fintype.card ι) ↦ F ^ i.val) ∧
      ∀ a, (N ^ a).rank = jordanRank D a := by
  let d := sizes D
  let e : Row d ≃ ι := Fintype.equivOfCardEq (card_rows D)
  let E := reindexAlgEquiv k k e
  obtain ⟨x,hx,_⟩ := distinct_nonzero k (Fin D.parts.toList.length)
  have h : Commute (cyclicF d x) (blocks k d) :=
    (scalar_commutes d x).add_left (Commute.refl _)
  refine ⟨E (cyclicF d x),jordan (d:=d) k e,h.map E,jordan_nil k e (le_sizes D),
    ?_,jordan_rank k (D:=D) e⟩
  have hl : LinearIndependent k (fun i : Fin (Fintype.card ι) ↦ cyclicF d x ^ i.val) := by
    have H := cyclic_independent (positive_sizes D) hx
    rw [card_rows] at H
    exact H
  have H := hl.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  change LinearIndependent k (fun i : Fin (Fintype.card ι) ↦ E (cyclicF d x ^ i.val)) at H
  simpa only [_root_.map_pow] using H

end BUFM.TameGeometry.Direct
end


end


-- RedGTraceRelations
section

/-! # A full-rank system of linear relations on the commutator entries -/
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

variable {F M : Matrix ι ι R}

def flipped (k : Type u) [Field k] (ι : Type u) : Matrix ι ι k →ₗ[k] (ι × ι → k) where
  toFun M c := M c.2 c.1
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [Fintype ι] [DecidableEq ι] in
theorem flipped_inj (k : Type u) [Field k] (ι : Type u) :
    Function.Injective (flipped k ι) := by
  intro M N h
  exact Matrix.ext fun i j ↦ congrFun h (j,i)

def traceRows (F : Matrix ι ι R) : Matrix (Fin (Fintype.card ι)) (ι × ι) R :=
  Matrix.of fun i c ↦ (F ^ i.val) c.2 c.1

def traceDet (F : Matrix ι ι R) (v : Fin (Fintype.card ι) → ι × ι) : R :=
  (Matrix.submatrix (traceRows F) id v).det

theorem map_traceDet (f : R →+* B) (v : Fin (Fintype.card ι) → ι × ι) :
    f (traceDet F v) = traceDet (f.mapMatrix F) v := by
  rw [traceDet,traceDet,RingHom.map_det]
  congr 1
  ext i j
  change f ((F ^ i.val) (v j).2 (v j).1) = (f.mapMatrix F ^ i.val) (v j).2 (v j).1
  rw [← map_pow]
  rfl

theorem trace_minor {F : Matrix ι ι k}
    (hl : LinearIndependent k (fun i : Fin (Fintype.card ι) ↦ F ^ i.val)) :
    ∃ v : Fin (Fintype.card ι) → ι × ι, Function.Injective v ∧ traceDet F v ≠ 0 := by
  have h : LinearIndependent k (traceRows F).row :=
    hl.map' (flipped k ι) (LinearMap.ker_eq_bot.mpr (flipped_inj k ι))
  exact KernelSize.full_minor _ h.rank_matrix

theorem trace_syzygy (F M : Matrix ι ι R) :
    traceRows F *ᵥ commEntry F M = 0 := by
  funext i
  rw [mulVec,dotProduct,Fintype.sum_prod_type,Pi.zero_apply]
  change (∑ a, ∑ b, (F ^ i.val) b a * (F * M - M * F) a b) = 0
  rw [Finset.sum_comm]
  change trace (F ^ i.val * (F * M - M * F)) = 0
  rw [mul_sub,trace_sub,← mul_assoc,← mul_assoc,← pow_succ,
    trace_mul_comm (F ^ i.val * M),← mul_assoc,← pow_succ',sub_self]

end BUFM.TameGeometry.Direct
end


end


-- RedGTraceMinor
section

/-! # Eliminating n commutation equations on the open cyclic locus -/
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

variable {F M : Matrix ι ι k} {v : Fin (Fintype.card ι) → ι × ι}

theorem commute_of_minor (hv : Function.Injective v)
    (hd : traceDet F v ≠ 0) (hc : ∀ c ∉ Set.range v, commEntry F M c = 0) : F*M = M*F := by
  let E := traceRows F
  let D := E.submatrix id v
  let z := commEntry F M
  have h : D *ᵥ (z ∘ v) = 0 := by
    rw [← trace_syzygy F M]
    funext i
    rw [mulVec,dotProduct,mulVec,dotProduct]
    exact Fintype.sum_of_injective v hv (fun j ↦ E i (v j) * z (v j)) (fun c ↦ E i c * z c)
      (fun c h ↦ by dsimp only; rw [show z c = 0 from hc c h,mul_zero]) (fun j ↦ rfl)
  have hu : IsUnit D := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have hz : z ∘ v = 0 := Matrix.mulVec_injective_of_isUnit hu (h.trans (mulVec_zero D).symm)
  rw [← sub_eq_zero]
  ext i j
  by_cases ht : (i,j) ∈ Set.range v
  · obtain ⟨a,ha⟩ := ht
    have hh := congrFun hz a
    rw [Function.comp_apply,ha] at hh
    exact hh
  exact hc _ ht

abbrev Reduced (v : Fin (Fintype.card ι) → ι × ι) :=
  Fin (Fintype.card ι) ⊕ { c : ι × ι // c ∉ Set.range v }

theorem card_reduced (hv : Function.Injective v) :
    Fintype.card (Reduced v) = Fintype.card ι ^ 2 := by
  have h : Fintype.card (Set.range v) = Fintype.card ι := by
    rw [Set.card_range_of_injective hv,Fintype.card_fin]
  have he := Fintype.card_congr (Equiv.sumCompl (fun c ↦ c ∈ Set.range v))
  rw [Fintype.card_sum] at he
  change Fintype.card (Set.range v) + _ = _ at he
  rw [h,Fintype.card_prod] at he
  unfold Reduced
  rw [Fintype.card_sum,Fintype.card_fin,sq]
  exact he

open Polynomial
def smallEquations (F M : Matrix ι ι R) (β : ι → R)
    (v : Fin (Fintype.card ι) → ι × ι) : Reduced v → R :=
  Sum.elim (coeffEq M (typePolynomial β)) (fun c ↦ commEntry F M c.val)

theorem small_test {F M : Matrix ι ι R} (β : ι → R) (f : R →+* k)
    (hv : Function.Injective v) (hd : traceDet (f.mapMatrix F) v ≠ 0) :
    Ideal.span (Set.range (smallEquations F M β v)) ≤ RingHom.ker f ↔
      charIdeal M (typePolynomial β) ≤ RingHom.ker f ∧ commuteIdeal F M ≤ RingHom.ker f := by
  rw [charIdeal,Ideal.span_le,Set.range_subset_iff,Ideal.span_le,Set.range_subset_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ h (Sum.inl i),?_⟩
    rw [commuteIdeal_test]
    apply commute_of_minor hv hd
    intro c hc
    rw [commEntry,← _root_.map_mul,← _root_.map_mul,← _root_.map_sub]
    exact h (Sum.inr ⟨c,hc⟩)
  rintro ⟨hi,hc⟩ (i|c)
  · exact hi i
  rw [commuteIdeal,Ideal.span_le,Set.range_subset_iff] at hc
  exact hc c.val

end BUFM.TameGeometry.Direct
end


end


-- RedGVerticalMinor
section

/-! # Cyclicity holds at every generic special point of a split inertial type -/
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

open JordanLabel
variable {α : ι → A} [IsAdicComplete (maximalIdeal A) A]

theorem split_special (ha : Irreducible a) (hr : ∀ i, residue A (α i) = 1) (i : ι) :
    α i - 1 ∈ Ideal.span {a} := by
  rw [← span_uniform ha,← residue_eq_zero_iff,map_sub,hr,map_one,sub_self]

theorem vertical_fixed (ha : Irreducible a) (hq : 1 ≤ q) (hi : Function.Injective α)
    (hr : ∀ i, residue A (α i) = 1) (hu : ∀ i, α i ^ (q-1) = 1)
    {b : A →+* k} (hb : b a = 0) {M : Matrix ι ι k} (hz : IsNilpotent M) :
    (1+M) ^ q = 1+M := by
  have h (i) : b (α i) = 1 := by
    have hc : Ideal.span {a} ≤ RingHom.ker b :=
      (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hb)
    have e := RingHom.mem_ker.mp (hc (split_special ha hr i))
    rwa [map_sub,map_one,sub_eq_zero] at e
  apply split_fixed hq hi hu (b:=b)
  rw [unipotent hz,typePolynomial_map]
  simp only [typePolynomial,Function.comp_apply,h,Polynomial.C_1,Finset.prod_const,Finset.card_univ]

theorem vertical_minor [Nonempty ι] (ha : Irreducible a) (hq : 1 ≤ q)
    (hi : Function.Injective α) (hr : ∀ i, residue A (α i) = 1) (hu : ∀ i, α i ^ (q-1) = 1)
    (hp : P ∈ (closedType ι a q).minimalPrimes) :
    ∃ v : Fin (Fintype.card ι) → ι × ι, Function.Injective v ∧
      traceDet (phi (coords ι A)) v ∉ P := by
  obtain ⟨k,_,_,f,hf⟩ := closed_point_at hp.1.1
  rw [← hf] at hp ⊢
  have hf' := closed_affine ha hp
  let g := f.comp (incl ι A)
  have hb : f (base ι A a) = 0 :=
    (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans hp.1.2)
  have hz := ((alg_at_point g).mp (le_sup_left.trans hf'.1.2)).2
  obtain ⟨D,hD⟩ := partition_of_nilpotent hz
  obtain ⟨F,N,hc,hn,hl,hr'⟩ := cyclic_pair k D
  have ht : intertwines q F N := by
    rw [intertwines,vertical_fixed ha hq hi hr hu (b:=f.comp (base ι A)) hb ⟨_,hn⟩,
      mul_add,add_mul,mul_one,one_mul,hc.eq]

  obtain ⟨w,hw,hx,_⟩ := specialize_pair hf' ht hn (fun j ↦ (hD j).trans (hr' j).symm)
  obtain ⟨v,hv,hd⟩ := trace_minor hl
  refine ⟨v,hv,?_⟩
  intro hy
  rw [RingHom.mem_ker,map_traceDet,phi,map_add,map_one] at hy
  have h : traceDet (1 + raw ι A false) v ∈ RingHom.ker (f.comp (incl ι A)) := by
    rw [RingHom.mem_ker,map_traceDet,map_add,map_one,incl_raw]
    exact hy
  have h' := hw h
  rw [RingHom.mem_ker,map_traceDet,hx] at h'
  exact hd h'

end BUFM.TameGeometry.Direct
end


end


-- RedGHorizontalSplit
section

/-! # No vertical branches for split tame types -/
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

variable {α : ι → A} [IsAdicComplete (maximalIdeal A) A]

theorem height_cyclic (hq : 1 ≤ q) (hi : Function.Injective α) (hu : ∀ i, α i ^ (q-1) = 1)
    [P.IsPrime] (hp : P ∈ (splitType q α).minimalPrimes)
    {v : Fin (Fintype.card ι) → ι × ι} (hv : Function.Injective v)
    (hd : traceDet (phi (coords ι A)) v ∉ P) : P.primeHeight ≤ ↑(Fintype.card ι ^ 2) := by
  let E := smallEquations (phi (coords ι A)) (inertia (coords ι A)) (base ι A ∘ α) v
  have he (Q : Ideal (AmbientRing ι A)) (hQ : Q.IsPrime) (h : Q ≤ P) :
      Ideal.span (Set.range E) ≤ Q ↔ splitType q α ≤ Q := by
    obtain ⟨k,_,_,f,hf⟩ := closed_point_at hQ
    have ht : traceDet (f.mapMatrix (phi (coords ι A))) v ≠ 0 := by
      rw [← map_traceDet,Ne,← RingHom.mem_ker,hf]
      exact fun e ↦ hd (h e)
    rw [← hf,split_test hq hi hu]
    exact small_test _ _ hv ht
  have hw : P ∈ (Ideal.span (Set.range E)).minimalPrimes :=
    ⟨⟨hp.1.1,(he _ hp.1.1 le_rfl).mpr hp.1.2⟩,fun Q hQ h ↦
      hp.2 ⟨hQ.1,(he Q hQ.1 h).mp hQ.2⟩ h⟩
  haveI := (commutative.complete A (Cells ι)).1
  have hh := entries_height hw
  rwa [card_reduced hv] at hh

theorem horizontal_split [Nonempty ι] (ha : Irreducible a) (hq : 1 ≤ q)
    (hi : Function.Injective α) (hr : ∀ i, residue A (α i) = 1) (hu : ∀ i, α i ^ (q-1) = 1)
    (hp : P ∈ (splitType q α).minimalPrimes) : base ι A a ∉ P := by
  haveI := hp.1.1
  intro hz
  have hQ : P ∈ (closedType ι a q).minimalPrimes := by
    rw [← split_closed (split_special ha hr)]
    exact ⟨⟨hp.1.1,sup_le hp.1.2 ((Ideal.span_singleton_le_iff_mem _).mpr hz)⟩,
      fun Q hQ h ↦ hp.2 ⟨hQ.1,le_sup_left.trans hQ.2⟩ h⟩
  obtain ⟨v,hv,hd⟩ := vertical_minor ha hq hi hr hu hQ
  have hh := height_cyclic hq hi hu hp hv hd
  obtain ⟨k,_,_,f,hf⟩ := closed_point_at hp.1.1
  have hn : f.mapMatrix (dev (coords ι A)) ^ Fintype.card ι = 0 :=
    nilpotent_at ((le_sup_left.trans hQ.1.2).trans hf.ge)
  have ho : Orbital (base ι A) f P (inertia (coords ι A)) := by
    rw [← hf]
    exact (nilpotent_orbit hn (fun _ ↦ rankTests_ker _ _)).add_one
  have ht : relation q (coords ι A) ≤ P := (relation_le _).trans hp.1.2
  have hc := matrix_common (I:=P) hf le_rfl (tangent_orbit hf.ge ht ho)
  have hinj := (hc.rigid (Q:=P) le_rfl le_rfl hh).2.1
  exact ha.ne_zero (hinj (by rw [map_zero,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem];exact hz))

#print axioms horizontal_split

end BUFM.TameGeometry.Direct
end


end


-- RedGTriangularNil
section



/-! # Triangularization of nilpotent matrices in the prescribed coordinates -/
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

def StrictLower (N : Matrix ι ι R) : Prop :=
  ∀ i j, N i j ≠ 0 → (Fintype.equivFin ι) j < (Fintype.equivFin ι) i

theorem StrictLower.nil {N : Matrix ι ι R} (h : StrictLower N) :
    N ^ Fintype.card ι = 0 := by
  let e := Fintype.equivFin ι
  have H (a : ℕ) (i j : ι) (ha : (e i).val < a) : (N^a) i j = 0 := by
    induction a generalizing i j with
    | zero => omega
    | succ a ih =>
      rw [pow_succ',Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu : N i u = 0
      · rw [hu,zero_mul]
      have h' : (e u).val < (e i).val := h i u hu
      rw [ih u j (by omega),mul_zero]
  exact Matrix.ext fun i j ↦ H _ i j (e i).isLt

theorem lower_jordan (D : Nat.Partition (Fintype.card ι)) :
    ∃ e : Row (sizes D) ≃ ι, StrictLower (jordan (d:=sizes D) k e) := by
  let d := sizes D
  letI : Fintype (Lex (Row d)) := Fintype.ofEquiv _ toLex
  have he : Fintype.card (Lex (Row d)) = Fintype.card ι :=
    (Fintype.card_congr toLex).symm.trans (card_rows D)
  let a := (monoEquivOfFin _ he).symm
  let e := (toLex.trans a.toEquiv).trans (Fintype.equivFin ι).symm
  refine ⟨e,?_⟩
  intro x y h
  obtain ⟨⟨i,s⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨j,t⟩,rfl⟩ := e.surjective y
  rw [jordan,reindexAlgEquiv_apply,reindex_apply,Matrix.submatrix_apply,
    e.symm_apply_apply,e.symm_apply_apply,← pow_one (blocks k d)] at h
  by_cases hij : i = j
  · subst j
    rw [blocks_power_same] at h
    have hs : t < s := by
      split at h
      · exact Fin.lt_iff_val_lt_val.mpr (by omega)
      exact False.elim (h rfl)
    simp only [e,Equiv.trans_apply,Equiv.apply_symm_apply]
    exact a.strictMono (show toLex (⟨i,t⟩ : Row d) < toLex (⟨i,s⟩ : Row d)
      from Sigma.Lex.right _ _ hs)
  exact False.elim (h (blocks_power_other k d _ hij _ _))

theorem strict_triangularization {N : Matrix ι ι k} (hn : N ^ Fintype.card ι = 0) :
    ∃ (G : (Matrix ι ι k)ˣ) (T : Matrix ι ι k), StrictLower T ∧ G.val * T * G.inv = N := by
  obtain ⟨D,hD⟩ := partition_of_nilpotent hn
  obtain ⟨e,he⟩ := lower_jordan (k:=k) D
  obtain ⟨G,hG⟩ := matrix_conjugate_of_ranks he.nil hn (fun a ↦
    (jordan_rank k (D:=D) e a).trans (hD a).symm)
  exact ⟨G,_,he,hG⟩

end BUFM.TameGeometry.Direct
end


end


-- RedGUniversalTriangle
section

/-! # Polynomial parametrization of the nilpotent cone over the residue field -/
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

theorem StrictLower.conjugate [Nonempty ι] {T : Matrix ι ι R} (h : StrictLower T)
    (G : Matrix ι ι R) : (G * T * G.adjugate) ^ Fintype.card ι = 0 := by
  have he (n : ℕ) : (G * T * G.adjugate) ^ (n+1) =
      G.det ^ n • (G * T ^ (n+1) * G.adjugate) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih,smul_mul_assoc,← mul_assoc,← mul_assoc,
        mul_assoc (G * T ^ (n+1)) G.adjugate G,adjugate_mul,mul_smul_comm,mul_one,
        smul_mul_assoc,smul_mul_assoc,smul_smul,← pow_succ,mul_assoc G (T ^ (n+1)),← pow_succ]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=ι)).ne'
  change Fintype.card ι = n+1 at hn
  have hh := he n
  rwa [← hn,h.nil,mul_zero,zero_mul,smul_zero] at hh

theorem parametrize_lower {N : Matrix ι ι k} (hn : N ^ Fintype.card ι = 0) :
    ∃ G T : Matrix ι ι k, StrictLower T ∧ G * T * G.adjugate = N := by
  obtain ⟨G,T,hT,h⟩ := strict_triangularization hn
  have hd := (Matrix.isUnit_iff_isUnit_det G.val).mp G.isUnit
  refine ⟨G.val,G.val.det⁻¹ • T,?_,?_⟩
  · intro i j hne
    exact hT _ _ fun hz ↦ hne (by rw [Matrix.smul_apply,hz,smul_zero])

  have hg : G.val.adjugate = G.val.det • G.inv := by
    rw [← one_mul G.val.adjugate,← G.inv_val,mul_assoc,mul_adjugate,mul_smul_comm,mul_one]
  rw [hg,mul_smul_comm G.val.det⁻¹,smul_mul_assoc,mul_smul_comm,smul_smul,inv_mul_cancel₀ hd.ne_zero,
    one_smul,h]

def lowerPart (T : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if (Fintype.equivFin ι) j < (Fintype.equivFin ι) i then T i j else 0

omit [DecidableEq ι] in
theorem lowerPart_lower (T : Matrix ι ι R) : StrictLower (lowerPart T) := by
  intro i j h
  by_contra hn
  exact h (if_neg hn)

omit [DecidableEq ι] in
theorem lowerPart_fixed {T : Matrix ι ι R} (h : StrictLower T) : lowerPart T = T := by
  ext i j
  rw [lowerPart,Matrix.of_apply]
  split
  · rfl
  next hh => exact (not_not.mp (fun hn ↦ hh (h i j hn))).symm

theorem lowerPart_map (g : R →+* B) (T : Matrix ι ι R) :
    g.mapMatrix (lowerPart T) = lowerPart (g.mapMatrix T) := by
  ext i j
  change g (if _ then T i j else 0) = if _ then g (T i j) else 0
  split <;> simp

end BUFM.TameGeometry.Direct
end


end


-- RedGNilCone
section

/-! # All field-valued nilpotents arise by specialization of one polynomial family -/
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

abbrev Single (ι A : Type u) [CommRing A] := MvPowerSeries (ι × ι) A
abbrev OnePoly (ι A : Type u) [CommRing A] := MvPolynomial (ι × ι) A

def singleX (ι A : Type u) [CommRing A] : Matrix ι ι (Single ι A) :=
  Matrix.of fun i j ↦ MvPowerSeries.X (i,j)

def polyX (ι A : Type u) [CommRing A] : Matrix ι ι (OnePoly ι A) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i,j)

def nilEntries (N : Matrix ι ι R) (c : ι × ι) := (N ^ Fintype.card ι) c.1 c.2

def nilFibre (N : Matrix ι ι R) (x : R) := Ideal.span (Set.range (nilEntries N)) ⊔ Ideal.span {x}

theorem nil_test (f : R →+* B) {N : Matrix ι ι R} {x : R} :
    nilFibre N x ≤ RingHom.ker f ↔ f.mapMatrix N ^ Fintype.card ι = 0 ∧ f x = 0 := by
  rw [nilFibre,sup_le_iff,Ideal.span_le,Set.range_subset_iff,Ideal.span_singleton_le_iff_mem,
    RingHom.mem_ker,← map_pow]
  exact and_congr_left' ⟨fun h ↦ Matrix.ext fun i j ↦ h (i,j),
    fun h c ↦ congrArg (fun M : Matrix ι ι B ↦ M c.1 c.2) h⟩

theorem map_nil (f : R →+* B) (N : Matrix ι ι R) (x : R) :
    (nilFibre N x).map f = nilFibre (f.mapMatrix N) (f x) := by
  have he : f ∘ nilEntries N = nilEntries (f.mapMatrix N) := by
    funext c
    rw [nilEntries,← map_pow]
    rfl
  rw [nilFibre,Ideal.map_sup,Ideal.map_span,← Set.range_comp,he,Ideal.map_span,
    Set.image_singleton,nilFibre]

def polyPoint (c : A →+* R) (N : Matrix ι ι R) : OnePoly ι A →+* R :=
  MvPolynomial.eval₂Hom c fun i ↦ N i.1 i.2

theorem polyPoint_eval (c : A →+* R) (N : Matrix ι ι R) :
    (polyPoint c N).mapMatrix (polyX ι A) = N :=
  Matrix.ext fun i j ↦ MvPolynomial.eval₂Hom_X' _ _ (i,j)

theorem polyPoint_eq (c : A →+* R) (N : Matrix ι ι R)
    (g : R →+* B) (f : OnePoly ι A →+* B)
    (hc : g.comp c = f.comp MvPolynomial.C) (hn : g.mapMatrix N = f.mapMatrix (polyX ι A)) :
    g.comp (polyPoint c N) = f := by
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [RingHom.comp_apply,polyPoint,MvPolynomial.eval₂Hom_C]
    exact DFunLike.congr_fun hc x
  intro i
  rw [RingHom.comp_apply,polyPoint,MvPolynomial.eval₂Hom_X']
  exact Matrix.ext_iff.mpr hn i.1 i.2

def genericNil (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] :
    Matrix ι ι (Polys ι k) :=
  raw ι k false * lowerPart (raw ι k true) * (raw ι k false).adjugate

theorem genericNil_nil [Nonempty ι] : genericNil ι k ^ Fintype.card ι = 0 :=
  (lowerPart_lower _).conjugate _

theorem genericNil_specialize (c : k →+* K) {N : Matrix ι ι K} (hn : N ^ Fintype.card ι = 0) :
    ∃ g : Polys ι k →+* K, g.comp MvPolynomial.C = c ∧ g.mapMatrix (genericNil ι k) = N := by
  obtain ⟨G,T,hT,h⟩ := parametrize_lower hn
  let v : Cells ι → K := fun i ↦ if i.1 then T i.2.1 i.2.2 else G i.2.1 i.2.2
  let g := MvPolynomial.eval₂Hom c v
  have hG : g.mapMatrix (raw ι k false) = G :=
    Matrix.ext fun i j ↦ MvPolynomial.eval₂Hom_X' _ v (false,i,j)
  have hU : g.mapMatrix (raw ι k true) = T :=
    Matrix.ext fun i j ↦ MvPolynomial.eval₂Hom_X' _ v (true,i,j)
  refine ⟨g,RingHom.ext fun _ ↦ MvPolynomial.eval₂Hom_C _ v _,?_⟩
  rw [genericNil,map_mul,map_mul,RingHom.map_adjugate,lowerPart_map,hG,hU,lowerPart_fixed hT,h]

end BUFM.TameGeometry.Direct
end


end


-- RedGAffineNil
section

/-! # Unique minimal prime of the affine special fibre of the inertia matrix -/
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

def nilMap (ι A : Type u) [Fintype ι] [DecidableEq ι] [CommRing A] [IsLocalRing A] :
    OnePoly ι A →+* Polys ι (ResidueField A) :=
  polyPoint (MvPolynomial.C.comp (residue A)) (genericNil ι (ResidueField A))

abbrev affineNil (ι : Type u) [Fintype ι] [DecidableEq ι] (a : A) :=
  nilFibre (polyX ι A) (scalar (ι × ι) a)
abbrev specialNil (ι : Type u) [Fintype ι] [DecidableEq ι] (a : A) :=
  nilFibre (singleX ι A) (MvPowerSeries.C (ι × ι) A a)

theorem map_affineNil : (affineNil ι a).map (includePolys (ι × ι) A) = specialNil ι a := by
  have h : (includePolys (ι × ι) A).mapMatrix (polyX ι A) = singleX ι A :=
    Matrix.ext fun i j ↦ include_var (i,j)
  rw [affineNil,map_nil,h,include_scalar,specialNil]

theorem nilMap_specialize (ha : Irreducible a)
    {f : OnePoly ι A →+* k} (hf : affineNil ι a ≤ RingHom.ker f) :
    RingHom.ker (nilMap ι A) ≤ RingHom.ker f := by
  obtain ⟨hn,h⟩ := (nil_test _).mp hf
  have hker : maximalIdeal A ≤ RingHom.ker (f.comp MvPolynomial.C) := by
    rw [span_uniform ha,Ideal.span_singleton_le_iff_mem]
    exact h

  let b : ResidueField A →+* k := Ideal.Quotient.lift _ _ hker
  obtain ⟨g,hg,he⟩ := genericNil_specialize b hn
  have e : g.comp (nilMap ι A) = f :=
    polyPoint_eq _ _ g f (by rw [← RingHom.comp_assoc,hg]; rfl) he
  intro x hx
  rw [RingHom.mem_ker,← e,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]

theorem nilMap_point [Nonempty ι] (ha : Irreducible a) :
    affineNil ι a ≤ RingHom.ker (nilMap ι A) := by
  have hh : residue A a = 0 := (residue_eq_zero_iff _).mpr
    (by rw [span_uniform ha];exact Ideal.subset_span (Set.mem_singleton _))
  rw [affineNil,nil_test,nilMap,polyPoint_eval]
  refine ⟨genericNil_nil,?_⟩
  rw [polyPoint,scalar,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,hh,map_zero]

theorem nilMap_generic [Nonempty ι] (ha : Irreducible a)
    {T : Ideal (OnePoly ι A)} (ht : T ∈ (affineNil ι a).minimalPrimes) :
    T = RingHom.ker (nilMap ι A) := by
  obtain ⟨k,_,_,f,hf⟩ := closed_point_at ht.1.1
  rw [← hf] at ht ⊢
  have h := nilMap_specialize ha ht.1.2
  exact le_antisymm (ht.2 ⟨RingHom.ker_isPrime _,nilMap_point ha⟩ h) h

end BUFM.TameGeometry.Direct
end


end


-- RedGConeScaling
section

/-! # Preservation of homogeneous components over a complete coefficient ring -/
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
variable {σ : Type u} {m W U : Ideal (MvPolynomial σ A)} {I : Ideal R}
    {f : MvPolynomial σ A →+* R}

def dilated (g : MvPolynomial σ A →+* R) :=
  scale (g.comp MvPolynomial.C) (g ∘ MvPolynomial.X)

theorem dilated_C (g : MvPolynomial σ A →+* R) (x : A) :
    dilated g (MvPolynomial.C x) = Polynomial.C (g (MvPolynomial.C x)) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem dilated_X (g : MvPolynomial σ A →+* R) (i : σ) :
    dilated g (MvPolynomial.X i) = Polynomial.C (g (MvPolynomial.X i)) * Polynomial.X :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem dilated_polyX (g : OnePoly ι A →+* R) :
    (dilated g).mapMatrix (polyX ι A) = (X : R[X]) • (C.mapMatrix (g.mapMatrix (polyX ι A))) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,mul_comm]
  exact dilated_X g (i,j)

theorem scaling_prime [IsLocalRing R] [IsNoetherianRing R]
    (hj : SameJets f m I) (hi : I ≤ maximalIdeal R) (hw : W ∈ U.minimalPrimes)
    (hm : m.map (Ideal.Quotient.mk W) = vertex (Ideal.Quotient.mk W ∘ MvPolynomial.X))
    (hd : U ≤ RingHom.ker (dilated (Ideal.Quotient.mk W))) (hn : W.map f ≠ ⊤) :
    (W.map f).IsPrime := by
  haveI := hw.1.1
  let g := Ideal.Quotient.mk W
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective
  have he : MvPolynomial.eval₂Hom (g.comp MvPolynomial.C) (g ∘ MvPolynomial.X) = g :=
    MvPolynomial.ringHom_ext (fun _ ↦ MvPolynomial.eval₂Hom_C _ _ _)
      (fun _ ↦ MvPolynomial.eval₂Hom_X' _ _ _)
  have hk : RingHom.ker g = W := Ideal.mk_ker
  obtain ⟨t,ht⟩ := scale_component (U:=U) (by rw [he]; exact hg)
    (by rw [he,hk]; exact hw) hd
  let π := Ideal.Quotient.mk (W.map f)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  haveI : Nontrivial (R ⧸ W.map f) := Ideal.Quotient.nontrivial hn
  haveI := IsLocalRing.of_surjective' π hπ
  have hne : I.map π ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
      ((Ideal.map_mono hi).trans (max_map hπ).le)
  haveI : IsHausdorff (I.map π) (R ⧸ W.map f) := IsHausdorff.of_isLocalRing _ _ hne
  obtain ⟨l,_,hs,h⟩ := hj.induced hg hk
  change m.map g = vertex (g ∘ MvPolynomial.X) at hm
  rw [hm] at h
  exact (Ideal.Quotient.isDomain_iff_prime _).mp (ht.domain (f:=l) (I:=I.map π) hs h)

end BUFM.TameGeometry.Direct
end


end
