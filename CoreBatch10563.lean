import CoreBatch10475
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank


-- GSize
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

theorem Curve.generic_of_units (H : Curve R O) {x : O}
    (h : ∀ a : R, IsUnit (x-algebraMap R O a)) : Generic R x := by
  haveI := H.rich
  haveI := H.localHom
  let j := ResidueField.map (algebraMap R O)
  letI : Algebra (ResidueField R) (ResidueField O) := j.toAlgebra
  have hx : Transcendental (ResidueField R) (residue O x) := by
    intro ha
    obtain ⟨a,he⟩ := closed_scalar ha
    obtain ⟨b,rfl⟩ := residue_surjective a
    change ResidueField.map (algebraMap R O) (residue R b) = _ at he
    rw [ResidueField.map_residue] at he
    exact ((residue_ne_zero_iff_isUnit _).mpr (h b)) (by rw [map_sub,he,sub_self])
  have he : (residue O).comp (algebraMap R O) =
      (algebraMap (ResidueField R) (ResidueField O)).comp (residue R) :=
    RingHom.ext fun a ↦ (ResidueField.map_residue _ a).symm
  intro P
  have h₁ : residue O (aeval x P) = aeval (residue O x) (reduce R P) := by
    change _ = aeval _ (P.map (residue R))
    rw [aeval_def,eval₂_eq_eval_map,←eval₂_at_apply,eval₂_map,he,aeval_def,eval₂_map]
  rw [←residue_ne_zero_iff_isUnit,h₁,map_ne_zero_iff _ (transcendental_iff_injective.mp hx)]

theorem two_terms {s : Finset ℕ} (hs : s.Nonempty) {f : ℕ → O}
    (hf : ∀ i ∈ s, f i≠0) (h : ∑ i∈s, f i=0) :
    ∃ i ∈ s, ∃ j ∈ s, i<j ∧ Associated (f i) (f j) := by
  obtain ⟨i,hi,hm⟩ := exists_min_dvd f hs
  rw [←Finset.add_sum_erase _ _ hi] at h
  have he : (s.erase i).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty,add_zero] at h
    exact hf _ hi h
  obtain ⟨j,hj,hk⟩ := exists_min_dvd f he
  have hd := Finset.dvd_sum hk
  rw [eq_neg_of_add_eq_zero_right h,dvd_neg] at hd
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  have ha := associated_of_dvd_dvd (hm _ hj) hd
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact ⟨j,hj,i,hi,h',ha.symm⟩
  exact ⟨i,hi,j,hj,h',ha⟩

theorem two_powers (H : Curve R O) {x : O} (hx : x≠0) :
    ∃ a b : R, a≠0 ∧ b≠0 ∧ ∃ n : ℕ, 0<n ∧
      Associated (algebraMap R O a) (algebraMap R O b*x^n) := by
  haveI := H.faithful
  obtain ⟨t,ht,hk⟩ := H.start
  obtain ⟨P,hP,hp⟩ := hk x
  let f (n : ℕ) := aeval t (P.coeff n)*x^n
  have hn : ∀ n ∈ P.support, f n≠0 := fun n h ↦ mul_ne_zero
    ((map_ne_zero_iff _ (transcendental_iff_injective.mp ht.trans)).mpr
      (mem_support_iff.mp h)) (pow_ne_zero _ hx)
  rw [eval₂_eq_sum,sum_def] at hp
  obtain ⟨i,hi,j,hj,hij,ha⟩ := two_terms
    (Finset.nonempty_iff_ne_empty.mpr (by simpa only [Ne,support_eq_empty] using hP)) hn hp
  obtain ⟨a,ha₀,Q,hQ,hq⟩ := poly_factors R _ (mem_support_iff.mp hi)
  obtain ⟨b,hb₀,S,hS,hs⟩ := poly_factors R _ (mem_support_iff.mp hj)
  refine ⟨a,b,ha₀,hb₀,j-i,Nat.sub_pos_of_lt hij,?_⟩
  unfold f at ha
  rw [hQ,hS,map_mul,map_mul,aeval_C,aeval_C] at ha
  have e := ((associated_mul_unit_right _ _ ((ht Q).mpr hq)).mul_right (x^i)).trans
    (ha.trans ((associated_mul_unit_left _ _ ((ht S).mpr hs)).mul_right (x^j)))
  apply Associated.of_mul_right (b:=x^i) (d:=x^i) _ (Associated.refl _) (pow_ne_zero _ hx)
  rw [mul_assoc (algebraMap R O b),←pow_add,Nat.sub_add_cancel hij.le]
  exact e

#print axioms two_powers
end BUFM.Periods.Specializations
end

end


-- GScale
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

theorem comparable_powers {a b : O} {n : ℕ} (hn : 0<n)
    (h : Associated (a^n) (b^n)) (hd : a ∣ b) : Associated a b := by
  obtain ⟨d,rfl⟩ := hd
  by_cases ha : a=0
  · rw [ha,zero_mul]
  rw [mul_pow] at h
  have h' : Associated (a^n*1) (a^n*d^n) := by rw [mul_one];exact h
  have hu := (h'.of_mul_left (Associated.refl _) (pow_ne_zero _ ha)).isUnit isUnit_one
  exact associated_mul_unit_right _ _ ((isUnit_pow_iff hn.ne').mp hu)

theorem Curve.scale (H : Curve R O) {x : O} (hx : x≠0) :
    ∃ b : R, b≠0 ∧ Associated (algebraMap R O b) x := by
  haveI := H.base
  haveI := H.faithful
  obtain ⟨a,b,ha,hb,n,hn,h⟩ := two_powers H hx
  have hd := (dvd_mul_right (algebraMap R O b) (x^n)).trans h.symm.dvd
  obtain ⟨c,rfl⟩ := H.dvd_iff.mp hd
  rw [map_mul] at h
  have h' := h.of_mul_left (Associated.refl _) ((map_ne_zero_iff _
    (FaithfulSMul.algebraMap_injective R O)).mpr hb)
  obtain ⟨d,rfl⟩ := scalar_root c hn
  rw [map_pow] at h'
  refine ⟨d,?_,?_⟩
  · intro e;rw [e,zero_pow hn.ne',mul_zero] at ha;exact ha rfl
  rcases compare (algebraMap R O d) x with h₀|h₀
  · exact comparable_powers hn h' h₀
  exact (comparable_powers hn h'.symm h₀).symm

theorem exists_max_dvd {ι : Type x} (f : ι → O) {s : Finset ι} (h : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, f j ∣ f i := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty h)
  | @insert i s _ ih =>
    by_cases he : s.Nonempty
    · obtain ⟨j,hj,m⟩ := ih he
      rcases compare (f j) (f i) with hij|hji
      · refine ⟨i,Finset.mem_insert_self _ _,?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact dvd_refl _
        exact (m _ hk).trans hij
      · refine ⟨j,Finset.mem_insert_of_mem hj,?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact hji
        exact m _ hk
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at *
    simp

#print axioms Curve.scale
end BUFM.Periods.Specializations
end

end


-- GNear
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

def Close (x : O) (c : R) (s : Finset R) : Prop :=
  ∀ a ∈ s, ∃ d : O, residue O d=0 ∧ algebraMap R O c - x = (x-algebraMap R O a)*d

theorem Close.mono {x : O} {c : R} {s t : Finset R} (h : Close x c t)
    (he : s ⊆ t) : Close x c s := fun a ha ↦ h a (he ha)

variable {K : Type w} [Field K] [Algebra R K] [IsFractionRing R K]
    {L : Type y} [Field L] [Algebra O L] [Algebra R L] [Algebra K L]
    [IsScalarTower R O L] [IsScalarTower R K L]
local notation "i" => algebraMap R O
local notation "j" => algebraMap O L
local notation "k" => algebraMap K L

theorem integral_or_reciprocal (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
    [Algebra R K] [IsFractionRing R K] (a : K) :
    (∃ b : R, algebraMap R K b = a) ∨ ∃ b : R, ¬IsUnit b ∧ a*algebraMap R K b=1 := by
  have h : (ValuationRing.valuation R K).Integers R :=
    ⟨IsFractionRing.injective _ _,fun x ↦ (ValuationRing.mem_integer_iff _ _ _).mpr ⟨x,rfl⟩,
      fun _ hx ↦ (ValuationRing.mem_integer_iff _ _ _).mp hx⟩
  obtain ⟨b,hb|hb⟩ := h.eq_algebraMap_or_inv_eq_algebraMap a
  · exact Or.inl ⟨b,hb.symm⟩
  by_cases ha : a=0
  · exact Or.inl ⟨0,(map_zero _).trans ha.symm⟩
  have e : a*algebraMap R K b=1 := by rw [←hb,mul_inv_cancel₀ ha]
  by_cases hu : IsUnit b
  · obtain ⟨d,hd⟩ := (show b ∣ 1 from hu.dvd)
    refine Or.inl ⟨d,?_⟩
    apply mul_left_cancel₀ ((IsUnit.map _ hu).ne_zero : algebraMap R K b ≠ 0)
    rw [←map_mul,←hd,map_one,mul_comm,e]
  exact Or.inr ⟨b,hu,e⟩

theorem approximate_linear
    (H : Curve R O) (x : O) (a : K) :
    ∃ s : Finset R, ∀ c : R, Close x c s →
      ∃ d : O, residue O d=1 ∧ j (i c)-k a = (j x-k a)*j d := by
  haveI := H.localHom
  rcases integral_or_reciprocal R a with ⟨b,rfl⟩|⟨b,hb,he⟩
  · refine ⟨{b},?_⟩
    intro c hc
    obtain ⟨d,hd,h⟩ := hc b (by simp)
    refine ⟨1+d,by rw [map_add,map_one,hd,add_zero],?_⟩
    rw [←IsScalarTower.algebraMap_apply R K L,IsScalarTower.algebraMap_apply R O L,
      ←map_sub j,←map_sub j,←map_mul j]
    apply congrArg j
    rw [mul_add,mul_one,←h]
    abel
  have h₀ : residue O (i b)=0 := not_ne_iff.mp
    (mt (residue_ne_zero_iff_isUnit _).mp (mt (isUnit_map_iff _ _).mp hb))
  have hu : IsUnit (x*i b-1) := (residue_ne_zero_iff_isUnit _).mp (by
    rw [map_sub,map_mul,h₀,mul_zero,map_one,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero)
  obtain ⟨v,hv⟩ := (show x*i b-1 ∣ 1 from hu.dvd)
  refine ⟨∅,?_⟩
  intro c _
  let d := (i c-x)*i b*v
  refine ⟨1+d,by unfold d;rw [map_add,map_one,map_mul,map_mul,h₀,mul_zero,zero_mul,add_zero],?_⟩
  have hk : (k a)*(j (i b))=1 := by
    rw [←IsScalarTower.algebraMap_apply R O L,IsScalarTower.algebraMap_apply R K L,
      ←map_mul,he,map_one]
  have ht : (j x-k a)*j d = j (i c)-j x := by
    unfold d
    rw [map_mul,map_mul,map_sub,mul_assoc (j (i c)-j x),mul_left_comm _ (j (i c)-j x),
      ←mul_assoc _ (j (i b)),sub_mul (j x) (k a),hk,←map_mul,←map_one j,←map_sub j _ 1,←map_mul j,←hv,map_one,mul_one]
  rw [map_add,map_one,mul_add,mul_one,ht]
  abel

#print axioms approximate_linear
end BUFM.Periods.Specializations
end

end


-- GApprox
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]
variable {K : Type w} [Field K] [Algebra R K] [IsFractionRing R K]
    {L : Type y} [Field L] [Algebra O L] [Algebra R L] [Algebra K L]
    [IsScalarTower R O L] [IsScalarTower R K L]
local notation "i" => algebraMap R O
local notation "j" => algebraMap O L
local notation "k" => algebraMap K L

theorem approximate_roots (H : Curve R O) (x : O) (S : Multiset K) :
    ∃ s : Finset R, ∀ c : R, Close x c s →
      ∃ d : O, residue O d=1 ∧
      eval₂ k (j (i c)) (S.map fun a ↦ X-C a).prod =
      eval₂ k (j x) (S.map fun a ↦ X-C a).prod * j d := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨∅,fun _ _ ↦ ⟨1,map_one _,?_⟩⟩
    rw [map_one,mul_one,Multiset.map_zero,Multiset.prod_zero,eval₂_one,eval₂_one]
  | cons a S ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨r,hr⟩ := approximate_linear (L:=L) H x a
    refine ⟨r∪s,?_⟩
    intro c hc
    obtain ⟨d,hd,he⟩ := hr c (hc.mono Finset.subset_union_left)
    obtain ⟨d',hd',he'⟩ := hs c (hc.mono Finset.subset_union_right)
    refine ⟨d*d',by rw [map_mul,hd,hd',one_mul],?_⟩
    rw [Multiset.map_cons,Multiset.prod_cons,eval₂_mul,eval₂_mul,
      eval₂_sub,eval₂_sub,eval₂_X,eval₂_C,eval₂_X,eval₂_C,he,he',map_mul,
      mul_mul_mul_comm]

theorem approximate_field [IsAlgClosed K] (H : Curve R O) (x : O) (P : K[X]) :
    ∃ s : Finset R, ∀ c : R, Close x c s →
      ∃ d : O, residue O d=1 ∧ eval₂ k (j (i c)) P=eval₂ k (j x) P * j d := by
  obtain ⟨s,hs⟩ := approximate_roots (L:=L) H x P.roots
  refine ⟨s,?_⟩
  intro c hc
  obtain ⟨d,hd,he⟩ := hs _ hc
  refine ⟨d,hd,?_⟩
  rw [eq_prod_roots_of_splits_id (IsAlgClosed.splits P),eval₂_mul,eval₂_mul,
    eval₂_C,eval₂_C,he,mul_assoc]

theorem approximate (H : Curve R O) (x : O) (P : R[X]) :
    ∃ s : Finset R, ∀ c : R, Close x c s →
      ∃ d : O, residue O d=1 ∧ aeval x P=i (Polynomial.eval c P)*d := by
  haveI := H.base
  haveI := H.faithful
  let K := FractionRing R
  let L := FractionRing O
  haveI : FaithfulSMul R L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr ((IsFractionRing.injective O L).comp
      (FaithfulSMul.algebraMap_injective R O))
  letI := FractionRing.liftAlgebra R L
  haveI := FractionRing.isScalarTower_liftAlgebra R L
  obtain ⟨s,hs⟩ := approximate_field (L:=L) H x (P.map (algebraMap R K))
  refine ⟨s,?_⟩
  intro c hc
  obtain ⟨d,hd,he⟩ := hs _ hc
  have hi : (algebraMap K L).comp (algebraMap R K) = (algebraMap O L).comp i :=
    (IsScalarTower.algebraMap_eq R K L).symm.trans (IsScalarTower.algebraMap_eq R O L)
  rw [eval₂_map,eval₂_map,hi,←eval₂_map,←eval₂_map,eval₂_at_apply,eval₂_at_apply,
    eval_map,eval_map,eval₂_at_apply,←map_mul] at he
  have h : i (Polynomial.eval c P) = aeval x P*d := IsFractionRing.injective O L he
  have hu : IsUnit d := (residue_ne_zero_iff_isUnit _).mp (by rw [hd];exact one_ne_zero)
  obtain ⟨e,he⟩ := (show d∣1 from hu.dvd)
  have he' := congrArg (residue O) he
  rw [map_one,map_mul,hd,one_mul] at he'
  exact ⟨e,he'.symm,by rw [h,mul_assoc,←he,mul_one]⟩

#print axioms approximate
end BUFM.Periods.Specializations
end

end


-- GNoImprove
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

local notation "i" => algebraMap R O

theorem independent_units [FaithfulSMul R O] {t : O} (ht : Generic R t)
    {s : Finset ℕ} (hs : s.Nonempty) {f : ℕ → O} (hf : ∀ n∈s, f n≠0)
    {a : ℕ → R} (h : ∀ n ∈ s, ∃ d : O, residue O d=1 ∧ f n=i (a n)*d) :
    ∑ n∈s, f n*t^n ≠ 0 := by
  choose! d hd he using h
  obtain ⟨m,hm,hk⟩ := exists_min_dvd a hs
  have h₀ : a m ≠ 0 := fun e ↦ hf m hm (by rw [he m hm,e,map_zero,zero_mul])
  choose! b hb using hk
  have h₁ : b m=1 := mul_left_cancel₀ h₀ ((hb m hm).symm.trans (mul_one _).symm)
  let Q : R[X] := ∑ n∈s, C (b n)*X^n
  have hq : reduce R Q ≠ 0 := by
    intro hq
    have hr : (Q.map (residue R)).coeff m=0 := by
      change Q.map _=0 at hq
      rw [hq,coeff_zero]
    rw [coeff_map] at hr
    unfold Q at hr
    simp only [finset_sum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,if_pos hm,h₁,map_one] at hr
    exact one_ne_zero hr
  have hu := (residue_ne_zero_iff_isUnit _).mpr ((ht Q).mpr hq)
  let S := ∑ n∈s, i (b n)*d n*t^n
  have es : residue O S = residue O (aeval t Q) := by
    unfold S Q
    rw [_root_.map_sum,_root_.map_sum,_root_.map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [map_mul,map_mul,hd _ hn,mul_one]
    simp only [map_mul,map_pow,aeval_C,aeval_X]
  have e : ∑ n∈s, f n*t^n = i (a m)*S := by
    unfold S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [he _ hn,hb _ hn,map_mul,mul_assoc,mul_assoc,mul_assoc]
  rw [e]
  exact mul_ne_zero ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R O)).mpr h₀)
    (fun h ↦ hu (by rw [←es,h,map_zero]))

theorem Curve.no_improvement (H : Curve R O) {x : O} (hx : Transcendental R x) :
    ∃ s : Finset R, ∀ c : R, ¬Close x c s := by
  haveI := H.faithful
  obtain ⟨t,ht,_⟩ := H.start
  obtain ⟨P,hP,h⟩ := H.relation hx t
  choose s hs using fun n ↦ approximate H x (P.coeff n)
  refine ⟨P.support.biUnion s,?_⟩
  intro c hc
  have h₀ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (by simpa only [Ne,support_eq_empty] using hP)
  let f (n : ℕ) := aeval x (P.coeff n)
  have hf : ∀ n ∈ P.support, f n≠0 := fun n hn ↦
    (map_ne_zero_iff _ (transcendental_iff_injective.mp hx)).mpr (mem_support_iff.mp hn)
  apply independent_units ht h₀ hf (a:=fun n ↦ Polynomial.eval c (P.coeff n))
    (fun n hn ↦ hs n c (hc.mono (Finset.subset_biUnion_of_mem s hn)))
  rw [eval₂_eq_sum,sum_def] at h
  exact h

#print axioms Curve.no_improvement
end BUFM.Periods.Specializations
end

end


-- GNormalize
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

local notation "i" => algebraMap R O

theorem Curve.normal_form (H : Curve R O) {x : O} (hx : Transcendental R x) :
    ∃ a b : R, b≠0 ∧ ∃ y : O, Generic R y ∧ x=i a+i b*y := by
  obtain ⟨s,hs⟩ := H.no_improvement hx
  obtain ⟨a,_,ha⟩ := exists_max_dvd (fun a ↦ x-i a)
    (Finset.insert_nonempty 0 s)
  have hn : x-i a ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ isAlgebraic_algebraMap a)
  obtain ⟨b,hb,⟨u,hu⟩⟩ := H.scale hn
  have h₀ : x=i a+i b*u := by rw [hu,add_sub_cancel]
  refine ⟨a,b,hb,u,H.generic_of_units ?_,h₀⟩
  intro c
  by_contra! he
  have h : residue O (i c-u)=0 := by
    rw [←neg_sub, map_neg,not_ne_iff.mp (mt (residue_ne_zero_iff_isUnit _).mp he),neg_zero]
  apply hs (a+b*c)
  intro d hd
  obtain ⟨e,he⟩ := ha d (Finset.mem_insert_of_mem hd)
  have hdvd : x-i d ∣ i b := by
    apply (IsUnit.dvd_mul_right u.isUnit).mp
    rw [hu,he]
    exact dvd_mul_right _ _
  obtain ⟨q,hq⟩ := hdvd
  refine ⟨q*(i c-u),by rw [map_mul,h,mul_zero],?_⟩
  rw [←mul_assoc,←hq,map_add,map_mul,mul_sub]
  exact by rw [hu];abel

theorem Curve.normal_or_constant (H : Curve R O) (x : O) :
    (∃ a : R, x=i a) ∨ ∃ a b : R, b≠0 ∧ ∃ y : O, Generic R y ∧ x=i a+i b*y := by
  by_cases h : IsAlgebraic R x
  · obtain ⟨a,ha⟩ := H.scalar h
    exact Or.inl ⟨a,ha.symm⟩
  exact Or.inr (H.normal_form h)

#print axioms Curve.normal_or_constant
end BUFM.Periods.Specializations
end

end


-- GKnown
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

open Filter
variable {D : Type w} [CommRing D]
    {j : R →+* D} {a b : R} {f g : Sample R O → D}
local notation "i" => algebraMap R O

def Known (j : R →+* D) (a : R) (f : Sample R O → D) : Prop :=
  ∃ y : O, ∀ᶠ w in samples R O, j a ∣ f w - j (w.2 y)

def Controlled (j : R →+* D) (a : R) (f : Sample R O → D) : Prop :=
  ∀ n : ℕ, Known j (a^n) f

theorem Known.fixed (c : R) : Known j a (fun _ : Sample R O ↦ j c) :=
  ⟨i c,(constant c).mono fun _ h ↦ by rw [h,sub_self];exact dvd_zero _⟩

theorem Known.coordinate (y : O) : Known j a (fun w : Sample R O ↦ j (w.2 y)) :=
  ⟨y,Eventually.of_forall fun _ ↦ by rw [sub_self];exact dvd_zero _⟩

theorem Known.lower (h : Known j a f) (hb : b∣a) : Known j b f := by
  obtain ⟨y,hy⟩ := h
  exact ⟨y,hy.mono fun _ h ↦ (_root_.map_dvd _ hb).trans h⟩

theorem Known.close (h : Known j a f) (hc : ∀ᶠ w in samples R O, j a ∣ g w-f w) :
    Known j a g := by
  obtain ⟨y,hy⟩ := h
  exact ⟨y,(hc.and hy).mono fun _ ⟨u,v⟩ ↦ by
    have e := dvd_add u v
    rwa [sub_add_sub_cancel] at e⟩

theorem Known.add (h : Known j a f) (k : Known j a g) : Known j a (fun w ↦ f w+g w) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  refine ⟨x+y,((hx.and hy).and (adding x y)).mono ?_⟩
  rintro w ⟨⟨u,v⟩,e⟩
  rw [e,map_add,add_sub_add_comm]
  exact dvd_add u v

theorem Known.sub (h : Known j a f) (k : Known j a g) : Known j a (fun w ↦ f w-g w) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  refine ⟨x-y,((hx.and hy).and (subtracting x y)).mono ?_⟩
  rintro w ⟨⟨u,v⟩,e⟩
  rw [e,map_sub,sub_sub_sub_comm]
  exact dvd_sub u v

theorem Known.mul (h : Known j a f) (k : Known j a g) : Known j a (fun w ↦ f w*g w) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  refine ⟨x*y,((hx.and hy).and (multiplying x y)).mono ?_⟩
  rintro w ⟨⟨u,v⟩,e⟩
  rw [e,map_mul,←sub_add_sub_cancel _ (j (w.2 x)*g w),←sub_mul,←mul_sub]
  exact dvd_add (dvd_mul_of_dvd_left u _) (dvd_mul_of_dvd_right v _)

theorem Known.pow (h : Known j a f) (n : ℕ) : Known j a (fun w ↦ f w^n) := by
  induction n with
  | zero => simpa only [pow_zero,map_one] using
      (Known.fixed (O:=O) (a:=a) (j:=j) (1:R))
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

theorem Controlled.fixed (c : R) : Controlled j a (fun _ : Sample R O ↦ j c) :=
  fun _ ↦ Known.fixed c

theorem Controlled.coordinate (y : O) : Controlled j a (fun w : Sample R O ↦ j (w.2 y)) :=
  fun _ ↦ Known.coordinate y

theorem Controlled.add (h : Controlled j a f) (k : Controlled j a g) :
    Controlled j a (fun w ↦ f w+g w) := fun n ↦ (h n).add (k n)
theorem Controlled.sub (h : Controlled j a f) (k : Controlled j a g) :
    Controlled j a (fun w ↦ f w-g w) := fun n ↦ (h n).sub (k n)
theorem Controlled.mul (h : Controlled j a f) (k : Controlled j a g) :
    Controlled j a (fun w ↦ f w*g w) := fun n ↦ (h n).mul (k n)
theorem Controlled.pow (h : Controlled j a f) (m : ℕ) :
    Controlled j a (fun w ↦ f w^m) := fun n ↦ (h n).pow m

theorem Controlled.congr (h : Controlled j a f) (he : ∀ᶠ w in samples R O, g w=f w) :
    Controlled j a g := fun n ↦
  (h n).close (he.mono fun _ e ↦ by rw [e,sub_self];exact dvd_zero _)

theorem Controlled.limit
    (h : ∀ n : ℕ, ∃ g : Sample R O → D, Controlled j a g ∧
      ∀ᶠ w in samples R O, j a ^ n ∣ f w-g w) : Controlled j a f := by
  intro n
  obtain ⟨g,hg,he⟩ := h n
  exact (hg n).close (by rw [map_pow]; exact he)

#print axioms Controlled.limit
end BUFM.Periods.Specializations
end

end


-- GDiv
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

open Filter
variable {D : Type w} [CommRing D]
    {j : R →+* D} {a b : R} {f g : Sample R O → D}
local notation "i" => algebraMap R O

def Reflects (j : R →+* D) : Prop := ∀ {b c : R}, j b ∣ j c → b ∣ c
def Dense (j : R →+* D) (a : R) : Prop := ∀ x : D, ∃ c : R, j a ∣ x - j c

theorem units {x : O} (hx : IsUnit x) :
    ∀ᶠ w in samples R O, IsUnit (w.2 x) := by
  obtain ⟨z,hz⟩ := (show x ∣ 1 from hx.dvd)
  refine ((constant (O:=O) (1:R)).and (multiplying x z)).mono ?_
  rintro w ⟨h,e⟩
  rw [map_one, hz] at h
  exact isUnit_of_dvd_unit (show w.2 x ∣ 1 from ⟨w.2 z,h.symm.trans e⟩) isUnit_one

theorem Curve.sample_dvd (H : Curve R O) (hj : Reflects j) {x : O}
    (h : ∀ᶠ w in samples R O, j b ∣ j (w.2 x)) : i b ∣ x := by
  by_cases hx : x=0
  · rw [hx];exact dvd_zero _
  obtain ⟨a,_,⟨u,hu⟩⟩ := H.scale hx
  obtain ⟨w,⟨⟨hd,he⟩,hm⟩,hw⟩ := H.exists_sample
    (((h.and (constant a)).and (multiplying (i a) (u:O))).and (units u.isUnit))
  rw [←hu,hm,he,map_mul] at hd
  have ha := hj (((hw.map j).dvd_mul_right).mp hd)
  rw [←hu]
  exact dvd_mul_of_dvd_left (_root_.map_dvd _ ha) _

theorem Dense.pow (h : Dense j a) (n : ℕ) (x : D) :
    ∃ c : R, j a ^ n ∣ x-j c := by
  induction n generalizing x with
  | zero => exact ⟨0,by rw [pow_zero];exact one_dvd _⟩
  | succ n ih =>
    obtain ⟨b,y,hy⟩ := h x
    obtain ⟨c,hc⟩ := ih y
    refine ⟨b+a*c,?_⟩
    rw [map_add,map_mul,←sub_sub,hy,←mul_sub,pow_succ']
    exact mul_dvd_mul_left _ hc

theorem Dense.controlled (h : Dense j a) (x : D) :
    Controlled j a (fun _ : Sample R O ↦ x) := by
  intro n
  obtain ⟨c,hc⟩ := h.pow n x
  apply (Known.fixed c).close
  rw [map_pow]
  exact Eventually.of_forall fun _ ↦ hc

variable [IsDomain D]

theorem Known.divide (h : Known j (b*a) f) (H : Curve R O) (hj : Reflects j)
    (hb : j b ≠ 0) (hg : ∀ᶠ w in samples R O, f w=j b*g w) : Known j a g := by
  obtain ⟨x,hx⟩ := h
  have hd : ∀ᶠ w in samples R O, j b ∣ j (w.2 x) := by
    refine (hx.and hg).mono ?_
    rintro w ⟨u,e⟩
    rw [e,map_mul] at u
    have v := dvd_sub (dvd_mul_right (j b) (g w)) ((dvd_mul_right _ _).trans u)
    rwa [sub_sub_cancel] at v
  obtain ⟨y,rfl⟩ := H.sample_dvd hj hd
  refine ⟨y,(((hx.and hg).and (multiplying (i b) y)).and (constant b)).mono ?_⟩
  rintro w ⟨⟨⟨u,e⟩,hm⟩,hw⟩
  rw [hm,hw,e,map_mul,map_mul,←mul_sub] at u
  exact (mul_dvd_mul_iff_left hb).mp u

theorem Controlled.divide (h : Controlled j a f) (H : Curve R O) (hj : Reflects j)
    (hb : j b ≠ 0) {m : ℕ} (hm : b ∣ a^m) (hg : ∀ᶠ w in samples R O, f w=j b*g w) :
    Controlled j a g := by
  intro n
  apply ((h (m+n)).lower _).divide H hj hb hg
  rw [pow_add]
  exact mul_dvd_mul_right hm _

#print axioms Controlled.divide
end BUFM.Periods.Specializations
end

end


-- GDichotomy
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

open Filter
variable {D : Type w} [CommRing D]
    {j : R →+* D} {a b : R} {f g : Sample R O → D}
local notation "i" => algebraMap R O

def Flat (j : R →+* D) (a : R) (f : Sample R O → D) : Prop :=
  ∀ n : ℕ, ∃ c : R, ∀ᶠ w in samples R O, j a ^ n ∣ f w-j c

def Varying (j : R →+* D) (a : R) (f : Sample R O → D) : Prop :=
  ∃ n : ℕ, ∀ (k : ℕ) (x : D) (P : Sample R O → Prop),
    (∀ᶠ w in samples R O, P w) →
      ∃ u v : Sample R O, P u ∧ P v ∧ j a ^ (n+k) ∣ f u-f v - j a ^ n * x

theorem varying_approx (H : Curve R O) (hd : Dense j a)
    {n k : ℕ} {z : O} (hz : Generic R z)
    {c : R} (hb : b ∣ a^n)
    (h : ∀ᶠ w in samples R O, j a ^ (n+k) ∣ f w-j (c+b*w.2 z))
    (x : D) (P : Sample R O → Prop) (hp : ∀ᶠ w in samples R O, P w) :
    ∃ u v : Sample R O, P u ∧ P v ∧ j a ^ (n+k) ∣ f u-f v - j a ^ n * x := by
  obtain ⟨d,hx⟩ := hd.pow k x
  obtain ⟨q,hq⟩ := hb
  obtain ⟨u,v,⟨hu,hu'⟩,⟨hv,hv'⟩,he⟩ := H.difference hz (hp.and h) (q*d)
  have h₀ := dvd_sub hu' hv'
  rw [sub_sub_sub_comm,←map_sub,add_sub_add_left_eq_sub,←mul_sub,he,←mul_assoc,
      ←hq,map_mul,map_pow] at h₀
  refine ⟨u,v,hu,hv,?_⟩
  have h₁ : j a ^ (n+k) ∣ j a^n*x - j a^n*j d := by
    rw [←mul_sub,pow_add]
    exact mul_dvd_mul_left _ hx
  have h₂ := dvd_sub h₀ h₁
  rwa [sub_sub_sub_cancel_right] at h₂

theorem Controlled.alternative (h : Controlled j a f) (H : Curve R O) (hd : Dense j a) :
    Flat j a f ∨ Varying j a f := by
  by_cases ht : Flat j a f
  · exact Or.inl ht
  right
  unfold Flat at ht
  push_neg at ht
  obtain ⟨n,hn⟩ := ht
  refine ⟨n,?_⟩
  intro k
  obtain ⟨y,hy⟩ := h (n+k)
  rw [map_pow] at hy
  have hn' (c : R) (hc : ∀ᶠ w in samples R O, j a^n ∣ j (w.2 y)-j c) : False := by
    apply hn c
    refine (hy.and hc).mono ?_
    rintro w ⟨e,g⟩
    have h₁ := dvd_add ((pow_dvd_pow _ (Nat.le_add_right n k)).trans e) g
    rwa [sub_add_sub_cancel] at h₁
  rcases H.normal_or_constant y with ⟨c,rfl⟩|⟨c,b,_,z,hz,rfl⟩
  · exact False.elim (hn' c ((constant c).mono fun _ e ↦ by rw [e,sub_self];exact dvd_zero _))
  have hm : ∀ᶠ w in samples R O, w.2 (i c+i b*z)=c+b*w.2 z := by
    refine (((adding (i c) (i b*z)).and (multiplying (i b) z)).and
      ((constant c).and (constant b))).mono ?_
    rintro w ⟨⟨e,e'⟩,e₁,e₂⟩
    rw [e,e',e₁,e₂]
  rcases compare b (a^n) with hb|hb
  · exact varying_approx H hd hz (c:=c) hb ((hy.and hm).mono fun _ ⟨h,e⟩ ↦ e ▸ h)
  apply False.elim
  apply hn' c
  refine hm.mono ?_
  intro w e
  rw [e,map_add,add_sub_cancel_left,map_mul,←map_pow]
  exact dvd_mul_of_dvd_left (_root_.map_dvd _ hb) _

#print axioms Controlled.alternative
end BUFM.Periods.Specializations
end

end


-- GDelayed
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

open Filter
variable {D : Type w} [CommRing D]
    {j : R →+* D} {a b : R} {f g : Sample R O → D}
local notation "i" => algebraMap R O

variable {Y : Type x} [Nonempty Y] {E : Type y}

theorem delayed (r : Y → ℕ → E) (x : Sample R O → ℕ → E)
    (hr : ∀ n : ℕ, ∀ᶠ w in samples R O, ∃ y : Y, ∀ k ≤ n, r y k=x w k) :
    ∃ t : Sample R O → Y, ∀ n : ℕ, ∀ᶠ w in samples R O, r (t w) n=x w n := by
  let A (w : Sample R O) (n : ℕ) := ∃ y : Y, ∀ k≤n, r y k=x w k
  let s (w : Sample R O) := (Finset.range (w.1+1)).filter (A w)
  have h : ∀ w : Sample R O, ∃ y : Y, ∀ n ∈ s w, r y n=x w n := by
    intro w
    by_cases hs : (s w).Nonempty
    · obtain ⟨y,hy⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ hs)).2
      exact ⟨y,fun n hn ↦ hy _ (Finset.le_max' _ _ hn)⟩
    exact ⟨Classical.arbitrary _,fun n hn ↦ (hs ⟨n,hn⟩).elim⟩
  choose t ht using h
  exact ⟨t,fun n ↦ ((level n).and (hr n)).mono fun w ⟨hn,he⟩ ↦
    ht w n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),he⟩)⟩

theorem delayed_chain (r : Y → ℕ → E) (x : Sample R O → ℕ → E)
    (F : E → E) (hr : ∀ y n, F (r y (n+1))=r y n)
    (hs : ∀ n e, ∃ y, r y n=e)
    (hx : ∀ n, ∀ᶠ w in samples R O, F (x w (n+1))=x w n) :
    ∃ t : Sample R O → Y, ∀ n : ℕ, ∀ᶠ w in samples R O, r (t w) n=x w n := by
  have h : ∀ n : ℕ, ∀ᶠ w in samples R O,
      ∀ y : Y, r y n=x w n → ∀ k≤n, r y k=x w k := by
    intro n
    induction n with
    | zero => exact Eventually.of_forall fun _ _ h k hk ↦ (Nat.eq_zero_of_le_zero hk) ▸ h
    | succ n ih =>
      refine (ih.and (hx n)).mono ?_
      rintro w ⟨hi,ht⟩ y hy k hk
      rcases Nat.eq_or_lt_of_le hk with rfl|hk
      · exact hy
      apply hi _ _ _ (Nat.le_of_lt_succ hk)
      rw [←hr,hy,ht]
  apply delayed
  intro n
  refine (h n).mono ?_
  intro w hw
  obtain ⟨y,hy⟩ := hs n (x w n)
  exact ⟨y,hw y hy⟩

theorem Curve.tower (H : Curve R O) {p : ℕ} (hp : 0<p)
    (r : Y → ℕ → E) (F : E → E) (q : R → E)
    (hq : ∀ x, F (q x) = q (x^p)) (hr : ∀ y n, F (r y (n+1))=r y n)
    (hs : ∀ n e, ∃ y, r y n=e) (x : O) :
    ∃ t : Sample R O → Y, (∀ᶠ w in samples R O, r (t w) 0=q (w.2 x)) ∧
      ∀ n : ℕ, ∃ z : O, ∀ᶠ w in samples R O, r (t w) n=q (w.2 z) := by
  haveI := H.closed
  choose b hb using fun x : O ↦ scalar_root x hp
  obtain ⟨t,ht⟩ := delayed_chain r (fun w n ↦ q (w.2 (b^[n] x))) F hr hs (by
    intro n
    refine (powering (b^[n+1] x) p).mono ?_
    intro w hw
    rw [hq,←hw,Function.iterate_succ_apply',hb])
  exact ⟨t,ht 0,fun n ↦ ⟨_,ht n⟩⟩

#print axioms Curve.tower
end BUFM.Periods.Specializations
end

end


-- GReduced
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type v} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]

open Filter
variable {E : Type w} [CommRing E] {q : R →+* E}
    {f g : Sample R O → E}
local notation "i" => algebraMap R O

def Reduced (q : R →+* E) (f : Sample R O → E) : Prop :=
  ∃ x : O, ∀ᶠ w in samples R O, f w = q (w.2 x)

theorem Reduced.fixed (hq : Function.Surjective q) (a : E) :
    Reduced q (fun _ : Sample R O ↦ a) := by
  obtain ⟨x,rfl⟩ := hq a
  exact ⟨i x,(constant _).mono fun _ h ↦ by rw [h]⟩

theorem Reduced.sub (h : Reduced q f) (k : Reduced q g) :
    Reduced q (fun w ↦ f w-g w) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  refine ⟨x-y,((hx.and hy).and (subtracting x y)).mono ?_⟩
  rintro w ⟨⟨h₁,h₂⟩,h₃⟩
  dsimp only
  rw [h₁,h₂,h₃,map_sub]

theorem Reduced.add (h : Reduced q f) (k : Reduced q g) :
    Reduced q (fun w ↦ f w+g w) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  refine ⟨x+y,((hx.and hy).and (adding x y)).mono ?_⟩
  rintro w ⟨⟨h₁,h₂⟩,h₃⟩
  dsimp only
  rw [h₁,h₂,h₃,map_add]

theorem Reduced.mul (h : Reduced q f) (k : Reduced q g) :
    Reduced q (fun w ↦ f w*g w) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  refine ⟨x*y,((hx.and hy).and (multiplying x y)).mono ?_⟩
  rintro w ⟨⟨h₁,h₂⟩,h₃⟩
  dsimp only
  rw [h₁,h₂,h₃,map_mul]

theorem Reduced.divide {p : ℕ} [Fact p.Prime] [CharP E p] {b c : R}
    (h : Reduced q (fun w ↦ q b*f w)) (H : Curve R O) (hq : Function.Surjective q)
    (hk : ∀ a, q a = 0 ↔ (p:R)∣a)
    (hb : b≠0) (hc : (p:R)=b*c) (hd : (p:R)∣c^p) :
    Reduced q (fun w ↦ f w ^ p) := by
  choose g hg using fun w ↦ hq (f w)
  obtain ⟨x,hx⟩ := h
  have h₁ : ∀ᶠ w in samples R O, (p:R)∣b*g w - w.2 x := by
    refine hx.mono ?_
    intro w he
    dsimp only at he
    rw [←hk,map_sub,map_mul,hg,he,sub_self]
  have h₂ : ∀ᶠ w in samples R O, b∣w.2 x := by
    refine h₁.mono fun w e ↦ (dvd_sub_right (dvd_mul_right _ (g w))).mp ?_
    exact (show b∣(p:R) from ⟨c,hc⟩).trans e
  obtain ⟨y,rfl⟩ := H.sample_dvd (j:=RingHom.id R) (fun h ↦ h) (b:=b) h₂
  refine ⟨y^p,((h₁.and (multiplying (i b) y)).and
    ((constant b).and (powering y p))).mono ?_⟩
  rintro w ⟨⟨h₃,h₄⟩,h₅,h₆⟩
  rw [h₄,h₅,←mul_sub,hc,mul_dvd_mul_iff_left hb] at h₃
  have h₇ := (hk _).mpr (hd.trans (pow_dvd_pow_of_dvd h₃ p))
  rw [map_pow,map_sub,hg,sub_pow_char] at h₇
  rw [h₆,map_pow]
  exact sub_eq_zero.mp h₇

#print axioms Reduced.divide
end BUFM.Periods.Specializations
end

end


-- GFamilies
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {S : Type u} {T : Type v} [CommRing T]
    {p : ℕ} [Fact p.Prime]

structure Families (S : Type u) (T : Type v) [CommRing T] where
  valid : (S → T) → Prop
  fixed : ∀ a, valid (fun _ ↦ a)
  sub : ∀ {f g}, valid f → valid g → valid (fun w ↦ f w-g w)
  mul : ∀ {f g}, valid f → valid g → valid (fun w ↦ f w*g w)

namespace Families
variable (C : Families S T) {f g : S → T}

theorem neg (h : C.valid f) : C.valid (fun w ↦ -f w) := by
  simpa only [zero_sub] using C.sub (C.fixed 0) h

theorem add (h : C.valid f) (k : C.valid g) : C.valid (fun w ↦ f w+g w) := by
  simpa only [sub_neg_eq_add] using C.sub h (C.neg k)

theorem pow (h : C.valid f) (n : ℕ) : C.valid (fun w ↦ f w^n) := by
  induction n with
  | zero => simp only [pow_zero];exact C.fixed 1
  | succ n ih => simp only [pow_succ];exact C.mul ih h

theorem sum {ι : Type w} (s : Finset ι) {f : S → ι → T}
    (h : ∀ i, C.valid (fun w ↦ f w i)) :
    C.valid (fun w ↦ ∑ i ∈ s, f w i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact C.fixed 0
  | insert i s hi ih => simp only [Finset.sum_insert hi];exact C.add (h i) ih

def ring : Subring (S → T) where
  carrier := {f | C.valid f}
  zero_mem' := C.fixed 0
  one_mem' := C.fixed 1
  add_mem' := C.add
  neg_mem' := C.neg
  mul_mem' := C.mul

def evalAt (w : S) : C.ring →+* T :=
  (Pi.evalRingHom (fun _ : S ↦ T) w).comp C.ring.subtype

end Families

variable {R : Type w} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type x} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]
    {E : Type y} [CommRing E]

def reducedFamilies (O : Type x) [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]
    (q : R →+* E) (hq : Function.Surjective q) (r : ℕ → T →+* E) :
    Families (Sample R O) T where
  valid f := ∀ n, Reduced q (fun w ↦ r n (f w))
  fixed _ n := Reduced.fixed hq _
  sub := by
    intro f g hf hg n
    simp only [map_sub]
    exact (hf n).sub (hg n)
  mul := by
    intro f g hf hg n
    simp only [map_mul]
    exact (hf n).mul (hg n)

def controlledFamilies (O : Type x) [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]
    (j : R →+* T) (a : R) (h : Dense j a) :
    Families (Sample R O) T where
  valid := Controlled j a
  fixed := h.controlled
  sub := Controlled.sub
  mul := Controlled.mul

#print axioms reducedFamilies
end BUFM.Periods.Specializations
end

end


-- GWitt
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {S : Type u} {T : Type v} [CommRing T]
    {p : ℕ} [Fact p.Prime]

namespace Families
local notation "W" => WittVector p T
variable (C : Families S T) {f g : S → WittVector p T}

theorem lift_iff :
    (∀ n, C.valid (fun w ↦ (f w).coeff n)) ↔
    ∃ z : WittVector p C.ring, ∀ w, WittVector.map (C.evalAt w) z=f w := by
  constructor
  · intro h
    let g (n : ℕ) : C.ring := ⟨fun w ↦ (f w).coeff n,h n⟩
    refine ⟨WittVector.mk p g,fun w ↦ WittVector.ext fun n ↦ ?_⟩
    rw [WittVector.map_coeff];rfl
  rintro ⟨z,hz⟩ n
  simp only [←hz,WittVector.map_coeff]
  exact (z.coeff n).property

def witt (p : ℕ) [Fact p.Prime] : Families S (WittVector p T) where
  valid f := ∀ n, C.valid (fun w ↦ (f w).coeff n)
  fixed a n := C.fixed (a.coeff n)
  sub := by
    intro f g hf hg
    obtain ⟨x,hx⟩ := C.lift_iff.mp hf
    obtain ⟨y,hy⟩ := C.lift_iff.mp hg
    exact C.lift_iff.mpr ⟨x-y,fun w ↦ by rw [map_sub,hx,hy]⟩
  mul := by
    intro f g hf hg
    obtain ⟨x,hx⟩ := C.lift_iff.mp hf
    obtain ⟨y,hy⟩ := C.lift_iff.mp hg
    exact C.lift_iff.mpr ⟨x*y,fun w ↦ by rw [map_mul,hx,hy]⟩

theorem teich (p : ℕ) [Fact p.Prime] {r : S → T} (h : C.valid r) :
    (C.witt p).valid (fun w ↦ WittVector.teichmuller p (r w)) := by
  apply C.lift_iff.mpr
  refine ⟨WittVector.teichmuller p (⟨r,h⟩:C.ring),fun w ↦ ?_⟩
  rw [WittVector.map_teichmuller]
  rfl

theorem first (h : (C.witt p).valid f) :
    C.valid (fun w ↦ WittVector.constantCoeff (f w)) := h 0

variable [CharP T p] [PerfectRing T p]

def Rooted (C : Families S T) (p : ℕ) : Prop :=
  ∀ r : S → T, C.valid (fun w ↦ r w ^ p) → C.valid r

theorem divide_p (hc : C.Rooted p) (h : (C.witt p).valid (fun w ↦ (p:W)*f w)) :
    (C.witt p).valid f := by
  intro n
  apply hc _
  have he : C.valid (fun w ↦ ((p:W)*f w).coeff (n+1)) := h (n+1)
  simpa only [mul_comm (p:W),WittVector.mul_charP_coeff_succ] using he

theorem witt_limit
    (h : ∀ n : ℕ, ∃ g : S → W, (C.witt p).valid g ∧ ∀ w, (p:W)^n ∣ f w-g w) :
    (C.witt p).valid f := by
  intro n
  obtain ⟨g,hg,he⟩ := h (n+1)
  have h' : (fun w ↦ (f w).coeff n)=(fun w ↦ (g w).coeff n) := by
    funext w
    have h₀ := he w
    rw [←Ideal.mem_span_singleton,WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
      ←WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h₀
    exact h₀ n (Nat.lt_succ_self n)
  rw [h']
  exact hg n

theorem split (f : S → W) :
    ∃ g : S → W, ∀ w, f w = WittVector.teichmuller p (WittVector.constantCoeff (f w))+(p:W)*g w := by
  have h (w : S) : (p:W) ∣ f w - WittVector.teichmuller p (WittVector.constantCoeff (f w)) := by
    rw [←Ideal.mem_span_singleton,WittVector.mem_span_p_iff_coeff_zero_eq_zero,
      ←WittVector.constantCoeff_apply,map_sub,WittVector.constantCoeff_apply
        (WittVector.teichmuller p _),WittVector.teichmuller_coeff_zero,sub_self]
  choose g hg using h
  exact ⟨g,fun w ↦ sub_eq_iff_eq_add'.mp (hg w)⟩

#print axioms witt_limit
end Families
end BUFM.Periods.Specializations
end

end


-- GWittDiv
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {S : Type u} {T : Type v} [CommRing T]
    {p : ℕ} [Fact p.Prime]

namespace Families
local notation "W" => WittVector p T
variable (C : Families S T) {f g : S → WittVector p T}

variable [CharP T p] [PerfectRing T p]

theorem peel {q : W} (hc : C.Rooted p)
    (h : (C.witt p).valid (fun w ↦ q*f w))
    (h₀ : C.valid (fun w ↦ WittVector.constantCoeff (f w)))
    (hg : ∀ w, f w=WittVector.teichmuller p (WittVector.constantCoeff (f w))+(p:W)*g w) :
    (C.witt p).valid (fun w ↦ q*g w) := by
  have ht := (C.witt p).mul ((C.witt p).fixed q) (C.teich p h₀)
  have e : (fun w ↦ q*f w-q*WittVector.teichmuller p (WittVector.constantCoeff (f w))) =
      (fun w ↦ (p:W)*(q*g w)) := by
    funext w
    nth_rw 1 [hg w]
    rw [mul_add,add_sub_cancel_left,mul_left_comm]
  apply C.divide_p hc
  rw [←e]
  exact (C.witt p).sub h ht

theorem divide (q : W) (hc : C.Rooted p)
    (hd : ∀ r : S → T,
      C.valid (fun w ↦ WittVector.constantCoeff q*r w) → C.valid r)
    (h : (C.witt p).valid (fun w ↦ q*f w)) : (C.witt p).valid f := by
  apply C.witt_limit
  intro n
  induction n generalizing f with
  | zero => exact ⟨_,(C.witt p).fixed 0,fun w ↦ by rw [pow_zero];exact one_dvd _⟩
  | succ n ih =>
    have h₀ : C.valid (fun w ↦ WittVector.constantCoeff (f w)) := by
      apply hd
      simpa only [map_mul] using C.first h
    obtain ⟨g,hg⟩ := split f
    obtain ⟨r,hr,h₁⟩ := ih (f:=g) (C.peel hc h h₀ hg)
    refine ⟨_,(C.witt p).add (C.teich p h₀)
      ((C.witt p).mul ((C.witt p).fixed (p:W)) hr),?_⟩
    intro w
    change (p:W)^(n+1) ∣ f w -
      (WittVector.teichmuller p (WittVector.constantCoeff (f w))+(p:W)*r w)
    nth_rw 1 [hg w]
    rw [add_sub_add_left_eq_sub,←mul_sub,pow_succ']
    exact mul_dvd_mul_left _ (h₁ w)

theorem shift (hc : C.Rooted p) (h : (C.witt p).valid f)
    (hg : ∀ w, f w=WittVector.teichmuller p (WittVector.constantCoeff (f w))+(p:W)*g w) :
    (C.witt p).valid g := by
  have h₁ := C.peel (q:=1) hc (f:=f) (by simpa only [one_mul]) (C.first h) hg
  simpa only [one_mul] using h₁

#print axioms divide
end Families
end BUFM.Periods.Specializations
end

end


-- GWittBound
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {S : Type u} {T : Type v} [CommRing T]
    {p : ℕ} [Fact p.Prime]

namespace Families
local notation "W" => WittVector p T
variable (C : Families S T) {f g : S → WittVector p T}

variable [CharP T p] [PerfectRing T p] {D : Type w} [CommRing D]

def Closed (M : Families S D) (p : ℕ) : Prop :=
  ∀ f : S → D, (∀ n : ℕ, ∃ g : S → D, M.valid g ∧ ∀ w, (p:D)^n∣f w-g w) → M.valid f

theorem witt_closed : (C.witt p).Closed p := fun _ h ↦ C.witt_limit h

theorem project (θ : W →+* D) (M : Families S D) (hc : C.Rooted p)
    (hm : M.Closed p) (ht : ∀ r : S → T, C.valid r →
      M.valid (fun w ↦ θ (WittVector.teichmuller p (r w))))
    (h : (C.witt p).valid f) : M.valid (fun w ↦ θ (f w)) := by
  apply hm
  intro n
  induction n generalizing f with
  | zero => exact ⟨_,M.fixed 0,fun w ↦ by rw [pow_zero];exact one_dvd _⟩
  | succ n ih =>
    obtain ⟨g,hg⟩ := split f
    obtain ⟨r,hr,h₁⟩ := ih (f:=g) (C.shift hc h hg)
    refine ⟨_,M.add (ht _ (C.first h)) (M.mul (M.fixed (p:D)) hr),?_⟩
    intro w
    change (p:D)^(n+1) ∣ θ (f w) -
      (θ (WittVector.teichmuller p (WittVector.constantCoeff (f w)))+(p:D)*r w)
    nth_rw 1 [hg w]
    rw [map_add,map_mul,map_natCast,add_sub_add_left_eq_sub,←mul_sub,pow_succ']
    exact mul_dvd_mul_left _ (h₁ w)

end Families

variable {R : Type w} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type x} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]
    {j : R →+* T}

theorem disk_closed (h : Dense j (p:R)) : (controlledFamilies O j (p:R) h).Closed p := by
  intro f hf
  apply Controlled.limit
  intro n
  obtain ⟨g,hg,he⟩ := hf n
  refine ⟨g,hg,Filter.Eventually.of_forall ?_⟩
  rw [map_natCast]
  exact he

#print axioms Families.project
end BUFM.Periods.Specializations
end

end


-- CFSelect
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

variable {D : Type u} [Field D] {I : Type v} [Fintype I] {T : Type w}

theorem rows_span (z : T → I → D)
    (h : LinearIndependent D (fun i : I ↦ fun t : T ↦ z t i)) :
    Submodule.span D (Set.range z) = ⊤ := by
  by_contra H
  let b := Pi.basisFun D I
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr H) inferInstance
  have hv (t : T) : f (z t) = 0 := by
    have hm : f (z t) ∈ Submodule.map f (Submodule.span D (Set.range z)) :=
      ⟨_, Submodule.subset_span (Set.mem_range_self t), rfl⟩
    rw [hz] at hm
    exact hm
  apply hf
  apply b.ext
  intro i
  rw [LinearMap.zero_apply]
  refine Fintype.linearIndependent_iff.mp h (fun i ↦ f (b i)) ?_ i
  funext t
  have he := congrArg f (b.sum_repr (z t))
  simp only [b, map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,hv] at he
  simp only [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  simpa only [mul_comm] using he

theorem select_rows [DecidableEq I] (z : T → I → D)
    (h : LinearIndependent D (fun i : I ↦ fun t : T ↦ z t i)) :
    ∃ a : I → T, (Matrix.of (fun j i ↦ z (a j) i)).det ≠ 0 := by
  obtain ⟨J,a,_,he,hi⟩ := exists_linearIndependent' D z
  rw [rows_span z h] at he
  let b := Basis.mk hi he.ge
  let c := Pi.basisFun D I
  let e := b.indexEquiv c
  refine ⟨a ∘ e.symm,?_⟩
  have hdet : c.det (b.reindex e) ≠ 0 :=
    ((is_basis_iff_det c).mp ⟨(b.reindex e).linearIndependent,(b.reindex e).span_eq⟩).ne_zero
  rw [Basis.det_apply,←Matrix.det_transpose] at hdet
  convert hdet using 2
  ext j i
  simp only [Matrix.of_apply,Matrix.transpose_apply,Basis.toMatrix_apply,c,Pi.basisFun_repr,
    Basis.reindex_apply,b,Basis.mk_apply,Function.comp_apply]

theorem select (z : T → I → D) :
    ∃ (n : ℕ) (r : Fin n → I) (a : Fin n → T) (c : I → Fin n → D),
      (Matrix.of (fun j i ↦ z (a j) (r i))).det ≠ 0 ∧
      (∀ i t, ∑ j, c i j * z t (r j) = z t i) := by
  let v (i : I) (t : T) := z t i
  obtain ⟨J,r,hr,he,hi⟩ := exists_linearIndependent' D v
  haveI : Finite J := Finite.of_injective r hr
  letI := Fintype.ofFinite J
  let e := (Fintype.equivFin J).symm
  let u := r ∘ e
  obtain ⟨a,ha⟩ := select_rows (fun t i ↦ z t (u i)) (hi.comp e e.injective)
  have h (i : I) : v i ∈ Submodule.span D (Set.range (v ∘ u)) := by
    rw [show Set.range (v ∘ u) = Set.range (v ∘ r) by
      ext x
      exact ⟨fun ⟨j,hj⟩ ↦ ⟨e j,hj⟩, fun ⟨j,hj⟩ ↦ ⟨e.symm j,by simpa only [u,
        Function.comp_apply,Equiv.apply_symm_apply] using hj⟩⟩,
      he]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose c hc using fun i ↦ (Submodule.mem_span_range_iff_exists_fun D).mp (h i)
  refine ⟨_,u,a,c,ha,fun i t ↦ ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun (hc i) t

#print axioms select

end BUFM.Periods.FilteredDescent
end

end
