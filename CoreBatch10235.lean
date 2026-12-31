import BUFM.TameSpectrum
import BUFM.SpectralPowers
import CoreBatch00336
import Positive.AllPartitionsOccurAtMinimalPrimesOfTheCommutingCone
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Field.Subfield.Basic


-- RedGInertiaIntegral
section



/-! # Every inertia polynomial satisfying the tame conjugacy equation has integral coefficients -/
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
variable {M F : Matrix ι ι K} {x : K}

theorem root_spectrum : x ∈ M.charpoly.roots ↔ x ∈ spectrum K M := by
  rw [mem_roots M.charpoly_monic.ne_zero,Polynomial.IsRoot,Matrix.charpoly,
    eval_det,matPolyEquiv_charmatrix,spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero,not_not]
  change _ ↔ (Matrix.scalar ι x - M).det = 0
  simp

theorem pow_spectrum (h : x ∈ spectrum K M) (q : ℕ) : x^q ∈ spectrum K (M^q) := by
  have hd : X - C x ∣ (X^q - C (x^q) : K[X]) := by
    rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_self]
  obtain ⟨b,he⟩ := hd
  have h' := congrArg (aeval M) he
  simp only [map_sub,map_mul,map_pow,aeval_X,aeval_C] at h'
  have heq := congrArg Neg.neg h'
  rw [neg_sub,← neg_mul,neg_sub] at heq
  rw [spectrum.mem_iff,map_pow,heq,Matrix.isUnit_iff_isUnit_det,det_mul]
  exact fun hu ↦ spectrum.mem_iff.mp h ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_of_mul_isUnit_left hu))


theorem tame_integral_roots [Algebra A K]
    (hq : 1 < q) (hu : IsUnit F) (he : F * M = M ^ q * F)
    (hx : x ∈ M.charpoly.roots) : IsIntegral A x := by
  by_cases hz : x = 0
  · rw [hz];exact isIntegral_zero
  have h : IsOfFinOrder x := by
    refine Reduction.finite_power_orbit hq hz
      (s := {a | a ∈ M.charpoly.roots}) (M.charpoly.roots.toFinset.finite_toSet.subset
        (fun _ h ↦ Multiset.mem_toFinset.mpr h)) hx (fun y hy ↦ ?_)
    have eq : M ^ q = hu.unit.val * M * (hu.unit⁻¹).val := by
      rw [show hu.unit.val = F from rfl,he,mul_assoc]
      rw [show F * (hu.unit⁻¹).val = 1 from hu.unit.val_inv,mul_one]
    have hp := pow_spectrum (root_spectrum.mp hy) q
    rw [eq,spectrum.units_conjugate] at hp
    exact root_spectrum.mpr hp
  obtain ⟨m,hm,hx⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact IsIntegral.of_pow hm (by rw [hx];exact isIntegral_one)

theorem split_integral [Algebra A K] (s : Multiset K) (h : ∀ x ∈ s, IsIntegral A x)
    (n : ℕ) : IsIntegral A ((s.map fun a ↦ X - C a).prod.coeff n) := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    simp only [Multiset.map_zero,Multiset.prod_zero,coeff_one]
    split
    · exact isIntegral_one
    exact isIntegral_zero
  | cons x s ih =>
    have hs : ∀ x ∈ s, IsIntegral A x := fun y hy ↦ h y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.map_cons,Multiset.prod_cons,sub_mul,coeff_sub,coeff_C_mul]
    apply IsIntegral.sub _ ((h x (Multiset.mem_cons_self _ _)).mul (ih hs n))
    cases n with
    | zero => rw [coeff_X_mul_zero];exact isIntegral_zero
    | succ n => rw [coeff_X_mul];exact ih hs n

theorem tame_integral_coeff [Algebra A K] [IsAlgClosed K]
    (hq : 1 < q) (hu : IsUnit F) (he : F * M = M ^ q * F)
    (n : ℕ) : IsIntegral A (M.charpoly.coeff n) := by
  rw [← Patch.split_product M.charpoly_monic]
  exact split_integral _ (fun _ ↦ tame_integral_roots hq hu he) n

end BUFM.TameGeometry.Direct
end


end


-- RedGInertiaSpecialization
section


/-! # Horizontal specializations preserve the full characteristic polynomial -/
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
variable {P Q I J : Ideal R} {a : A} {π : R} {b : A →+* R}
    {f : R →+* K} {g : R →+* B}
    {M F : Matrix ι ι R} {y : Cells ι → R}

theorem integral_zero [Nontrivial A] (hk : RingHom.ker f ≤ RingHom.ker g)
    (hi : Function.Injective (g.comp b)) {x : R} (hx : g x = 0)
    (hint : letI := (f.comp b).toAlgebra; IsIntegral A (f x)) : f x = 0 := by
  letI := (f.comp b).toAlgebra
  by_contra hn
  obtain ⟨w,hw,he⟩ := hint.isAlgebraic.exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hn)
  have hz : w.eval₂ b x ∈ RingHom.ker f := by
    rw [RingHom.mem_ker,hom_eval₂]
    exact he
  have ht := hk hz
  rw [RingHom.mem_ker,hom_eval₂,hx,eval₂_at_zero] at ht
  exact hw (hi (ht.trans (map_zero _).symm))

theorem integral_charpoly [Nontrivial A] [IsAlgClosed K]
    (hq : 1 < q) (hu : IsUnit F)
    (hm : f.mapMatrix F * f.mapMatrix M = f.mapMatrix M ^ q * f.mapMatrix F)
    (hk : RingHom.ker f ≤ RingHom.ker g) (hi : Function.Injective (g.comp b))
    (χ : A[X]) (hχ : (g.mapMatrix M).charpoly = χ.map (g.comp b)) :
    (f.mapMatrix M).charpoly = χ.map (f.comp b) := by
  letI := (f.comp b).toAlgebra
  ext n
  rw [RingHom.mapMatrix_apply,charpoly_map,coeff_map,coeff_map,RingHom.comp_apply,
    ← sub_eq_zero,← map_sub]
  apply integral_zero hk hi
  · have hv := congrArg (fun r : B[X] ↦ r.coeff n) hχ
    simp only [RingHom.mapMatrix_apply,charpoly_map,coeff_map,RingHom.comp_apply] at hv
    rw [map_sub,hv,sub_self]
  have ht := tame_integral_coeff (A:=A) hq (hu.map f.mapMatrix) hm n
  rw [RingHom.mapMatrix_apply,charpoly_map,coeff_map] at ht
  rw [map_sub]
  exact ht.sub (isIntegral_algebraMap (R:=A) (A:=K) (x:=χ.coeff n))

theorem closed_point_at {P : Ideal R} (hp : P.IsPrime) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (f : R →+* K), RingHom.ker f = P := by
  obtain ⟨k,_,f,hf⟩ := JordanLabel.field_at_prime hp
  let K := AlgebraicClosure k
  refine ⟨K,inferInstance,inferInstance,(algebraMap k K).comp f,?_⟩
  rw [RingHom.ker_comp_of_injective f (algebraMap k K).injective,hf]

end BUFM.TameGeometry.Direct
end


end


-- RedGRelationMinimal
section

/-! # Isolation of the inertial type at every horizontal component -/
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
variable {P Q I J : Ideal R} {a : A} {π : R} {b : A →+* R}
    {f : R →+* K} {g : R →+* B}
    {M F : Matrix ι ι R} {y : Cells ι → R}

abbrev phi (y : Cells ι → R) := 1 + mat y false
abbrev dev (y : Cells ι → R) := mat y true
abbrev inertia (y : Cells ι → R) := 1 + dev y

def relation (q : ℕ) (y : Cells ι → R) : Ideal R :=
  Ideal.span (Set.range fun i : ι × ι ↦
    (phi y * inertia y - inertia y ^ q * phi y) i.1 i.2)

theorem map_phi (g : R →+* B) (y : Cells ι → R) :
    g.mapMatrix (phi y) = phi (g ∘ y) := by rw [phi,map_add,map_one];rfl
theorem map_inertia (g : R →+* B) (y : Cells ι → R) :
    g.mapMatrix (inertia y) = inertia (g ∘ y) := by rw [inertia,map_add,map_one];rfl

theorem relation_test (g : R →+* B) :
    relation q y ≤ RingHom.ker g ↔
      g.mapMatrix (phi y) * g.mapMatrix (inertia y) =
        g.mapMatrix (inertia y) ^ q * g.mapMatrix (phi y) := by
  rw [← map_pow,← map_mul,← map_mul,← sub_eq_zero,← map_sub,
    relation,Ideal.span_le,Set.range_subset_iff]
  exact ⟨fun h ↦ Matrix.ext (fun i j ↦ h (i,j)),fun h i ↦ congrArg (fun z : Matrix ι ι B ↦ z i.1 i.2) h⟩

theorem presentation_test (g : R →+* B) (χ : R[X]) :
    typeEquations q χ y ≤ RingHom.ker g ↔
      (g.mapMatrix (inertia y)).charpoly = χ.map g ∧ relation q y ≤ RingHom.ker g := by
  rw [type_equations,relation_test,map_inertia,map_phi]
  rfl

theorem relation_le (χ : R[X]) : relation q y ≤ typeEquations q χ y := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact Ideal.subset_span (Or.inr ⟨i,j,rfl⟩)

theorem relation_minimal [Nontrivial A] {χ : A[X]} (hq : 1 < q)
    (hu : IsUnit (phi y)) (hp : P ∈ (typeEquations q (χ.map b) y).minimalPrimes)
    (hi : Function.Injective ((Ideal.Quotient.mk P).comp b)) :
    P ∈ (relation q y).minimalPrimes := by
  refine ⟨⟨hp.1.1,(relation_le _).trans hp.1.2⟩,?_⟩
  rintro Q ⟨hQ,hrel⟩ hle
  apply hp.2 ⟨hQ,?_⟩ hle
  obtain ⟨K,_,_,f,hf⟩ := closed_point_at hQ
  have hχ := hp.1.2
  conv_rhs at hχ => rw [← Ideal.mk_ker (I:=P)]
  rw [presentation_test,Polynomial.map_map] at hχ
  rw [← hf] at hrel ⊢
  rw [presentation_test,Polynomial.map_map]
  exact ⟨integral_charpoly hq hu ((relation_test f).mp hrel)
    (by rw [hf,Ideal.mk_ker];exact hle) hi χ hχ.1,hrel⟩

end BUFM.TameGeometry.Direct
end


end


-- RedECount
section









/-! # Multiplicity of fixed points in a finite action -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
variable {G : Type u} [Group G] [Fintype G] {X : Type v} [MulAction G X]

def silent (X : Type v) [MulAction G X] (g : G) : Prop := ∀ x : X, g • x = x

def single (g : G) (x : X) : Prop :=
  g • x = x ∧ ∀ y : X, g • y = y → y = x

structure Binary (G : Type u) (X : Type v) [Group G] [Fintype G] [MulAction G X] : Prop where
  kernel : #{g : G | silent X g} = 2
  split : ∀ g : G, ¬silent X g →
    (∃ x : X, single g x) ∨ (∃ x y : X, x ≠ y ∧ ∀ z : X, g • z = z ↔ z = x ∨ z = y)

def score (g : G) (x : X) : ℕ :=
  if silent X g then 0 else
    (if g • x = x then 1 else 0) + (if single g x then 1 else 0)

def weight (G : Type u) [Group G] [Fintype G] [MulAction G X] (x : X) :=
  ∑ g : G, score g x

def axes (G : Type u) [Group G] [Fintype G] [MulAction G X] (x : X) : Finset G :=
  {g : G | ¬silent X g ∧ single g x}

def fixes (G : Type u) [Group G] [Fintype G] [MulAction G X] (x : X) : Finset G :=
  {g : G | g • x = x}

def track (G : Type u) [Group G] [Fintype G] [MulAction G X] (x : X) :=
  (Finite.finite_mulAction_orbit (M:=G) x).toFinset

@[simp] theorem mem_track {x y : X} : y ∈ track G x ↔ y ∈ orbit G x := by
  simp [track]

@[simp] theorem mem_fixes {x : X} {g : G} : g ∈ fixes G x ↔ g • x = x := by
  simp [fixes]

@[simp] theorem mem_axes {x : X} {g : G} : g ∈ axes G x ↔ ¬silent X g ∧ single g x := by
  simp [axes]

theorem card_fixes (G : Type u) [Group G] [Fintype G] [MulAction G X] (x : X) :
    #(fixes G x) = Fintype.card (stabilizer G x) := by
  exact (Fintype.card_subtype (fun g : G ↦ g • x = x)).symm

theorem card_track (G : Type u) [Group G] [Fintype G] [MulAction G X] (x : X) :
    #(track G x) * #(fixes G x) = Fintype.card G := by
  letI : Fintype (orbit G x) := (Finite.finite_mulAction_orbit x).fintype
  have e : track G x = (orbit G x).toFinset := by ext; simp
  rw [e,Set.toFinset_card,card_fixes]
  exact card_orbit_mul_card_stabilizer_eq_card_group G x

theorem track_pos (G : Type u) [Group G] [Fintype G] [MulAction G X] (x : X) :
    0 < #(track G x) := card_pos.mpr ⟨x,mem_track.mpr (mem_orbit_self x)⟩

theorem disjoint_track {x y : X} (h : y ∉ orbit G x) :
    Disjoint (track G x) (track G y) := by
  rw [Finset.disjoint_left]
  intro z hx hy
  exact h (orbit_eq_iff.mp
    ((orbit_eq_iff.mpr (mem_track.mp hy)).symm.trans (orbit_eq_iff.mpr (mem_track.mp hx))))

theorem fixes_eq_orbit {x y : X} (h : y ∈ orbit G x) :
    #(fixes G y) = #(fixes G x) := by
  have e : track G y = track G x := by ext; simp only [mem_track,orbit_eq_iff.mpr h]
  have h' := card_track G y
  rw [e] at h'
  exact Nat.eq_of_mul_eq_mul_left (track_pos G x) (h'.trans (card_track G x).symm)

theorem stab_pow {g : G} {x : X} (h : g • x = x) : g ^ #(fixes G x) = 1 := by
  rw [card_fixes]
  exact congrArg (fun a : stabilizer G x ↦ (a : G))
    (pow_card_eq_one (x:=⟨g,mem_stabilizer_iff.mpr h⟩))

theorem Binary.weight_eq (h : Binary G X) (x : X) :
    weight G x + 2 = #(fixes G x) + #(axes G x) := by
  rw [← h.kernel,weight,fixes,axes,card_filter,card_filter,card_filter,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl (fun g _ ↦ ?_)
  by_cases hk : silent X g
  · simp [score,hk,hk x]
  · simp [score,hk]

theorem Binary.stab_even (h : Binary G X) (x : X) :
    2 ∣ #(fixes G x) := by
  have he : ∀ g : G, g ∈ (toPermHom G X).ker ↔ silent X g := by
    intro g
    rw [MonoidHom.mem_ker]
    exact Equiv.ext_iff
  have hd := Subgroup.card_dvd_of_le
    (show (toPermHom G X).ker ≤ stabilizer G x from fun g hg ↦ (he g |>.mp hg) x)
  have hk : Fintype.card (toPermHom G X).ker = 2 := by
    rw [← h.kernel]
    refine (Fintype.card_subtype (fun g : G ↦ g ∈ (toPermHom G X).ker)).trans ?_
    congr 1
    ext g
    simp [he]
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,hk] at hd
  rwa [card_fixes]

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEWeight
section


/-! # Double counting by conjugacy and by points -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
variable {G : Type u} [Group G] [Fintype G] {X : Type v} [MulAction G X]

theorem conj_fix (a g : G) (x : X) :
    (MulAut.conj a g) • (a • x) = a • x ↔ g • x = x := by
  simp only [MulAut.conj_apply,mul_smul,inv_smul_smul]
  exact (MulAction.injective a).eq_iff

theorem conj_silent (a g : G) (X : Type v) [MulAction G X] :
    silent X (MulAut.conj a g) ↔ silent X g := by
  constructor
  · exact fun h x ↦ (conj_fix a g x).mp (h _)
  · intro h x
    obtain ⟨y,rfl⟩ := (toPerm a).surjective x
    exact (conj_fix a g y).mpr (h _)

theorem conj_single (a g : G) (x : X) :
    single (MulAut.conj a g) (a • x) ↔ single g x := by
  rw [single,single,conj_fix]
  refine and_congr_right (fun _ ↦ ⟨fun h y hy ↦ ?_,fun h y hy ↦ ?_⟩)
  · exact MulAction.injective a (h _ ((conj_fix a g y).mpr hy))
  · obtain ⟨z,rfl⟩ := (toPerm a).surjective y
    exact congrArg (a • ·) (h z ((conj_fix a g z).mp hy))

theorem weight_smul (a : G) (x : X) : weight G x = weight G (a • x) := by
  refine Fintype.sum_equiv (MulAut.conj a).toEquiv _ _ (fun g ↦ ?_)
  change score g x = score (MulAut.conj a g) (a • x)
  simp only [score,conj_fix,conj_silent,conj_single]

theorem weight_track (G : Type u) [Group G] [Fintype G] [MulAction G X] (x : X) :
    ∑ y ∈ track G x, weight G y = #(track G x) * weight G x := by
  have e : ∀ y ∈ track G x, weight G y = weight G x := by
    intro y hy
    obtain ⟨g,rfl⟩ := mem_track.mp hy
    exact (weight_smul g x).symm
  rw [sum_congr rfl e,sum_const,smul_eq_mul]

theorem Binary.each (h : Binary G X) (S : Finset X) (g : G) :
    let u := (∑ x ∈ S, score g x) + (if silent X g then 2 else 0)
    u ≤ 2 ∧ ((∀ x : X, ¬ silent X g → g • x = x → x ∈ S) → u = 2) := by
  by_cases hs : silent X g
  · simp [score,hs]
  simp only [hs,if_false,add_zero]
  obtain ⟨x,hx⟩|⟨x,y,hxy,h⟩ := h.split g hs
  · have e : ∀ z : X, score g z = if z = x then 2 else 0 := by
      intro z
      by_cases hz : z = x
      · subst z; simp [score,hs,hx,hx.1]
      · have hh : g • z ≠ z := mt (hx.2 z) hz
        simp [score,hs,hz,hh,single]
    simp only [e,sum_ite_eq']
    split
    · simp
    · rename_i hn
      exact ⟨by decide,fun t ↦ (hn (t x (by simp) hx.1)).elim⟩
  · have e : ∀ z : X, score g z =
        (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
      intro z
      have hd : ¬single g z := fun hh ↦ hxy
        ((hh.2 x ((h x).mpr (.inl rfl))).trans (hh.2 y ((h y).mpr (.inr rfl))).symm)
      by_cases hz : z = x
      · subst z; simp [score,hs,hd,h,hxy]
      · simp [score,hs,hd,h,hz]
    simp only [e,sum_add_distrib,sum_ite_eq']
    constructor
    · split <;> split <;> decide
    · intro t
      rw [if_pos (t x (by simp) ((h x).mpr (.inl rfl))),
          if_pos (t y (by simp) ((h y).mpr (.inr rfl)))]

theorem Binary.total (h : Binary G X) (S : Finset X) :
    let u := (∑ x ∈ S, weight G x) + 4
    u ≤ 2 * Fintype.card G ∧
      ((∀ (g : G) (x : X), ¬silent X g → g • x = x → x ∈ S) → u = 2 * Fintype.card G) := by
  have hk : ∑ g : G, (if silent X g then 2 else 0) = 4 := by
    rw [← sum_filter,sum_const,h.kernel]
    decide
  simp only [weight]
  rw [← hk,sum_comm,← sum_add_distrib]
  have e : 2 * Fintype.card G = ∑ _ : G, (2:ℕ) := by simp [mul_comm]
  rw [e]
  refine ⟨sum_le_sum fun g _ ↦ (h.each S g).1, fun t ↦ sum_congr rfl ?_⟩
  exact fun g _ ↦ (h.each S g).2 (t g)

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEOrbit
section


/-! # The second orbit of projective fixed points -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
variable {G : Type u} [Group G] [Fintype G] {X : Type v} [MulAction G X]

theorem Binary.axes_two (h : Binary G X) (x : X) (hx : (axes G x).Nonempty) :
    2 ≤ #(axes G x) := by
  obtain ⟨g,hg⟩ := hx
  obtain ⟨h₀,hg⟩ := mem_axes.mp hg
  let Z : Finset G := {a : G | silent X a}
  let f : G ↪ G := (Equiv.mulRight g).toEmbedding
  have hZ : Z.map f ⊆ axes G x := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
    have ha : silent X a := (mem_filter.mp ha).2
    unfold silent at ha
    change a * g ∈ axes G x
    simp only [mem_axes,silent,single,mul_smul,ha]
    exact ⟨h₀,hg⟩
  rw [← h.kernel,← card_map (s:=Z) (f:=f)]
  exact card_le_card hZ

theorem Binary.fix_four (h : Binary G X) {x : X} {g : G}
    (hs : ¬silent X g) (hx : g • x = x) : 4 ≤ #(fixes G x) := by
  let Z : Finset G := {a : G | silent X a}
  have hz : Z ⊂ fixes G x := by
    refine ⟨fun a ha ↦ mem_fixes.mpr ((mem_filter.mp ha).2 x),fun hn ↦ ?_⟩
    exact hs (mem_filter.mp (hn (mem_fixes.mpr hx))).2
  have he := h.stab_even x
  have hlt : 2 < #(fixes G x) := h.kernel ▸ card_lt_card hz
  omega

theorem Binary.lower (h : Binary G X) {x : X} {g : G}
    (hs : ¬silent X g) (hx : g • x = x) :
    Fintype.card G ≤ 2 * ∑ y ∈ track G x, weight G y := by
  have hf := h.fix_four hs hx
  have hw := h.weight_eq x
  rw [weight_track,← card_track G x,mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Binary.big (h : Binary G X) (x : X) (hx : (axes G x).Nonempty) :
    Fintype.card G ≤ ∑ y ∈ track G x, weight G y := by
  have hf := h.axes_two x hx
  have hw := h.weight_eq x
  rw [weight_track,← card_track G x]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Binary.outside (h : Binary G X) (x : X) (hx : (axes G x).Nonempty) {y : X}
    (hy : y ∉ orbit G x) : #(axes G y) = 0 := by
  by_contra hn
  have h₁ := h.big x hx
  have h₂ := h.big y (card_pos.mp (Nat.pos_of_ne_zero hn))
  have h₃ := (h.total (track G x ∪ track G y)).1
  rw [sum_union (disjoint_track hy)] at h₃
  omega

theorem Binary.exclusive (h : Binary G X) (x : X) (hx : (axes G x).Nonempty) {y : X}
    (hy : y ∉ orbit G x) {a : G} (hs : ¬silent X a) (ha : a • y = y)
    (g : G) (z : X) (hg : ¬silent X g) (hz : g • z = z) :
    z ∈ track G x ∪ track G y := by
  by_contra hn
  simp only [mem_union,mem_track,not_or] at hn
  have h₁ := h.big x hx
  have h₂ := h.lower hs ha
  have h₃ := h.lower hg hz
  have h₄ := (h.total (track G x ∪ track G y ∪ track G z)).1
  rw [sum_union (disjoint_union_left.mpr ⟨disjoint_track hn.1,disjoint_track hn.2⟩),
      sum_union (disjoint_track hy)] at h₄
  omega

theorem Binary.equation (h : Binary G X) (x : X) (hx : (axes G x).Nonempty) {y : X}
    (hy : y ∉ orbit G x) {a : G} (hs : ¬silent X a) (ha : a • y = y) :
    2 * #(track G y) + 2 * #(track G x) = 4 + #(track G x) * #(axes G x) ∧
    ∀ g : G, g ^ #(fixes G x) = 1 ∨ g ^ #(fixes G y) = 1 := by
  have he := h.exclusive x hx hy hs ha
  have hw := (h.total (track G x ∪ track G y)).2 he
  rw [sum_union (disjoint_track hy),weight_track,weight_track] at hw
  constructor
  · have h₁ := congrArg (#(track G x) * ·) (h.weight_eq x)
    have h₂ := congrArg (#(track G y) * ·) (h.weight_eq y)
    rw [h.outside x hx hy] at h₂
    have h₃ := card_track G x
    have h₄ := card_track G y
    dsimp only at h₁ h₂
    linarith
  · intro g
    by_cases hg : silent X g
    · exact .inl (stab_pow (hg x))
    have hfix : ∃ z : X, g • z = z := by
      obtain ⟨z,hz⟩|⟨z,_,_,ht⟩ := h.split g hg
      · exact ⟨z,hz.1⟩
      · exact ⟨z,(ht z).mpr (.inl rfl)⟩
    obtain ⟨z,hz⟩ := hfix
    have ht := stab_pow hz
    rcases mem_union.mp (he g z hg hz) with hx|hy
    · rw [fixes_eq_orbit (mem_track.mp hx)] at ht
      exact .inl ht
    · rw [fixes_eq_orbit (mem_track.mp hy)] at ht
      exact .inr ht

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedESizes
section


/-! # Arithmetic of the two orbit sizes -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

theorem sizes_aux {b d r a : ℕ} (hb : 1 ≤ b) (ha : 2 ≤ a) (hd : 2 ≤ d)
    (hd' : d ≤ 2 + 2 * b) (h₂ : 2 ∣ d) (hr : 2 ∣ r)
    (h : (1 + a * b) * r = (1 + a * (b + 2)) * d) :
    b = 1 ∧ a = 3 ∧ d = 4 ∧ r = 10 := by
  have hg : d < r := by
    by_contra! hn
    have hl := Nat.mul_le_mul_left (1 + a * b) hn
    have hu : 0 < a * d := Nat.mul_pos (by omega) (by omega)
    linarith
  obtain ⟨e,he⟩ : ∃ e : ℕ, r = d + 2 * e := ⟨(r-d)/2,by omega⟩
  rw [he] at h
  have hw : e + a * (e * b) = a * d := by linarith
  have h₁ : e * b < d := by
    by_contra! hn
    have hu := Nat.mul_le_mul_left a hn
    omega
  obtain ⟨c,hc⟩ : ∃ c : ℕ, d = e * b + c := ⟨d-e*b,by omega⟩
  have he' : e = a * c := by rw [hc] at hw; linarith
  have hc' : 0 < c := by omega
  have h₃ : c = 1 := by
    by_contra! hn
    have h₄ : 4 ≤ e := by rw [he']; exact Nat.mul_le_mul ha (show 2 ≤ c by omega)
    have h₅ := Nat.mul_le_mul_right b h₄
    omega
  rw [h₃,mul_one] at he'
  rw [h₃,he'] at hc
  have h₄ : 3 ≤ a := by
    by_contra! hn
    have : a = 2 := by omega
    rw [this] at hc
    omega
  have h₅ := Nat.mul_le_mul_right b h₄
  have h₆ : b = 1 := by omega
  rw [h₆,mul_one] at hc
  omega

theorem sizes {q d r w v a : ℕ} (hq : 3 ≤ q) (ha : 1 ≤ a) (hd : 2 ≤ d)
    (hd' : d + 2 ≤ 2 * q) (h₂ : 2 ∣ d) (hr : 2 ∣ r)
    (hw : w = 1 + a * q) (hv : 2 * v + 2 * w = 4 + w * (2 * q - 2))
    (h : v * r = w * (q * d)) :
    w = q + 1 ∨ (q = 3 ∧ d = 4 ∧ r = 10 ∧ w = 10) := by
  by_cases h₁ : a = 1
  · rw [h₁,one_mul] at hw
    exact .inl (by omega)
  obtain ⟨b,hb⟩ : ∃ b : ℕ, q = b + 2 := ⟨q-2,by omega⟩
  have hz : 2 * q - 2 = 2 * b + 2 := by omega
  rw [hz,hw,hb] at hv
  have h₃ : v = (1 + a * b) * q := by rw [hb]; linarith
  rw [h₃,hw,mul_right_comm _ q r,← mul_assoc _ q d,mul_right_comm _ q d] at h
  have he := Nat.eq_of_mul_eq_mul_right (show 0 < q by omega) h
  rw [hb] at he
  obtain ⟨rfl,rfl,rfl,rfl⟩ :=
    sizes_aux (by omega) (by omega) hd (by omega) h₂ hr he
  right
  omega

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEAlternatives
section


/-! # The two possibilities for a group containing translations -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
variable {G : Type u} [Group G] [Fintype G] {X : Type v} [MulAction G X]

structure AffineCount (G : Type u) [Group G] [Fintype G] [MulAction G X] (x : X) (q : ℕ) : Prop where
  low : 3 ≤ q
  wild : #(axes G x) = 2 * q - 2
  cosets : ∃ a : ℕ, 1 ≤ a ∧ #(track G x) = 1 + a * q
  stabilizer : ∃ d : ℕ, 2 ≤ d ∧ d + 2 ≤ 2 * q ∧ 2 ∣ d ∧ #(fixes G x) = q * d

variable {q : ℕ} {x : X}

theorem AffineCount.nonempty (h : AffineCount G x q) : (axes G x).Nonempty := by
  apply card_pos.mp
  have h₁ := h.low
  rw [h.wild]
  omega

theorem Binary.second (h : Binary G X) (t : AffineCount G x q) :
    ∃ y : X, y ∉ orbit G x ∧ ∃ a : G, ¬silent X a ∧ a • y = y := by
  obtain ⟨a,ha,hw⟩ := t.cosets
  obtain ⟨d,hd,_,_,hf⟩ := t.stabilizer
  have hq := t.low
  have hw' : 1 < #(track G x) := by
    have hn := Nat.mul_le_mul_right q ha
    omega
  have hi : 2 * q ≤ #(fixes G x) := by
    rw [hf,mul_comm]
    exact Nat.mul_le_mul_left _ hd
  have hs := h.weight_eq x
  rw [t.wild] at hs
  have hu : weight G x + 4 ≤ 2 * #(fixes G x) := by omega
  by_contra! hn
  have he := (h.total (track G x)).2
    (fun g y hz hy ↦ mem_track.mpr (by by_contra h₁; exact hn y h₁ g hz hy))
  rw [weight_track,← card_track G x] at he
  have hg := Nat.mul_le_mul_left #(track G x) hu
  linarith

theorem Binary.alternatives (h : Binary G X) (t : AffineCount G x q) :
    #(track G x) = q + 1 ∨ (q = 3 ∧ ∀ g : G, g ^ 12 = 1 ∨ g ^ 10 = 1) := by
  obtain ⟨a,ha,hw⟩ := t.cosets
  obtain ⟨d,hd,hd',h₂,hf⟩ := t.stabilizer
  obtain ⟨y,hy,b,hb,hz⟩ := h.second t
  obtain ⟨hv,hp⟩ := h.equation x t.nonempty hy hb hz
  rw [t.wild] at hv
  have he := (card_track G y).trans (card_track G x).symm
  rw [hf] at he
  rcases sizes t.low ha hd hd' h₂ (h.stab_even y) hw hv he with ht|⟨hq,hd,hr,_⟩
  · exact .inl ht
  · rw [hf,hq,hd,hr] at hp
    exact .inr ⟨hq,hp⟩

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEProjective
section






/-! # A projective line over a splitting field -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
open scoped MatrixGroups
variable {k : Type u} [Field k] {E : Type v} [Field E] [Algebra k E]

scoped instance evenTwo : Fact (Even (Fintype.card (Fin 2))) := ⟨by simp⟩

theorem neg_one_distinct (k : Type u) [Field k] [NeZero (2:k)] : (-1:k) ≠ 1 :=
  fun h ↦ NeZero.ne (2:k) (by linear_combination -h)

theorem det (g : SL(2,k)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.2

theorem entry_mul (g h : SL(2,k)) (i j : Fin 2) :
    (g*h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]

inductive Point (E : Type v)
  | inf
  | aff (x : E)

namespace Point

def ofPair (a b : E) : Point E := if b = 0 then inf else aff (a/b)

@[simp] theorem ofPair_inf (a b : E) : ofPair a b = inf ↔ b = 0 := by
  unfold ofPair; split <;> simp_all

theorem ofPair_scale (a b t : E) (ht : t ≠ 0) :
    ofPair (a*t) (b*t) = ofPair a b := by
  simp [ofPair,ht,mul_div_mul_right]

local notation "ι" => algebraMap k E

def act (g : SL(2,k)) : Point E → Point E
  | inf => ofPair (ι (g 0 0)) (ι (g 1 0))
  | aff x => ofPair (ι (g 0 0)*x + ι (g 0 1)) (ι (g 1 0)*x + ι (g 1 1))

theorem act_pair (g : SL(2,k)) (x y : E) (hn : x ≠ 0 ∨ y ≠ 0) :
    act g (ofPair x y) = ofPair
      (ι (g 0 0)*x + ι (g 0 1)*y) (ι (g 1 0)*x + ι (g 1 1)*y) := by
  by_cases hy : y = 0
  · rw [(ofPair_inf _ _).mpr hy,act,hy,mul_zero,mul_zero,add_zero,add_zero]
    exact (ofPair_scale _ _ x (hn.resolve_right (by simp [hy]))).symm
  · rw [show ofPair x y = aff (x/y) from if_neg hy,act,← ofPair_scale _ _ y hy]
    simp only [add_mul,mul_assoc,div_mul_cancel₀ _ hy]

theorem det_map (g : SL(2,k)) :
    ι (g 0 0) * ι (g 1 1) - ι (g 0 1) * ι (g 1 0) = (1:E) := by
  simpa only [map_sub,map_mul,map_one] using congrArg (algebraMap k E) (det g)

theorem col_nonzero (g : SL(2,k)) : ι (g 0 0) ≠ 0 ∨ ι (g 1 0) ≠ 0 := by
  by_contra! h
  simpa [h.1,h.2] using det_map (E:=E) g

theorem vec_nonzero (g : SL(2,k)) (x : E) :
    ι (g 0 0)*x + ι (g 0 1) ≠ 0 ∨ ι (g 1 0)*x + ι (g 1 1) ≠ 0 := by
  by_contra! h
  have he : (1:E) = 0 := by
    linear_combination ι (g 0 0) * h.2 - ι (g 1 0) * h.1 - det_map (E:=E) g
  exact one_ne_zero he

instance : MulAction SL(2,k) (Point E) where
  smul := act
  one_smul x := by
    change act (1:SL(2,k)) x = x
    cases x <;> simp [act,ofPair,Matrix.one_apply]
  mul_smul g h x := by
    change act (g*h) x = act g (act h x)
    cases x with
    | inf =>
      rw [act,act,act_pair _ _ _ (col_nonzero h)]
      simp only [entry_mul,map_add,map_mul]
    | aff x =>
      rw [act,act,act_pair _ _ _ (vec_nonzero h x)]
      simp only [entry_mul,map_add,map_mul]
      congr 1 <;> ring

@[simp] theorem inf_fixed (g : SL(2,k)) : g • (inf : Point E) = inf ↔ g 1 0 = 0 := by
  change ofPair _ _ = _ ↔ _
  rw [ofPair_inf,map_eq_zero]

theorem aff_fixed (g : SL(2,k)) (x : E) : g • aff x = aff x ↔
    ι (g 1 0) * (x*x) + (ι (g 1 1)-ι (g 0 0))*x + (-ι (g 0 1)) = 0 := by
  change ofPair _ _ = _ ↔ _
  unfold ofPair
  split
  · rename_i h
    have hu := (vec_nonzero g x).resolve_right (not_not.mpr h)
    simp only [reduceCtorEq,false_iff]
    intro he
    apply hu
    linear_combination x * h - he
  · rename_i h
    rw [aff.injEq,div_eq_iff h]
    constructor <;> intro he <;> linear_combination -he

end Point

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEShears
section


/-! # Upper and lower unipotent subgroups -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
open scoped MatrixGroups
variable {k : Type u} [Field k] {E : Type v} [Field E] [Algebra k E]

namespace RankTwo
open Point
variable {H : Subgroup SL(2,k)}

def upper (t : k) : SL(2,k) := ⟨!![1,t;0,1],by simp [Matrix.det_fin_two_of]⟩
def lower (t : k) : SL(2,k) := ⟨!![1,0;t,1],by simp [Matrix.det_fin_two_of]⟩

@[simp] theorem upper_zero : upper (0:k) = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  simp [Fin.forall_fin_two,upper,Matrix.one_apply]

theorem upper_add (s t : k) : upper (s+t) = upper s * upper t := by
  apply Matrix.SpecialLinearGroup.ext
  simp [Fin.forall_fin_two,upper,Matrix.mul_fin_two,add_comm]

theorem upper_neg (s : k) : upper (-s) = (upper s)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one,← upper_add,neg_add_cancel,upper_zero]

theorem upper_inj : Function.Injective (upper : k → SL(2,k)) := by
  intro s t h
  exact congrArg (fun g : SL(2,k) ↦ g 0 1) h

def params (H : Subgroup SL(2,k)) : AddSubgroup k where
  carrier := {t : k | upper t ∈ H}
  zero_mem' := by change upper 0 ∈ H; rw [upper_zero]; exact H.one_mem
  add_mem' := by
    intro s t hs ht
    change upper (s+t) ∈ H
    rw [upper_add]
    exact H.mul_mem hs ht
  neg_mem' := by
    intro s hs
    change upper (-s) ∈ H
    rw [upper_neg]
    exact H.inv_mem hs

@[simp] theorem mem_params {s : k} : s ∈ params H ↔ upper s ∈ H := Iff.rfl

@[simp] theorem upper_act (t : k) (x : E) : upper t • aff x = aff (x + algebraMap k E t) := by
  change Point.act _ _ = _
  simp [Point.act,ofPair,upper]

theorem lower_act {s : k} (hs : s ≠ 0) :
    lower s • (inf : Point E) = aff (algebraMap k E s⁻¹) := by
  change Point.act _ _ = _
  simp [Point.act,ofPair,lower,hs]

theorem upper_triangular {g : SL(2,k)} (hc : g 1 0 = 0) :
    g 0 0 * g 1 1 = 1 := by
  simpa only [hc,mul_zero,sub_zero] using det g

theorem upper_detect {g : SL(2,k)} (hc : g 1 0 = 0) (ha : g 0 0 = 1) :
    g = upper (g 0 1) := by
  have hd := upper_triangular hc
  rw [ha,one_mul] at hd
  apply Matrix.SpecialLinearGroup.ext
  simp [Fin.forall_fin_two,upper,ha,hc,hd]

theorem upper_coset {g h : SL(2,k)} (hc : g 1 0 = 0) (hc' : h 1 0 = 0)
    (ha : g 0 0 = h 0 0) :
    ∃ t : k, h * g⁻¹ = upper t := by
  refine ⟨_,upper_detect ?_ ?_⟩
  · simp [entry_mul,Matrix.SpecialLinearGroup.SL2_inv_expl,hc,hc']
  · simpa [entry_mul,Matrix.SpecialLinearGroup.SL2_inv_expl,hc,← ha] using upper_triangular hc

theorem upper_conj {g : SL(2,k)} (hc : g 1 0 = 0) :
    g * upper 1 * g⁻¹ = upper (g 0 0 ^ 2) := by
  have hd := upper_triangular hc
  apply Matrix.SpecialLinearGroup.ext
  simp [Fin.forall_fin_two,Matrix.SpecialLinearGroup.SL2_inv_expl,upper,
    Matrix.mul_apply,Fin.sum_univ_two,hc,hd]
  constructor
  · ring
  · linear_combination hd

theorem lower_single {s : k} (hs : s ≠ 0) :
    ¬silent (Point E) (lower s) ∧ single (lower s) (aff (0:E)) := by
  refine ⟨fun h ↦ hs ((inf_fixed (E:=E) (lower s)).mp (h _)),?_,?_⟩
  · simp [Point.aff_fixed,lower]
  · rintro (_|x) hx
    · exact (hs ((inf_fixed (E:=E) (lower s)).mp hx)).elim
    · simp [Point.aff_fixed,lower,hs] at hx
      simp [hx]

end RankTwo

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEDiagonal
section


/-! # The square multipliers of the affine stabilizer -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
open scoped MatrixGroups
variable {k : Type u} [Field k] {E : Type v} [Field E] [Algebra k E]

namespace RankTwo
open Point
variable {H : Subgroup SL(2,k)}

variable [Fintype k] [NeZero (2:k)]

def multipliers (H : Subgroup SL(2,k)) : Finset k :=
  {a : k | ∃ g ∈ H, g 1 0 = 0 ∧ g 0 0 = a}

@[simp] theorem mem_mult {a : k} : a ∈ multipliers H ↔
    ∃ g ∈ H, g 1 0 = 0 ∧ g 0 0 = a := by
  simp [multipliers]

theorem mult_nonzero {a : k} (ha : a ∈ multipliers H) : a ≠ 0 := by
  obtain ⟨g,_,hc,rfl⟩ := mem_mult.mp ha
  exact left_ne_zero_of_mul_eq_one (upper_triangular hc)

theorem mult_neg (hm : -1 ∈ H) {a : k} (ha : a ∈ multipliers H) :
    -a ∈ multipliers H := by
  obtain ⟨g,hg,hc,rfl⟩ := mem_mult.mp ha
  have hh : -g ∈ H := by simpa using H.mul_mem hm hg
  exact mem_mult.mpr ⟨-g,hh,by simp [hc],rfl⟩

theorem mult_sq (hu : upper 1 ∈ H) {a : k} (ha : a ∈ multipliers H) :
    a^2 ∈ params H := by
  obtain ⟨g,hg,hc,rfl⟩ := mem_mult.mp ha
  rw [mem_params,← upper_conj hc]
  exact H.mul_mem (H.mul_mem hg hu) (H.inv_mem hg)

def squares (H : Subgroup SL(2,k)) : Finset k := (multipliers H).image (· ^ 2)

theorem mult_count (hm : -1 ∈ H) :
    #(multipliers H) = 2 * #(squares H) := by
  have hf : ∀ b ∈ squares H, #{a ∈ multipliers H | a ^ 2 = b} = 2 := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have hn := mult_nonzero ha
    have hd : a ≠ -a := by
      intro e
      have hz : (2:k) * a = 0 := by linear_combination e
      exact mul_ne_zero (NeZero.ne _) hn hz
    refine Eq.trans ?_ (card_pair hd)
    congr 1
    ext c
    simp only [mem_filter,mem_insert,mem_singleton,sq_eq_sq_iff_eq_or_eq_neg]
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨by rcases h with rfl|rfl; exact ha; exact mult_neg hm ha,h⟩⟩
  have he := card_eq_sum_card_image (fun a : k ↦ a ^ 2) (multipliers H)
  refine he.trans ?_
  refine (sum_congr rfl hf).trans ?_
  rw [sum_const,smul_eq_mul,mul_comm]

theorem mult_bound (hm : -1 ∈ H) (hu : upper 1 ∈ H) :
    2 ≤ #(multipliers H) ∧ #(multipliers H) + 2 ≤ 2 * Fintype.card (params H) ∧
    2 ∣ #(multipliers H) := by
  have hi : (1:k) ∈ multipliers H :=
    mem_mult.mpr ⟨1,H.one_mem,by simp [Matrix.one_apply],by simp⟩
  have h₁ : 0 < #(squares H) := card_pos.mpr ⟨_,mem_image_of_mem _ hi⟩
  let P : Finset k := {a : k | a ∈ params H}
  have hz : (0:k) ∈ P := by simp [P, H.one_mem]
  have h₂ : squares H ⊆ P.erase 0 := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact mem_erase.mpr ⟨pow_ne_zero _ (mult_nonzero ha),mem_filter.mpr ⟨mem_univ _,mult_sq hu ha⟩⟩
  have h₃ := card_le_card h₂
  have h₄ := card_erase_add_one hz
  have h₅ : Fintype.card (params H) = #P := Fintype.card_subtype (· ∈ params H)
  rw [mult_count hm]
  omega

theorem params_low (hu : upper 1 ∈ H) : 3 ≤ Fintype.card (params H) := by
  let P : Finset k := {a : k | a ∈ params H}
  have h₁ : (1:k) ∈ params H := hu
  have hp : ({-1,0,1}:Finset k) ⊆ P := by
    intro a ha
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact (params H).neg_mem h₁
    · exact (params H).zero_mem
    · exact h₁
  have h₅ : Fintype.card (params H) = #P := Fintype.card_subtype (· ∈ params H)
  rw [h₅]
  refine le_trans ?_ (card_le_card hp)
  rw [card_insert_of_not_mem (by simp [neg_one_distinct k]),card_pair zero_ne_one]

end RankTwo

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedERoots
section


/-! # Fixed lines of a two-dimensional determinant-one operator -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
open scoped MatrixGroups
variable {k : Type u} [Field k] {E : Type v} [Field E] [Algebra k E]

namespace Point
local notation "ι" => algebraMap k E

theorem fixed_affine {g : SL(2,k)} (h : g 1 0 = 0) (x : E) :
    g • aff x = aff x ↔ x * ι (g 1 1 - g 0 0) = ι (g 0 1) := by
  rw [aff_fixed,h,map_zero,map_sub]
  constructor <;> intro he <;> linear_combination he

theorem silent_coeff (g : SL(2,k)) :
    silent (Point E) g ↔ g 1 0 = 0 ∧ g 0 1 = 0 ∧ g 1 1 = g 0 0 := by
  constructor
  · intro hs
    have h := (inf_fixed (E:=E) g).mp (hs _)
    have h₁ := (fixed_affine h (0:E)).mp (hs _)
    have h₂ := (fixed_affine h (1:E)).mp (hs _)
    rw [zero_mul,eq_comm,map_eq_zero] at h₁
    rw [one_mul,h₁,map_zero,map_eq_zero,sub_eq_zero] at h₂
    exact ⟨h,h₁,h₂⟩
  · rintro ⟨h,h₁,h₂⟩ (_|x)
    · exact (inf_fixed g).mpr h
    · simp [fixed_affine h,h₁,h₂]

theorem silent_iff (g : SL(2,k)) :
    silent (Point E) g ↔ g = 1 ∨ g = -1 := by
  rw [silent_coeff]
  constructor
  · rintro ⟨hc,hb,hd⟩
    have ht := det g
    rw [hd,hc,mul_zero,sub_zero,mul_self_eq_one_iff] at ht
    rcases ht with ha|ha
    · left
      apply Matrix.SpecialLinearGroup.ext
      simp [Fin.forall_fin_two,Matrix.one_apply,hb,hc,hd,ha]
    · right
      apply Matrix.SpecialLinearGroup.ext
      simp [Fin.forall_fin_two,Matrix.one_apply,hb,hc,hd,ha]
  · rintro (rfl|rfl) <;> simp [Matrix.one_apply]

theorem root_linear {g : SL(2,k)} (hc : g 1 0 = 0) (hd : g 1 1 ≠ g 0 0) :
    ∃ y : Point E, ∀ z : Point E, g • z = z ↔ z = inf ∨ z = y := by
  have ne : ι (g 1 1 - g 0 0) ≠ 0 := (map_ne_zero (algebraMap k E)).mpr (sub_ne_zero.mpr hd)
  refine ⟨aff (ι (g 0 1) / ι (g 1 1 - g 0 0)),?_⟩
  rintro (_|x)
  · simp [hc]
  · simp only [fixed_affine hc,reduceCtorEq,false_or,aff.injEq,eq_div_iff ne]

theorem single_inf {g : SL(2,k)} (hs : ¬silent (Point E) g) :
    single g (inf : Point E) ↔ g 1 0 = 0 ∧ g 1 1 = g 0 0 := by
  constructor
  · intro ht
    have hc := (inf_fixed (E:=E) g).mp ht.1
    refine ⟨hc,?_⟩
    by_contra hd
    have h := (fixed_affine hc (ι (g 0 1) / ι (g 1 1 - g 0 0))).mpr
      (div_mul_cancel₀ _ ((map_ne_zero _).mpr (sub_ne_zero.mpr hd)))
    exact Point.noConfusion (ht.2 _ h)
  · rintro ⟨hc,hd⟩
    refine ⟨(inf_fixed g).mpr hc,?_⟩
    rintro (_|x) hx
    · rfl
    · rw [fixed_affine hc,hd,sub_self,map_zero,mul_zero,eq_comm,map_eq_zero] at hx
      exact (hs ((silent_coeff _).mpr ⟨hc,hx,hd⟩)).elim

theorem root_quadratic [NeZero (2:E)] [IsAlgClosed E] {g : SL(2,k)}
    (hc : g 1 0 ≠ 0) :
    ∃ x y : Point E, ∀ z : Point E, g • z = z ↔ z = x ∨ z = y := by
  let a := ι (g 1 0)
  let b := ι (g 1 1)-ι (g 0 0)
  let c := -ι (g 0 1)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim a b c) (n:=2) (by decide)
  rw [sq] at hs
  have h := quadratic_eq_zero_iff (show a ≠ 0 from (map_ne_zero _).mpr hc) hs.symm
  refine ⟨aff ((-b+s)/(2*a)),aff ((-b-s)/(2*a)),?_⟩
  rintro (_|x)
  · simp [hc]
  · rw [aff_fixed]
    simpa only [reduceCtorEq,false_or,aff.injEq] using h x

theorem projective_binary [Fintype k] [NeZero (2:k)] [NeZero (2:E)] [IsAlgClosed E]
    {H : Subgroup SL(2,k)} (hm : -1 ∈ H) : Binary H (Point E) where
  kernel := by
    let z : H := ⟨-1,hm⟩
    have hd : z ≠ 1 := by
      intro he
      have hh := congrArg (fun g : H ↦ g.val 0 0) he
      exact neg_one_distinct k (by simpa [z] using hh)
    refine Eq.trans ?_ (card_pair hd)
    congr 1
    ext g
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    change silent (Point E) g.val ↔ _
    rw [silent_iff,or_comm]
    change (g.val = z.val ∨ g.val = (1:H).val) ↔ _
    exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm
  split := by
    intro g hs
    change ¬silent (Point E) g.val at hs
    have hw : ∃ x y : Point E, ∀ z : Point E, g • z = z ↔ z = x ∨ z = y := by
      by_cases hc : g.val 1 0 = 0
      · by_cases hd : g.val 1 1 = g.val 0 0
        · have ht := (single_inf hs).mpr ⟨hc,hd⟩
          exact ⟨inf,inf,fun z ↦ ⟨fun h ↦ .inl (ht.2 z h),
            by rintro (rfl|rfl) <;> exact ht.1⟩⟩
        · exact ⟨inf,root_linear hc hd⟩
      · exact root_quadratic hc
    obtain ⟨x,y,he⟩ := hw
    by_cases h : x = y
    · subst y
      simp only [or_self] at he
      exact .inl ⟨x,(he x).mpr rfl,fun z ↦ (he z).mp⟩
    · exact .inr ⟨x,y,h,he⟩

end Point

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedECosets
section


/-! # Translation orbits in the finite chart of the projective line -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
open scoped MatrixGroups
variable {k : Type u} [Field k] {E : Type v} [Field E] [Algebra k E]

namespace RankTwo
open Point
variable {H : Subgroup SL(2,k)}

variable [Fintype k] [NeZero (2:k)]

def affineSet (H : Subgroup SL(2,k)) (E : Type v) [Field E] [Algebra k E] :=
  (track H (inf : Point E)).erase inf

def coord : Point E → E
  | Point.inf => 0
  | aff x => x

theorem trans_orbit {x : E} (hx : aff x ∈ orbit H (inf : Point E)) {t : k}
    (ht : t ∈ params H) : aff (x + algebraMap k E t) ∈ orbit H (inf : Point E) := by
  rw [← upper_act,← orbit_eq_iff.mpr hx]
  exact mem_orbit _ (⟨upper t,ht⟩ : H)

theorem aff_mem (x : E) : aff x ∈ affineSet H E ↔ aff x ∈ orbit H inf := by
  simp [affineSet]

theorem aff_card : #(affineSet H E) + 1 = #(track H (inf : Point E)) :=
  card_erase_add_one (mem_track.mpr (mem_orbit_self _))

theorem coset_size {s : k} (hs : s ≠ 0) (hl : lower s ∈ H) :
    ∃ a : ℕ, 1 ≤ a ∧ #(track H (inf : Point E)) = 1 + a * Fintype.card (params H) := by
  let P := (params H).map (algebraMap k E).toAddMonoidHom
  let f : Point E → E ⧸ P := fun x ↦ QuotientAddGroup.mk (coord x)
  let S := affineSet H E
  have hr : ∀ x ∈ S, ∃ t : E, x = aff t := by
    rintro (_|x) hx
    · exact ((mem_erase.mp hx).1 rfl).elim
    · exact ⟨x,rfl⟩
  have hf : ∀ b ∈ S.image f, #{x ∈ S | f x = b} = Fintype.card (params H) := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨x,rfl⟩ := hr x hx
    rw [← card_univ]
    symm
    refine card_bij (fun t _ ↦ aff (x + algebraMap k E t.val)) ?_ ?_ ?_
    · intro t _
      refine mem_filter.mpr ⟨(aff_mem _).mpr (trans_orbit ((aff_mem _).mp hx) t.property),?_⟩
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      simp only [coord,add_sub_cancel_left]
      exact AddSubgroup.mem_map.mpr ⟨t.val,t.property,rfl⟩
    · intro t _ y _ h
      exact Subtype.ext ((algebraMap k E).injective (add_left_cancel (aff.inj h)))
    · intro y hy
      obtain ⟨hy,hf⟩ := mem_filter.mp hy
      obtain ⟨y,rfl⟩ := hr y hy
      obtain ⟨t,ht,he⟩ := AddSubgroup.mem_map.mp (QuotientAddGroup.eq_iff_sub_mem.mp hf)
      change algebraMap k E t = y - x at he
      exact ⟨⟨t,ht⟩,mem_univ _,by simp [he]⟩
  have hS : aff (algebraMap k E s⁻¹) ∈ S := by
    rw [← lower_act hs]
    exact mem_erase.mpr ⟨by simp [Point.inf_fixed,lower,hs],
      mem_track.mpr (mem_orbit _ (⟨lower s,hl⟩ : H))⟩
  refine ⟨#(S.image f),card_pos.mpr ⟨_,mem_image_of_mem _ hS⟩,?_⟩
  rw [← aff_card,add_comm]
  congr 1
  exact (card_eq_sum_card_image f S).trans ((sum_congr rfl hf).trans (by
    rw [sum_const,smul_eq_mul]))

end RankTwo

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEStab
section



/-! # The order and the unipotents of the affine stabilizer -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
open scoped MatrixGroups
variable {k : Type u} [Field k] {E : Type v} [Field E] [Algebra k E]

namespace RankTwo
open Point
variable {H : Subgroup SL(2,k)}

variable [Fintype k] [NeZero (2:k)]

def piece (H : Subgroup SL(2,k)) (D : Finset k) : Finset H :=
  {g : H | g.val 1 0 = 0 ∧ g.val 0 0 ∈ D}

@[simp] theorem mem_piece {g : H} {D : Finset k} : g ∈ piece H D ↔
    g.val 1 0 = 0 ∧ g.val 0 0 ∈ D := by simp [piece]

theorem piece_size {D : Finset k} (hd : D ⊆ multipliers H) :
    #(piece H D) = Fintype.card (params H) * #D := by
  let f : H → k := fun g ↦ g.val 0 0
  have hr : (piece H D).toSet.MapsTo f D := fun _ h ↦ (mem_piece.mp h).2
  have hf : ∀ b ∈ D, #{g ∈ piece H D | f g = b} = Fintype.card (params H) := by
    intro b hb
    obtain ⟨g,hg,hc,rfl⟩ := mem_mult.mp (hd hb)
    let t : params H → H := fun x ↦ ⟨upper x.val * g,H.mul_mem x.property hg⟩
    rw [← card_univ]
    symm
    refine card_bij (fun x _ ↦ t x) ?_ ?_ ?_
    · intro x _
      simp [mem_filter,mem_piece,t,f,entry_mul,upper,hc,hb]
    · intro x _ y _ h
      exact Subtype.ext (upper_inj (mul_right_cancel (congrArg Subtype.val h)))
    · intro y hy
      obtain ⟨hp,hf⟩ := mem_filter.mp hy
      obtain ⟨a,ha⟩ := upper_coset hc (mem_piece.mp hp).1 hf.symm
      have hw : a ∈ params H := by
        rw [mem_params,← ha]
        exact H.mul_mem y.property (H.inv_mem hg)
      exact ⟨⟨a,hw⟩,mem_univ _,Subtype.ext (by
        change upper a * g = y.val
        rw [← ha,inv_mul_cancel_right])⟩
  refine (card_eq_sum_card_fiberwise hr).trans ((sum_congr rfl hf).trans ?_)
  rw [sum_const,smul_eq_mul,mul_comm]

theorem fixed_count :
    #(fixes H (inf : Point E)) = Fintype.card (params H) * #(multipliers H) := by
  have he : fixes H (inf : Point E) = piece H (multipliers H) := by
    ext g
    rw [mem_fixes,Subgroup.smul_def,Point.inf_fixed,mem_piece]
    exact ⟨fun h ↦ ⟨h,mem_mult.mpr ⟨_,g.property,h,rfl⟩⟩,And.left⟩
  rw [he,piece_size (Subset.refl _)]

theorem diagonal_equal {g : SL(2,k)} (hc : g 1 0 = 0) :
    g 1 1 = g 0 0 ↔ g 0 0 = 1 ∨ g 0 0 = -1 := by
  have ht := upper_triangular hc
  rw [← mul_self_eq_one_iff]
  constructor
  · intro he
    rwa [he] at ht
  · exact fun he ↦ mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ht) (ht.trans he.symm)

theorem axes_count (hm : -1 ∈ H) (h : Binary H (Point E)) :
    #(axes H (inf : Point E)) = 2 * Fintype.card (params H) - 2 := by
  let D : Finset k := {1,-1}
  let Z : Finset H := {g : H | silent (Point E) g}
  have hD : D ⊆ multipliers H := by
    intro a ha
    simp only [D,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact mem_mult.mpr ⟨1,H.one_mem,by simp [Matrix.one_apply],by simp⟩
    · exact mem_mult.mpr ⟨-1,hm,by simp [Matrix.one_apply],by simp⟩
  have hz : Z ⊆ piece H D := by
    intro g hg
    have hs : silent (Point E) g.val := (mem_filter.mp hg).2
    obtain ⟨hc,_,hd⟩ := (silent_coeff _).mp hs
    exact mem_piece.mpr ⟨hc,by simpa [D] using (diagonal_equal hc).mp hd⟩
  have he : axes H (inf : Point E) = piece H D \ Z := by
    ext g
    rw [mem_axes,mem_sdiff,mem_piece]
    have hh : g ∈ Z ↔ silent (Point E) g.val := by
      rw [show Z = _ from rfl,mem_filter, and_iff_right (mem_univ g)]
      rfl
    rw [hh,and_comm (a:=_ ∧ _)]
    change (¬silent (Point E) g.val ∧ single g.val (inf : Point E)) ↔ _
    apply and_congr_right
    intro hs
    rw [single_inf hs]
    apply and_congr_right
    intro hc
    simp [D,diagonal_equal hc]
  have hsum := card_sdiff_add_card_eq_card hz
  have hD' : #D = 2 := card_pair (neg_one_distinct k).symm
  have hZ : #Z = 2 := h.kernel
  rw [← he,hZ,piece_size hD,hD',mul_comm] at hsum
  omega

end RankTwo

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEBinary
section



/-! # The projective alternatives for two opposite unipotents -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
open scoped MatrixGroups
variable {k : Type u} [Field k] {E : Type v} [Field E] [Algebra k E]

namespace RankTwo
open Point
variable {H : Subgroup SL(2,k)}

variable [Fintype k] [NeZero (2:k)]

theorem affine_count (h : Binary H (Point E))
    (hm : -1 ∈ H) (hu : upper 1 ∈ H) {s : k} (hs : s ≠ 0) (hl : lower s ∈ H) :
    AffineCount H (inf : Point E) (Fintype.card (params H)) where
  low := params_low hu
  wild := axes_count hm h
  cosets := coset_size hs hl
  stabilizer := by
    obtain ⟨ha,hb,hc⟩ := mult_bound hm hu
    exact ⟨#(multipliers H),ha,hb,hc,fixed_count⟩

def chart (H : Subgroup SL(2,k)) (E : Type v) [Field E] [Algebra k E] : Prop :=
  ∀ a : k, aff (algebraMap k E a) ∈ orbit H inf ↔ a ∈ params H

theorem chart_of_size (h : Binary H (Point E)) (t : AffineCount H (inf : Point E)
    (Fintype.card (params H))) {s : k} (hs : s ≠ 0) (hl : lower s ∈ H)
    (hw : #(track H (inf : Point E)) = Fintype.card (params H) + 1) : chart H E := by
  have hz : aff (0:E) ∈ orbit H inf := by
    by_contra hn
    have hc := h.outside _ t.nonempty hn
    have hp : 0 < #(axes H (aff (0:E))) := card_pos.mpr
      ⟨⟨lower s,hl⟩,mem_axes.mpr (lower_single hs)⟩
    omega
  let f : params H → Point E := fun x ↦ aff (algebraMap k E x.val)
  have hf : Function.Injective f := fun x y he ↦
    Subtype.ext ((algebraMap k E).injective (aff.inj he))
  have hr : univ.image f ⊆ affineSet H E := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact (aff_mem _).mpr (by simpa [f] using trans_orbit hz x.property)
  have he : univ.image f = affineSet H E := by
    refine eq_of_subset_of_card_le hr ?_
    rw [card_image_of_injective _ hf,card_univ]
    have hh := aff_card (H:=H) (E:=E)
    omega
  intro a
  rw [← aff_mem,← he]
  constructor
  · intro ha
    obtain ⟨x,_,hx⟩ := mem_image.mp ha
    rw [← (algebraMap k E).injective (aff.inj hx)]
    exact x.property
  · intro ha
    exact mem_image.mpr ⟨⟨a,ha⟩,mem_univ _,rfl⟩

theorem dichotomy (hm : -1 ∈ H) (hu : upper 1 ∈ H) {s : k} (hs : s ≠ 0)
    (hl : lower s ∈ H) : chart H (AlgebraicClosure k) ∨
    (Fintype.card (params H) = 3 ∧ ∀ g ∈ H, g ^ 12 = 1 ∨ g ^ 10 = 1) := by
  let E := AlgebraicClosure k
  letI : NeZero (2:E) := ⟨by simpa only [map_ofNat] using
    ((map_ne_zero (algebraMap k E)).mpr (NeZero.ne (2:k)))⟩
  have h : Binary H (Point E) := projective_binary hm
  have t := affine_count h hm hu hs hl
  rcases h.alternatives t with hw|⟨hq,hg⟩
  · exact .inl (chart_of_size h t hs hl hw)
  · refine .inr ⟨hq,fun g h₁ ↦ ?_⟩
    rcases hg ⟨g,h₁⟩ with ha|ha
    · exact .inl (congrArg Subtype.val ha)
    · exact .inr (congrArg Subtype.val ha)

end RankTwo

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedESubfield
section



/-! # Odd finite additive subgroups closed under squares -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open MulAction
open scoped MatrixGroups
variable {k : Type u} [Field k] {E : Type v} [Field E] [Algebra k E]

variable [Finite k] [NeZero (2:k)] (A : AddSubgroup k)

theorem cancel_two_mem {x : k} (h : x+x ∈ A) : x ∈ A := by
  let f : A → A := fun y ↦ ⟨y.val+y.val,A.add_mem y.property y.property⟩
  have hi : Function.Injective f := by
    intro y z e
    apply Subtype.ext
    have hh : y.val + y.val = z.val + z.val := congrArg Subtype.val e
    rw [← two_mul,← two_mul] at hh
    exact mul_left_cancel₀ (NeZero.ne _) hh
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective hi ⟨x+x,h⟩
  have hh : y.val + y.val = x+x := congrArg Subtype.val hy
  rw [← two_mul,← two_mul] at hh
  rw [← mul_left_cancel₀ (NeZero.ne _) hh]
  exact y.property

theorem polarized (h : ∀ x ∈ A, x ^ 2 ∈ A) {x y : k} (hx : x ∈ A) (hy : y ∈ A) :
    x * y ∈ A := by
  apply cancel_two_mem
  rw [show x*y+x*y = (x+y)^2-x^2-y^2 by ring]
  exact A.sub_mem (A.sub_mem (h _ (A.add_mem hx hy)) (h _ hx)) (h _ hy)

theorem cancel_mem (h : ∀ x ∈ A, x ^ 2 ∈ A) (hu : 1 ∈ A)
    {x : k} (hx : x ∈ A) : x⁻¹ ∈ A := by
  by_cases he : x = 0
  · rw [he,inv_zero]; exact A.zero_mem
  let f : A → A := fun y ↦ ⟨x*y.val,polarized A h hx y.property⟩
  have hi : Function.Injective f := by
    intro y z e
    exact Subtype.ext (mul_left_cancel₀ he (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective hi ⟨1,hu⟩
  have hh : x * y.val = 1 := congrArg Subtype.val hy
  rw [← eq_inv_of_mul_eq_one_right hh]
  exact y.property

def fieldOfSquares (hu : 1 ∈ A) (h : ∀ x ∈ A, x ^ 2 ∈ A) : Subfield k where
  carrier := A
  zero_mem' := A.zero_mem
  one_mem' := hu
  neg_mem' := A.neg_mem
  add_mem' := A.add_mem
  mul_mem' := polarized A h
  inv_mem' := fun _ hx ↦ cancel_mem A h hu hx

@[simp] theorem mem_fieldOfSquares (hu : 1 ∈ A) (h : ∀ x ∈ A, x ^ 2 ∈ A) (x : k) :
    x ∈ fieldOfSquares A hu h ↔ x ∈ A := Iff.rfl

end BUFM.PositiveBG.RealCohomology.Transvection
end

end
