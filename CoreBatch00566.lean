import CoreBatch00563
import CoreBatch00299
import BUFM.LocalHecke
import BUFM.FormalSeparation
import CoreBatch00348
import CoreBatch00330
import BUFM.UnipotentBranches
import CoreBatch00344
import BUFM.BasedProduct
import CoreBatch00127
import CoreBatch00243
import BUFM.DvrOrder
import BUFM.CardClasses
import BUFM.JacobianBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs


-- Positive.PolynomialsOnEverySuccessiveSubquotient
section



/-! # Characteristic polynomials are unchanged on the successive graded representation -/

noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u
set_option maxHeartbeats 2400000
variable {F G : Type u} [Field F] [Group G]
    {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module F X] [Module F Y] [Module F Z]
    [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F Z]
variable {A B C : Object G F}

theorem Sequence.charpoly (T : Sequence A B C) (g : G) :
    (B.act g).charpoly = (A.act g).charpoly * (C.act g).charpoly :=
  charpoly_exact T.incl T.quot T.inj T.exact T.onto _ _ _ (T.sub g) (T.lift g)

theorem Iso.charpoly (e : Iso A B) (g : G) :
    (A.act g).charpoly = (B.act g).charpoly := by
  have h : e.e.conj (A.act g) = B.act g := by
    ext x
    rw [LinearEquiv.conj_apply_apply,e.comm,e.e.apply_symm_apply]
  rw [← h,LinearEquiv.charpoly_conj]

theorem Graded.charpoly (h : Graded A B) (g : G) :
    (A.act g).charpoly = (B.act g).charpoly := by
  induction h with
  | iso e => exact e.charpoly g
  | step T S _ _ _ ha hb => rw [T.charpoly,S.charpoly,ha,hb]

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.AnIntegralOperatorIdentityFromItsPolynomialValues
section


/-! # Faithful coefficient comparison over a possibly nonreduced algebra -/

noncomputable section
namespace BUFM.Patch
open Matrix Jacquet TameGeometry Polynomial
universe u v w
variable {ι G B K E : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    [CommRing B] [Field K] {q : E → B →+* K} {r : E → G →* Matrix ι ι K} {c : G → ℕ → B}
    {O V : Type u} [CommRing O] [CommRing V] {m : O →+* B} {l : O →+* V}
    {g : G} {y : ι → O}

variable {Λ J : Type u} [CommRing Λ] [Fintype J] [DecidableEq J]
    {U D : ι → Matrix J J Λ} {j : B →+* Matrix J J Λ}
    {w : E → Λ →+* K} {Y : E → Type u} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {P : ∀ i, Matrix (Y i) J K} {f t : G}


set_option maxHeartbeats 2700000
/-- The lattice separates the coefficients of a polynomial in the
operators. The scalar field may be infinite even when the integral
coefficient algebra has zero divisors. -/
theorem Lattice.coefficients [Infinite K] (H : Lattice j q w P)
    (E₀ : EigenValues q r c) (g : G) (A : Matrix J J Λ[X])
    (h : ∀ e (z : K), Link (P e) ((eval₂RingHom (w e) z).mapMatrix A)
      (eval z (r e g).charpoly • (1 : Matrix (Y e) (Y e) K))) (n : ℕ) :
    j (c g n) = A.map (fun p ↦ p.coeff n) := by
  apply H.faithful
  intro e
  have hs := H.scalar e (c g n)
  unfold Link at hs
  rw [hs,E₀.coeff e g n,Matrix.smul_mul,Matrix.one_mul]
  ext i k
  have hp : (r e g).charpoly * C (P e i k) =
      ∑ l, C (P e i l) * (A l k).map (w e) := by
    apply Polynomial.funext
    intro z
    have ha := h e z
    unfold Link at ha
    rw [Matrix.smul_mul,Matrix.one_mul] at ha
    have he := Matrix.ext_iff.mpr ha.symm i k
    simp only [eval_mul,eval_C,eval_finset_sum,eval_map]
    exact he
  have he := congrArg (fun p : K[X] ↦ p.coeff n) hp
  simp only [coeff_mul_C,finset_sum_coeff,coeff_C_mul,coeff_map] at he
  exact he

end BUFM.Patch

end
end


-- Positive.TheMixedPolynomialOnTheIntegralLatticeForAllIntegerExponents
section



/-! # The full mixed polynomial on the original integral lattice -/

noncomputable section
namespace BUFM.Patch
open Matrix Jacquet TameGeometry Polynomial
universe u v w
variable {ι G B K E : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    [CommRing B] [Field K] {q : E → B →+* K} {r : E → G →* Matrix ι ι K} {c : G → ℕ → B}
    {O V : Type u} [CommRing O] [CommRing V] {m : O →+* B} {l : O →+* V}
    {g : G} {y : ι → O}

variable {Λ J : Type u} [CommRing Λ] [Fintype J] [DecidableEq J]
    {U D : ι → Matrix J J Λ} {j : B →+* Matrix J J Λ}
    {w : E → Λ →+* K} {Y : E → Type u} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {P : ∀ i, Matrix (Y i) J K} {f t : G}


set_option maxHeartbeats 2700000
/-- Every characteristic polynomial coefficient of the mixed word
on the integral lattice, with both exponents allowed to be negative.
The product has a fixed order in the operator ring. -/
theorem Lattice.integer_polynomial [Infinite K] (H : Lattice j q w P)
    (E₀ : EigenValues q r c) (hl : ∀ e, LocalPiece (w e) (P e) U D (r e) f t)
    (a b : ℤ) (n : ℕ) :
    j (c (f^a*t^b) n) =
      ((Finset.univ.toList.map fun i ↦ (X : Λ[X]) • (1 : Matrix J J Λ[X]) -
        C.mapMatrix (ipow (D i) b * ipow (U i) a)).prod).map (fun p ↦ p.coeff n) := by
  obtain ⟨hu,hd⟩ := H.integral_units E₀ hl
  apply H.coefficients E₀
  intro e z
  obtain ⟨A,B,x,d,hA,hB,hm,hw⟩ := hl e
  obtain ⟨hX,hY⟩ := local_units hm hw
  rw [← local_product hm hw,map_list_prod,List.map_map]
  apply Link.prod
  intro i
  dsimp only [Function.comp_apply]
  rw [linear_factor_at,_root_.map_mul,integer_power_change _ _ (hd i),
    integer_power_change _ _ (hu i)]
  exact (Link.const z).sub (((hB i).integer ((hd i).map _) (hY i) b).mul
    ((hA i).integer ((hu i).map _) (hX i) a))

end BUFM.Patch

end


noncomputable section
namespace BUFM.Patch
open Matrix Jacquet TameGeometry Polynomial
universe u v w
variable {ι G B K E : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    [CommRing B] [Field K] {q : E → B →+* K} {r : E → G →* Matrix ι ι K} {c : G → ℕ → B}
    {O V : Type u} [CommRing O] [CommRing V] {m : O →+* B} {l : O →+* V}
    {g : G} {y : ι → O}

variable {Λ J : Type u} [CommRing Λ] [Fintype J] [DecidableEq J]
    {U D : ι → Matrix J J Λ} {j : B →+* Matrix J J Λ}
    {w : E → Λ →+* K} {Y : E → Type u} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {P : ∀ i, Matrix (Y i) J K} {f t : G}


set_option maxHeartbeats 2700000
theorem ipow_right {A B : Matrix J J Λ} (h : Commute A B)
    (hb : IsUnit B) (m : ℤ) : Commute A (ipow B m) := by
  cases m with
  | ofNat n => exact h.pow_right _
  | negSucc n =>
    have hinv : Commute A B⁻¹ := by
      apply hb.mul_left_cancel
      change B * (A * B⁻¹) = B * (B⁻¹ * A)
      rw [← Matrix.mul_assoc,← h.eq,Matrix.mul_assoc,← Matrix.mul_assoc B B⁻¹ A,
        Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hb),
        Matrix.mul_one,Matrix.one_mul]
    exact hinv.pow_right _

theorem Lattice.mixed_polynomial [Infinite K] (H : Lattice j q w P)
    (E₀ : EigenValues q r c) (hl : ∀ e, LocalPiece (w e) (P e) U D (r e) f t)
    (comm : ∀ i, Commute (U i) (D i)) (a b : ℤ) (n : ℕ) :
    j (c (f^a*t^b) n) =
      ((Finset.univ.toList.map fun i ↦ (X : Λ[X]) • (1 : Matrix J J Λ[X]) -
        C.mapMatrix (ipow (U i) a * ipow (D i) b)).prod).map (fun p ↦ p.coeff n) := by
  obtain ⟨hu,hd⟩ := H.integral_units E₀ hl
  have he (i) : ipow (D i) b * ipow (U i) a = ipow (U i) a * ipow (D i) b :=
    (ipow_right (ipow_right (comm i) (hd i) b).symm (hu i) a).eq
  simpa only [he] using H.integer_polynomial E₀ hl a b n

end BUFM.Patch

end
end


-- Positive.ExtensionAndContractionAtTheVertexOfTheCone
section


/-! # Extension and contraction on completed components through a common point -/

noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix IsLocalRing Geometry Curves
universe u
set_option maxHeartbeats 1500000
variable {A R : Type u} [CommRing A] [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : Ideal R} {a : A}
    {n p q h : ℕ}
/-- Every component on the special fibre passes through the centre, and
each one stays integral in the completion. Hence extension and contraction
give mutually inverse maps on minimal primes. -/
theorem all_branches [IsLocalRing R] {f : A →+* R} {V : Ideal A}
    (hf : Flat f) (hs : NoSplit f V)
    (hm : ∀ W ∈ V.minimalPrimes, W ≤ (maximalIdeal R).comap f) :
    ∃ e : V.minimalPrimes ≃ (V.map f).minimalPrimes,
      (∀ w, (e w).val = w.val.map f) ∧ (∀ z, (e.symm z).val = z.val.comap f) := by
  let g : (V.map f).minimalPrimes → V.minimalPrimes :=
    fun z ↦ ⟨z.val.comap f, contract hf z.property⟩
  have he (z : (V.map f).minimalPrimes) : (g z).val.map f = z.val :=
    hs.above z.property (g z).property le_rfl
  have hi : Function.Injective g := by
    intro z w h
    exact Subtype.ext ((he z).symm.trans ((congrArg (fun x ↦ Ideal.map f (Subtype.val x)) h).trans (he w)))
  have ho : Function.Surjective g := by
    intro w
    letI := f.toAlgebra
    haveI : Module.Flat A R := hf
    haveI := w.property.1.1
    obtain ⟨D,_,hd,ho⟩ := (maximalIdeal R).exists_ideal_le_liesOver_of_le
      (p := w.val) (q := (maximalIdeal R).under A) (hm _ w.property)
    have heq : D.comap f = w.val := ho.over.symm
    have hv : V.map f ≤ D := Ideal.map_le_iff_le_comap.mpr (heq.symm ▸ w.property.1.2)
    obtain ⟨Q,hQ,hq⟩ := Ideal.exists_minimalPrimes_le hv
    have hu : Q.comap f ≤ w.val := (Ideal.comap_mono hq).trans heq.le
    exact ⟨⟨Q,hQ⟩,Subtype.ext (le_antisymm hu (w.property.2 (contract hf hQ).1 hu))⟩
  let e := Equiv.ofBijective g ⟨hi,ho⟩
  refine ⟨e.symm, fun w ↦ ?_, fun _ ↦ rfl⟩
  rw [← he, show g (e.symm w) = w from e.apply_symm_apply w]

end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.EveryJordanPartitionAfterCompletionOfTheTameMatrixScheme
section





/-! # The Jordan labelling and all incidences after completion at the trivial pair -/

noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix IsLocalRing Geometry Curves
universe u
set_option maxHeartbeats 1500000
variable {A R : Type u} [CommRing A] [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : Ideal R} {a : A}
    {n p q h : ℕ}
open Series

theorem partition_comparison [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [Nonempty ι]
    [Fact p.Prime] [CharP (ResidueField A) p]
    (CA : CommutativeAlgebra.{u}) (C : Incidence.LocalDimensions.{u})
    (ha : maximalIdeal A = Ideal.span {a}) (hi : Irreducible a)
    (hn : Fintype.card ι ≤ p ^ h) (hq : ∃ t : ℕ, q = 1 + p ^ h*t)
    (D : UnipotentInput ι a q) (U : Strata (alg ι A q)) (V : Strata (closed ι a q)) :
    ∃ e : Nat.Partition (Fintype.card ι) ≃ (closedType ι a q).minimalPrimes,
    ∃ l : Nat.Partition (Fintype.card ι) ≃ (unitType ι A q).minimalPrimes,
      (e (ones _)).val = unr ι A ⊔ Ideal.span {base ι A a} ∧
      (∀ d, Pattern (e d).val (mat MvPowerSeries.X true) d) ∧
      (∀ d, Pattern (l d).val (mat MvPowerSeries.X true) d) ∧
      (∀ b d, (l b).val ≤ (e d).val ↔ b = d) := by
  haveI := (CA.complete A (Cells ι)).2
  obtain ⟨hd,hm⟩ := match_unipotent CA C ha hn hq D
  obtain ⟨t,ht⟩ := hm.correspondence
  obtain ⟨u,hu⟩ := V.through_identity ha hi hn hq
  have hj := matrix_jets (Cells ι) ha
  have hf : Flat (incl ι A) := hj.flat hj.maximal C
  have H := all_branches hf (unipotent_no_split (ι:=ι) CA ha hn hq) (fun w hw ↦ by
    change w ≤ Ideal.comap (includePolys _ _) _
    rw [hj.center]
    exact at_identity ha hn hq hw)
  rw [extends_closed] at H
  obtain ⟨s,_,hs⟩ := H
  let e := u.trans s
  let l := e.trans t.symm
  have he (d) : (e d).val.comap (incl ι A) = (u d).val := by
    rw [← hs]
    exact congrArg Subtype.val (s.symm_apply_apply _)
  have hl (b d) : (l b).val ≤ (e d).val ↔ b = d := by
    rw [← ht]
    change t (t.symm (e b)) = e d ↔ _
    rw [t.apply_symm_apply,e.injective.eq_iff]
  have hP (d) : ((l d).val.comap (incl ι A)) ∈ (alg ι A q).minimalPrimes :=
    contract hf (by rw [extends_type]; exact (l d).property)
  let w (d) : (alg ι A q).minimalPrimes := ⟨_,hP d⟩
  have hw (d) : (w d).val ≤ (u d).val := by
    rw [← he]
    exact Ideal.comap_mono ((hl d d).mpr rfl)
  have hJ : (incl ι A).mapMatrix (raw ι A true) = mat MvPowerSeries.X true := by
    refine Matrix.ext fun i j ↦ ?_
    exact include_var (A:=A) (true,i,j)
  have hE (d) : Pattern (e d).val (mat MvPowerSeries.X true) d := by
    rw [← hJ, ← pattern_comap, he]
    exact hu d
  refine ⟨e,l,unramified_label (e _).property (hE _) (unramified_special CA ha hd),hE,?_,hl⟩
  intro d
  rw [← hJ, ← pattern_comap]
  exact U.preserve ha hi hn hq D.alg_sep u hu w hw d

end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.TheCompletedTameComponentsOverEveryCoefficientExtension
section




/-! # The two completed tame lifting rings over every coefficient extension -/

noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix IsLocalRing Geometry Curves
universe u
set_option maxHeartbeats 1500000
variable {A R : Type u} [CommRing A] [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : Ideal R} {a : A}
    {n p q h : ℕ}
theorem branch_flat [IsDomain A] [IsDiscreteValuationRing A]
    {l : A →+* R} {I : Ideal R} {d : ℕ} (H : Whole l I d)
    {W : Ideal R} (hw : W ∈ I.minimalPrimes) :
    Flat (induced l W) := by
  haveI := hw.1.1
  letI := (induced l W).toAlgebra
  exact TensorCompletion.dvr_flat.mpr (H.geometric W hw).1

end BUFM.TameGeometry.JordanLabel

end


noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix IsLocalRing Geometry Curves
universe u
set_option maxHeartbeats 1500000
variable {A R : Type u} [CommRing A] [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : Ideal R} {a : A}
    {n p q h : ℕ}
open Series

/-- The two completed lifting rings at any extension of the coefficient ring.
The last equivalence gives the complete specialization relation on the left. -/
theorem at_every_extension [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [Nonempty ι]
    [Fact p.Prime] [CharP (ResidueField A) p] {α : ι → R}
    (CA : CommutativeAlgebra.{u}) (C : Incidence.LocalDimensions.{u}) (Z : Arc.NilpotentForm.{u})
    (T : OldInputs.{u} p) (H : OldType p q h α) {t : R →+* A} (ht : Function.Injective t)
    (hi : Irreducible a) (U : Strata (alg ι A q)) (V : Strata (closed ι a q)) :
    BasedTypes (base ι A) a (unitType ι A q) (splitType q (t ∘ α)) (closedType ι a q)
      (unr ι A) (Fintype.card ι ^ 2) ∧
    (∀ P ∈ (unitType ι A q).minimalPrimes, Flat (induced (base ι A) P)) ∧
    (∀ P ∈ (splitType q (t ∘ α)).minimalPrimes, Flat (induced (base ι A) P)) ∧
    ∃ e : Nat.Partition (Fintype.card ι) ≃ (closedType ι a q).minimalPrimes,
    ∃ l : Nat.Partition (Fintype.card ι) ≃ (unitType ι A q).minimalPrimes,
      (e (ones _)).val = unr ι A ⊔ Ideal.span {base ι A a} ∧
      (l (ones _)).val = unr ι A ∧
      (∀ d, Pattern (e d).val (mat MvPowerSeries.X true) d) ∧
      (∀ d, Pattern (l d).val (mat MvPowerSeries.X true) d) ∧
      (∀ b d, (l b).val ≤ (e d).val ↔ b = d) := by
  have X := H.extend ht
  have Y := based_place CA C Z T hi X
  obtain ⟨e,l,he,hE,hL,hl⟩ := partition_comparison CA C hi.maximalIdeal_eq hi H.bound
    H.tame (T hi X).1 U V
  refine ⟨Y,fun _ ↦ branch_flat Y.left,fun _ ↦ branch_flat Y.right,e,l,he,?_,hE,hL,hl⟩
  exact (Y.bijective.unique _ (e (ones _)).property).unique
    ⟨(l _).property,(hl _ _).mpr rfl⟩ ⟨Y.distinguished,he.symm ▸ le_sup_left⟩

end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.TraceAtEveryMemberOfTheDiscreteStrings
section



/-! # The trace of the direct sum and the cancellation of both parity shifts -/

noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v t w
set_option maxHeartbeats 2300000
variable {G : Type u} [Group G] {F : Type v} [Field F] {ι : Type w}
    [Fintype ι] [DecidableEq ι] {A : Type t} [Fintype A] [DecidableEq A]
    {a b : A → ℕ}
theorem trace_basis (U : GL ι F) (r : G →* Matrix ι ι F) (g : G) :
    (basis U r g).trace = (r g).trace := by
  change (U.val * r g * U.inv).trace = _
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,U.inv_val,one_mul]

theorem trace_reorder {J : Type*} [Fintype J] [DecidableEq J] (e : ι ≃ J)
    (r : G →* Matrix ι ι F) (g : G) : (reorder e r g).trace = (r g).trace :=
  Equiv.sum_comp e.symm fun i ↦ r g i i

theorem trace_orthogonal (e : ι ≃ Index a)
    (r : ∀ i, G →* Matrix (Fin (a i)) (Fin (a i)) F) (g : G) :
    (orthogonal e r g).trace = ∑ i, (r i g).trace := by
  let B := blockDiagonal' fun i ↦ r i g
  have he : (B.submatrix e e).trace = B.trace := Equiv.sum_comp e fun i ↦ B i i
  exact he.trans (Matrix.trace_blockDiagonal' _)

theorem trace_speh (m : ℕ) (ε : G →* Fˣ) (r : G →* Matrix ι ι F) (g : G) :
    (speh m ε r g).trace = ∑ j : Fin m, (ε g).val ^ j.val * (r g).trace := by
  change (blockDiagonal fun j : Fin m ↦ ((ε g)^j.val).val • r g).trace = _
  simp only [Matrix.trace_blockDiagonal, Matrix.trace_smul, Units.val_pow_eq_pow_val,smul_eq_mul]
end BUFM.Isobaric
end


noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v t w
set_option maxHeartbeats 2300000
variable {G : Type u} [Group G] {F : Type v} [Field F] {ι : Type w}
    [Fintype ι] [DecidableEq ι] {A : Type t} [Fintype A] [DecidableEq A]
    {a b : A → ℕ}
theorem trace_discrete (e : ι ≃ Index (fun i ↦ a i * b i))
    (ε : G →* Fˣ) (s : ∀ i, G →* Matrix (Fin (a i)) (Fin (a i)) F)
    (ψ : A → G →* Fˣ) (g : G) :
    (discrete ε s ψ b e g).trace = ∑ i, ∑ j : Fin (b i),
      (ε g).val ^ j.val * ((ψ i g).val * (s i g).trace) := by
  rw [discrete,trace_orthogonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trace_reorder,trace_speh]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ * ((ψ i g).val • s i g).trace = _
  rw [Matrix.trace_smul,smul_eq_mul]

theorem trace_corrected {a₀ b₀ N : ℕ} (ha : 0 < a₀) (hn : 0 < N) (w c : Fˣ)
    (j : Fin b₀) (z : F) :
    ((w^2)⁻¹ : Fˣ).val ^ j.val *
      ((correcting a₀ b₀ N w c).val * ((w^(a₀-1) * c).val * z)) =
    (w^(N-1)).val * ((stringScalar b₀ j w).val * z) := by
  rw [← Units.val_pow_eq_pow_val,← mul_assoc (correcting _ _ _ _ _).val,
    ← mul_assoc,← Units.val_mul,← Units.val_mul,recombine ha hn,Units.val_mul,mul_assoc]
end BUFM.Isobaric

end
end


-- Positive.SizesOfAllPrincipalQuotientsOfADiscreteValuationRing
section



/-! # Counting successive principal quotients of a discrete valuation ring -/
noncomputable section
namespace BUFM.KernelSize
open IsLocalRing CompactSupport
universe u
variable {D : Type u} [CommRing D] [IsDomain D]
set_option maxHeartbeats 1800000
/-- Count the successive quotients even when the factors are not
coprime. -/
theorem index_product {a : D} (ha : a ≠ 0) (b : D) :
    index (a*b) = index a * index b := by
  let I := Ideal.span ({a*b} : Set D)
  let J := Ideal.span ({a} : Set D)
  let K := Ideal.span ({b} : Set D)
  have h : I ≤ J := (Ideal.span_singleton_le_iff_mem J).mpr
    (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  let q := (Ideal.Quotient.factor h).toAddMonoidHom
  let f : D →+ (D ⧸ I) := {
    toFun := fun x ↦ Ideal.Quotient.mk I (a*x)
    map_zero' := by simp
    map_add' := by intro x y; simp [mul_add] }
  have hk : f.ker = K.toAddSubgroup := by
    ext x
    change Ideal.Quotient.mk I (a*x) = 0 ↔ x ∈ Ideal.span ({b} : Set D)
    unfold I
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,Ideal.mem_span_singleton,
      mul_dvd_mul_iff_left ha]
  have hr : f.range = q.ker := by
    ext x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    change (∃ y, f y = Ideal.Quotient.mk I x) ↔ Ideal.Quotient.factor h (Ideal.Quotient.mk I x) = 0
    rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro ⟨y,hy⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.factor_mk h,← hy]
      change Ideal.Quotient.factor h (Ideal.Quotient.mk I (a*y)) = 0
      rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · intro hx
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
      exact ⟨y,rfl⟩
  have e := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [hk,hr] at e
  exact (card_surj q (Ideal.Quotient.factor_surjective h)).trans (congrArg _ e.symm)

end BUFM.KernelSize

end

noncomputable section
namespace BUFM.KernelSize
open IsLocalRing CompactSupport
universe u
variable {D : Type u} [CommRing D] [IsDomain D]
set_option maxHeartbeats 1800000
theorem index_power {a : D} (ha : a ≠ 0) (n : ℕ) :
    index (a^n) = index a ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,index,Ideal.span_singleton_one]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  | succ n ih => rw [pow_succ',index_product ha,ih,pow_succ']

variable [IsDiscreteValuationRing D]

theorem size_of_power_quotient {π : D} (hπ : maximalIdeal D = Ideal.span {π}) (n : ℕ) :
    Nat.card (D ⧸ (maximalIdeal D)^n) = Nat.card (ResidueField D) ^ n := by
  have hn : π ≠ 0 := by
    intro h
    exact IsDiscreteValuationRing.not_a_field D
      (hπ.trans (Ideal.span_singleton_eq_bot.mpr h))
  change Nat.card (D ⧸ (maximalIdeal D)^n) = Nat.card (D ⧸ maximalIdeal D) ^ n
  rw [hπ,Ideal.span_singleton_pow]
  exact index_power hn n

end BUFM.KernelSize

end
end


-- Positive.LengthsOfModulesAndAnnihilatorsAtFiniteCoefficientLevels
section


/-! # Residue cardinality exponents of finite modules and a uniform bound -/
noncomputable section
namespace BUFM.KernelSize
open IsLocalRing CompactSupport FiniteTest Module
open scoped BUFM.FiniteTest Pointwise
universe u
variable {D : Type u} [CommRing D] [IsLocalRing D]
set_option maxHeartbeats 1600000
/-- The exponent of the residue cardinality is the sum of the
dimensions of the successive uniformizer quotients. -/
theorem length_exponent {π : D} (hπ : maximalIdeal D = Ideal.span {π}) (l : ℕ)
    (W : Type u) [AddCommGroup W] [Module D W] [Finite W]
    (hz : ∀ x : W, π ^ l • x = 0) :
    ∃ d : ℕ, Nat.card W = Nat.card (ResidueField D) ^ d := by
  induction l generalizing W with
  | zero =>
    refine ⟨0,?_⟩
    haveI : Subsingleton W := ⟨fun x y ↦ by simpa using (hz x).trans (hz y).symm⟩
    rw [pow_zero]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  | succ l ih =>
    let N : Submodule D W := maximalIdeal D • ⊤
    have hh (x : N) : π ^ l • x = 0 := by
      apply Subtype.ext
      have hx : x.val ∈ LinearMap.range (LinearMap.lsmul D W π) := by
        rw [range_scalar,← hπ]
        exact x.property
      obtain ⟨y,hy⟩ := hx
      change π ^ l • x.val = 0
      rw [← hy,LinearMap.lsmul_apply,← mul_smul,← pow_succ]
      exact hz y
    obtain ⟨d,hd⟩ := ih (↥N) hh
    haveI : Finite (Fibre D W) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
    haveI : Module.Finite (ResidueField D) (Fibre D W) := Module.Finite.of_finite
    refine ⟨finrank (ResidueField D) (Fibre D W) + d,?_⟩
    rw [pow_add,← hd,card_quot N]
    exact congrArg (fun x ↦ x * Nat.card N) (Module.natCard_eq_pow_finrank
      (K := ResidueField D) (V := Fibre D W))

end BUFM.KernelSize

end

noncomputable section
namespace BUFM.KernelSize
open IsLocalRing CompactSupport Characters
universe u
variable {D B : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Finite (ResidueField D)] [CommRing B] [Finite B]
set_option maxHeartbeats 2200000
omit [Finite (ResidueField D)] [Finite B] in
theorem size_of_level {π : D} (hπ : maximalIdeal D = Ideal.span {π})
    {l : ℕ} (q : D →+* B) (hq : Function.Surjective q)
    (hk : RingHom.ker q = maximalIdeal D ^ l) :
    Nat.card B = Nat.card (ResidueField D) ^ l := by
  have h := Nat.card_congr (RingHom.quotientKerEquivOfSurjective hq).toEquiv
  rw [← h,hk]
  exact size_of_power_quotient hπ l

omit [Finite (ResidueField D)] [Finite B] in
theorem length_at_level {π : D} (hπ : maximalIdeal D = Ideal.span {π})
    {l : ℕ} (q : D →+* B) (hk : RingHom.ker q = maximalIdeal D ^ l)
    (W : Type u) [AddCommGroup W] [Module B W] [Finite W] :
    ∃ d : ℕ, Nat.card W = Nat.card (ResidueField D) ^ d := by
  letI : Module D W := Module.compHom W q
  have hz : q (π ^ l) = 0 := by
    rw [← RingHom.mem_ker,hk,hπ,Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  apply length_exponent hπ l
  intro x
  change q (π^l) • x = 0
  rw [hz,zero_smul]

theorem size_of_annihilator {π : D} (hπ : maximalIdeal D = Ideal.span {π})
    (q : D →+* B) (hq : Function.Surjective q) (a : ℕ) :
    Nat.card (times B (q (π ^ a) ^ 4)).ker ≤ Nat.card (ResidueField D) ^ (a * 4) := by
  have hn : π ≠ 0 := by
    intro h
    exact IsDiscreteValuationRing.not_a_field D
      (hπ.trans (Ideal.span_singleton_eq_bot.mpr h))
  rw [← map_pow,← pow_mul,← size_of_power_quotient hπ,hπ,Ideal.span_singleton_pow]
  exact ann_le q hq (pow_ne_zero _ hn)

end BUFM.KernelSize

end
end


-- Positive.AnExplicitUniformConstantInTheTangentLengthEstimate
section



/-! # An explicit uniform estimate for tangent lengths at the spanning point -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "Vars" => Position ξ ι T J
local notation "SeriesRing" => MvPowerSeries Vars Λ
local notation "baseMap" => MvPowerSeries.C Vars Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Jet
namespace Presentation
variable {A : Presentation w d ν K m a} [Fintype ξ] [Fintype T] [Fintype J]
    {B : Type u} [CommRing B] [Finite B] [IsLocalRing B] [IsNoetherianRing B]
    {t : MvPowerSeries (Position ξ ι T J) Λ →+* B} {μ : Z →* Bˣ}
    {ht : ∀ i, t (induced (MvPowerSeries.C (Position ξ ι T J) Λ) ν i).val = (μ i).val}
    {b : Finset A.ideal}

open CompactSupport Characters

variable [Finite Z] {p : ℕ} [Fact p.Prime] {α : B} {loss : ℕ} {sharp : Bool}

variable [CharP (ResidueField B) p]
open KernelSize
set_option maxHeartbeats 3500000
/-- An explicit constant in the tangent length estimate at every
truncation. Neither the bound nor the number of word generators
depends on this level of the coefficient ring. -/
theorem Realization.tangent_length
    {D : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Finite (ResidueField D)] {π : D} (hπ : maximalIdeal D = Ideal.span {π})
    {l : ℕ} (q : D →+* B) (hq : Function.Surjective q)
    (hk : RingHom.ker q = maximalIdeal D ^ l)
    (c : ℕ) (R : A.Realization σ p t (q (π ^ c)) loss true)
    (hσ : Diagonal K σ) (hi : A.ideal ≤ RingHom.ker t) (hb : Full b) :
    ∃ d₀ : ℕ, Nat.card (LinearMap.ker (Series.jacobian t b).mulVecLin) =
        Nat.card (ResidueField D) ^ d₀ ∧
      l * (Fintype.card ι * Fintype.card J) ≤ d₀ + l * loss ∧
      d₀ + l * loss ≤ l * (Fintype.card ι * Fintype.card J) +
        c * 4 * (Nat.card ι ^ 2 * Nat.card ξ) := by
  obtain ⟨x,hx⟩ := length_at_level hπ q hk (LinearMap.ker (Series.jacobian t b).mulVecLin)
  obtain ⟨hl,hu⟩ := R.bounds hσ hi hb
  have hr := Nat.pow_le_pow_left (size_of_annihilator hπ q hq c)
    (Nat.card ι ^ 2 * Nat.card ξ)
  have hm := hu.trans (Nat.mul_le_mul_left _ hr)
  have hc := size_of_level hπ q hq hk
  rw [hx,hc,← pow_mul,← pow_mul,← pow_add] at hl
  rw [hx,hc,show AtPoint.excess ι true = 0 by rfl,add_zero,← pow_mul,← pow_mul,← pow_mul,
    ← pow_add,← pow_add] at hm
  exact ⟨x,hx,(Nat.pow_le_pow_iff_right Finite.one_lt_card).mp hl,
    (Nat.pow_le_pow_iff_right Finite.one_lt_card).mp hm⟩

end Presentation
end BUFM.Polar

end
end


-- BUFM.FlagTrace
section


/-! # Distinct characters and ordered annihilators

To test the necessity of any one step, omit that factor and evaluate
the product on the remaining characters. This argument uses no division
by an integer and no semisimplicity of the inertia action.
-/

noncomputable section
namespace BUFM.Flag
open Matrix Polynomial

variable {K I ι : Type*} [Field K] [Group I] {n : ℕ}
    (r : I →* Matrix (Fin n) (Fin n) K) (χ : ι → I →* K)

def difference (i : ι) (h : I) : Matrix (Fin n) (Fin n) K :=
  r h - (χ i h) • (1 : Matrix (Fin n) (Fin n) K)

def word (L : List ι) (h : ι → I) : Matrix (Fin n) (Fin n) K :=
  (L.map fun i ↦ difference r χ i (h i)).prod

def weight (L : List ι) (h : ι → I) (j : ι) : K :=
  (L.map fun i ↦ χ j (h i) - χ i (h i)).prod

theorem word_cons (i : ι) (L : List ι) (h : ι → I) :
    word r χ (i :: L) h = difference r χ i (h i) * word r χ L h := by
  simp only [word, List.map_cons, List.prod_cons]

variable [Fintype ι]

theorem trace_of_charpoly [IsAlgClosed K] (g : I)
    (hc : (r g).charpoly = ∏ i, (X - C (χ i g))) :
    trace (r g) = ∑ i, χ i g := by
  classical
  rw [Matrix.trace_eq_sum_roots_charpoly, hc]
  let s := (Finset.univ : Finset ι).val.map (fun i ↦ χ i g)
  have e : (∏ i, (X - C (χ i g))) = (s.map fun a ↦ X - C a).prod := by
    simp only [s, Multiset.map_map, Function.comp_def]
    rfl
  rw [e, Polynomial.roots_multiset_prod_X_sub_C]
  rfl

theorem word_trace (ht : ∀ g, trace (r g) = ∑ i, χ i g)
    (L : List ι) (h : ι → I) (g : I) :
    trace (r g * word r χ L h) = ∑ j, χ j g * weight χ L h j := by
  induction L generalizing g with
  | nil => simp [word, weight, ht]
  | cons i L ih =>
    rw [word_cons, ← mul_assoc, difference, mul_sub, Matrix.mul_smul, mul_one,
      ← map_mul, sub_mul, Matrix.smul_mul, trace_sub, trace_smul, ih, ih,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [weight, map_mul, List.map_cons, List.prod_cons, mul_assoc, sub_mul, mul_sub]
    rw [mul_left_comm (χ i (h i))]

theorem word_trace_one (ht : ∀ g, trace (r g) = ∑ i, χ i g)
    (L : List ι) (h : ι → I) :
    trace (word r χ L h) = ∑ j, weight χ L h j := by
  simpa only [map_one, one_mul] using word_trace r χ ht L h 1

/-- If all characters but one occur, the ordered product cannot vanish
identically. -/
theorem word_without_one (hi : Function.Injective χ)
    (ht : ∀ g, trace (r g) = ∑ i, χ i g) (i : ι) {L : List ι}
    (omit_i : i ∉ L) (others : ∀ j, j ≠ i → j ∈ L) :
    ∃ h, word r χ L h ≠ 0 := by
  classical
  have pick : ∀ j : ι, ∃ g : I, j ≠ i → χ i g ≠ χ j g := by
    intro j
    by_cases he : j = i
    · exact ⟨1,fun h ↦ (h he).elim⟩
    have hne : ¬ ∀ g, χ i g = χ j g := fun e ↦ he (hi (MonoidHom.ext e)).symm
    obtain ⟨g,hg⟩ := not_forall.mp hne
    exact ⟨g,fun _ ↦ hg⟩
  choose h hh using pick
  refine ⟨h, ?_⟩
  intro hw
  have hz := word_trace_one r χ ht L h
  rw [hw, trace_zero, Finset.sum_eq_single i] at hz
  · apply absurd hz.symm
    apply List.prod_ne_zero
    intro hm
    obtain ⟨j,hj,hz'⟩ := List.mem_map.mp hm
    exact hh j (fun he ↦ omit_i (he ▸ hj)) (sub_eq_zero.mp hz')
  · intro j _ hj
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨j,others j hj, sub_self _⟩
  · simp

end BUFM.Flag

end
end


-- BUFM.FlagFiltration
section


/-! # A filtration by successive maximal eigenspaces -/

noncomputable section
namespace BUFM.Flag
open Matrix

variable {K I ι : Type*} [Field K] [Group I] {n : ℕ}
    (r : I →* Matrix (Fin n) (Fin n) K) (χ : ι → I →* K)

abbrev Space (K : Type*) [Field K] (n : ℕ) := Submodule K (Fin n → K)

def grow (W : Space K n) (i : ι) : Space K n :=
  ⨅ h : I, W.comap (Matrix.toLin' (difference r χ i h))

theorem mem_grow (W : Space K n) (i : ι) (x : Fin n → K) :
    x ∈ grow r χ W i ↔ ∀ h, difference r χ i h *ᵥ x ∈ W := by
  simp only [grow, Submodule.mem_iInf, Submodule.mem_comap, Matrix.toLin'_apply]

theorem grow_mono {W W' : Space K n} (h : W ≤ W') (i : ι) :
    grow r χ W i ≤ grow r χ W' i := by
  intro x hx
  exact (mem_grow r χ _ i x).mpr fun g ↦ h ((mem_grow r χ _ i x).mp hx g)

def accumulate (W : Space K n) (L : List ι) : Space K n :=
  L.foldl (grow r χ) W

theorem accumulate_append (W : Space K n) (A B : List ι) :
    accumulate r χ W (A ++ B) = accumulate r χ (accumulate r χ W A) B :=
  List.foldl_append

theorem accumulate_cons (W : Space K n) (i : ι) (L : List ι) :
    accumulate r χ W (i :: L) = accumulate r χ (grow r χ W i) L := rfl

theorem word_mem (W : Space K n) (L : List ι) (h : ι → I)
    {x : Fin n → K} (hx : x ∈ accumulate r χ W L) : word r χ L h *ᵥ x ∈ W := by
  induction L generalizing W with
  | nil => simpa only [word, List.map_nil, List.prod_nil, one_mulVec] using hx
  | cons i L ih =>
    rw [accumulate_cons] at hx
    rw [word_cons, ← mulVec_mulVec]
    exact (mem_grow r χ W i _).mp (ih _ hx) (h i)

theorem word_update [DecidableEq ι] (h : ι → I) {A : List ι} {i : ι}
    (hi : i ∉ A) (a : I) : word r χ A (Function.update h i a) = word r χ A h := by
  unfold word
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [Function.update_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj))]

theorem mem_of_word_mem (W : Space K n) {L : List ι} (hn : L.Nodup)
    {x : Fin n → K} (hx : ∀ h, word r χ L h *ᵥ x ∈ W) : x ∈ accumulate r χ W L := by
  classical
  induction L generalizing W with
  | nil =>
    simpa only [word, List.map_nil, List.prod_nil, one_mulVec] using hx (fun _ ↦ 1)
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
    rw [accumulate_cons]
    apply ih _ hL
    intro h
    rw [mem_grow]
    intro a
    have h' := hx (Function.update h i a)
    rw [word_cons, word_update _ _ h hi, Function.update_self, ← mulVec_mulVec] at h'
    exact h'

theorem top_of_product {L : List ι} (hn : L.Nodup) (hz : ∀ h, word r χ L h = 0) :
    accumulate r χ ⊥ L = ⊤ := by
  apply top_unique
  intro x _
  apply mem_of_word_mem r χ _ hn
  intro h
  rw [hz, zero_mulVec]
  exact Submodule.zero_mem _

theorem product_of_top {L : List ι} (ht : accumulate r χ ⊥ L = ⊤) (h : ι → I) :
    word r χ L h = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  have hx : Pi.single i (1 : K) ∈ accumulate r χ ⊥ L := by
    rw [ht]
    exact Submodule.mem_top
  have h₀ := word_mem r χ ⊥ L h hx
  rwa [Submodule.mem_bot] at h₀

variable {G : Type*} [Group G] (R : G →* Matrix (Fin n) (Fin n) K)

def Stable (W : Space K n) : Prop := ∀ g : G, ∀ x ∈ W, R g *ᵥ x ∈ W

/-- The data supplied by a normal subgroup with invariant characters. -/
structure Restriction : Prop where
  image : ∀ h, ∃ g, r h = R g
  conjugation : ∀ (g : G) (h : I), ∃ h' : I,
    r h * R g = R g * r h' ∧ ∀ i, χ i h = χ i h'

theorem stable_grow (c : Restriction r χ R) {W : Space K n} (hw : Stable R W)
    (i : ι) : Stable R (grow r χ W i) := by
  intro g x hx
  rw [mem_grow] at hx ⊢
  intro h
  obtain ⟨h',e,hχ⟩ := c.conjugation g h
  have hd : difference r χ i h * R g = R g * difference r χ i h' := by
    rw [difference, difference, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        mul_one, one_mul, hχ, e]
  rw [mulVec_mulVec, hd, ← mulVec_mulVec]
  exact hw g _ (hx h')

theorem stable_accumulate (c : Restriction r χ R) (W : Space K n)
    (hw : Stable R W) (L : List ι) : Stable R (accumulate r χ W L) := by
  induction L generalizing W with
  | nil => exact hw
  | cons i L ih => exact ih _ (stable_grow r χ R c hw i)

theorem le_grow (c : Restriction r χ R) {W : Space K n} (hw : Stable R W)
    (i : ι) : W ≤ grow r χ W i := by
  intro x hx
  rw [mem_grow]
  intro h
  obtain ⟨g,e⟩ := c.image h
  rw [difference, e, sub_mulVec, smul_mulVec_assoc, one_mulVec]
  exact W.sub_mem (hw g x hx) (W.smul_mem _ hx)

theorem strict_step [Fintype ι] (c : Restriction r χ R)
    (hi : Function.Injective χ) (ht : ∀ g, trace (r g) = ∑ i, χ i g)
    (A : List ι) (i : ι) (B : List ι)
    (nd : (A ++ i :: B).Nodup) (all : ∀ j, j ∈ A ++ i :: B)
    (full : accumulate r χ ⊥ (A ++ i :: B) = ⊤) :
    accumulate r χ ⊥ A < grow r χ (accumulate r χ ⊥ A) i := by
  have hb : Stable R (⊥ : Space K n) := by
    intro g x hx
    rw [Submodule.mem_bot] at hx
    rw [hx, mulVec_zero]
    exact Submodule.zero_mem _
  refine lt_of_le_of_ne (le_grow r χ R c (stable_accumulate r χ R c _ hb A) i) ?_
  intro he
  rw [accumulate_append, accumulate_cons, ← he, ← accumulate_append] at full
  obtain ⟨_,hnd,hd⟩ := List.nodup_append.mp nd
  have absent : i ∉ A ++ B := by
    intro hm
    rcases List.mem_append.mp hm with h | h
    · exact hd h List.mem_cons_self
    · exact (List.nodup_cons.mp hnd).1 h
  obtain ⟨h,hz⟩ := word_without_one r χ hi ht i absent (by
    intro j hj
    simpa only [List.mem_append, List.mem_cons, hj, false_or] using all j)
  exact hz (product_of_top r χ full h)

end BUFM.Flag

end
end
