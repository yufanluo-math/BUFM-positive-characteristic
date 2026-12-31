import CJFrob
import CMLift
import Mathlib.Algebra.Polynomial.Reverse

/- Source CNProjection.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Lifting
open Matrix Patch IsLocalRing
variable {J S V R O F K E X : Type u} [Fintype J] [DecidableEq J]
  [CommRing S] [CommRing V] [Algebra S V] [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [CharZero K] {T : V →+* Matrix J J S} {t : V →+* O}
  {j : V →+* R} {e : R →+* O} {f : S →+* O} {i : O →+* K}
  {Y : E → Type u} {P : ∀ e, Matrix (Y e) J K}

open Polynomial

omit [CharZero K] [IsDomain O] in
theorem polynomial_on_rows {Z : Type u} (P : Matrix Z J K)
    {B : Matrix J J O} {t₀ : K} (hb : P * i.mapMatrix B = t₀ • P)
    (p : O[X]) : P * i.mapMatrix (aeval B p) = p.eval₂ i t₀ • P := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,eval₂_C,Algebra.algebraMap_eq_smul_one,RingHom.mapMatrix_apply,
      Matrix.map_smul' i _ _ (map_mul i),Matrix.map_one _ (map_zero _) (map_one _),Matrix.mul_smul,Matrix.mul_one]
  | add p q hp hq =>
    rw [map_add,map_add,Matrix.mul_add,hp,hq,eval₂_add,add_smul]
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc,map_mul,aeval_X,map_mul,←Matrix.mul_assoc,ih,
      Matrix.smul_mul,hb,smul_smul,eval₂_mul,eval₂_mul,eval₂_X,eval₂_mul]

omit [IsDomain O] in
theorem polynomial_on_kernel {k : Type v} [Field k] {f : O →+* k}
    {B : Matrix J J O} {x : J → k} (hx : f.mapMatrix B *ᵥ x = 0)
    (p : O[X]) : f.mapMatrix (aeval B p) *ᵥ x = f (p.coeff 0) • x := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,coeff_C_zero,Algebra.algebraMap_eq_smul_one,RingHom.mapMatrix_apply,
      Matrix.map_smul' f _ _ (map_mul f),Matrix.map_one _ (map_zero _) (map_one _),smul_mulVec_assoc,one_mulVec]
  | add p q hp hq =>
    rw [map_add,map_add,Matrix.add_mulVec,hp,hq,coeff_add,map_add,add_smul]
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc,map_mul,aeval_X,map_mul,←mulVec_mulVec,hx,mulVec_zero,
      coeff_mul_X_zero,map_zero,zero_smul]

#print axioms polynomial_on_rows
#print axioms polynomial_on_kernel

end Attach.Lifting
end BUFM.LLC
end


/- Source CNZero.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Lifting
open Matrix Patch IsLocalRing
variable {J S V R O F K E X : Type u} [Fintype J] [DecidableEq J]
  [CommRing S] [CommRing V] [Algebra S V] [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [CharZero K] {T : V →+* Matrix J J S} {t : V →+* O}
  {j : V →+* R} {e : R →+* O} {f : S →+* O} {i : O →+* K}
  {Y : E → Type u} {P : ∀ e, Matrix (Y e) J K}

open Polynomial

omit [CharZero K] [IsDomain O] in
theorem reject_cover {k : Type v} [Field k] {f : O →+* k}
    {x : J → k} (U : Finset E)
    (A : X → Matrix J J O) (b : E → X → K)
    (hp : ∀ e y, P e * i.mapMatrix (A y) = b e y • P e)
    (hb : ∀ y, f.mapMatrix (A y) *ᵥ x = 0)
    (hd : ∀ e ∈ U, ∃ (y : X) (p : O[X]), p.coeff 0 = 1 ∧ p.eval₂ i (b e y) = 0) :
    ∃ M : Matrix J J O, f.mapMatrix M *ᵥ x = x ∧ ∀ e ∈ U, P e * i.mapMatrix M = 0 := by
  induction U using Finset.induction_on with
  | empty => exact ⟨1,by rw [map_one,one_mulVec],by simp⟩
  | @insert e U he ih =>
    obtain ⟨M,hm,hM⟩ := ih (fun t ht ↦ hd t (Finset.mem_insert_of_mem ht))
    obtain ⟨y,p,hp₀,hz⟩ := hd e (Finset.mem_insert_self _ _)
    refine ⟨aeval (A y) p * M,?_,fun j hj ↦ ?_⟩
    · rw [map_mul,←mulVec_mulVec,hm,polynomial_on_kernel (hb y) p,hp₀,map_one,one_smul]
    rw [map_mul,←Matrix.mul_assoc,polynomial_on_rows (P j) (hp j y),Matrix.smul_mul]
    rcases Finset.mem_insert.mp hj with rfl | h
    · rw [hz,zero_smul]
    · rw [hM j h,smul_zero]

omit [CharZero K] [IsDomain O] in
theorem spectral_choice {k : Type v} [Field k] {f : O →+* k}
    {x : J → k} (hx : x ≠ 0) (hd : Decomposition (fun _ ↦ i) P)
    (A : X → Matrix J J O) (b : E → X → K)
    (hp : ∀ e y, P e * i.mapMatrix (A y) = b e y • P e)
    (hb : ∀ y, f.mapMatrix (A y) *ᵥ x = 0) :
    ∃ e, ∀ y p, (p : O[X]).coeff 0 = 1 → p.eval₂ i (b e y) ≠ 0 := by
  by_contra! h
  obtain ⟨U,_,hu⟩ := finite_rows hd
  obtain ⟨M,hm,hM⟩ := reject_cover U A b hp hb (fun e _ ↦ h e)
  have he : M = 0 := by
    ext j l
    have hz : M.col l = 0 := by
      apply hu
      intro e he
      ext a
      exact congrFun (congrFun (hM e he) a) l
    exact congrFun hz j
  rw [he,map_zero,zero_mulVec] at hm
  exact hx hm.symm

#print axioms spectral_choice

end Attach.Lifting
end BUFM.LLC
end


/- Source CNResidue.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Lifting
open Matrix Patch IsLocalRing
variable {J S V R O F K E X : Type u} [Fintype J] [DecidableEq J]
  [CommRing S] [CommRing V] [Algebra S V] [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [CharZero K] {T : V →+* Matrix J J S} {t : V →+* O}
  {j : V →+* R} {e : R →+* O} {f : S →+* O} {i : O →+* K}
  {Y : E → Type u} {P : ∀ e, Matrix (Y e) J K}

open Polynomial PositiveBG Coefficient

omit [CharZero K] [IsDomain O] in
theorem polynomial_choice {k : Type v} [Field k] {f : O →+* k}
    {x : J → k} (hx : x ≠ 0) (hd : Decomposition (fun _ ↦ i) P)
    (A : X → Matrix J J O) (b : E → X → K) (a : X → O)
    (hp : ∀ e y, P e * i.mapMatrix (A y) = b e y • P e)
    (hb : ∀ y, f.mapMatrix (A y) *ᵥ x = f (a y) • x) :
    ∃ e, ∀ y p, (p : O[X]).coeff 0 = 1 → p.eval₂ i (b e y - i (a y)) ≠ 0 := by
  refine spectral_choice (f:=f) hx hd (fun y ↦ A y - a y • 1) (fun e y ↦ b e y - i (a y)) ?_ ?_
  · intro e y
    rw [map_sub,Matrix.mul_sub,hp,sub_smul,RingHom.mapMatrix_apply,
      Matrix.map_smul' i _ _ (map_mul i),Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.mul_smul,Matrix.mul_one]
  intro y
  rw [map_sub,sub_mulVec,hb,RingHom.mapMatrix_apply,
    Matrix.map_smul' f _ _ (map_mul f),Matrix.map_one _ (map_zero _) (map_one _),
    smul_mulVec_assoc,one_mulVec,sub_self]

variable [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
  [Finite (ResidueField O)] [CharZero O]

theorem reciprocal (D : Coefficient.Comparison O) {z : Closure O}
    (hz : ∀ p : O[X], p.coeff 0 = 1 → p.eval₂ (algebraMap O (Closure O)) z ≠ 0) :
    D.A.valuation z < 1 := by
  by_contra! h
  have h' : z ≠ 0 := fun he ↦ by
    rw [he,map_zero] at h
    exact not_le_of_gt zero_lt_one h
  have hinv : z⁻¹ ∈ D.A := by
    apply (D.A.valuation_le_one_iff _).mp
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ h
  obtain ⟨p,hp,he⟩ := (D.integers_iff _).mp hinv
  apply hz p.reverse ((coeff_zero_reverse p).trans hp.leadingCoeff)
  letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero h')
  have H := (eval₂_reverse_eq_zero_iff (algebraMap O (Closure O)) z⁻¹ p).mpr he
  rwa [invOf_eq_inv,inv_inv] at H

/-- Simultaneous lifting of a single eigensystem modulo the maximal
ideal. No projectors are assumed integral and no eigenvalue is assumed
to belong to the coefficient field of the lattice. -/
theorem residue_choice {k : Type v} [Field k] {f : O →+* k}
    {x : J → k} (hx : x ≠ 0) (D : Coefficient.Comparison O)
    {Q : ∀ e, Matrix (Y e) J (Closure O)}
    (hd : Decomposition (fun _ ↦ algebraMap O (Closure O)) Q)
    (A : X → Matrix J J O) (b : E → X → Closure O) (a : X → O)
    (hp : ∀ e y, Q e * (algebraMap O (Closure O)).mapMatrix (A y) = b e y • Q e)
    (hb : ∀ y, f.mapMatrix (A y) *ᵥ x = f (a y) • x)
    :
    ∃ e, ∀ y, D.A.valuation (b e y - algebraMap O (Closure O) (a y)) < 1 := by
  obtain ⟨e,he⟩ := polynomial_choice hx hd A b a hp hb
  exact ⟨e,fun y ↦ reciprocal D (he y)⟩

#print axioms residue_choice

end Attach.Lifting
end BUFM.LLC
end


/- Source CNSpectrum.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Filter Matrix PositiveBG Primes Reduction
open Coefficient SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
open LocalWD LocalWD.Polar LocalWD.Polar.FinitePairs Potential
namespace Precision
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
   {p : ℕ} {V : Curves.Valuation.{u} p} [CharZero V.D]
   {Y : Published.CuspidalData.{u}} {D : Coefficient.Comparison V.D}
   {x : (Y.factors.all K (Fintype.card ι)).Rep}
   {σ : GK K →* GL ι (Closure V.D)}

open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open DefiniteCatalogue.Intrinsic.Spherical
open PositiveBG.DeligneSL.Chains SinglePlace.BaseChange.LocalComparison
open LocalTrace

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
variable [Fact p.Prime]

open Published.CuspidalModel Reduction.Avoidance Crystalline
open Topology
variable {A : Published.CuspidalModel.Family Y.factors} {Φ : Rational.PeriodRings}
  {r : GK K →* GL ι V.D} {C : AlgebraicField K}

open Dwork.Hecke SinglePlace.Induction CMNorm Infinity
variable {F : Type u} [Field F] [NumberField F] [Algebra F K] {j : K ≃ₐ[ℚ] K}
  {L : DiscreteFamily Y.packets.spectrum.catalogue K} {n : ℕ}
  {a : Highest.Weight K n}

open LargeResidual Patch

/-- The integral operators at a fixed weight, together with the
characteristic-zero projections and the first traces of their discrete
transfers. The indexing set can be infinite. Neither irreducibility of
a transfer nor the existence of a Galois representation on its span
is part of this data. -/
structure Operators (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (a : Highest.Weight K n) (U : Set (Place K)) (J : Type u) [Fintype J] [DecidableEq J] where
  act : U → Matrix J J V.D
  E : Type u
  row : E → Type u
  P : ∀ e, Matrix (row e) J (Closure V.D)
  dec : Decomposition (fun _ ↦ algebraMap V.D (Closure V.D)) P
  eigen : E → U → Closure V.D
  scalar : ∀ e v, P e * (algebraMap V.D (Closure V.D)).mapMatrix (act v) =
    eigen e v • P e
  transfer : ∀ e, ∃ L : DiscreteFamily Y.packets.spectrum.catalogue K, L.matchesWeight a ∧
    ∀ᶠ v : Place K in cofinite, ∀ hv : v ∈ U, eigen e ⟨v,hv⟩ = slotValue D L n v

namespace Operators
variable {J : Type u} [Fintype J] [DecidableEq J] {U : Set (Place K)}
    {a : Highest.Weight K (Fintype.card ι)}
    (T : Operators Y D a U J)
    {k : Type v} [Field k]

def eigensystem {R : Type v} [CommRing R] (T : Operators Y D a U J) (r : GK K →* GL ι V.D) (f : V.D →+* R) : Prop :=
  ∃ x : J → R, x ≠ 0 ∧ ∀ v : U, f.mapMatrix (T.act v) *ᵥ x =
    f (r (reference v.val).φ⁻¹).val.trace • x

theorem residue {f : V.D →+* k} (hx : T.eigensystem r f) :
    ∃ L : DiscreteFamily Y.packets.spectrum.catalogue K, L.matchesWeight a ∧
      residualTest D r U L := by
  obtain ⟨x,hx,h⟩ := hx
  obtain ⟨e,he⟩ := Lifting.residue_choice hx D T.dec T.act T.eigen
    (fun v ↦ (r (reference v.val).φ⁻¹).val.trace) T.scalar h
  obtain ⟨L,hL,hb⟩ := T.transfer e
  refine ⟨L,hL,?_⟩
  filter_upwards [hb] with v hv hv'
  rw [←hv hv',target,←trace_lift]
  exact he ⟨v,hv'⟩

theorem of_constituent (e : T.E) (he : ∀ v, T.eigen e v = target r v.val) :
    ∃ L : DiscreteFamily Y.packets.spectrum.catalogue K, L.matchesWeight a ∧
      ∀ᶠ v : Place K in cofinite, v ∈ U → slotValue D L (Fintype.card ι) v = target r v := by
  obtain ⟨L,hL,hb⟩ := T.transfer e
  refine ⟨L,hL,?_⟩
  filter_upwards [hb] with v hv hv'
  exact (hv hv').symm.trans (he ⟨v,hv'⟩)

theorem integral (hx : T.eigensystem r (RingHom.id _)) :
    ∃ L : DiscreteFamily Y.packets.spectrum.catalogue K, L.matchesWeight a ∧
      ∀ᶠ v : Place K in cofinite, v ∈ U → slotValue D L (Fintype.card ι) v = target r v := by
  obtain ⟨x,hx,h⟩ := hx
  have he : ∃ e, T.P e *ᵥ (algebraMap V.D (Closure V.D) ∘ x) ≠ 0 := by
    by_contra! hh
    exact hx (T.dec.detects _ hh)
  obtain ⟨e,he⟩ := he
  apply T.of_constituent e
  intro v
  rw [target,←trace_lift]
  exact Lifting.projected_value (show T.act v *ᵥ x =
    (r (reference v.val).φ⁻¹).val.trace • x from h v) he (T.scalar e v)

#print axioms residue
#print axioms integral

end Operators

end Precision
end Attach
end BUFM.LLC
end


/- Source CNDet.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Lifting
open Matrix Patch IsLocalRing
variable {J S V R O F K E X : Type u} [Fintype J] [DecidableEq J]
  [CommRing S] [CommRing V] [Algebra S V] [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [CharZero K] {T : V →+* Matrix J J S} {t : V →+* O}
  {j : V →+* R} {e : R →+* O} {f : S →+* O} {i : O →+* K}
  {Y : E → Type u} {P : ∀ e, Matrix (Y e) J K}

/-- Incompatible primitive solutions at unbounded precisions suffice for
a genuine null vector of a square matrix, with no limiting argument. -/
theorem primitive_kernel {m : Ideal O} [IsHausdorff m O] (A : Matrix J J O)
    (h : ∀ k : ℕ, ∃ x : J → O ⧸ m ^ k, (∃ j, IsUnit (x j)) ∧
      (Ideal.Quotient.mk (m^k)).mapMatrix A *ᵥ x = 0) :
    ∃ v, v ≠ 0 ∧ A *ᵥ v = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mpr
  apply IsHausdorff.haus' (I:=m)
  intro k
  rw [SModEq.zero]
  change A.det ∈ (m^k)*(⊤ : Ideal O)
  rw [Ideal.mul_top]
  obtain ⟨x,⟨j,hj⟩,hx⟩ := h k
  let f := Ideal.Quotient.mk (m ^ k)
  have hn := congrArg (fun y ↦ (f.mapMatrix A).adjugate *ᵥ y) hx
  change (f.mapMatrix A).adjugate *ᵥ (f.mapMatrix A *ᵥ x) = (f.mapMatrix A).adjugate *ᵥ 0 at hn
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec_assoc,one_mulVec,mulVec_zero,←f.map_det] at hn
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hj.mul_right_cancel
  rw [zero_mul]
  exact congrFun hn j

omit [DecidableEq J] in
theorem detector (A : X → Matrix J J O) :
    ∃ (U : Finset X) (B : Matrix J J O), U.card ≤ Fintype.card J ∧
      (∀ i, B i = 0 ∨ ∃ y ∈ U, ∃ k, B i = A y k) ∧
      ∀ v : J → O, B *ᵥ v = 0 → ∀ y, A y *ᵥ v = 0 := by
  let L := FractionRing O
  let f := algebraMap O L
  let s : Set (J → L) := {a | ∃ y i, f ∘ A y i = a}
  obtain ⟨D,hD,hd,hs,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn L s
  have h (d : D) : ∃ y i, f ∘ A y i = d.val := hD d.prop
  choose y i hi using h
  have hcard : D.card ≤ Fintype.card J :=
    hd.le.trans ((Submodule.finrank_le _).trans_eq (Module.finrank_pi L))
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card D ≤ Fintype.card J from (Fintype.card_coe D).le.trans hcard)
  let B : Matrix J J O := Matrix.of (Function.extend t (fun d ↦ A (y d) (i d)) (fun _ ↦ 0))
  have ht (d : D) : B (t d) = A (y d) (i d) :=
    t.injective.extend_apply (fun d ↦ A (y d) (i d)) (fun _ ↦ 0) d
  refine ⟨D.attach.image y,B,Finset.card_image_le.trans (by rwa [Finset.card_attach]),?_,?_⟩
  · intro j
    by_cases hj : ∃ d, t d = j
    · obtain ⟨d,rfl⟩ := hj
      exact .inr ⟨y d,Finset.mem_image_of_mem y (Finset.mem_attach _ _),i d,ht d⟩
    · exact .inl (Function.extend_apply' (fun d ↦ A (y d) (i d)) (fun _ ↦ 0) j hj)
  intro v hv z
  funext k
  apply IsFractionRing.injective O L
  change f (A z k ⬝ᵥ v) = f 0
  rw [RingHom.map_dotProduct,map_zero]
  have he : f ∘ A z k ∈ Submodule.span L (D : Set (J → L)) := by
    rw [hs]
    exact Submodule.subset_span (show f ∘ A z k ∈ s from ⟨z,k,rfl⟩)
  generalize f ∘ A z k = w at he ⊢
  induction he using Submodule.span_induction with
  | mem x hx =>
    let d : D := ⟨x,hx⟩
    change d.val ⬝ᵥ f ∘ v = 0
    rw [←hi d,←ht d,←RingHom.map_dotProduct]
    exact (congrArg f (congrFun hv (t d))).trans (map_zero f)
  | zero => exact zero_dotProduct _
  | add x y _ _ hx hy => rw [add_dotProduct,hx,hy,zero_add]
  | smul c x _ hx => rw [smul_dotProduct,hx,smul_zero]

#print axioms primitive_kernel
#print axioms detector

end Attach.Lifting
end BUFM.LLC
end


/- Source CNFinite.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Lifting
open Matrix Patch IsLocalRing
variable {J S V R O F K E X : Type u} [Fintype J] [DecidableEq J]
  [CommRing S] [CommRing V] [Algebra S V] [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [CharZero K] {T : V →+* Matrix J J S} {t : V →+* O}
  {j : V →+* R} {e : R →+* O} {f : S →+* O} {i : O →+* K}
  {Y : E → Type u} {P : ∀ e, Matrix (Y e) J K}

/-- At most the rank of the space many operators need to be tested at
each precision. Solutions for distinct precisions and distinct finite
sets of operators are not assumed related. -/
theorem integral_solution {m : Ideal O} [IsHausdorff m O]
    (A : X → Matrix J J O) (a : X → O)
    (h : ∀ U : Finset X, U.card ≤ Fintype.card J → ∀ k : ℕ,
      let f := Ideal.Quotient.mk (m^k)
      ∃ x : J → O ⧸ m^k, (∃ j, IsUnit (x j)) ∧ ∀ y ∈ U,
        f.mapMatrix (A y) *ᵥ x = f (a y) • x) :
    ∃ x : J → O, x ≠ 0 ∧ ∀ y, A y *ᵥ x = a y • x := by
  let R := fun y ↦ A y - a y • 1
  obtain ⟨U,B,hu,hb,ht⟩ := detector R
  have hv : ∃ x, x ≠ 0 ∧ B *ᵥ x = 0 := by
    apply primitive_kernel (m:=m)
    intro k
    let f := Ideal.Quotient.mk (m ^ k)
    obtain ⟨x,hx,he⟩ := h U hu k
    refine ⟨x,hx,?_⟩
    have hy (y : X) (hy : y ∈ U) : f.mapMatrix (R y) *ᵥ x = 0 := by
      unfold R
      rw [map_sub,sub_mulVec,he y hy,RingHom.mapMatrix_apply,
        Matrix.map_smul' f _ _ (map_mul f),Matrix.map_one _ (map_zero _) (map_one _),
        smul_mulVec_assoc,one_mulVec,sub_self]
    funext i
    change (f ∘ B i) ⬝ᵥ x = 0
    rcases hb i with hz|⟨y,hy',j,hj⟩
    · rw [hz,show f ∘ (0 : J → O) = 0 from funext (fun _ ↦ map_zero f)]
      exact zero_dotProduct _
    · rw [hj]
      exact congrFun (hy y hy') j
  obtain ⟨v,hv,he⟩ := hv
  refine ⟨v,hv,fun y ↦ ?_⟩
  simpa only [R,sub_mulVec,smul_mulVec_assoc,one_mulVec,sub_eq_zero] using ht v he y

#print axioms integral_solution

end Attach.Lifting
end BUFM.LLC
end


/- Source CNCharacter.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Filter Matrix PositiveBG Primes Reduction
open Coefficient SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
open LocalWD LocalWD.Polar LocalWD.Polar.FinitePairs Potential
namespace Precision
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
   {p : ℕ} {V : Curves.Valuation.{u} p} [CharZero V.D]
   {Y : Published.CuspidalData.{u}} {D : Coefficient.Comparison V.D}
   {x : (Y.factors.all K (Fintype.card ι)).Rep}
   {σ : GK K →* GL ι (Closure V.D)}

open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open DefiniteCatalogue.Intrinsic.Spherical
open PositiveBG.DeligneSL.Chains SinglePlace.BaseChange.LocalComparison
open LocalTrace

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
variable [Fact p.Prime]

open Published.CuspidalModel Reduction.Avoidance Crystalline
open Topology
variable {A : Published.CuspidalModel.Family Y.factors} {Φ : Rational.PeriodRings}
  {r : GK K →* GL ι V.D} {C : AlgebraicField K}

open Dwork.Hecke SinglePlace.Induction CMNorm Infinity
variable {F : Type u} [Field F] [NumberField F] [Algebra F K] {j : K ≃ₐ[ℚ] K}
  {L : DiscreteFamily Y.packets.spectrum.catalogue K} {n : ℕ}
  {a : Highest.Weight K n}

open Patch LargeResidual
namespace Operators
variable {J : Type u} [Fintype J] [DecidableEq J] {U : Set (Place K)}
    {a : Highest.Weight K (Fintype.card ι)}
    (T : Operators Y D a U J)
    {k : Type v} [Field k]

def tests (T : Operators Y D a U J) (r : GK K →* GL ι V.D) : Prop :=
  ∀ W : Finset U, W.card ≤ Fintype.card J → ∀ d : ℕ,
    let f := Ideal.Quotient.mk (IsLocalRing.maximalIdeal V.D ^ d)
    ∃ x : J → V.D ⧸ IsLocalRing.maximalIdeal V.D ^ d,
      (∃ j, IsUnit (x j)) ∧ ∀ v ∈ W,
        f.mapMatrix (T.act v) *ᵥ x = f (r (reference v.val).φ⁻¹).val.trace • x

theorem tests_integral (ht : T.tests r) : T.eigensystem r (RingHom.id _) := by
  exact Lifting.integral_solution (m:=IsLocalRing.maximalIdeal V.D) T.act
    (fun v ↦ (r (reference v.val).φ⁻¹).val.trace) ht

variable [Nonempty ι]
    (hr : CMAttachment Φ Y A)
    (B : ∀ (F : Type u) [Field F] [NumberField F], Y.symbols.FiniteLaw F)
    (h : RealPart F j) (l : Y.localAndDefinite)
    (m : SatakeChoice.Independence Y.system) (E : ArtinInputs.{u})
    (ha : ∀ s, Antitone (a s))
    (hs : SingleBlock.Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (hu : frequent U)

include hr B h l m E ha hs hc hu

/-- A single mod-p eigenvector forces a true polarized cuspidal lift of
the residual Galois representation, with the correct regular weight. -/
theorem seed_of_vector {f : V.D →+* k} (hx : T.eigensystem r f) :
    ∃ π : (Y.factors.all K (Fintype.card ι)).Rep, CMFunctions A π ∧
      Highest.OfWeight (Y.packets.spectrum.systems K _).classes π (contra a) ∧
      ∃ σ : GK K →* GL ι (Closure V.D), NormalizedWD Y D π σ ∧
        IntegralModels.Residual (geometric (LargeResidual.reduction r)) σ := by
  obtain ⟨L,hL,hf⟩ := T.residue hx
  obtain ⟨π,hp,hw,_,he⟩ := lift_first hr B h l m E ha hL hs hc hu hf
  exact ⟨π,hp,hw,he⟩

theorem cusp_of_tests (ht : T.tests r) :
    ∃ π : (Y.factors.all K (Fintype.card ι)).Rep, CMFunctions A π ∧
      Highest.OfWeight (Y.packets.spectrum.systems K _).classes π (contra a) ∧
      frobeniusTrace Y D π (scalarExtension (base V) r) := by
  obtain ⟨L,hL,hf⟩ := T.integral (T.tests_integral ht)
  exact exact_first hr B h l m E ha hL hs hc hu hf

#print axioms seed_of_vector
#print axioms cusp_of_tests
end Operators

end Precision
end Attach
end BUFM.LLC
end


/- Source CNField.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace Attach
open Filter Matrix PositiveBG Primes Reduction
open Coefficient SinglePlace SinglePlace.BaseChange.Satake.Cuspidal
open LocalWD LocalWD.Polar LocalWD.Polar.FinitePairs Potential
namespace Precision
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
   {p : ℕ} {V : Curves.Valuation.{u} p} [CharZero V.D]
   {Y : Published.CuspidalData.{u}} {D : Coefficient.Comparison V.D}
   {x : (Y.factors.all K (Fintype.card ι)).Rep}
   {σ : GK K →* GL ι (Closure V.D)}

open Primes.Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open DefiniteCatalogue.Intrinsic.Spherical
open PositiveBG.DeligneSL.Chains SinglePlace.BaseChange.LocalComparison
open LocalTrace

open SinglePlace.BaseChange.LocalComparison.WD.SingleLift
open SinglePlace.BaseChange.LocalComparison.WD.SingleLift.OpenMonodromy
variable [Fact p.Prime]

open Published.CuspidalModel Reduction.Avoidance Crystalline
open Topology
variable {A : Published.CuspidalModel.Family Y.factors} {Φ : Rational.PeriodRings}
  {r : GK K →* GL ι V.D} {C : AlgebraicField K}

open Dwork.Hecke SinglePlace.Induction CMNorm Infinity
variable {F : Type u} [Field F] [NumberField F] [Algebra F K] {j : K ≃ₐ[ℚ] K}
  {L : DiscreteFamily Y.packets.spectrum.catalogue K} {n : ℕ}
  {a : Highest.Weight K n}

open LargeResidual BaseChange.OrdinaryDual.OrdinaryPair

/-- Finite linear tests after avoidance. No cuspidal class or family of
Galois representations is required in the output of the construction. -/
inductive TestsOver (Y : Published.CuspidalData.{u})
    (r : GK K →* GL ι V.D) (D : Coefficient.Comparison V.D) (C : AlgebraicField K) : Prop
  | over (N : AlgebraicField K) [NumberField N] [IsGalois K N] (hz : N.LinearDisjoint C)
      (F : Type u) [Field F] [NumberField F] [Algebra F N] (j : N ≃ₐ[ℚ] N)
      (h : RealPart F j) (U : Set (Place N)) (hu : frequent U)
      (a : Highest.Weight N (Fintype.card ι)) (ha : ∀ s, Antitone (a s))
      (J : Type u) [Fintype J] [DecidableEq J] (T : Operators Y D a U J)
      (ht : T.tests (r.comp (FieldView.fromSubfield N).emb))

theorem at_field [Nonempty ι]
    (hr : CMAttachment Φ Y A)
    (B : ∀ (F : Type u) [Field F] [NumberField F], Y.symbols.FiniteLaw F)
    (l : Y.localAndDefinite)
    (m : SatakeChoice.Independence Y.system) (E : ArtinInputs.{u})
    (hs : SingleBlock.Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    [FiniteDimensional K C]
    (ht : ∀ N : AlgebraicField K, FiniteDimensional K N → IsGalois K N → TestsOver Y r D N) :
    Potential.FrobeniusCMFirst Y A r D C := by
  obtain ⟨W,hW,hw,hc',hs'⟩ := protect_residual (r:=r) D C hc
  cases ht W hW hw with
  | over N hz F j h U hu a ha J T hT =>
    have hn : SingleBlock.Simple (geometric
        (LargeResidual.reduction (r.comp (FieldView.fromSubfield N).emb))).range := by
      change SingleBlock.Simple
        ((geometric (LargeResidual.reduction r)).comp (FieldView.fromSubfield N).emb).range
      rw [hs' N hz]
      exact hs
    have hn' : letI := Valued.mk' D.A.valuation
               Continuous fun g ↦
                 (scalarExtension (base V) (r.comp (FieldView.fromSubfield N).emb) g).val := by
      letI := Valued.mk' D.A.valuation
      exact hc.comp (FieldView.fromSubfield N).continuous
    obtain ⟨π,hp,hw',hf⟩ := T.cusp_of_tests hr B h l m E ha hn hn' hu hT
    exact .over N (hz.of_le_right hc') π _ hp hw' hf

#print axioms at_field

end Precision
end Attach
end BUFM.LLC
end


/- Source CNPotential.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

open PositiveBG SinglePlace
open Matrix Module IsLocalRing Reduction Primes Completions
open Specialization AuxiliaryPrime Coefficient CyclicTower OrderedFlag Dwork.Hecke
open Induction SingleBlock Reduction.Avoidance Dwork.Binary
open AtCoefficient CutAt Crystalline
namespace Attach.Precision
open Potential
open BaseChange BaseChange.Satake.Cuspidal BaseChange.Satake.Cuspidal.LocalWD
open BaseChange.OrdinaryDual BaseChange.OrdinaryDual.OrdinaryPair PlaceRing
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 465000
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {E₀ : ArtinInputs.{u}} {W : LocalWD.Polar.Spectra.{u}}
    {Z : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity Z}
    {Φ : RationalTheory.{u}}
    {r : GK K →* GL ι V.D} {C : AlgebraicField K}
    {c : Closure V.D ≃+* Cplx.{u}} {π : (W.systems K (Fintype.card ι)).Rep}
    {a : Highest.Weight K (Fintype.card ι)}
    {t : GK K →* GL ι (Closure V.D)}
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {P₁ : DirectArtin.Family.{u}} {U : LocalWD.Polar.Operations W P₁.weilSystem}
    {D₀ : RawSystems P₁}

variable {E L : Type u} [Field E] [Field L] [CharZero E] [IsAlgClosed E]
    {κ : ℤ_[p] →+* V.D} {j : FractionRing V.D →+* E}
open BUFM.Periods.Weil.Splitting
variable {G : Type u} [Group G]

open LargeResidual LargeResidual.CompactSylow

open Hodge.TensorLabel.Weights
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData

open LocalWD.Polar Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
    {Φ₀ : Rational.PeriodRings} {J : FinitePairs.FunctionalAttachment Φ₀ Y A}

open Dwork.Correction Filter
variable {D : Coefficient.Comparison V.D} {x : (Y.factors.all K (Fintype.card ι)).Rep}
    {s : GK K →* GL ι (Closure V.D)}


open PlaceRing.DirectArtin
/-- A construction using a field avoiding any prescribed finite extension,
finite-dimensional integral operators at one weight and primitive
vectors modulo powers of the maximal ideal. -/
def FinitePotential (M : Rational.Models) (Y : Published.CuspidalData.{u})
    : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K H : Type u} [Field K] [NumberField K]
    [Field H] [NumberField H] [Algebra H K]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {Q : FieldView H K}
    {r : GK K →* GL ι V.D},
    let κ := (Coefficient.canonical p V.D).exists.choose
    RealBase H → Nonreal K → finrank H K = 2 →
    0 < Fintype.card ι → 2 < p →
    ∀ m : ℕ, 0 < m → IsGreatest (sectionSizes
      ((sylowPart (GK K) p).map (geometric (LargeResidual.reduction r)))) m → 2*(m+1) ≤ p →
    FiniteRamification r →
    LocalCoefficients κ (base V) →
    (∀ ζ : K, ¬ IsPrimitiveRoot ζ p) →
    (∀ F : FieldView K (cyclotomicField K p),
      let H' := ((geometric (LargeResidual.reduction r)).comp F.emb).range
      Finite H' ∧ Simple H' ∧ Simple ((scalarExtension (base V) r).comp F.emb).range) →
    Simple (scalarExtension (base V) r).range →
    Rational.Completion.isCrystalline M κ r →
    Hodge.TensorLabel.LocalGround.regular ((base V).comp ((inc V).comp κ)) (scalarExtension (base V) r) → Rational.Completion.hasLines (base V) r →
    ∀ C : AlgebraicField K, FiniteDimensional K C → IsGalois K C →
    ∀ D : Coefficient.Comparison V.D, Crystalline.AtComparison κ D →
    (∃ (d : ℤ) (χ : GK H →* V.Dˣ),
      (∀ g, χ g = (Units.map κ.toMonoidHom (epsilon H p g)) ^ (-d)) ∧
      Polarization.TotallyOdd D Q.emb (scalarExtension (base V) r) (Polarization.extended χ)) →
      TestsOver Y r D C



theorem FinitePotential.exact {M : Rational.Models} (H : FinitePotential M Y)
    (hr : FinitePairs.CMAttachment Φ₀ Y A)
    (B : ∀ (F : Type u) [Field F] [NumberField F], Y.symbols.FiniteLaw F)
    (l : Y.localAndDefinite)
    (m : SatakeChoice.Independence Y.system) (E : ArtinInputs.{u}) :
    Potential.FrobeniusPotential M Y A := by
  intro p hp K H₀ _ _ _ _ _ V _ ι _ _ Q r κ hK hi hd hn hp' t hm hm' hb
    hf hκ ho hres hsimple hx hR ht C he hg D hc hD
  haveI := Fintype.card_pos_iff.mp hn
  have hs : Simple (geometric (LargeResidual.reduction r)).range := by
    intro W hw
    apply (hres (FieldView.fromSubfield (cyclotomicField K p))).2.1 W
    rintro _ ⟨g,rfl⟩
    exact hw _ ⟨_,rfl⟩
  have hc' := hD
  obtain ⟨_,_,_,ht'⟩ := hc'
  exact at_field hr B l m E hs ht'.2.1
    (fun N hN hG ↦ H (Q:=Q) (r:=r) hK hi hd hn hp' t hm hm' hb hf hκ ho hres hsimple
      hx hR ht N hN hG D hc hD)

#print axioms FinitePotential.exact
end Attach.Precision
end BUFM.LLC
end

