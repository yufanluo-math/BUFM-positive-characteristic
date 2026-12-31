import CMLift
import CNPotential
import CoreBatch00243
import CoreBatch10380
import CoreBatch10415
import CoreBatch10417
import CoreBatch10889
import CoreBatch16173
import CoreBatch16190

/- Source CQElementary.lean -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Precision
open Finset Isobaric
variable {I : Type u} [Fintype I] {k : Type v} [Field k] (w : kˣ) (z : I → k)

theorem first_spherical :
    sphericalValues w z 1 = w.val ^ (Fintype.card I - 1) * ∑ i, z i := by
  simp [sphericalValues,esymm_map_val,powersetCard_one]

theorem central_spherical :
    sphericalValues w z (Fintype.card I) = ∏ i, z i := by
  simp only [sphericalValues,tsub_self,mul_zero,pow_zero,one_mul,esymm_map_val]
  rw [←card_univ,powersetCard_self,sum_singleton]

theorem penultimate_esymm [Nonempty I] (hz : ∀ i, z i ≠ 0) :
    (univ.val.map z).esymm (Fintype.card I - 1) =
      (∑ i, (z i)⁻¹) * ∏ i, z i := by
  rw [esymm_map_val,sum_mul]
  symm
  refine sum_bij (fun i _ ↦ (univ : Finset I).erase i) (fun i hi ↦ ?_)
    (fun i _ j _ he ↦ ?_) (fun s hs ↦ ?_) (fun i hi ↦ ?_)
  · exact mem_powersetCard.mpr ⟨erase_subset _ _,by simp [card_erase_of_mem hi]⟩
  · dsimp only at he
    have h : i ∉ (univ : Finset I).erase j := by rw [←he]; simp
    simpa using h
  · have h : sᶜ.card = 1 := by
      have hh := (mem_powersetCard.mp hs).2
      have hp : 0 < Fintype.card I := Fintype.card_pos
      rw [card_compl,hh]
      omega
    obtain ⟨i,hi⟩ := card_eq_one.mp h
    refine ⟨i,mem_univ _,?_⟩
    rw [←compl_compl s,hi]
    ext j
    simp
  · rw [←prod_erase_mul univ z hi,mul_comm _ (z i),←mul_assoc,inv_mul_cancel₀ (hz i),one_mul]

theorem opposite_spherical [Nonempty I] (hz : ∀ i, z i ≠ 0) :
    sphericalValues w z (Fintype.card I - 1) / sphericalValues w z (Fintype.card I) =
      w.val ^ (Fintype.card I - 1) * ∑ i, (z i)⁻¹ := by
  rw [central_spherical,sphericalValues,penultimate_esymm z hz,
    show Fintype.card I - (Fintype.card I - 1) = 1 by
      have h : 0 < Fintype.card I := Fintype.card_pos
      omega,mul_one,←mul_assoc,mul_div_cancel_right₀ _ (prod_ne_zero_iff.mpr (fun i _ ↦ hz i))]

#print axioms opposite_spherical
end Attach.Precision

end BUFM.LLC
end


/- Source CQRoots.lean -/



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


namespace Attach.Precision
open PositiveBG Matrix
variable {n : ℕ} {I : Type u} [Fintype I] {z : I → ℂ}

theorem diagonal_values (M : GL (Fin n) ℂ) (e : Fin n ≃ I)
    (h : M.val.charpoly = ∏ i, (Polynomial.X - Polynomial.C (z i))) :
    (∀ i, z i ≠ 0) ∧ M.val.trace = ∑ i, z i ∧ M⁻¹.val.trace = ∑ i, (z i)⁻¹ := by
  let r (i : Fin n) := z (e i)
  have he : M.val.charpoly = (diagonal r).charpoly := by
    rw [LocalBasis.diagonal_poly,h]
    exact (e.prod_comp (fun i ↦ Polynomial.X - Polynomial.C (z i))).symm
  have hr : ∀ i, r i ≠ 0 := by
    have hd := Matrix.det_ne_zero_of_right_inverse M.val_inv
    rw [Matrix.det_eq_prod_roots_charpoly,he,←Matrix.det_eq_prod_roots_charpoly,
      Matrix.det_diagonal] at hd
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ i)
  let N : GL (Fin n) ℂ := ⟨diagonal r,diagonal (fun i ↦ (r i)⁻¹),
    by simp only [diagonal_mul_diagonal,mul_inv_cancel₀ (hr _),diagonal_one],
    by simp only [diagonal_mul_diagonal,inv_mul_cancel₀ (hr _),diagonal_one]⟩
  refine ⟨fun i ↦ ?_,?_,?_⟩
  · obtain ⟨j,rfl⟩ := e.surjective i
    exact hr j
  · rw [Matrix.trace_eq_sum_roots_charpoly,he,←Matrix.trace_eq_sum_roots_charpoly,trace_diagonal]
    exact e.sum_comp z
  · rw [Matrix.trace_eq_sum_roots_charpoly,TracePairing.inverse_characteristic (N:=N) he,
      ←Matrix.trace_eq_sum_roots_charpoly]
    change (diagonal (fun i ↦ (r i)⁻¹)).trace = _
    rw [trace_diagonal]
    exact e.sum_comp (fun i ↦ (z i)⁻¹)

#print axioms diagonal_values
end Attach.Precision

end BUFM.LLC
end


/- Source CPPolynomial.lean -/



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

open Completions PlaceRing StringLabel SinglePlace.BaseChange

theorem all_traces {I : Type u} [Fintype I] (d : I → ℕ)
    (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    (∏ i, (M i).charpoly).roots.sum = ∑ i, (M i).trace := by
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr
    (fun i _ ↦ (M i).charpoly_monic.ne_zero)),Multiset.sum_bind]
  simp only [Matrix.trace_eq_sum_roots_charpoly]
  rfl

theorem atBlocks_roots (L : DiscreteFamily Y.packets.spectrum.catalogue K)
    (v : Place K) : atBlocks L v = (L.polynomial v).roots.sum := by
  let d := fun b : L.positions ↦ (L.block b.1).a
  let T : Isobaric.Blocks d ℂ := fun b ↦ (LocalWD.normPower v
    (shift (L.block b.1).b b.2)).val • ((L.dataAt b.1).raw v).val
  have hp : L.polynomial v = ∏ b, (T b).charpoly := by
    rw [Fintype.prod_sigma]
    rfl
  rw [hp,all_traces d T,Fintype.sum_sigma]
  simp only [T,Matrix.trace_smul,smul_eq_mul,atBlocks]

theorem invert_vectors {I : Type u} [Fintype I] [DecidableEq I] {a : ℕ}
    (g : GL I ℂ) (t : GL (Fin a) ℂ)
    (f : (I → ℂ) → (Fin a → ℂ)) (h : ∀ x, f (g.val *ᵥ x) = t.val *ᵥ f x)
    (x : I → ℂ) :
    f (g⁻¹.val *ᵥ x) = t⁻¹.val *ᵥ f x := by
  have he := h (g⁻¹.val *ᵥ x)
  rw [mulVec_mulVec,Units.mul_inv,one_mulVec] at he
  rw [he,mulVec_mulVec,Units.inv_mul,one_mulVec]

#print axioms atBlocks_roots

end Precision
end Attach
end BUFM.LLC
end


/- Source CPSides.lean -/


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

open Completions PlaceRing StringLabel SinglePlace.BaseChange
variable {v : Place K} {R : LocalWD.Parameter (reference v) n}

/-- The same parameter at the selected split place determines the
Euler polynomial at each of the two primes. -/
theorem sides (S : LocalBlockSum v L R) :
    let M := R.r (LocalWeil.frob (reference v))⁻¹
    L.polynomial v = M.val.charpoly ∧
      (∏ i, dualBlockPoly v (L.block i).b ((L.dataAt i).raw v)) = M⁻¹.val.charpoly := by
  let d := fun b : L.positions ↦ (L.block b.1).a
  let T := fun b : L.positions ↦ LocalWD.scaledUnit (LocalWD.normPower v
    (shift (L.block b.1).b b.2)) ((L.dataAt b.1).raw v)
  let M := R.r (LocalWeil.frob (reference v))⁻¹
  have hf : ∀ x b, S.iso (M.val *ᵥ x) b = (T b).val *ᵥ S.iso x b :=
    S.frobenius
  have hi : ∀ x b, S.iso (M⁻¹.val *ᵥ x) b = (T b)⁻¹.val *ᵥ S.iso x b :=
    fun x b ↦ invert_vectors M (T b) (fun y ↦ S.iso y b) (fun y ↦ hf y b) x
  constructor
  · rw [polynomial_by_blocks (d:=d) _ (fun b ↦ (T b).val) S.iso hf,Fintype.prod_sigma]
    rfl
  rw [polynomial_by_blocks (d:=d) _ (fun b ↦ (T b)⁻¹.val) S.iso hi,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro k _
  rw [OrdinaryDual.transpose]
  rfl

#print axioms sides

end Precision
end Attach
end BUFM.LLC
end


/- Source CPSplit.lean -/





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

open Completions Marked
variable [IsGalois F K] (Q : FieldView F K) (E : Arithmetic.{u}) (E₀ : ArtinInputs.{u})

def splitPlaces (Q : FieldView F K) : Set (Place K) :=
  { y | SplitAt Q (Reduction.below F y) }

include E₀ in
theorem completely_split {G : Type u} [Group G] {q : GK F →* G} {z : Primes.Frobenius F}
    (hu : Primes.Unramified q z.v) (hx : ∀ a : GK F, q a = q z.φ⁻¹ → a ∈ Q.emb.range) :
    SplitAt Q z.v := by
  have hz := hx _ rfl
  have hi : inertia z.w ≤ Q.emb.range := by
    intro g hg
    have ha := hx (g * z.φ⁻¹) (by rw [map_mul,hu _ z.frob.1 _ hg,one_mul])
    simpa only [mul_assoc,mul_inv_cancel,inv_mul_cancel,mul_one] using
      Q.emb.range.mul_mem ha (Q.emb.range.inv_mem hz)
  have hd := AuxiliaryCyclotomy.decomp_le E₀ z Q.opened hi
    (by simpa only [inv_inv] using Q.emb.range.inv_mem hz)
  intro l hl g hg
  obtain ⟨a,ha,h₀⟩ := move_test z.frob.1 hl hg
  exact (h₀ _ (normal_range Q)).mpr (hd ha)

include E in
theorem split_exhibitor {G : Type u} [Group G] {q : GK F →* G} {z : Primes.Frobenius F}
    (hu : Primes.Unramified q z.v) (hs : SplitAt Q z.v) :
    ∃ (v : Place K) (g : GK K), Reduction.below F v = z.v ∧
      q (Q.emb (g * (reference v).φ⁻¹ * g⁻¹)) = q z.φ⁻¹ := by
  obtain ⟨a,ha,hf⟩ := CMNorm.frobenius_lifts z hs E
  let t : Primes.Frobenius K := ⟨_,_,a,hf⟩
  obtain ⟨g,hg⟩ := Primes.Frobenius.align (z:=reference t.v) (t:=t) rfl
  have h := hu _ z.frob.1 _ (Q.inert.mpr hg)
  rw [map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one] at h
  refine ⟨t.v,g,Q.below_eq z.frob.1 hf.1,?_⟩
  rw [←Primes.Frobenius.moved_geo,map_inv,map_inv,h,show Q.emb t.φ = _ from ha,map_inv]

#print axioms completely_split
#print axioms split_exhibitor

end Precision
end Attach
end BUFM.LLC
end


/- Source CPFrequent.lean -/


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

open Completions Marked
variable [IsGalois F K] (Q : FieldView F K) (E : Arithmetic.{u}) (E₀ : ArtinInputs.{u})

include E E₀ in
/-- Auxiliary congruences may be tested on the split Hecke algebra alone.
The conjugacy classes use the fixed reference lifts in the upper field. -/
theorem frequent_split : frequent (splitPlaces Q) := by
  intro S hS
  change Dense (Set.range _)
  rw [dense_iff_inter_open]
  intro U hu he
  obtain ⟨x,hx⟩ := he
  haveI := compact_galois (K:=F)
  haveI : TotallyDisconnectedSpace (GK F) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  obtain ⟨N,hN⟩ := separates (Q.open_embedding.isOpenMap _ hu)
    (show Q.emb x ∈ Q.emb '' U from ⟨x,hx,rfl⟩)
  haveI := Subgroup.quotient_finite_of_isOpen N.toSubgroup N.toOpenSubgroup.isOpen'
  let q := QuotientGroup.mk' N.toSubgroup
  obtain ⟨z,hz,_,hr,hφ⟩ := Primes.Chebotarev.at_element (E₀.split F) q (lc_quot N.toOpenSubgroup.isOpen')
    (Q.emb x)⁻¹ (hS.image (Reduction.below F)) (Set.finite_empty)
  have h (a : GK F) (ha : q a = q z.φ⁻¹) : a ∈ Q.emb '' U := by
    apply hN
    rw [ha,map_inv,hφ,map_inv,inv_inv]
  have hs := completely_split Q E₀ hr (fun a ha ↦ by
    obtain ⟨u,_,hu⟩ := h a ha
    exact ⟨u,hu⟩)
  obtain ⟨y,g,hy,hg⟩ := split_exhibitor Q E hr hs
  obtain ⟨t,ht,he⟩ := h _ hg
  refine ⟨t,ht,⟨(⟨y,?_⟩,g), (Q.injective he).symm⟩⟩
  rintro (hm|hm)
  · exact hz ⟨y,hm,hy⟩
  · exact hm (show SplitAt Q (Reduction.below F y) by rwa [hy])

theorem frequent.restrict {U W : Set (Place K)}
    (hu : frequent U) (hw : ∀ᶠ v in cofinite, v ∈ U → v ∈ W) : frequent W := by
  intro S hS
  apply (hu _ (hS.union (eventually_cofinite.mp hw))).mono
  rintro _ ⟨⟨⟨v,hv⟩,g⟩,rfl⟩
  refine ⟨(⟨v,?_⟩,g),rfl⟩
  rintro (hm|hm)
  · exact hv (.inl (.inl hm))
  · have hw' : v ∈ U → v ∈ W := not_not.mp fun h ↦ hv (.inl (.inr h))
    exact hm (hw' (not_not.mp fun h ↦ hv (.inr h)))

#print axioms frequent_split
#print axioms frequent.restrict

end Precision
end Attach
end BUFM.LLC
end


/- Source CPRead.lean -/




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

open Completions PlaceRing StringLabel SinglePlace.BaseChange
open LocalIndices LocalIndices.Roster LocalWD.SplitPair
open DefiniteCatalogue DefiniteCatalogue.Intrinsic FullComponents FiniteVector

variable [IsGalois F K] {Q : FieldView F K}
  {C₀ : Primes.Catalogue (∅ : Set (Place F)) ↥(∅ : Set (Place F))}
  {R : Roster C₀ (ULift.{u} (Fin n)) Q}
  [Nonempty (ULift.{u} (Fin n))] {E : Arithmetic.{u}} {hR : usualCharts R}
  {P : RationalChart R} {Ξ : InertDecompositions R}

def splitMatrix (Y : Published.CuspidalData.{u}) (E : Arithmetic.{u}) (hR : usualCharts R)
    (d : localSource R) (y : Place K) (h : y ∈ splitPlaces Q) : GL (Fin n) ℂ :=
  let v := Reduction.below F y
  let hs : SplitAt Q v := h
  let z := selectedPrime Q v
  let G := pull E hs (sourceParameter Y.correspondence hR hs (d.parts v)) z (above_selected Q v)
  let M := G.r (LocalWeil.frob (reference z))⁻¹
  if y = z then M else M⁻¹

theorem read_split (f : Eligible Q) {d : localSource R}
    (hs : oneSplitList (Y:=Y) L E hR d) :
    ∀ᶠ y in cofinite, ∀ hy : y ∈ splitPlaces Q,
      atBlocks L y = (splitMatrix Y E hR d y hy).val.trace := by
  obtain ⟨c,hc⟩ := cm_involution f.real f.imaginary f.quadratic
  filter_upwards [L.goodBelowConjugate hc] with y hu
  intro hy
  dsimp only [splitMatrix]
  rw [atBlocks_roots,Matrix.trace_eq_sum_roots_charpoly]
  obtain ⟨b⟩ := hs (Reduction.below F y) hy
  have ht := sides (L:=L) b
  by_cases ey : y = selectedPrime Q (Reduction.below F y)
  · rw [if_pos ey]
    exact congrArg (fun p : Polynomial ℂ ↦ p.roots.sum) ((congrArg L.polynomial ey).trans ht.1)
  rw [if_neg ey]
  obtain ⟨_,hp⟩ := hu _ (exchanged_primes f hc (above_selected Q _) rfl ey)
  exact congrArg (fun p : Polynomial ℂ ↦ p.roots.sum) (hp.trans ht.2)

#print axioms read_split

end Precision
end Attach
end BUFM.LLC
end


/- Source CPClassical.lean -/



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

open Completions PlaceRing StringLabel SinglePlace.BaseChange
open LocalIndices LocalIndices.Roster LocalWD.SplitPair
open DefiniteCatalogue DefiniteCatalogue.Intrinsic FullComponents FiniteVector

variable [IsGalois F K] {Q : FieldView F K}
  {C₀ : Primes.Catalogue (∅ : Set (Place F)) ↥(∅ : Set (Place F))}
  {R : Roster C₀ (ULift.{u} (Fin n)) Q}
  [Nonempty (ULift.{u} (Fin n))] {E : Arithmetic.{u}} {hR : usualCharts R}
  {P : RationalChart R} {Ξ : InertDecompositions R}

def splitValue (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (E : Arithmetic.{u}) (hR : usualCharts R) (d : localSource R)
    (y : Place K) (h : y ∈ splitPlaces Q) : Closure V.D :=
  D.j (Potential.normPower y n * (splitMatrix Y E hR d y h).val.trace)

theorem of_classical (D : Coefficient.Comparison V.D)
    (f : Eligible Q) (ht : eulerTransfer P Y Ξ E hR)
    (W : FiniteVector R) (hw : ClassicalAt P W) :
    ∃ L : DiscreteFamily Y.packets.spectrum.catalogue K, L.matchesWeight W.a ∧
      ∀ᶠ y in cofinite, ∀ hy : y ∈ splitPlaces Q,
        splitValue Y D E hR (localData P W hw) y hy = slotValue D L n y := by
  obtain ⟨L,hL,hs,_⟩ := ht W hw
  refine ⟨L,hL,?_⟩
  filter_upwards [read_split f hs] with y hy
  intro h
  rw [splitValue,slotValue,hy h]

noncomputable def splitOperators (D : Coefficient.Comparison V.D)
    (f : Eligible Q) (ht : eulerTransfer P Y Ξ E hR)
    {J : Type u} [Fintype J] [DecidableEq J] {U : Set (Place K)} (hu : U ⊆ splitPlaces Q)
    (act : U → Matrix J J V.D) {I : Type u} (W : I → FiniteVector R)
    (hw : ∀ i, ClassicalAt P (W i)) (ha : ∀ i, (W i).a = a)
    {row : I → Type u} (T : ∀ i, Matrix (row i) J (Closure V.D))
    (hd : Patch.Decomposition (fun _ ↦ algebraMap V.D (Closure V.D)) T)
    (hs : ∀ i (v : U), T i * (algebraMap V.D (Closure V.D)).mapMatrix (act v) =
        splitValue Y D E hR (localData P (W i) (hw i)) v.val (hu v.property) • T i) :
    Operators Y D a U J where
  act := act
  E := I
  row := row
  P := T
  dec := hd
  eigen i v := splitValue Y D E hR (localData P (W i) (hw i)) v.val (hu v.property)
  scalar := hs
  transfer i := by
    obtain ⟨L,hL,hv⟩ := of_classical D f ht (W i) (hw i)
    refine ⟨L,by rw [← ha i]; exact hL,?_⟩
    filter_upwards [hv] with v hy
    exact fun h ↦ hy (hu h)

#print axioms of_classical
#print axioms splitOperators

end Precision
end Attach
end BUFM.LLC
end


/- Source CQSource.lean -/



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

open Completions PlaceRing StringLabel SinglePlace.BaseChange
open LocalIndices LocalIndices.Roster LocalWD.SplitPair
open DefiniteCatalogue DefiniteCatalogue.Intrinsic FullComponents FiniteVector

variable [IsGalois F K] {Q : FieldView F K}
  {C₀ : Primes.Catalogue (∅ : Set (Place F)) ↥(∅ : Set (Place F))}
  {R : Roster C₀ (ULift.{u} (Fin n)) Q}
  [Nonempty (ULift.{u} (Fin n))] {E : Arithmetic.{u}} {hR : usualCharts R}
  {P : RationalChart R} {Ξ : InertDecompositions R}

open Published.CuspidalModel.Adelic.CyclicForms.Journal.Length
open LocalFactors LocalSupport Isobaric LocalWD.Parameter
open LocalWeil Control.Adeles
variable {b : Place F}

open Jacquet.Parabolic
omit [IsGalois F K] [NumberField K] [Nonempty (ULift.{u} (Fin n))] in
theorem reset_label {m : ℕ} (h : m = n) (D : LocalWD.Parameter (reference b) m) :
    D.label = cardChange h.symm (LocalSupport.resized h D).label := by
  cases h
  rfl

omit [IsGalois F K] [NumberField K] in
theorem source_values (Y : Published.CuspidalData.{u})
    (hR : usualCharts R) (hs : SplitAt Q b) {M : localIrrep R b}
    (hf : HasFixed (M.r.comp (R.B.K b).subtype)) :
    let G := sourceParameter Y.correspondence hR hs M
    G.unramified ∧ ∃ z : Ix.{u} n → ℂ,
      TransferSatake.test (b:=b) (inChart hs M) z ∧ (∀ i, z i ≠ 0) ∧
      (G.r (frob (reference b))⁻¹).val.trace = ∑ i, z i ∧
      (G.r (frob (reference b))⁻¹)⁻¹.val.trace = ∑ i, (z i)⁻¹ := by
  let G := sourceParameter Y.correspondence hR hs M
  let z := rootsAt (ι:=Ix.{u} n) (finLabel G)
  let r := inChart_simple hR hs M
  have he : ((Y.correspondence.atPlace b).param (inChart hs M) r).label = finLabel G :=
    reset_label (b:=b) (n:=n) (by simp) _
  have hg : G.unramified := by
    have h := ((Y.correspondence.atPlace b).spherical _ r).mp (inChart_fixed hs hf)
    rw [he,finLabel,cardChange_spherical] at h
    exact h
  refine ⟨hg,z,TransferSatake.LLC (b:=b) Y r he hg,?_⟩
  exact diagonal_values _ Equiv.ulift.symm
    (TransferSatake.roots_card (ι:=Ix.{u} n) (by simp) G)

#print axioms source_values

end Precision
end Attach
end BUFM.LLC
end


/- Source CQRead.lean -/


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

open Completions PlaceRing StringLabel SinglePlace.BaseChange
open LocalIndices LocalIndices.Roster LocalWD.SplitPair
open DefiniteCatalogue DefiniteCatalogue.Intrinsic FullComponents FiniteVector

variable [IsGalois F K] {Q : FieldView F K}
  {C₀ : Primes.Catalogue (∅ : Set (Place F)) ↥(∅ : Set (Place F))}
  {R : Roster C₀ (ULift.{u} (Fin n)) Q}
  [Nonempty (ULift.{u} (Fin n))] {E : Arithmetic.{u}} {hR : usualCharts R}
  {P : RationalChart R} {Ξ : InertDecompositions R}

open Published.CuspidalModel.Adelic.CyclicForms.Journal.Length
open LocalFactors LocalSupport Isobaric LocalWD.Parameter
open LocalWeil Control.Adeles
variable {b : Place F}

open Jacquet.Parabolic

def powers (b : Place F) (z : Ix.{u} n → ℂ) : ℕ → ULift.{u} ℂ :=
  sphericalValues (ComplexRoots.root complexLift.toRingHom b) (fun i ↦ complexLift (z i))

theorem powers_pair {y : Place K} (hy : y ∈ splitPlaces Q)
    (E : Arithmetic.{u}) (z : Ix.{u} n → ℂ) (hz : ∀ i, z i ≠ 0) :
    let b := Reduction.below F y
    powers b z n ≠ 0 ∧
    powers b z 1 = complexLift (Potential.normPower y n * ∑ i, z i) ∧
    powers b z (n-1) / powers b z n = complexLift (Potential.normPower y n * ∑ i, (z i)⁻¹) := by
  let b := Reduction.below F y
  let u i := complexLift.{u} (z i)
  let w := ComplexRoots.root complexLift.{u}.toRingHom b
  have he : Fintype.card (Ix.{u} n) = n := by simp [Ix]
  have hu (i) : u i ≠ 0 := by simpa only [u,map_ne_zero_iff _ complexLift.injective] using hz i
  have hn : 0 < n := he ▸ Fintype.card_pos
  have h : complexLift.{u} (Potential.normPower y n) = w.val ^ (n - 1) := by
    have hv : Primes.norm y = Primes.norm b := norm_same E hy rfl
    rw [Potential.normPower_eq y hn,LocalWD.factor,Units.val_pow_eq_pow_val,map_pow]
    change complexLift.{u} ((Real.sqrt (Primes.norm y) : ℝ) : ℂ) ^ _ = _
    rw [hv]
    rfl
  have h₀ := central_spherical w u
  have h₁ := first_spherical w u
  have h₂ := opposite_spherical w u hu
  rw [he] at h₀ h₁ h₂
  dsimp only
  refine ⟨h₀.trans_ne (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hu i)),?_,?_⟩
  · rw [map_mul,h,map_sum]
    exact h₁
  · rw [map_mul,h,map_sum]
    simp only [map_inv₀]
    exact h₂

#print axioms powers_pair

end Precision
end Attach
end BUFM.LLC
end


/- Source CQValue.lean -/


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

open Completions PlaceRing StringLabel SinglePlace.BaseChange
open LocalIndices LocalIndices.Roster LocalWD.SplitPair
open DefiniteCatalogue DefiniteCatalogue.Intrinsic FullComponents FiniteVector

variable [IsGalois F K] {Q : FieldView F K}
  {C₀ : Primes.Catalogue (∅ : Set (Place F)) ↥(∅ : Set (Place F))}
  {R : Roster C₀ (ULift.{u} (Fin n)) Q}
  [Nonempty (ULift.{u} (Fin n))] {E : Arithmetic.{u}} {hR : usualCharts R}
  {P : RationalChart R} {Ξ : InertDecompositions R}

open Published.CuspidalModel.Adelic.CyclicForms.Journal.Length
open LocalFactors LocalSupport Isobaric LocalWD.Parameter
open LocalWeil Control.Adeles
variable {b : Place F}

open Jacquet.Parabolic
def oriented (Q : FieldView F K) (y : Place K) (n : ℕ) (s : ℕ → ULift.{u} ℂ) :
    ULift.{u} ℂ :=
  if y = selectedPrime Q (Reduction.below F y) then s 1 else s (n - 1) / s n

theorem ordinary_value (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (E : Arithmetic.{u}) (hR : usualCharts R)
    (d : localSource R) (y : Place K) (hy : y ∈ splitPlaces Q)
    (hf : HasFixed ((d.parts (Reduction.below F y)).r.comp
      (R.B.K (Reduction.below F y)).subtype)) :
    let b := Reduction.below F y
    let h : SplitAt Q b := hy
    ∃ z : Ix.{u} n → ℂ, TransferSatake.test (b:=b) (inChart h (d.parts b)) z ∧
      powers b z n ≠ 0 ∧
      splitValue Y D E hR d y hy = D.j (complexLift.symm (oriented Q y n (powers b z))) := by
  let b := Reduction.below F y
  let h : SplitAt Q b := hy
  let G := sourceParameter Y.correspondence hR h (d.parts b)
  obtain ⟨hu,z,ht,hz,hv,hi⟩ := source_values Y hR h hf
  obtain ⟨hc,h₁,h₂⟩ := powers_pair hy E z hz
  refine ⟨z,ht,hc,?_⟩
  have he : (SplitPair.pull E h G _ (above_selected Q b)).r
      (frob (reference (selectedPrime Q b)))⁻¹ = G.r (frob (reference b))⁻¹ :=
    on_geometric E h G hu (above_selected Q b)
  dsimp only [splitValue,splitMatrix,oriented]
  change (G.r (frob (reference b))⁻¹).val.trace = _ at hv
  change (G.r (frob (reference b))⁻¹)⁻¹.val.trace = _ at hi
  rw [he]
  split
  · rw [hv,h₁,RingEquiv.symm_apply_apply]
  · rw [hi,h₂,RingEquiv.symm_apply_apply]

#print axioms ordinary_value

end Precision
end Attach
end BUFM.LLC
end

