import BUFM.DisjointFields
import CLTransfer
import CoreBatch10387
import CoreBatch10924
import Packed743.B0016
import Packed743.B0078

/- Source CMProtect.lean -/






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

open IntermediateField LargeResidual

theorem images {G M T : Type u} [Group G] [Group M] [Group T] (f : G →* M) (g : T →* G)
    (h : g.range ⊔ f.ker = ⊤) : (f.comp g).range = f.range := by
  rw [MonoidHom.range_comp]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  have hb : f.ker.map f ≤ g.range.map f := by
    rintro _ ⟨x,hx,rfl⟩
    rw [MonoidHom.mem_ker.mp hx]
    exact Subgroup.one_mem _
  have he : (⊤ : Subgroup G).map f = g.range.map f := by
    rw [←h,Subgroup.map_sup,sup_eq_left.mpr hb]
  rw [←he]
  rintro _ ⟨x,rfl⟩
  exact ⟨x,Subgroup.mem_top x,rfl⟩

theorem protects {G : Type u} [Group G] (f : GK K →* G) (hf : IsLocallyConstant f)
    (C : AlgebraicField K) [FiniteDimensional K C] :
    ∃ B : AlgebraicField K, FiniteDimensional K B ∧ IsGalois K B ∧ C ≤ B ∧
      ∀ N : AlgebraicField K, N.LinearDisjoint B →
      (f.comp (FieldView.fromSubfield N).emb).range = f.range := by
  have ho : IsOpen (f.ker : Set (GK K)) := hf.isOpen_fiber 1
  obtain ⟨hR,_⟩ := finite_galois ho (inferInstance : f.ker.Normal)
  let U : AlgebraicField K := C ⊔ fixedField f.ker
  haveI : FiniteDimensional K U := finiteDimensional_sup C _
  let B := normalClosure K U (AlgebraicClosure K)
  haveI : FiniteDimensional K B := by unfold B; infer_instance
  haveI : IsGalois K B := by unfold B; infer_instance
  refine ⟨B,inferInstance,inferInstance,le_sup_left.trans (le_normalClosure U),?_⟩
  intro N hN
  apply images
  apply Avoidance.sup_top ho
  rw [FieldView.natural_range]
  exact (hN.of_le_right (le_sup_right.trans (le_normalClosure U))).inf_eq_bot

theorem protect_residual (D : Coefficient.Comparison V.D) (C : AlgebraicField K)
    [FiniteDimensional K C] (hc : letI := Valued.mk' D.A.valuation
      Continuous fun g ↦ (scalarExtension (base V) r g).val) :
    let t := geometric (LargeResidual.reduction r)
    ∃ B : AlgebraicField K, FiniteDimensional K B ∧ IsGalois K B ∧ C ≤ B ∧
      ∀ N : AlgebraicField K, N.LinearDisjoint B →
      (t.comp (FieldView.fromSubfield N).emb).range = t.range := by
  have hi : Function.Injective (algebraMap V.D (Closure V.D)) :=
    (base V).injective.comp (IsFractionRing.injective V.D (FractionRing V.D))
  obtain ⟨f,hf⟩ := IntegralModels.residue_extension V.D (Closure V.D) hi
  exact protects _ (Polarization.representation_lc D hf hc) C

#print axioms protect_residual

end Precision
end Attach
end BUFM.LLC
end


/- Source CMGram.lean -/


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

open Patch LargeResidual IntegralModels IsLocalRing

theorem integral_minor (hs : SingleBlock.Simple (geometric (LargeResidual.reduction r)).range) :
    ∃ X Y : ι × ι → GK K, IsUnit (gram (fun g ↦ (r g).val.trace) X Y).det := by
  obtain ⟨X,Y,h⟩ := Blocks.minor hs
  refine ⟨X,Y,isUnit_of_map_unit (residue V.D) _
    (isUnit_of_map_unit (algebraMap (ResidueField V.D) (AlgebraicClosure (ResidueField V.D))) _ ?_)⟩
  rw [RingHom.map_det,RingHom.map_det]
  convert h using 3
  ext i j
  change algebraMap _ _ (residue V.D ((r (X i * Y j)).val.trace)) = _
  rw [AddMonoidHom.map_trace,AddMonoidHom.map_trace]
  rfl

omit [Fact p.Prime] [CharZero V.D] in
theorem congruent_det {I : Type v} [Fintype I] [DecidableEq I]
    (D : Coefficient.Comparison V.D) {M : Matrix I I V.D} {T : Matrix I I (Closure V.D)}
    (hM : IsUnit M.det)
    (ht : ∀ i j, D.A.valuation (T i j - algebraMap V.D (Closure V.D) (M i j)) < 1) :
    IsUnit T.det := by
  let f : V.D →+* D.A := (algebraMap V.D (Closure V.D)).codRestrict D.A.toSubring D.bounded
  let t : Matrix I I D.A := Matrix.of fun i j ↦ f (M i j) +
    ⟨T i j - algebraMap V.D (Closure V.D) (M i j),
      (D.A.valuation_le_one_iff _).mp (ht i j).le⟩
  have hT : D.A.subtype.mapMatrix t = T := by
    ext i j
    change algebraMap V.D (Closure V.D) (M i j) +
      (T i j - algebraMap V.D (Closure V.D) (M i j)) = _
    exact add_sub_cancel _ _
  have he : (residue D.A).mapMatrix t = (residue D.A).mapMatrix (f.mapMatrix M) := by
    ext i j
    apply sub_eq_zero.mp
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.map_apply,
      ← map_sub, residue_eq_zero_iff]
    change f (M i j) + _ - f (M i j) ∈ _
    rw [add_sub_cancel_left,D.A.valuation_lt_one_iff]
    exact ht i j
  rw [←hT,←RingHom.map_det]
  apply IsUnit.map
  apply isUnit_of_map_unit (residue D.A)
  rw [RingHom.map_det,he,←RingHom.map_det,←RingHom.map_det]
  exact (hM.map f).map _

#print axioms integral_minor
#print axioms congruent_det

end Precision
end Attach
end BUFM.LLC
end


/- Source CMNear.lean -/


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

theorem residual_position {I : Type u} [Fintype I] {d b : I → ℕ}
    (D : Coefficient.Comparison V.D)
    (hd : ∀ i, 0 < d i) (hb : ∀ i, 0 < b i)
    (hn : (∑ i, d i * b i) = Fintype.card ι)
    (hs : SingleBlock.Simple (geometric (LargeResidual.reduction r)).range)
    (T : ∀ i, Fin (b i) → GK K →* Matrix (Fin (d i)) (Fin (d i)) (Closure V.D))
    (ht : ∀ g, D.A.valuation ((∑ i, ∑ j, (T i j g).trace) -
      algebraMap V.D (Closure V.D) (r g).val.trace) < 1) :
    Subsingleton I ∧ ∀ i, b i = 1 := by
  obtain ⟨X,Y,h⟩ := integral_minor hs
  let f := fun g ↦ ∑ i, ∑ j, (T i j g).trace
  have h' : IsUnit (gram f X Y).det := congruent_det D h (fun i j ↦ ht (X i * Y j))
  let J := Σ i, Fin (b i)
  let d' : J → ℕ := fun x ↦ d x.1
  have H := Blocks.bound (d:=d') (t:=f) (fun i ↦ T i.1 i.2)
    (fun g ↦ (Fintype.sum_sigma (fun j : J ↦ (T j.1 j.2 g).trace)).symm) X Y
  rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr h'),Fintype.card_prod,←sq] at H
  have he : (∑ j, d' j) = Fintype.card ι := by
    rw [←hn]
    simp [d',J,Fintype.sum_sigma,mul_comm]
  rw [←he] at H
  exact Blocks.collapse hb (Blocks.one_of_squares (d:=d') (fun j ↦ hd j.1) H)

omit [Fact p.Prime] [CharZero V.D] in
theorem dense_near {T : Type v} {x : T → GK K} (D : Coefficient.Comparison V.D)
    (hd : DenseRange x) {t : GK K → Closure V.D}
    (hc : letI := Valued.mk' D.A.valuation
          Continuous t)
    (ht : ∀ y, D.A.valuation (t (x y)) < 1) (g : GK K) :
    D.A.valuation (t g) < 1 := by
  letI := Valued.mk' D.A.valuation
  have h : Tendsto (fun z ↦ t g - t z) (𝓝 g) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x:=t g)).sub (hc.tendsto g)
  have hn : {y | D.A.valuation y < 1} ∈ 𝓝 (0:Closure V.D) :=
    Valued.mem_nhds_zero.mpr ⟨1,fun _ a ↦ a⟩
  obtain ⟨y,hy⟩ := hd.mem_nhds (h hn)
  change D.A.valuation (t g - t (x y)) < 1 at hy
  have H := lt_of_le_of_lt (D.A.valuation.map_add _ _) (max_lt hy (ht y))
  rwa [sub_add_cancel] at H

#print axioms residual_position
#print axioms dense_near

end Precision
end Attach
end BUFM.LLC
end


/- Source CMFamily.lean -/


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

def frequent (U : Set (Place K)) : Prop :=
  ∀ S : Set (Place K), S.Finite → DenseRange (Scalar.point (S ∪ Uᶜ))

theorem frequent_univ (E : ArtinInputs.{u}) : frequent (K:=K) Set.univ := by
  intro S hS
  apply Scalar.points_dense (E.split K)
  simpa only [Set.compl_univ,Set.union_empty] using hS

theorem global_terms
    (D : Coefficient.Comparison V.D) (hr : CMAttachment Φ Y A)
    (B : ∀ (F : Type u) [Field F] [NumberField F], Y.symbols.FiniteLaw F)
    (h : RealPart F j) (l : Y.localAndDefinite)
    (m : SatakeChoice.Independence Y.system) (E : ArtinInputs.{u})
    (ha : ∀ s, Antitone (a s)) (hw : L.matchesWeight a) :
    ∃ T : ∀ i, Fin (L.block i).b → GK K →*
      Matrix (Fin (L.block i).a) (Fin (L.block i).a) (Closure V.D),
      (letI := Valued.mk' D.A.valuation
       Continuous fun g ↦ ∑ i, ∑ j, (T i j g).trace) ∧
      ∀ᶠ v : Place K in cofinite, (∑ i, ∑ j, (T i j (reference v).φ⁻¹).trace) =
        D.j (Potential.normPower v n * atBlocks L v) := by
  let G := PlaceRing.DirectArtin.Global Y.symbols.family
    (PlaceRing.DirectArtin.LocalSymbols.assembled B E.split)
  let I : QuadraticReciprocity.{u} := GlobalArtin.Quadratic.reciprocity G E.split
  choose T ht hi using attach_slot D hr ((G.symbol K).imaginary h.imaginary).toGlobalSymbol
    I h l m E ha hw
  letI := Valued.mk' D.A.valuation
  refine ⟨T,continuous_finset_sum _ (fun i _ ↦ continuous_finset_sum _ (fun j _ ↦ ht i j)),?_⟩
  filter_upwards [eventually_all.mpr (fun i ↦ eventually_all.mpr (hi i))] with v hv
  simp only [atBlocks, Finset.mul_sum,map_sum,hv]

omit [Fact p.Prime] [CharZero V.D] in
theorem frequent_congruence
    (D : Coefficient.Comparison V.D) {f : GK K → Closure V.D} {U : Set (Place K)}
    {w : Place K → Closure V.D}
    (hf : letI := Valued.mk' D.A.valuation
          Continuous f)
    (hc : ∀ a b, f (a*b*a⁻¹) = f b)
    (hu : frequent U)
    (ht : ∀ᶠ v : Place K in cofinite, f (reference v).φ⁻¹ = w v)
    (hm : ∀ᶠ v : Place K in cofinite, v ∈ U → D.A.valuation (w v) < 1) :
    ∀ g, D.A.valuation (f g) < 1 := by
  apply dense_near D (hu _ (eventually_cofinite.mp (ht.and hm))) hf
  rintro ⟨⟨v,hv⟩,g⟩
  have he := not_not.mp (fun h ↦ hv (.inl h))
  have hw := not_not.mp (fun h ↦ hv (.inr h))
  change D.A.valuation (f (g * (reference v).φ⁻¹ * g⁻¹)) < 1
  rw [hc,he.1]
  exact he.2 hw

#print axioms global_terms
#print axioms frequent_congruence

end Precision
end Attach
end BUFM.LLC
end


/- Source CMFirst.lean -/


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

variable {U : Set (Place K)}

omit [Fact p.Prime] [CharZero V.D] in
theorem trace_lift (r : GK K →* GL ι V.D) (g : GK K) :
    algebraMap V.D (Closure V.D) (r g).val.trace =
      (scalarExtension (base V) r g).val.trace := by
  rw [AddMonoidHom.map_trace]
  rfl

def slotValue (D : Coefficient.Comparison V.D) (L : DiscreteFamily Y.packets.spectrum.catalogue K)
    (n : ℕ) (v : Place K) := D.j (Potential.normPower v n * atBlocks L v)

def target (r : GK K →* GL ι V.D) (v : Place K) :=
  (scalarExtension (base V) r (reference v).φ⁻¹).val.trace

def residualTest (D : Coefficient.Comparison V.D) (r : GK K →* GL ι V.D)
    (U : Set (Place K)) (L : DiscreteFamily Y.packets.spectrum.catalogue K) : Prop :=
  ∀ᶠ v : Place K in cofinite, v ∈ U →
    D.A.valuation (slotValue D L (Fintype.card ι) v - target r v) < 1

theorem first_test
    (hr : CMAttachment Φ Y A)
    (B : ∀ (F : Type u) [Field F] [NumberField F], Y.symbols.FiniteLaw F)
    (h : RealPart F j) (l : Y.localAndDefinite)
    (m : SatakeChoice.Independence Y.system) (E : ArtinInputs.{u})
    {a : Highest.Weight K (Fintype.card ι)}
    (ha : ∀ s, Antitone (a s)) (hw : L.matchesWeight a)
    (hs : SingleBlock.Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (hu : frequent U) (hf : residualTest D r U L) :
    Subsingleton L.I ∧ ∀ i, (L.block i).b = 1 := by
  obtain ⟨T,ht,he⟩ := global_terms D hr B h l m E ha hw
  refine residual_position D (fun i ↦ (L.block i).pos) (fun i ↦ (L.block i).length)
    (total_rank hw) hs T ?_
  letI := Valued.mk' D.A.valuation
  simp only [trace_lift]
  refine frequent_congruence D (ht.sub hc.matrix_trace) ?_ hu ?_ hf
  · intro x y
    simp only [component_class,trace_class]
  · filter_upwards [he] with v hv
    simp only [hv,slotValue,target]

#print axioms first_test

end Precision
end Attach
end BUFM.LLC
end


/- Source CMSeed.lean -/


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

open LargeResidual
variable {U : Set (Place K)}

/-- A single congruence modulo the maximal ideal suffices. No integral
model of any individual summand, and no lower bound on p, are required. -/
theorem seed [Nonempty ι]
    (hr : CMAttachment Φ Y A)
    (B : ∀ (F : Type u) [Field F] [NumberField F], Y.symbols.FiniteLaw F)
    (h : RealPart F j) (l : Y.localAndDefinite)
    (m : SatakeChoice.Independence Y.system) (E : ArtinInputs.{u})
    {a : Highest.Weight K (Fintype.card ι)}
    (ha : ∀ s, Antitone (a s)) (hw : L.matchesWeight a)
    (hs : SingleBlock.Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (hu : frequent U) (hf : residualTest D r U L) :
    ∃ π : (Y.factors.all K (Fintype.card ι)).Rep, CMFunctions A π ∧
      Highest.OfWeight (Y.packets.spectrum.systems K _).classes π (contra a) ∧
      ∀ v, values (ι:=ι) Y D π v = slotValue D L (Fintype.card ι) v := by
  obtain ⟨hI,hb⟩ := first_test hr B h l m E ha hw hs hc hu hf
  have hn := total_rank hw
  have hi : Nonempty L.I := by
    by_contra he
    have h' := Fintype.card_pos (α:=ι)
    rw [←hn] at h'
    rw [Finset.sum_eq_zero (fun i _ ↦ (he ⟨i⟩).elim)] at h'
    exact lt_irrefl _ h'
  let i := hi.some
  have he : (L.block i).a = Fintype.card ι := by
    rw [←hn,Fintype.sum_eq_single i (fun k hk ↦ (hk (hI.elim k i)).elim),hb,mul_one]
  let G := PlaceRing.DirectArtin.Global Y.symbols.family
    (PlaceRing.DirectArtin.LocalSymbols.assembled B E.split)
  let I : QuadraticReciprocity.{u} := GlobalArtin.Quadratic.reciprocity G E.split
  refine ⟨_,centre_cm (L:=L) I h A ⟨l.1,l.2.1⟩ m E i he,centre_weight hw ha i he (hb i),?_⟩
  intro v
  rw [slotValue,single_value v i hI (hb i),data_cast v i he]
  rfl

#print axioms seed

end Precision
end Attach
end BUFM.LLC
end


/- Source CMModel.lean -/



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

open LargeResidual IntegralModels IsLocalRing
variable {U : Set (Place K)}

omit [Fact p.Prime] in
theorem first_reduction [Nonempty ι]
    (D : Coefficient.Comparison V.D)
    (hs : SingleBlock.Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (σ g).val)
    (he : ∀ g, D.A.valuation ((σ g).val.trace -
      (scalarExtension (base V) r g).val.trace) < 1) :
    IntegralModels.Residual (geometric (LargeResidual.reduction r)) σ := by
  haveI := compact_galois (K:=K)
  refine ⟨CompactBasis.exists_model D hc,residue_extension _ _ (closure_injective V.D),?_⟩
  intro w hw f hf
  obtain ⟨T,hT⟩ := hw
  have ht (g : GK K) : (GeneralLinearGroup.map f (w g)).val.trace =
      (geometric (LargeResidual.reduction r) g).val.trace := by
    have h := trace_conjugate (hT g)
    rw [IntegralModels.trace_map] at h
    rw [IntegralModels.trace_map]
    change f _ = (GeneralLinearGroup.map (geometricMap V.D) (r g)).val.trace
    rw [IntegralModels.trace_map]
    rw [←hf _,←sub_eq_zero,←map_sub,D.reduction_zero hf]
    change D.A.valuation (((w g).val.trace).val -
      algebraMap V.D (Closure V.D) (r g).val.trace) < 1
    change ((w g).val.trace).val = (σ g).val.trace at h
    rw [trace_lift,h]
    exact he g
  obtain ⟨Q,hQ⟩ := SingleBlock.same_realization (r:=(GeneralLinearGroup.map f).comp w)
    Reduction.Density.image_spanning hs ht
  exact ⟨Q,fun g ↦ (mul_inv_eq_iff_eq_mul.mp (hQ g)).symm⟩

#print axioms first_reduction

end Precision
end Attach
end BUFM.LLC
end


/- Source CMLift.lean -/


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

open LargeResidual
variable {U : Set (Place K)}

variable [Nonempty ι]
    (hr : CMAttachment Φ Y A)
    (B : ∀ (F : Type u) [Field F] [NumberField F], Y.symbols.FiniteLaw F)
    (h : RealPart F j) (l : Y.localAndDefinite)
    (m : SatakeChoice.Independence Y.system) (E : ArtinInputs.{u})
    {a : Highest.Weight K (Fintype.card ι)}
    (ha : ∀ s, Antitone (a s)) (hw : L.matchesWeight a)
    (hs : SingleBlock.Simple (geometric (LargeResidual.reduction r)).range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (scalarExtension (base V) r g).val)
    (hu : frequent U)

include hr B h l m E ha hw hs hc hu

theorem lift_first (hf : residualTest D r U L) :
    ∃ π : (Y.factors.all K (Fintype.card ι)).Rep, CMFunctions A π ∧
      Highest.OfWeight (Y.packets.spectrum.systems K _).classes π (contra a) ∧
      (∀ v, values (ι:=ι) Y D π v = slotValue D L (Fintype.card ι) v) ∧
      ∃ σ : GK K →* GL ι (Closure V.D), NormalizedWD Y D π σ ∧
        IntegralModels.Residual (geometric (LargeResidual.reduction r)) σ := by
  obtain ⟨π,hp,hw',he⟩ := seed hr B h l m E ha hw hs hc hu hf
  have hp' := hp
  obtain ⟨H,i,n,o,s,H',_⟩ := hp'
  let Q := FieldView.choose H K
  obtain ⟨σ,hσ⟩ := (hr (ι:=ι) Q π (contra a)
    ⟨H'.real,H'.imaginary,H'.degree⟩ hp hw' V D).1
  refine ⟨π,hp,hw',he,σ,hσ,first_reduction D hs hσ.continuous ?_⟩
  letI := Valued.mk' D.A.valuation
  refine frequent_congruence D (hσ.continuous.matrix_trace.sub hc.matrix_trace) ?_ hu ?_ hf
  · intro x y
    simp only [trace_class]
  filter_upwards [hσ.trace] with v hv
  exact congrArg (fun z ↦ z - target r v) (hv.trans (he v))

theorem exact_first (hf : ∀ᶠ v : Place K in cofinite,
      v ∈ U → slotValue D L (Fintype.card ι) v = target r v) :
    ∃ π : (Y.factors.all K (Fintype.card ι)).Rep, CMFunctions A π ∧
      Highest.OfWeight (Y.packets.spectrum.systems K _).classes π (contra a) ∧
      frobeniusTrace Y D π (scalarExtension (base V) r) := by
  have ht : residualTest D r U L := by
    filter_upwards [hf] with v hv hU
    rw [hv hU,sub_self,map_zero]
    exact zero_lt_one
  obtain ⟨π,hp,hw',he,σ,hσ,_⟩ := lift_first hr B h l m E ha hw hs hc hu ht
  have h' := hσ.trace
  letI := Valued.mk' D.A.valuation
  have H : (fun g ↦ (σ g).val.trace) =
      (fun g ↦ (scalarExtension (base V) r g).val.trace) := by
    refine (hu _ (eventually_cofinite.mp (h'.and hf))).equalizer
      hσ.continuous.matrix_trace hc.matrix_trace ?_
    funext w
    rcases w with ⟨⟨v,hv⟩,g⟩
    have hv' := not_not.mp (fun h ↦ hv (.inl h))
    have hw₀ := not_not.mp (fun h ↦ hv (.inr h))
    simp only [Function.comp_apply,Scalar.point,trace_class]
    exact hv'.1.trans ((he v).trans (hv'.2 hw₀))
  refine ⟨π,hp,hw',?_⟩
  filter_upwards [h'] with v hv
  exact (congrFun H (reference v).φ⁻¹).symm.trans hv

#print axioms lift_first
#print axioms exact_first

end Precision
end Attach
end BUFM.LLC
end

