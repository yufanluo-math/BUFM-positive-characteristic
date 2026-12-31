import CEGlobal
import CGMatrix
import CoreBatch00708
import Mathlib.Topology.DenseEmbedding

/- Source CHLimit.lean -/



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
open Filter Topology Set Matrix PositiveBG
namespace Scalar
variable {k G : Type u} [Field k] [TopologicalSpace k] [Group G]
  {X : Type v} {Y : Type w} [TopologicalSpace Y] {i : X → Y} {a : X → k}

noncomputable def continuation (i : X → Y) (a : X → k) (y : Y) : k :=
  limUnder (comap i (𝓝 y)) a

def interpolates (i : X → Y) (a : X → k) : Prop :=
  ∀ y, ∃ r, Tendsto a (comap i (𝓝 y)) (𝓝 r)

theorem interpolates.continuous [T3Space k] (h : interpolates i a) (hi : DenseRange i) :
    Continuous (continuation i a) := by
  letI := TopologicalSpace.induced i inferInstance
  have hd : IsDenseInducing i := ⟨⟨rfl⟩,hi⟩
  exact hd.continuous_extend h

theorem interpolates.exact [T2Space k] (h : interpolates i a) (hi : DenseRange i) (x : X) :
    continuation i a (i x) = a x := by
  letI := TopologicalSpace.induced i inferInstance
  have hd : IsDenseInducing i := ⟨⟨rfl⟩,hi⟩
  obtain ⟨r,hr⟩ := h (i x)
  have e := hd.extend_eq_of_tendsto hr
  rw [← hd.nhds_eq_comap] at hr
  exact e.trans (tendsto_nhds_unique (hr.mono_left (pure_le_nhds x)) (tendsto_pure_nhds a x))

theorem of_continuous [T2Space k] (hi : DenseRange i) {t : Y → k} (ht : Continuous t)
    (he : ∀ x, t (i x) = a x) :
    interpolates i a ∧ continuation i a = t := by
  letI := TopologicalSpace.induced i inferInstance
  have hd : IsDenseInducing i := ⟨⟨rfl⟩,hi⟩
  refine ⟨fun y ↦ ⟨t y,?_⟩,hd.extend_unique he ht⟩
  rw [show a = t ∘ i from (funext he).symm]
  exact ht.continuousAt.tendsto.comp tendsto_comap

end Scalar
end Attach
end BUFM.LLC
end


/- Source CHPoints.lean -/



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
open Filter Topology Set Matrix PositiveBG
namespace Scalar
variable {k G : Type u} [Field k] [TopologicalSpace k] [Group G]
  {X : Type v} {Y : Type w} [TopologicalSpace Y] {i : X → Y} {a : X → k}

open Primes Reduction SinglePlace SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
  {S : Set (Place K)} {b : Place K → k}

abbrev Samples (S : Set (Place K)) := {v : Place K // v ∉ S} × GK K

noncomputable def point (S : Set (Place K)) (v : Samples S) : GK K :=
  v.2 * (reference v.1.val).φ⁻¹ * v.2⁻¹

noncomputable def traceAt (S : Set (Place K)) (b : Place K → k) (v : Samples S) : k := b v.1.val

theorem points_dense (C : Chebotarev K) (hS : S.Finite) : DenseRange (point S) := by
  change Dense (Set.range _)
  rw [dense_iff_inter_open]
  intro U hu he
  have h : atOne (fun z : Frobenius K ↦ z = reference z.v ∧ z.v ∉ S) :=
    ⟨S,hS,fun v hv ↦ ⟨reference v,rfl,rfl,hv⟩⟩
  obtain ⟨z,g,⟨hz,ht⟩,hh⟩ := C.oneLift h hu he
  exact ⟨_,hh,⟨(⟨z.v,ht⟩,g),by unfold point;dsimp only;rw [← hz]⟩⟩

noncomputable def extrapolate (S : Set (Place K)) (b : Place K → k) : GK K → k :=
  continuation (point S) (traceAt S b)

theorem value_at [T2Space k] (C : Chebotarev K) (hS : S.Finite)
    (h : interpolates (point S) (traceAt S b)) :
    ∀ v ∉ S, extrapolate S b (reference v).φ⁻¹ = b v := by
  intro v hv
  have he := h.exact (points_dense C hS) (⟨v,hv⟩,1)
  simpa only [extrapolate,point,inv_one,mul_one,one_mul,traceAt] using he

theorem limits [T2Space k] (C : Chebotarev K) (hS : S.Finite) {t : GK K → k}
    (ht : Continuous t) (h : ∀ x y, t (x*y) = t (y*x))
    (he : ∀ v ∉ S, t (reference v).φ⁻¹ = b v) :
    interpolates (point S) (traceAt S b) ∧ extrapolate S b = t := by
  refine of_continuous (points_dense C hS) ht ?_
  rintro ⟨⟨v,hv⟩,g⟩
  change t (g * (reference v).φ⁻¹ * g⁻¹) = b v
  rw [h,inv_mul_cancel_left]
  exact he _ hv

end Scalar
end Attach
end BUFM.LLC
end


/- Source CHRead.lean -/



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
open Filter Topology Set Matrix PositiveBG
namespace Scalar
variable {k G : Type u} [Field k] [TopologicalSpace k] [Group G]
  {X : Type v} {Y : Type w} [TopologicalSpace Y] {i : X → Y} {a : X → k}

open Primes Reduction SinglePlace SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
  {S : Set (Place K)} {b : Place K → k}

def from_primes (n : ℕ) (b : Place K → k) (P : (GK K → k) → Prop) : Prop :=
  ∃ S : Set (Place K), S.Finite ∧ interpolates (point S) (traceAt S b) ∧
    Criteria (extrapolate S b) n ∧ P (extrapolate S b)

theorem from_primes_iff [CharZero k] [IsAlgClosed k] [T2Space k] [IsTopologicalRing k]
    (C : Chebotarev K) {P : (GK K → k) → Prop} :
    from_primes (Fintype.card ι) b P ↔ Precision.Represents ι b P := by
  haveI := top_group (K:=K)
  constructor
  · rintro ⟨S,hS,h,hc,hP⟩
    have ht : Continuous (extrapolate S b) := h.continuous (points_dense C hS)
    obtain ⟨s,hs,hs',he⟩ := (criteria_iff (ι:=ι)).mp ⟨hc,ht⟩
    refine ⟨s,hs,hs',eventually_cofinite.mpr (hS.subset ?_),?_⟩
    · intro v hv
      by_contra hn
      exact hv ((he _).trans (value_at C hS h v hn))
    · rw [funext he]
      exact hP
  rintro ⟨s,hs,hc,he,hP⟩
  let t : GK K → k := fun g ↦ (s g).val.trace
  obtain ⟨ht,hc'⟩ := (criteria_iff (t:=t) (ι:=ι)).mpr ⟨s,hs,hc,fun _ ↦ rfl⟩
  let S := {v : Place K | ¬ t (reference v).φ⁻¹ = b v}
  have hS : S.Finite := eventually_cofinite.mp he
  obtain ⟨h,h'⟩ := limits (b:=b) C hS hc' ht.central (fun v hv ↦ not_not.mp hv)
  rw [← h'] at ht
  exact ⟨S,hS,h,ht,by rw [h'];exact hP⟩

#print axioms from_primes_iff

end Scalar
end Attach
end BUFM.LLC
end


/- Source CHNormalized.lean -/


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

/-- Conditions on the values of the characteristic-zero Hecke traces.
No Galois representation is included in this predicate. -/
def ScalarWD (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) : Prop :=
  letI := Valued.mk' D.A.valuation
  Scalar.from_primes (Fintype.card ι) (values (ι:=ι) Y D x) (Reads (ι:=ι) Y D x)

theorem scalarWD_iff (C : Chebotarev K) :
    ScalarWD (ι:=ι) Y D x ↔ ∃ t : GK K →* GL ι (Closure V.D), NormalizedWD Y D x t := by
  letI := Valued.mk' D.A.valuation
  change Scalar.from_primes _ _ _ ↔ _
  rw [Scalar.from_primes_iff (ι:=ι) C]
  constructor
  · rintro ⟨s,hs,hc,_,hr⟩
    exact ⟨s,normalized_iff.mpr ⟨hs,hc,hr⟩⟩
  · rintro ⟨s,hs⟩
    exact ⟨s,hs.semi,hs.continuous,hs.trace,(normalized_iff.mp hs).2.2⟩

def ScalarFrobenius (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) : Prop :=
  letI := Valued.mk' D.A.valuation
  Scalar.from_primes (Fintype.card ι) (values (ι:=ι) Y D x) (fun _ ↦ True)

theorem scalarFrobenius_iff (C : Chebotarev K) :
    ScalarFrobenius (ι:=ι) Y D x ↔ SeenFrobenius (ι:=ι) Y D x (fun _ ↦ True) := by
  letI := Valued.mk' D.A.valuation
  exact Scalar.from_primes_iff (ι:=ι) C

#print axioms scalarWD_iff
#print axioms scalarFrobenius_iff

end Precision
end Attach
end BUFM.LLC
end

