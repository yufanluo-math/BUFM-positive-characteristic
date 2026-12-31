import CARealize
import CoreBatch10213
import CoreBatch16182
import CoreBatch16185

/- Source CABase.lean -/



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
open Matrix PositiveBG PositiveBG.TraceCriterion
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {r : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

open Filter
namespace Precision
variable {R : Type u} [CommRing R] (I : Ideal R)
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {H : Type u} [Group H]

open Primes Reduction SinglePlace SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {K : Type u} [Field K] [NumberField K]
   {T : Set (Place K)} {a : Place K → R}
   {s : ∀ m, GK K →* GL ι (R ⧸ I ^ m)}

open IsLocalRing Scaling
variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [IsDomain R] [IsDiscreteValuationRing R]

theorem compact_complete : IsAdicComplete (maximalIdeal R) R := by
  let I := maximalIdeal R
  refine { (inferInstance : IsHausdorff I R) with prec' := ?_ }
  intro f hf
  let S : ℕ → Set R := fun n ↦ (q I n) ⁻¹' {q I n (f n)}
  have hc (m : ℕ) : IsClosed (S m) := closed_fiber _ _
  have hd (m : ℕ) : S (m+1) ⊆ S m := by
    intro x hx
    change q I (m+1) x = q I (m+1) (f (m+1)) at hx
    change q I m x = q I m (f m)
    have ht := (mod_iff I _ _ m).mp (hf (Nat.le_succ m))
    rw [ht,← down_q I (Nat.le_succ m),hx,down_q]
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hd
      (fun m ↦ ⟨f m,rfl⟩) (hc 0).isCompact hc
  exact ⟨x,fun m ↦ (mod_iff I _ _ m).mpr (Eq.symm (Set.mem_iInter.mp hx m))⟩

variable [TopologicalSpace k]

structure Order (k : Type u) [Field k] [TopologicalSpace k] where
  D : Type u
  [ring : CommRing D]
  [domain : IsDomain D]
  [dvr : IsDiscreteValuationRing D]
  [top : TopologicalSpace D]
  [tr : IsTopologicalRing D]
  [haus : T2Space D]
  [compact : CompactSpace D]
  i : D →+* k
  inj : Function.Injective i
  cont : Continuous i

attribute [instance] Order.ring Order.domain Order.dvr Order.top Order.tr Order.haus Order.compact

def Realized (ι : Type u) [Fintype ι] [DecidableEq ι] (b : Place K → k) : Prop :=
  ∃ σ : GK K →* GL ι k, SingleBlock.Semisimple σ.range ∧ (Continuous fun g ↦ (σ g).val) ∧
    ∀ᶠ v in cofinite, (σ (reference v).φ⁻¹).val.trace = b v

/-- One finite exceptional set for all precisions. No maps between
the finite representations are required. -/
def FiniteTraces (ι : Type u) [Fintype ι] [DecidableEq ι] (b : Place K → k) : Prop :=
  ∃ (A : Order k) (T : Set (Place K)) (a : Place K → A.D)
    (t : ∀ m, GK K →* GL ι (A.D ⧸ maximalIdeal A.D ^ m)),
    Samples (maximalIdeal A.D) T a t ∧ ∀ v ∉ T, A.i (a v) = b v

theorem FiniteTraces.realized [CharZero k] [IsTopologicalRing k] (C : Chebotarev K)
    {b : Place K → k} (h : FiniteTraces ι b) : Realized ι b := by
  obtain ⟨A,T,a,t,h,he⟩ := h
  haveI := compact_complete (R:=A.D)
  obtain ⟨σ,hs,hc,ha,_⟩ := realize C A.i A.cont h
  refine ⟨σ,hs,hc,eventually_cofinite.mpr (h.finite.subset ?_)⟩
  intro v hv
  by_contra hn
  exact hv ((ha v hn).trans (he v hn))

#print axioms FiniteTraces.realized

end Precision
end Attach
end BUFM.LLC
end


/- Source CADescend.lean -/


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
open Matrix PositiveBG PositiveBG.TraceCriterion
variable {k V G : Type u} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {r : G →* Module.End k V} {U W : Submodule k V} {x y : V} {A B : Module.End k V}

open Filter
namespace Precision
variable {R : Type u} [CommRing R] (I : Ideal R)
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {H : Type u} [Group H]

open Primes Reduction SinglePlace SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {K : Type u} [Field K] [NumberField K]
   {T : Set (Place K)} {a : Place K → R}
   {s : ∀ m, GK K →* GL ι (R ⧸ I ^ m)}

open IsLocalRing Scaling
variable [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] [IsAlgClosed k]
    [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] [Finite (ResidueField R)]
    [TopologicalSpace R] [CompactSpace R] [Algebra R k] [Algebra.IsAlgebraic R k]

theorem integral_form (hi : Function.Injective (algebraMap R k)) (hc : Continuous (algebraMap R k))
    (σ : GK K →* GL ι k) (hs : Continuous fun g ↦ (σ g).val) :
    ∃ (A : Order k) (t : GK K →* Matrix ι ι A.D),
      (∀ g, (σ g).val.trace = A.i (t g).trace) ∧
      ∀ m, IsLocallyConstant (fun g ↦ (q (maximalIdeal A.D) m).mapMatrix (t g)) := by
  haveI := top_group (K:=K)
  haveI := compact_galois (K:=K)
  let r := (Units.coeHom _).comp σ
  have hr (i j) : Continuous fun g ↦ r g i j :=
    (continuous_apply j).comp ((continuous_apply i).comp hs)
  obtain ⟨L,B,hB⟩ := finite_definition hi hc hr
  haveI : Infinite B.D :=
    ⟨fun h ↦ IsDiscreteValuationRing.not_isField B.D (Finite.isField_of_domain B.D)⟩
  obtain ⟨u,hu,hm⟩ := scale B.cont r hr hB
  obtain ⟨t,X,hx⟩ := integral B.i r B.injective hu hm
  have ht := integral_continuous B.injective B.cont hr hx
  let A : Order k := { D := B.D, i := B.i, inj := B.injective, cont := B.cont }
  refine ⟨A,t,?_,precision ht⟩
  intro g
  change (r g).trace = B.i (t g).trace
  rw [hx,Matrix.trace_mul_cycle,X.inv_val,one_mul,map_trace]

theorem Realized.finite (hi : Function.Injective (algebraMap R k))
    (hc : Continuous (algebraMap R k)) {b : Place K → k} (h : Realized ι b) :
    FiniteTraces ι b := by
  obtain ⟨σ,_,hs,he⟩ := h
  obtain ⟨A,t,ht,hl⟩ := integral_form hi hc σ hs
  let S := {v | ¬ (σ (reference v).φ⁻¹).val.trace = b v}
  let a : Place K → A.D := fun v ↦ (t (reference v).φ⁻¹).trace
  let w (m : ℕ) := (((q (maximalIdeal A.D) m).mapMatrix (m:=ι)).toMonoidHom.comp t).toHomUnits
  refine ⟨A,S,a,w,⟨eventually_cofinite.mp he,?_,?_⟩,?_⟩
  · intro m
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    exact ((hl m).eventually_eq g).mono fun x hx ↦ Units.ext hx
  · intro v _ m
    exact map_trace (q (maximalIdeal A.D) m) (t (reference v).φ⁻¹)
  intro v hv
  exact (ht _).symm.trans (Classical.byContradiction hv)

#print axioms Realized.finite

end Precision
end Attach
end BUFM.LLC
end


/- Source CAFinite.lean -/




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

noncomputable def values (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (v : Place K) : Closure V.D :=
  D.j (Potential.normPower v (Fintype.card ι) *
    (((Y.packets.spectrum.systems K _).finitePart x).raw v).val.trace)

def FiniteHecke (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) : Prop :=
  letI := Valued.mk' D.A.valuation
  FiniteTraces ι (values (ι:=ι) Y D x)

theorem finite_iff (C : Chebotarev K) :
    FiniteHecke (ι:=ι) Y D x ↔ SeenFrobenius (ι:=ι) Y D x (fun _ ↦ True) := by
  letI := Valued.mk' D.A.valuation
  letI := TopologicalSpace.induced (algebraMap V.D (Closure V.D)) inferInstance
  obtain ⟨hC,_,_,hc⟩ := D.topology
  haveI := closure_algebraic V.D
  constructor
  · intro h
    obtain ⟨s,hs,hc',hf⟩ := FiniteTraces.realized C
      (show FiniteTraces ι (values (ι:=ι) Y D x) from h)
    exact ⟨s,hs,hc',hf,trivial⟩
  · rintro ⟨s,hs,hc',hf,_⟩
    exact Realized.finite (closure_injective V.D) hc
      (show Realized ι (values (ι:=ι) Y D x) from ⟨s,hs,hc',hf⟩)

theorem finite_of_normalized [Fact p.Prime] (h : NormalizedWD Y D x σ) :
    FiniteHecke (ι:=ι) Y D x := by
  letI := Valued.mk' D.A.valuation
  letI := TopologicalSpace.induced (algebraMap V.D (Closure V.D)) inferInstance
  obtain ⟨hC,_,_,hc⟩ := D.topology
  haveI := closure_algebraic V.D
  exact Realized.finite (closure_injective V.D) hc
    (show Realized ι (values (ι:=ι) Y D x) from ⟨σ,h.semi,h.continuous,h.trace⟩)

#print axioms finite_iff
#print axioms finite_of_normalized

end Precision
end Attach
end BUFM.LLC
end

