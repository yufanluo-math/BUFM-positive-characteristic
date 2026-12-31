import CAFinite
import CDRead

/- Source CEComplex.lean -/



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

local instance pair {E : Type u} [Field E] (e : ℂ ≃+* E) :
    RingHomInvPair (e : ℂ →+* E) (e.symm : E →+* ℂ) := RingHomInvPair.of_ringEquiv e
local instance reversePair {E : Type u} [Field E] (e : ℂ ≃+* E) :
    RingHomInvPair (e.symm : E →+* ℂ) (e : ℂ →+* E) :=
  RingHomInvPair.symm (e : ℂ →+* E) (e.symm : E →+* ℂ)

noncomputable def vectors {E : Type u} [Field E] (j : ℂ ≃+* E) (n : ℕ) :
    (Fin n → ℂ) ≃ₛₗ[(j : ℂ →+* E)] (Fin n → E) where
  toFun x := j ∘ x
  invFun y := j.symm ∘ y
  left_inv x := funext fun i ↦ j.symm_apply_apply (x i)
  right_inv y := funext fun i ↦ j.apply_symm_apply (y i)
  map_add' x y := funext fun i ↦ map_add j (x i) (y i)
  map_smul' a x := funext fun i ↦ map_mul j a (x i)

omit [NumberField K] in
theorem split_scalar {E : Type u} [Field E] (j : ℂ ≃+* E) {n : ℕ}
    {t : GK K →* Matrix (Fin n) (Fin n) E} (ht : Isobaric.CompletelyReducible t) :
    split (linear (Identified.complex j t)) := by
  let f := vectors j n
  let e := Submodule.orderIsoMapComap f
  have he (g) (x) : f (linear (Identified.complex j t) g x) = (t g) *ᵥ f x := by
    ext i
    change j (((t g).map j.symm *ᵥ x) i) = (t g *ᵥ (j ∘ x)) i
    simp only [mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,Function.comp_apply,
      RingEquiv.apply_symm_apply]
  intro U hu
  obtain ⟨W,hc,hw⟩ := ht (e U) (by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,hu g _ hx,he g x⟩)
  refine ⟨e.symm W,?_,e.isCompl_iff.mpr (by rw [e.apply_symm_apply]; exact hc)⟩
  intro g x hx
  change f (linear (Identified.complex j t) g x) ∈ W
  rw [he]
  exact hw g (f x) hx

omit [NumberField K] [CharZero V.D] in
theorem complex_trace (D : Coefficient.Comparison V.D) (σ : GK K →* GL ι (Closure V.D))
    (g : GK K) :
    (Identified.complex D.j (indexed σ) g).trace = D.j.symm (σ g).val.trace := by
  change (∑ i, D.j.symm ((σ g).val ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm i))) =
    D.j.symm (∑ i, (σ g).val i i)
  rw [map_sum]
  exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun i ↦ D.j.symm ((σ g).val i i))

theorem family_ss (Y : Published.CuspidalData.{u})
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (z : Frobenius K) :
    (((Y.packets.spectrum.systems K _).finitePart x).localAt z.v).FrobeniusSemisimple :=
  (Y.factors.all K _).frobenius Y.correspondence x z.v

end Precision
end Attach
end BUFM.LLC
end


/- Source CECompare.lean -/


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

def ReadsAt (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (t : GK K → Closure V.D)
    (z : Frobenius K) (hp : Primes.below z.v ≠ p) : Prop :=
  let H := Published.deriveTame.localTame.quotients K p Fact.out
  let e := WD.TameCoordinate.complex V D
  let Q := markedQuotient z hp
  LocalTrace.reads (LocalFormula.coordinates H e Q) (D.j.symm ∘ t)
    (shifted Y.symbols.family.weilSystem ((Y.packets.spectrum.systems K _).finitePart x) z)

def Reads (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) (t : GK K → Closure V.D) : Prop :=
  ∀ v : Place K, ∀ hp : Primes.below v ≠ p, ReadsAt (ι:=ι) Y D x t (reference v) hp

theorem compare_iff (hs : SingleBlock.Semisimple σ.range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (σ g).val)
    (z : Frobenius K) (hp : Primes.below z.v ≠ p) :
    wdMatch Y D x σ hc z hp ↔ ReadsAt (ι:=ι) Y D x (fun g ↦ (σ g).val.trace) z hp := by
  let H := Published.deriveTame.localTame.quotients K p Fact.out
  let e := WD.TameCoordinate.complex V D
  let Q := markedQuotient z hp
  have h := LocalFormula.laws H e Q hp
  have hi := LocalFormula.integral_mark H e Q hp
  have he := LocalTrace.match_iff Y.symbols.family.weilSystem (computed (t:=σ) hc Q hi) h.1 h.2
    (split_scalar D.j (complements hs)) _ (family_ss (ι:=ι) Y x z)
  simp only [complex_trace] at he
  exact he

theorem normalized_iff :
    NormalizedWD Y D x σ ↔ SingleBlock.Semisimple σ.range ∧
      (letI := Valued.mk' D.A.valuation
       Continuous fun g ↦ (σ g).val) ∧ Reads (ι:=ι) Y D x (fun g ↦ (σ g).val.trace) := by
  constructor
  · intro h
    exact ⟨h.semi,h.continuous,fun v hp ↦
      (compare_iff h.semi h.continuous (reference v) hp).mp (h.away v hp)⟩
  rintro ⟨hs,hc,hr⟩
  exact ⟨hs,hc,fun v hp ↦ (compare_iff hs hc (reference v) hp).mpr (hr v hp)⟩

#print axioms normalized_iff

end Precision
end Attach
end BUFM.LLC
end


/- Source CECondition.lean -/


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

open IsLocalRing

section SampleComparison
variable {k R : Type u} [Field k] [TopologicalSpace k] [CharZero k]
  [IsTopologicalRing k] [T2Space k] [IsAlgClosed k]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  [Finite (ResidueField R)] [TopologicalSpace R] [CompactSpace R]
  [Algebra R k] [Algebra.IsAlgebraic R k]
  {b : Place K → k} {P : (GK K → k) → Prop}

def Observes (ι : Type u) [Fintype ι] [DecidableEq ι] (b : Place K → k)
    (P : (GK K → k) → Prop) : Prop :=
  ∃ (A : Order k) (T : Set (Place K)) (a : Place K → A.D)
    (t : ∀ m, GK K →* GL ι (A.D ⧸ maximalIdeal A.D ^ m)) (u : GK K → A.D),
    Samples (maximalIdeal A.D) T a t ∧ (∀ v ∉ T, A.i (a v) = b v) ∧
      (∀ g m, q (maximalIdeal A.D) m (u g) = (t m g).val.trace) ∧ P (A.i ∘ u)

def Represents (ι : Type u) [Fintype ι] [DecidableEq ι] (b : Place K → k)
    (P : (GK K → k) → Prop) : Prop :=
  ∃ σ : GK K →* GL ι k, SingleBlock.Semisimple σ.range ∧ (Continuous fun g ↦ (σ g).val) ∧
    (∀ᶠ v in cofinite, (σ (reference v).φ⁻¹).val.trace = b v) ∧ P (fun g ↦ (σ g).val.trace)

theorem Observes.represents (C : Chebotarev K) (h : Observes ι b P) : Represents ι b P := by
  obtain ⟨A,T,a,t,u,h,he,hc,hP⟩ := h
  haveI := compact_complete (R:=A.D)
  obtain ⟨s,hs,hs',ha,ht⟩ := realize C A.i A.cont h
  have ht' : (fun g ↦ (s g).val.trace) = A.i ∘ u := by
    funext g
    obtain ⟨y,hy,hy'⟩ := ht g
    exact hy.trans (congrArg A.i (separate (maximalIdeal A.D) fun m ↦
      (hy' m).trans (hc g m).symm))
  refine ⟨s,hs,hs',eventually_cofinite.mpr (h.finite.subset ?_),ht'.symm ▸ hP⟩
  intro v hv
  by_contra hn
  exact hv ((ha v hn).trans (he v hn))

theorem Represents.observes (hi : Function.Injective (algebraMap R k))
    (hc : Continuous (algebraMap R k)) (h : Represents ι b P) : Observes ι b P := by
  obtain ⟨s,_,hs,he,hP⟩ := h
  obtain ⟨A,t,ht,hl⟩ := integral_form hi hc s hs
  let S := {v | ¬ (s (reference v).φ⁻¹).val.trace = b v}
  let a : Place K → A.D := fun v ↦ (t (reference v).φ⁻¹).trace
  let w (m : ℕ) := (((q (maximalIdeal A.D) m).mapMatrix (m:=ι)).toMonoidHom.comp t).toHomUnits
  refine ⟨A,S,a,w,(fun g ↦ (t g).trace),⟨eventually_cofinite.mp he,?_,?_⟩,?_,?_,?_⟩
  · intro m
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    exact ((hl m).eventually_eq g).mono fun x hx ↦ Units.ext hx
  · intro v _ m
    exact map_trace (q (maximalIdeal A.D) m) (t (reference v).φ⁻¹)
  · intro v hv
    exact (ht _).symm.trans (Classical.byContradiction hv)
  · intro g m
    exact (map_trace (q (maximalIdeal A.D) m) (t g)).symm
  · exact (congrArg P (funext ht)).mp hP

end SampleComparison

end Precision
end Attach
end BUFM.LLC
end


/- Source CEGlobal.lean -/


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

/-- Character conditions on independent finite representations interpolating
the Hecke traces. The only compatibility is required of the traces. -/
def FiniteWD (Y : Published.CuspidalData.{u}) (D : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep) : Prop :=
  letI := Valued.mk' D.A.valuation
  Observes ι (values (ι:=ι) Y D x) (Reads (ι:=ι) Y D x)

theorem finiteWD_iff (C : Chebotarev K) :
    FiniteWD (ι:=ι) Y D x ↔ ∃ t : GK K →* GL ι (Closure V.D), NormalizedWD Y D x t := by
  letI := Valued.mk' D.A.valuation
  letI := TopologicalSpace.induced (algebraMap V.D (Closure V.D)) inferInstance
  obtain ⟨hC,_,_,hc⟩ := D.topology
  haveI := closure_algebraic V.D
  constructor
  · intro h
    obtain ⟨s,hs,hc',_,hr⟩ := Observes.represents C
      (show Observes ι (values (ι:=ι) Y D x) (Reads (ι:=ι) Y D x) from h)
    exact ⟨s, normalized_iff.mpr ⟨hs,hc',hr⟩⟩
  · rintro ⟨s,hs⟩
    exact Represents.observes (closure_injective V.D) hc
      (show Represents ι (values (ι:=ι) Y D x) (Reads (ι:=ι) Y D x) from
        ⟨s,hs.semi,hs.continuous,hs.trace,(normalized_iff.mp hs).2.2⟩)

#print axioms finiteWD_iff

end Precision
end Attach
end BUFM.LLC
end

