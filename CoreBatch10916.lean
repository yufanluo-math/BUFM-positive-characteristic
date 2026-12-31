import CoreBatch10906
import CoreBatch10454
import CoreBatch10380
import CoreBatch10887
import CoreBatch10317
import CoreBatch00604


-- DVRComparison
section




/-! # A degree-one identification on the complete fields -/

noncomputable section
namespace BUFM.PositiveBG
open Primes Reduction Module IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD LocalWD.Parameter.LocalClass
open LocalWD.SplitPair SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped Classical
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 330000
namespace CompletionOne
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L}
    {w : RootIdeal K} {J : FieldView K L}

variable (ht : Reduction.below K t = v) (r : O t ≃+* O v)

include ht in
theorem integral_inverse (h : extendsIntegers v t r) (a : O v) :
    r.symm a = Split.onO ht a := by
  apply sub_eq_zero.mp
  apply PlaceRing.eq (I:=t.val)
  intro n
  obtain ⟨z,hz⟩ := surj_mod v n (Ideal.Quotient.mk _ a)
  have he : incl v.val z - a ∈ maximalIdeal (O v) ^ n := Ideal.Quotient.eq.mp hz
  have hr := Published.CuspidalModel.map_m r.symm he
  have h₀ := Ideal.mem_map_of_mem (Split.onO ht) he
  rw [Ideal.map_pow] at h₀
  have hs := Ideal.pow_right_mono (Split.maps_max ht) n h₀
  rw [map_sub,← h z,RingEquiv.symm_apply_apply] at hr
  rw [map_sub,Split.onO_incl] at hs
  have hm := (maximalIdeal (O t) ^ n).sub_mem hs hr
  rw [sub_sub_sub_cancel_left,← eval_kernel,RingHom.mem_ker] at hm
  rw [hm,map_zero]

def inverse : FractionRing (O t) ≃+* FractionRing (O v) :=
  IsFractionRing.ringEquivOfRingEquiv r

include ht in
theorem inverse_on_field (h : extendsIntegers v t r) :
    (inverse r).toRingHom.comp (Tower.embed ht) = RingHom.id _ := by
  apply IsFractionRing.ringHom_ext (A:=O v)
  intro a
  change inverse r (Tower.embed ht (into (O v) a)) = into (O v) a
  rw [Tower.on_integral,← integral_inverse ht r h]
  exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K:=FractionRing (O t)) (L:=FractionRing (O v)) r (r.symm a)).trans
      (congrArg (into (O v)) (r.apply_symm_apply a))

end CompletionOne
end BUFM.PositiveBG
end

end


-- DegreeOneWeil
section


/-! # A local field isomorphism forces splitting at the indicated prolongation -/

noncomputable section
namespace BUFM.PositiveBG
open Primes Reduction Module IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD LocalWD.Parameter.LocalClass
open LocalWD.SplitPair SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped Classical
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 330000
namespace CompletionOne
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L}
    {w : RootIdeal K} {J : FieldView K L}

open Completions

theorem degree_one {F E : Type u} [Field F] [Field E] (i : F →+* E) (r : E ≃+* F)
    (h : r.toRingHom.comp i = RingHom.id _) :
    letI := i.toAlgebra
    finrank F E = 1 := by
  letI := i.toAlgebra
  have hs : Function.Surjective i := by
    intro x
    refine ⟨r x,r.injective ?_⟩
    exact DFunLike.congr_fun h (r x)
  let a : F ≃ₗ[F] E := LinearEquiv.ofBijective (Algebra.linearMap F E) ⟨i.injective,hs⟩
  rw [← a.finrank_eq,finrank_self]

theorem lifts_at_root (J : FieldView K L) (ht : Reduction.below K t = v)
    (f : FractionRing (O t) ≃+* FractionRing (O v))
    (hf : f.toRingHom.comp (Tower.embed ht) = RingHom.id _)
    (hw : Above w v) (ht' : Above (J.transfer w) t) :
    decomp w ≤ J.emb.range := by
  obtain ⟨C⟩ := chart_exists hw
  letI := (Tower.embed ht).toAlgebra
  obtain ⟨b⟩ := completion_equiv J C hw ht ht'
  apply local_split (C:=C) hw
  rw [← b.toLinearEquiv.finrank_eq]
  exact degree_one (Tower.embed ht) f hf

open PlaceRing.LocalWeil
variable {z : Frobenius K} {f : Frobenius L}

theorem restriction_bijective (h : OverFrob J z f)
    (hd : decomp z.w ≤ J.emb.range) : Function.Bijective h.restrict := by
  refine ⟨fun x y e ↦ Subtype.ext (J.injective (congrArg Subtype.val e)),?_⟩
  let M := (group f).map J.emb
  have hi : inertia z.w ≤ M := by
    intro g hg
    obtain ⟨a,rfl⟩ := hd (inertia_le _ hg)
    have ha := J.inert.mp hg
    rw [← h.root] at ha
    exact Subgroup.mem_map_of_mem _ (contains f ha)
  have hφ : J.emb f.φ ∈ M := ⟨f.φ,(frob f).prop,rfl⟩
  have hg : group z ≤ M := lifted_iff hi (change_lift z hi z.frob h.project hφ)
  intro g
  obtain ⟨x,hx,he⟩ := hg g.prop
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem change_bijective {z' : Frobenius K} (m : Change z'.w z.w) (he : z.v = z'.v) :
    Function.Bijective (m.onW (z:=z) (f:=z') he) := by
  refine ⟨?_,m.onto_weil he⟩
  intro x y e
  exact Subtype.ext ((MulAut.conj m.s).symm.injective (congrArg Subtype.val e))

theorem weil_iso (J : FieldView K L) (ht : Reduction.below K t = v)
    (hn : Primes.norm t = Primes.norm v)
    (d : FractionRing (O t) ≃+* FractionRing (O v))
    (hf : d.toRingHom.comp (Tower.embed ht) = RingHom.id _) :
    Function.Bijective (onGroup J (reference t) ht hn) := by
  let z := lower J (reference t) ht hn
  have ho : Above (J.transfer z.w) t := by
    rw [← (comparison J (reference t) ht hn).root]
    exact (reference t).frob.1
  have hd := lifts_at_root J ht d hf z.frob.1 ho
  exact (change_bijective (z:=z) (z':=reference v) (change z.frob.1) rfl).comp
    (restriction_bijective (comparison J (reference t) ht hn) hd)

end CompletionOne
end BUFM.PositiveBG
end

end


-- WeilActionOnClosure
section


/-! # Weil elements as actual automorphisms of the local algebraic closure -/


noncomputable section
namespace BUFM.PositiveBG
open Primes Reduction Module IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD LocalWD.Parameter.LocalClass
open LocalWD.SplitPair SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped Classical
universe u
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 330000
namespace CompletionOne
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L}
    {w : RootIdeal K} {J : FieldView K L}


open PlaceRing.LocalWeil AlgebraicUnits.Chart

def chosen (v : Place K) : AlgebraicUnits.Chart v (reference v).w :=
  (chart_exists (v:=v) (reference v).frob.1).some

def localAction (v : Place K) : group (reference v) →* Loc v :=
  ((chosen v).onto (reference v).frob.1).symm.toMulEquiv.toMonoidHom.comp
    (Subgroup.inclusion (inside (reference v)))

theorem acts (g : group (reference v)) (x : AlgebraicClosure K) :
    localAction v g ((chosen v).i x) = (chosen v).i (actOn g.val x) := by
  rw [(chosen v).compatibility (reference v).frob.1]
  have e : (chosen v).onto (reference v).frob.1 (localAction v g) =
      Subgroup.inclusion (inside (reference v)) g :=
    ((chosen v).onto _).apply_symm_apply _
  rw [e]
  rfl

theorem rigid {u₁ u₂ : Loc v}
    (h : ∀ x, u₁ ((chosen v).i x) = u₂ ((chosen v).i x)) : u₁ = u₂ := by
  apply (chosen v).faithful
  apply AlgEquiv.ext
  intro x
  apply (chosen v).i.injective
  exact ((chosen v).ρ_apply _ x).symm.trans ((h x).trans ((chosen v).ρ_apply _ x))

def aboveMap (d : FractionRing (O t) ≃+* FractionRing (O v)) (a : Ω t ≃+* Ω v) : Prop :=
  ∀ x, a (algebraMap (FractionRing (O t)) (Ω t) x) =
    algebraMap (FractionRing (O v)) (Ω v) (d x)

def Carries (a : Ω t ≃+* Ω v) (g : group (reference t)) (h : group (reference v)) : Prop :=
  ∀ x, a (localAction t g x) = localAction v h (a x)

theorem over_extension {d : FractionRing (O t) ≃+* FractionRing (O v)}
    {a : Ω t ≃+* Ω v} (ha : aboveMap d a) (g : group (reference t)) (h : group (reference v))
    (hc : ∀ z : AlgebraicClosure K,
      a (localAction t g (a.symm ((chosen v).i z))) =
        localAction v h ((chosen v).i z)) : Carries a g h := by
  let b : Loc v := { ((a.symm.trans (localAction t g).toRingEquiv).trans a) with
    commutes' := fun x ↦ by
      obtain ⟨y,rfl⟩ := d.surjective x
      change a (localAction t g (a.symm (algebraMap _ _ (d y)))) = _
      rw [← ha,a.symm_apply_apply,AlgEquiv.commutes] }
  have he : b = localAction v h := rigid (u₁:=b) hc
  intro x
  rw [← he]
  change a (localAction t g x) = a (localAction t g (a.symm (a x)))
  rw [a.symm_apply_apply]

end CompletionOne
end BUFM.PositiveBG
end
end


-- DegreeOneInertia
section


/-! # The inertial topology and Frobenius lift at a degree-one place -/

noncomputable section
namespace BUFM.PositiveBG
open Primes Reduction Module IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD LocalWD.Parameter.LocalClass
open LocalWD.SplitPair SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped Classical
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 330000
namespace CompletionOne
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L}
    {w : RootIdeal K} {J : FieldView K L}

open PlaceRing.LocalWeil
variable (J : FieldView K L) (ht : Reduction.below K t = v)
    (hn : Primes.norm t = Primes.norm v)
    (d : FractionRing (O t) ≃+* FractionRing (O v))
    (hf : d.toRingHom.comp (Tower.embed ht) = RingHom.id _)

include d hf in
theorem inertia_bijective : Function.Bijective (onUnits J (reference t) ht hn) := by
  let z := lower J (reference t) ht hn
  let m := change z.frob.1
  have ho : Above (J.transfer z.w) t := by
    rw [← (comparison J (reference t) ht hn).root]
    exact (reference t).frob.1
  have hd := lifts_at_root J ht d hf z.frob.1 ho
  constructor
  · intro a b e
    have he : onGroup J (reference t) ht hn (LocalWeil.incl (reference t) a) =
        onGroup J (reference t) ht hn (LocalWeil.incl (reference t) b) :=
      congrArg (LocalWeil.incl (reference v)) e
    exact Subtype.ext (congrArg (fun x : group (reference t) ↦ x.val) ((weil_iso J ht hn d hf).1 he))
  · refine m.onto_inertia.comp ?_
    intro i
    obtain ⟨a,ha⟩ := hd (inertia_le _ i.prop)
    have h : a ∈ inertia (reference t).w := by
      rw [(comparison J (reference t) ht hn).root]
      exact J.inert.mp (ha.symm ▸ i.property)
    exact ⟨⟨a,h⟩,Subtype.ext ha⟩

include d hf in
theorem inertia_homeomorphism :
    ∃ e : inertia (reference t).w ≃ₜ inertia (reference v).w,
      ∀ i, onGroup J (reference t) ht hn (LocalWeil.incl (reference t) i) =
        LocalWeil.incl (reference v) (e i) := by
  letI : T2Space (GK K) := inferInstanceAs (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  letI := compact_inertia (reference t).w
  let b := Equiv.ofBijective _ (inertia_bijective J ht hn d hf)
  have hc : Continuous b := onUnits_cont J (reference t) ht hn
  exact ⟨⟨b,hc,hc.continuous_symm_of_equiv_compact_to_t2⟩,fun _ ↦ rfl⟩

theorem frob_compatible :
    IsFrobenius (reference v).w v
      (onGroup J (reference t) ht hn (frob (reference t))).val := by
  let z := lower J (reference t) ht hn
  let m := change z.frob.1
  exact m.frobenius (reference v).frob.1 z.frob

end CompletionOne
end BUFM.PositiveBG
end

end


-- TransportedChart
section


/-! # Algebraic closure map attached to an isomorphism of completions -/


noncomputable section
namespace BUFM.PositiveBG
open Primes Reduction Module IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD LocalWD.Parameter.LocalClass
open LocalWD.SplitPair SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped Classical
universe u
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 330000
namespace CompletionOne
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L}
    {w : RootIdeal K} {J : FieldView K L}


open PlaceRing.LocalWeil AlgebraicUnits.Chart

def moved (m : LocalWD.Change (reference v).w w) : AlgebraicUnits.Chart v w where
  i := (chosen v).i.comp (actOn m.s⁻¹).toRingHom
  onK x := by
    change (chosen v).i (actOn m.s⁻¹ (algebraMap K (AlgebraicClosure K) x)) = _
    rw [AlgEquiv.commutes,(chosen v).onK]
  place x := ((chosen v).place (applyInt m.s⁻¹ x)).trans (m.inv.prime x)

def matching (e : (reference t).w = J.transfer w) : AlgebraicUnits.Chart t (J.transfer w) where
  i := (chosen t).i
  onK := (chosen t).onK
  place x := ((chosen t).place x).trans (by rw [e])

theorem extend (J : FieldView K L) (e : Reduction.below K t = v)
    (hw : Above w v) (hr : (reference t).w = J.transfer w)
    (m : LocalWD.Change (reference v).w w) (d : FractionRing (O t) ≃+* FractionRing (O v))
    (hd : d.toRingHom.comp (Tower.embed e) = RingHom.id _) :
    ∃ a : Ω t ≃+* Ω v, aboveMap d a ∧
      ∀ z, a.symm ((chosen v).i z) = (chosen t).i (J.e (actOn m.s z)) := by
  obtain ⟨b,hb,he⟩ := Tower.aligned (moved m) (matching hr) e hw
  refine ⟨b.symm,?_,?_⟩
  · intro x
    apply b.injective
    rw [b.apply_symm_apply,hb]
    have h : Tower.embed e (d x) = x := d.injective (DFunLike.congr_fun hd (d x))
    rw [h]
  intro z
  have hv := he (actOn m.s z)
  change b ((chosen v).i (actOn m.s⁻¹ (actOn m.s z))) = _ at hv
  rw [show actOn m.s⁻¹ (actOn m.s z) = z from (actOn m.s).symm_apply_apply z] at hv
  exact hv

end CompletionOne
end BUFM.PositiveBG
end
end


-- CompletedNaturality
section


/-! # Transport of local parameters under compatible isomorphisms of complete fields -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 510000

namespace DefiniteCatalogue


open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}


variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic

variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods

open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}

open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical


open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 11800000

variable {v : Place K} {y : Place K'}

variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}


open SatakeChoice
variable {W : LocalWD.SatakeChoice.System.{u}}

open LocalWD.Infinity LocalWD.Infinity.LocalType LocalWD.Infinity.LocalType.Logarithm
open SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments

open PlaceRing.DirectArtin PlaceRing.LocalWeil

def completedLaw (T : LocalSupport.Bijections R₂) : Prop :=
  ∀ {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]
    {x : Place F} {y : Place L} (J : FieldView F L) (e : Reduction.below F y = x)
    (hn : Primes.norm y = Primes.norm x)
    (d : FractionRing (PlaceRing.O y) ≃+* FractionRing (PlaceRing.O x)),
    d.toRingHom.comp (Tower.embed e) = RingHom.id _ →
    ∀ σ : LocalWeil.group (reference y) ≃* LocalWeil.group (reference x),
    (let m := change (lower J (reference y) e hn).frob.1
     ∀ g, (σ g).val = m.s⁻¹ * J.emb g.val * m.s) →
    (∃ b : Primes.inertia (reference y).w ≃ₜ Primes.inertia (reference x).w,
      ∀ i, σ (LocalWeil.incl (reference y) i) = LocalWeil.incl (reference x) (b i)) →
    IsFrobenius (reference x).w x (σ (LocalWeil.frob (reference y))).val →
    ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
      {V : LocalSpace (panel x) ι} {U : LocalSpace (panel y) ι}
      (hV : V.simple) (hU : U.simple),
    (∃ A : U.space ≃ₗ[ULift.{u} ℂ] V.space, ∀ g z,
      A (U.r g z) = V.r (matrixIso d ι g) (A z)) →
    let P := (T.atPlace x).param V hV
    let D := (T.atPlace y).param U hU
    ∃ S : GL (Fin (Fintype.card ι)) ℂ,
      (∀ g, D.r g * S = S * P.r (σ g)) ∧ D.N * S.val = S.val * P.N

theorem completedLaw.natural (h : completedLaw T) : degreeOneLaw T := by
  intro F L _ _ _ _ _ x y J e hn r hr ι _ _ _ V U hV hU ha
  let d := CompletionOne.inverse r
  have hd := CompletionOne.inverse_on_field e r hr
  let σ := MulEquiv.ofBijective _ (CompletionOne.weil_iso J e hn d hd)
  have hi := CompletionOne.inertia_homeomorphism J e hn d hd
  have hf := CompletionOne.frob_compatible J e hn
  obtain ⟨S,hS,hN⟩ := h J e hn d hd σ (fun _ ↦ rfl) hi hf hV hU ha
  exact Parameter.same_label.mpr ⟨S,hS,hN⟩

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- ClosureRealization
section


/-! # The chosen map on Weil groups comes from the completion isomorphism -/


noncomputable section
namespace BUFM.PositiveBG
open Primes Reduction Module IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD LocalWD.Parameter.LocalClass
open LocalWD.SplitPair SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped Classical
universe u
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 330000
namespace CompletionOne
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L}
    {w : RootIdeal K} {J : FieldView K L}


open PlaceRing.LocalWeil AlgebraicUnits.Chart

variable {d : FractionRing (O t) ≃+* FractionRing (O v)}
    {σ : group (reference t) ≃* group (reference v)}

theorem realization (J : FieldView K L) (e : Reduction.below K t = v)
    (hn : Primes.norm t = Primes.norm v)
    (hd : d.toRingHom.comp (Tower.embed e) = RingHom.id _)
    (hσ : let m := LocalWD.change (lower J (reference t) e hn).frob.1
          ∀ g, (σ g).val = m.s⁻¹ * J.emb g.val * m.s) :
    ∃ a : Ω t ≃+* Ω v, aboveMap d a ∧ ∀ g, Carries a g (σ g) := by
  let z := lower J (reference t) e hn
  let m := LocalWD.change z.frob.1
  obtain ⟨a,ha,he⟩ := extend J e z.frob.1 (comparison J (reference t) e hn).root m d hd
  refine ⟨a,ha,fun g ↦ over_extension ha _ _ ?_⟩
  intro x
  apply a.symm.injective
  rw [a.symm_apply_apply,he,acts,acts,he,← J.compat]
  have h : J.emb g.val * m.s = m.s * (σ g).val := by
    rw [show (σ g).val = m.s⁻¹ * J.emb g.val * m.s from hσ g,← mul_assoc,← mul_assoc,
      mul_inv_cancel,one_mul]
  exact congrArg (fun r : GK K ↦ (chosen t).i (J.e (actOn r x))) h

end CompletionOne
end BUFM.PositiveBG
end
end


-- ClosureConjugation
section


/-! # Changing the extension of the completed field isomorphism -/


noncomputable section
namespace BUFM.PositiveBG
open Primes Reduction Module IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD LocalWD.Parameter.LocalClass
open LocalWD.SplitPair SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped Classical
universe u
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 330000
namespace CompletionOne
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L}
    {w : RootIdeal K} {J : FieldView K L}


open PlaceRing.LocalWeil AlgebraicUnits.Chart

variable {d : FractionRing (O t) ≃+* FractionRing (O v)}
    {a b : Ω t ≃+* Ω v} {z : Frobenius K}

omit [Algebra K L] in
theorem difference (ha : aboveMap d a) (hb : aboveMap d b) :
    ∃ c : Loc v, ∀ x, b x = c (a x) := by
  let c : Loc v := { (a.symm.trans b) with
    commutes' := fun x ↦ by
      obtain ⟨y,rfl⟩ := d.surjective x
      change b (a.symm (algebraMap _ _ (d y))) = _
      rw [← ha,a.symm_apply_apply,hb,ha] }
  exact ⟨c,fun x ↦ congrArg b (a.symm_apply_apply x).symm⟩

def conjWeil (s : decomp z.w) : group z →* group z :=
  LocalWD.Change.onW (z:=z) (f:=z) ⟨s.val,s.prop⟩ rfl

theorem conj_acts (c : Loc v) (h : group (reference v)) :
    localAction v (conjWeil (z:=reference v) (((chosen v).onto (reference v).frob.1 c)⁻¹) h)
      = c * localAction v h * c⁻¹ := by
  let j := (chosen v).onto (reference v).frob.1
  have e (g : group (reference v)) :
      j (localAction v g) = Subgroup.inclusion (inside (reference v)) g := j.apply_symm_apply _
  apply j.injective
  rw [e,map_mul,map_mul,map_inv,e]
  apply Subtype.ext
  change ((j c).val⁻¹)⁻¹ * h.val * (j c).val⁻¹ = (j c).val * h.val * (j c).val⁻¹
  rw [inv_inv]

omit [Algebra K L] in
theorem adjust (ha : aboveMap d a) (hb : aboveMap d b) :
    ∃ u : decomp (reference v).w,
      ∀ g h, Carries a g h → Carries b g (conjWeil (z:=reference v) u h) := by
  obtain ⟨c,hc⟩ := difference ha hb
  refine ⟨((chosen v).onto (reference v).frob.1 c)⁻¹,fun g h he x ↦ ?_⟩
  rw [hc,hc,he,conj_acts c h]
  change c (localAction v h (a x)) = c (localAction v h (c.symm (c (a x))))
  rw [c.symm_apply_apply]

end CompletionOne
end BUFM.PositiveBG
end
end


-- TruncatedCloseFields
section




/-! # Integer rings and all truncations in a degree-one extension -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

def Lifts (d : FractionRing (O y) ≃+* FractionRing (O x)) (a : O y ≃+* O x) : Prop :=
  ∀ z, d (into (O y) z) = into (O x) (a z)

theorem Lifts.inverse {a : O y ≃+* O x} (h : Lifts d a) : Lifts d.symm a.symm := by
  intro z
  apply d.injective
  rw [RingEquiv.apply_symm_apply, h, RingEquiv.apply_symm_apply]

theorem integral_lift [Algebra F L] (e : Reduction.below F y = x)
    (hd : d.toRingHom.comp (Tower.embed e) = RingHom.id _) :
    ∃ a : O y ≃+* O x, Lifts d a ∧ ∀ z, a.symm z = Split.onO e z := by
  have hh (z : O x) : d (into (O y) (Split.onO e z)) = into (O x) z := by
    rw [← Tower.on_integral]
    exact DFunLike.congr_fun hd _
  letI := (Split.onO e).toAlgebra
  haveI : Module.Finite (O x) (O y) := Tower.finite_integers e
  let f : O y →ₐ[O x] FractionRing (O x) :=
    { d.toRingHom.comp (into (O y)) with commutes' := hh }
  have hs : Function.Surjective (Split.onO e) := by
    intro z
    have hi := IsIntegral.map f (Algebra.IsIntegral.isIntegral (R:=O x) z)
    obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    refine ⟨a,?_⟩
    apply IsFractionRing.injective (O y) (FractionRing (O y))
    apply d.injective
    exact (hh a).trans ha
  let r := RingEquiv.ofBijective (Split.onO e) ⟨Split.injective e,hs⟩
  refine ⟨r.symm,?_,fun _ ↦ rfl⟩
  intro z
  exact (congrArg (fun t ↦ d (into (O y) t)) (r.apply_symm_apply z)).symm.trans (hh _)

theorem identify_ideal (a : O y ≃+* O x) (l : ℕ) :
    maximalIdeal (O x) ^ l = Ideal.map a (maximalIdeal (O y) ^ l) := by
  apply le_antisymm
  · intro z hz
    have h := Ideal.mem_map_of_mem a (Published.CuspidalModel.map_m a.symm hz)
    rwa [RingEquiv.apply_symm_apply] at h
  · exact Ideal.map_le_iff_le_comap.mpr fun _ hz ↦ Published.CuspidalModel.map_m a hz

def truncation (a : O y ≃+* O x) (l : ℕ) :
    O y ⧸ maximalIdeal (O y) ^ l ≃+* O x ⧸ maximalIdeal (O x) ^ l :=
  Ideal.quotientEquiv _ _ a (identify_ideal a l)

theorem truncation_mk (a : O y ≃+* O x) (l : ℕ) (z : O y) :
    truncation a l (reduceAt y l z) = reduceAt x l (a z) := rfl

theorem uniformizers (a : O y ≃+* O x) :
    ∃ π : O y, _root_.Irreducible π ∧ _root_.Irreducible (a π) := by
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (O y)
  exact ⟨t,ht,(MulEquiv.irreducible_iff a.toMulEquiv).mpr ht⟩

end LocalLanglands.Level

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- LocalGaloisQuotient
section


/-! # Images of the local Weil groups in a common Galois quotient -/


noncomputable section
namespace BUFM.PositiveBG
open Primes Reduction Module IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD LocalWD.Parameter.LocalClass
open LocalWD.SplitPair SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped Classical
universe u
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 330000
namespace CompletionOne
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L}
    {w : RootIdeal K} {J : FieldView K L}


open PlaceRing.LocalWeil AlgebraicUnits.Chart

variable {d : FractionRing (O t) ≃+* FractionRing (O v)}
    {a : Ω t ≃+* Ω v}

/-- The local isomorphism on Galois groups attached to a single prolongation. -/
def overLoc (ha : aboveMap d a) : Loc t →* Loc v where
  toFun g := { ((a.symm.trans g.toRingEquiv).trans a) with
    commutes' := fun x ↦ by
      obtain ⟨y,rfl⟩ := d.surjective x
      change a (g (a.symm (algebraMap _ _ (d y)))) = _
      rw [← ha,a.symm_apply_apply,AlgEquiv.commutes] }
  map_one' := by
    apply AlgEquiv.ext
    intro x
    exact a.apply_symm_apply x
  map_mul' g h := by
    apply AlgEquiv.ext
    intro x
    change a (g (h (a.symm x))) = a (g (a.symm (a (h (a.symm x)))))
    rw [a.symm_apply_apply]

omit [Algebra K L] in
theorem overLoc_carried (ha : aboveMap d a) {g : group (reference t)} {h : group (reference v)}
    (hc : Carries a g h) : overLoc ha (localAction t g) = localAction v h := by
  apply AlgEquiv.ext
  intro x
  change a (localAction t g (a.symm x)) = _
  rw [hc,a.apply_symm_apply]

/-- The image of the local Weil group in the chosen Galois quotient. -/
def atQuotient (N : Subgroup (Loc v)) [N.Normal] :
    group (reference v) →* (Loc v ⧸ N) :=
  (QuotientGroup.mk' N).comp (localAction v)

def readAt (ha : aboveMap d a) (N : Subgroup (Loc v)) [N.Normal] :
    group (reference t) →* (Loc v ⧸ N) :=
  (QuotientGroup.mk' N).comp ((overLoc ha).comp (localAction t))

omit [Algebra K L] in
theorem carried_at (ha : aboveMap d a) {N : Subgroup (Loc v)} [N.Normal]
    {g : group (reference t)} {h : group (reference v)} (hc : Carries a g h) :
    readAt ha N g = atQuotient N h :=
  congrArg (QuotientGroup.mk' N) (overLoc_carried ha hc)

def pulls (ha : aboveMap d a) {N : Subgroup (Loc v)} [N.Normal]
    (h : (readAt ha N).range ≤ (atQuotient N).range) :
    group (reference t) →* (atQuotient N).range :=
  (readAt ha N).codRestrict _ fun g ↦ h ⟨g,rfl⟩

omit [Algebra K L] in
theorem pulls_eq (ha : aboveMap d a) {N : Subgroup (Loc v)} [N.Normal]
    (H : (readAt ha N).range ≤ (atQuotient N).range)
    {g : group (reference t)} {h : group (reference v)} (hc : Carries a g h) :
    pulls ha H g = (atQuotient N).rangeRestrict h :=
  Subtype.ext (carried_at ha hc)

end CompletionOne
end BUFM.PositiveBG
end
end


-- PrincipalTransport
section



/-! # Compatibility of congruence groups at every truncation -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}


variable {a : O y ≃+* O x}

theorem reduce_matrix (a : O y ≃+* O x) (l : ℕ) (z : GL ι (O y)) :
    GeneralLinearGroup.map (truncation a l).toRingHom (GeneralLinearGroup.map (reduceAt y l) z) =
    GeneralLinearGroup.map (reduceAt x l) (GeneralLinearGroup.map a.toRingHom z) :=
  Units.ext (Matrix.ext (fun i j ↦ truncation_mk a l (z.val i j)))

theorem reduce_kernel (a : O y ≃+* O x) (l : ℕ) {z : GL ι (O y)}
    (h : GeneralLinearGroup.map (reduceAt y l) z = 1) :
    GeneralLinearGroup.map (reduceAt x l) (GeneralLinearGroup.map a.toRingHom z) = 1 := by
  rw [← reduce_matrix, h, map_one]

theorem matrix_lift (hd : Lifts d a) (z : GL ι (O y)) :
    matrixIso d ι (GeneralLinearGroup.map (into (O y)) z) =
      GeneralLinearGroup.map (into (O x)) (GeneralLinearGroup.map a.toRingHom z) :=
  Units.ext (Matrix.ext (fun i j ↦ hd (z.val i j)))

theorem principal_map (hd : Lifts d a) (r : ℕ) {g : GL ι (panel y).F}
    (hg : g ∈ principal y ι r) : matrixIso d ι g ∈ principal x ι r := by
  obtain ⟨z,hz,rfl⟩ := hg
  exact ⟨GeneralLinearGroup.map a.toRingHom z,reduce_kernel a r hz,(matrix_lift hd z).symm⟩

theorem principal_iff (hd : Lifts d a) (r : ℕ) (g : GL ι (panel y).F) :
    matrixIso d ι g ∈ principal x ι r ↔ g ∈ principal y ι r := by
  refine ⟨fun h ↦ ?_,principal_map hd r⟩
  have hi : (matrixIso d ι).symm (matrixIso d ι g) ∈ principal y ι r :=
    principal_map hd.inverse r h
  rwa [MulEquiv.symm_apply_apply] at hi

theorem has_vector_map (hd : Lifts d a) {r : ℕ}
    {U : LocalSpace (panel y) ι} {V : LocalSpace (panel x) ι} (h : HasVector U r)
    (A : U.space ≃ₗ[ULift.{u} ℂ] V.space)
    (ha : ∀ g z, A (U.r g z) = V.r (matrixIso d ι g) (A z)) : HasVector V r := by
  obtain ⟨z,hz,hf⟩ := h
  refine ⟨A z,by simpa using hz,?_⟩
  intro g hg
  obtain ⟨w,rfl⟩ := (matrixIso d ι).surjective g
  rw [← ha,hf _ ((principal_iff hd _ w).mp hg)]

end LocalLanglands.Level

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- WeilInnerTransport
section



/-! # One Weil element works for every conjugacy comparison with open inertia kernel -/


noncomputable section
namespace BUFM.PositiveBG
open Primes Reduction Module IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD LocalWD.Parameter.LocalClass
open LocalWD.SplitPair SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped Classical
universe u
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 330000
namespace CompletionOne
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L}
    {w : RootIdeal K} {J : FieldView K L}


open PlaceRing.LocalWeil AlgebraicUnits.Chart

variable {z : Frobenius K} {B : Type*} [Group B]

theorem inertia_level (r : group z →* B) (hl : IsLocallyConstant (r.comp (LocalWeil.incl z))) :
    ∃ H : OpenNormalSubgroup (GK K), ∀ i : inertia z.w, i.val ∈ H.toSubgroup →
        r (LocalWeil.incl z i) = 1 := by
  haveI := compact_galois (K:=K)
  haveI : TotallyDisconnectedSpace (GK K) :=
    inferInstanceAs (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨T,hT,he⟩ := isOpen_induced_iff.mp (hl.isOpen_fiber 1)
  have ht : (1 : inertia z.w) ∈ Subtype.val ⁻¹' T := by
    rw [he]
    exact map_one _
  obtain ⟨H,hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one hT ht
  refine ⟨H,fun i hi ↦ ?_⟩
  have h : i ∈ Subtype.val ⁻¹' T := hH hi
  rw [he] at h
  exact h

theorem uniform_conjugation (E : ArtinInputs.{u}) (r : group z →* B)
    (hl : IsLocallyConstant (r.comp (LocalWeil.incl z))) (u : decomp z.w) :
    ∃ a : group z, ∀ g h : group z, h.val = u.val⁻¹ * g.val * u.val →
      r h = (r a)⁻¹ * r g * r a := by
  obtain ⟨H,hH⟩ := inertia_level r hl
  let q := QuotientGroup.mk' H.toSubgroup
  have hc : IsLocallyConstant q := Marked.lc_quot H.toOpenSubgroup.isOpen'
  obtain ⟨a,ha,e⟩ := LocalWD.approximate E z
    ((hc.isOpen_fiber (q u.val)).preimage continuous_subtype_val) u rfl
  change q a.val = q u.val at e
  let b : group z := ⟨a.val,ha⟩
  refine ⟨b,?_⟩
  intro g h he
  let k := b⁻¹ * g * b
  have hk : k.val = a.val⁻¹ * g.val * a.val := rfl
  have hv : (h * k⁻¹).val ∈ H.toSubgroup := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (h.val * k.val⁻¹) = 1
    rw [map_mul,map_inv,hk,he]
    simp only [map_mul,map_inv,e,mul_inv_cancel]
  have hi : (h * k⁻¹).val ∈ inertia z.w := by
    let f := PlaceRing.DirectArtin.proj z.w
    let g' : decomp z.w := ⟨_,inside z g.prop⟩
    have he' : (h*k⁻¹).val = (u⁻¹*g'*u*(a⁻¹*g'*a)⁻¹).val :=
      congrArg₂ (· * ·) he (congrArg Inv.inv hk)
    rw [he']
    change u⁻¹*g'*u*(a⁻¹*g'*a)⁻¹ ∈ (inertia z.w).subgroupOf (decomp z.w)
    apply PlaceRing.DirectArtin.kernel_inertia z.frob.1
    change f (u⁻¹*g'*u*(a⁻¹*g'*a)⁻¹) = 1
    simp only [map_mul,map_inv]
    rw [mul_inv_eq_one, mul_comm (f u)⁻¹, mul_comm (f a)⁻¹, mul_assoc, mul_assoc,
        inv_mul_cancel,inv_mul_cancel]
  have heq : r (h * k⁻¹) = 1 := hH ⟨_,hi⟩ hv
  rw [map_mul,map_inv,mul_inv_eq_one] at heq
  dsimp only [k] at heq
  rw [map_mul,map_mul,map_inv] at heq
  exact heq

end CompletionOne
end BUFM.PositiveBG
end
end


-- FixedLevelHecke
section



/-! # Positive-level comparison of invariant Hecke modules -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

open CongruenceTest

def Identified (d : FractionRing (O y) ≃+* FractionRing (O x)) (l : ℕ) : Prop :=
  ∃ (a : O y ≃+* O x) (π : O y),
    Lifts d a ∧ _root_.Irreducible π ∧ _root_.Irreducible (a π) ∧
    ∀ k ≤ l, ∃ t : O y ⧸ maximalIdeal (O y) ^ k ≃+* O x ⧸ maximalIdeal (O x) ^ k,
      ∀ z, t (reduceAt y k z) = reduceAt x k (a z)

theorem close {a : O y ≃+* O x} (hd : Lifts d a) (l : ℕ) : Identified d l := by
  obtain ⟨π,hπ,ha⟩ := uniformizers a
  exact ⟨a,π,hd,hπ,ha,fun k _ ↦ ⟨truncation a k,truncation_mk a k⟩⟩

def HeckeMatch (d : FractionRing (O y) ≃+* FractionRing (O x)) (r : ℕ)
    (U : LocalSpace (panel y) ι) (V : LocalSpace (panel x) ι) : Prop :=
  letI := (placeTopology y).top
  letI := (placeTopology y).ring
  letI := (placeTopology x).top
  letI := (placeTopology x).ring
  let p := compact_open y ι r
  let q := compact_open x ι r
  ∃ E : CongruenceTest.fixed (principal y ι r) U.r ≃ₗ[ULift.{u} ℂ]
      CongruenceTest.fixed (principal x ι r) V.r,
    ∀ t v, E (operator p.1 p.2 U.r t v) =
      operator q.1 q.2 V.r (matrixIso d ι t) (E v)

theorem compare {a : O y ≃+* O x} (hd : Lifts d a)
    {U : LocalSpace (panel y) ι} {V : LocalSpace (panel x) ι}
    (hU : U.simple)
    (A : U.space ≃ₗ[ULift.{u} ℂ] V.space)
    (ha : ∀ g z, A (U.r g z) = V.r (matrixIso d ι g) (A z)) :
    ∃ r l : ℕ, 0 < r ∧ 2 ^ (Fintype.card ι - 1) * r < l ∧
      Identified d l ∧ HasVector U r ∧ HasVector V r ∧ HeckeMatch d r U V := by
  obtain ⟨r,hr,hf⟩ := level hU
  let l := 2 ^ (Fintype.card ι - 1) * r + 1
  refine ⟨r,l,hr,Nat.lt_succ_self _,close hd _,hf,has_vector_map hd hf A ha,?_⟩
  letI := (placeTopology y).top
  letI := (placeTopology y).ring
  letI := (placeTopology x).top
  letI := (placeTopology x).ring
  have p := compact_open y ι r
  have q := compact_open x ι r
  exact CongruenceTest.transfer (r:=U.r) (s:=V.r) (principal_iff hd r)
    p.1 p.2 q.1 q.2 A ha

end LocalLanglands.Level

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- ParameterTransport
section




/-! # A single intertwiner for the Weil group and the algebraic SL₂ -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

open DeligneSL CuspidalBlocks

variable {σ : group (reference y) ≃* group (reference x)}

open PositiveBG.CompletionOne PlaceRing.DirectArtin.AlgebraicUnits

variable {ψ : Phi x n} {P : Parameter (reference x) n}

theorem inertia_phi (h : JM R ψ P) :
    IsLocallyConstant ((ψ.comp (MonoidHom.inl _ _)).comp (LocalWeil.incl (reference x))) := by
  have e : (ψ.comp (MonoidHom.inl _ _)).comp (LocalWeil.incl (reference x)) =
      P.r.comp (LocalWeil.incl (reference x)) := by
    apply MonoidHom.ext
    intro i
    change ψ (LocalWeil.incl (reference x) i,1) = P.r _
    have ht : DeligneSL.torus 1 = 1 := by
      apply Subtype.ext
      apply Matrix.ext
      intro k j
      fin_cases k <;> fin_cases j <;> simp [DeligneSL.torus,Matrix.one_apply]
    rw [h.2.1,LocalWD.weight_inertia,inv_one,ht]
  rw [e]
  exact P.lc

theorem full_inner (E : ArtinInputs.{u}) (h : JM R ψ P) (u : decomp (reference x).w) :
    ∃ A : GL (Fin n) ℂ, ∀ g t, ψ (conjWeil (z:=reference x) u g,t) * A = A * ψ (g,t) := by
  obtain ⟨a,ha⟩ := uniform_conjugation E _ (inertia_phi h) u
  refine ⟨(ψ (a,1))⁻¹,fun g t ↦ ?_⟩
  have he : ψ (conjWeil (z:=reference x) u g,1) = (ψ (a,1))⁻¹ * ψ (g,1) * ψ (a,1) :=
    ha g (conjWeil (z:=reference x) u g) rfl
  have ht (k : group (reference x)) : ψ (k,t) = ψ (k,1) * ψ (1,t) := by
    rw [← map_mul]
    simp
  have hc : ψ (a,1) * ψ (1,t) = ψ (1,t) * ψ (a,1) := by
    rw [← map_mul,← map_mul]
    simp
  rw [ht,ht g,he,mul_assoc _ (ψ (a,1)) (ψ (1,t)),hc,
    mul_assoc _ (ψ (1,t) * ψ (a,1)),mul_inv_cancel_right,mul_assoc]

theorem transport_parameter (E : ArtinInputs.{u}) (h : JM R ψ P)
    {a b : Ω y ≃+* Ω x} (ha : aboveMap d a) (hb : aboveMap d b)
    (hs : ∀ g, Carries a g (σ g)) {φ : Phi y n}
    (S : GL (Fin n) ℂ) (hS : ∀ g k, Carries b g k → ∀ t, φ (g,t) * S = S * ψ (k,t)) :
    ∃ A : GL (Fin n) ℂ, ∀ g t, φ (g,t) * A = A * ψ (σ g,t) := by
  obtain ⟨u,hu⟩ := adjust ha hb
  obtain ⟨A,hA⟩ := full_inner E h u
  refine ⟨S * A,fun g t ↦ ?_⟩
  rw [← mul_assoc,hS _ _ (hu g (σ g) (hs g)),mul_assoc,hA,← mul_assoc]

end LocalLanglands.Level

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- CommonWeilImage
section


/-! # Equality of the two Weil images for every local Galois quotient -/


noncomputable section
namespace BUFM.PositiveBG
open Primes Reduction Module IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open SinglePlace.BaseChange.Satake.Cuspidal LocalWD LocalWD.Parameter.LocalClass
open LocalWD.SplitPair SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped Classical
universe u
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 330000
namespace CompletionOne
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {v : Place K} {t : Place L}
    {w : RootIdeal K} {J : FieldView K L}


open PlaceRing.LocalWeil AlgebraicUnits.Chart

variable {d : FractionRing (O t) ≃+* FractionRing (O v)}
    {a b : Ω t ≃+* Ω v} {σ : group (reference t) ≃* group (reference v)}

theorem conj_surjective {z : Frobenius K} (u : decomp z.w) :
    Function.Surjective (conjWeil (z:=z) u) := by
  intro g
  refine ⟨conjWeil (z:=z) u⁻¹ g,?_⟩
  apply Subtype.ext
  change u.val⁻¹ * ((u.val⁻¹)⁻¹ * g.val * u.val⁻¹) * u.val = g.val
  rw [inv_inv,mul_assoc,inv_mul_cancel_right,inv_mul_cancel_left]

omit [Algebra K L] in
theorem common_image (ha : aboveMap d a) (hb : aboveMap d b)
    (hs : ∀ g, Carries a g (σ g)) (N : Subgroup (Loc v)) [N.Normal] :
    (readAt hb N).range = (atQuotient N).range := by
  obtain ⟨u,hu⟩ := adjust ha hb
  let μ := conjWeil (z:=reference v) u
  have hf (g) : readAt hb N g = atQuotient N (μ (σ g)) :=
    carried_at hb (hu g (σ g) (hs g))
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    exact ⟨μ (σ g),(hf g).symm⟩
  · rintro _ ⟨h,rfl⟩
    obtain ⟨k,rfl⟩ := conj_surjective u h
    obtain ⟨g,rfl⟩ := σ.surjective k
    exact ⟨g,hf g⟩

end CompletionOne
end BUFM.PositiveBG
end
end


-- CloseFieldsLaw
section




/-! # The finite-level diagram and transport of full Weil–Deligne classes -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 510000

namespace DefiniteCatalogue


open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}


variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic

variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods

open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}

open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical


open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 11800000

variable {v : Place K} {y : Place K'}

variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}


open SatakeChoice
variable {W : LocalWD.SatakeChoice.System.{u}}

open LocalWD.Infinity LocalWD.Infinity.LocalType LocalWD.Infinity.LocalType.Logarithm
open SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments

open PlaceRing.DirectArtin PlaceRing.LocalWeil

open LocalSupport.LocalLanglands.Level

/-- The split isomorphic-field case of the close-fields diagram at positive level.
The group isomorphisms come from a completion and a change of prolongation.
Only an isomorphism of invariant Hecke modules is required. -/
def closeFieldsLaw (T : LocalSupport.Bijections R₂) : Prop :=
  ∀ {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]
    {x : Place F} {y : Place L} (J : FieldView F L) (e : Reduction.below F y = x)
    (hn : Primes.norm y = Primes.norm x)
    (d : FractionRing (PlaceRing.O y) ≃+* FractionRing (PlaceRing.O x)),
    d.toRingHom.comp (Tower.embed e) = RingHom.id _ →
    ∀ σ : LocalWeil.group (reference y) ≃* LocalWeil.group (reference x),
    (let m := change (lower J (reference y) e hn).frob.1
     ∀ g, (σ g).val = m.s⁻¹ * J.emb g.val * m.s) →
    (∃ b : Primes.inertia (reference y).w ≃ₜ Primes.inertia (reference x).w,
      ∀ i, σ (LocalWeil.incl (reference y) i) = LocalWeil.incl (reference x) (b i)) →
    IsFrobenius (reference x).w x (σ (LocalWeil.frob (reference y))).val →
    ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
      {V : LocalSpace (panel x) ι} {U : LocalSpace (panel y) ι}
      (hV : V.simple) (hU : U.simple),
    ∀ (r l : ℕ), 0 < r → 2 ^ (Fintype.card ι - 1) * r < l →
    Identified d l → HasVector U r → HasVector V r → HeckeMatch d r U V →
    ∀ (φ : Phi y (Fintype.card ι)) (ψ : Phi x (Fintype.card ι)),
    JM R₂ φ ((T.atPlace y).param U hU) →
    JM R₂ ψ ((T.atPlace x).param V hV) →
    ∃ S : GL (Fin (Fintype.card ι)) ℂ, ∀ g t, φ (g,t) * S = S * ψ (σ g,t)

theorem closeFieldsLaw.completed (h : closeFieldsLaw T) (hj : JMExistence R₂) :
    completedLaw T := by
  intro F L _ _ _ _ _ x y J e hn d hd σ hσ hi hf ι _ _ _ V U hV hU ha
  obtain ⟨a,had,_⟩ := integral_lift e hd
  obtain ⟨A,hA⟩ := ha
  obtain ⟨r,l,hr,hl,hd',hu,hv,he⟩ := LocalSupport.LocalLanglands.Level.compare had hU A hA
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨φ,hφ⟩ := hj hpos ((T.atPlace y).param U hU)
    ((Parameter.standard_iff R₂ _ hpos).mpr ((T.atPlace y).normal U hU))
  obtain ⟨ψ,hψ⟩ := hj hpos ((T.atPlace x).param V hV)
    ((Parameter.standard_iff R₂ _ hpos).mpr ((T.atPlace x).normal V hV))
  obtain ⟨S,hS⟩ := h J e hn d hd σ hσ hi hf hV hU r l hr hl hd' hu hv he φ ψ hφ hψ
  exact ⟨S,wd_comparison hn hi hf hφ hψ S hS⟩

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end

end
