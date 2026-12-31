import CHNormalized
import CKCusp
import Positive.ContentUnderRelativeNorm

/- Source CLPower.lean -/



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

open CuspidalBlocks

theorem q_as_square (v : Place K) :
    rationalUnits ℂ (CMNorm.q v) = (sqrtNorm v)^2 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,sqrt_square]
  change (((Primes.norm v : ℕ) : ℚ) : ℂ) = _
  exact Rat.cast_natCast _

theorem half_multiplier (B : GlobalSymbol K (GK K))
    (I : QuadraticReciprocity.{u}) (h : RealPart F j) (n : ℕ) (z : ℤ) :
    ∃ μ, Multiplier n μ ∧ ∀ v : Place K, Angular.valueAt (μ.comp (relNorm h)) v =
      LocalWD.normPower v ((z:ℝ)/2) ^ 2 := by
  obtain ⟨μ,hm,hμ⟩ := quadratic I h n
  let ψ := (Polar.raise (-z)).comp (content F)
  refine ⟨μ * ψ,⟨hm.smooth.mul ((CMNorm.smooth F).comp (Polar.raise (-z))),?_⟩,?_⟩
  · obtain ⟨t,ht⟩ := hm.principal
    refine ⟨t + (-z),fun x ↦ ?_⟩
    rw [MonoidHom.mul_apply,ht,MonoidHom.comp_apply,principal_content,_root_.zpow_add,mul_assoc]
    rfl
  intro v
  rw [Angular.valueAt,MonoidHom.comp_apply,MonoidHom.mul_apply,hμ,one_mul,
    MonoidHom.comp_apply,relative_content B h,prime_content,normPower_half]
  change (rationalUnits ℂ (CMNorm.q v)) ^ (-z) = _
  rw [q_as_square,←zpow_natCast,←_root_.zpow_mul,mul_comm,_root_.zpow_mul,zpow_natCast]

#print axioms half_multiplier

end Precision
end Attach
end BUFM.LLC
end


/- Source CLTwist.lean -/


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

theorem classification (l : Y.localAndDefinite) : LocalClassification Y := by
  obtain ⟨b,hb,_⟩ := l.2.2
  exact ⟨l.1,l.2.1,b,hb⟩

theorem on_twist (B : GlobalSymbol K (GK K)) (I : QuadraticReciprocity.{u})
    (h : RealPart F j) (A : Published.CuspidalModel.Family Y.factors)
    (l : Y.localAndDefinite) (m : SatakeChoice.Independence Y.system)
    (E : ArtinInputs.{u}) (d : DiscreteCenter Y.packets.spectrum.catalogue K)
    (z : ℤ) : CMFunctions A (A.twistedClass d.center ((z:ℝ)/2)) := by
  obtain ⟨μ,hm,hμ⟩ := half_multiplier B I h d.a z
  obtain ⟨χ,hχ,hp⟩ := polar_iff.mp hm
  apply A.of_euler l m
  refine ⟨F,_,_,_,j,h,χ,hp.signs_and_weights h.real,?_⟩
  have lc : LocalCompatibility Y := ⟨l.1,l.2.1⟩
  have hr := (A.euler_laws lc m).traces.rules K d.a
  have ht := A.twistedClass_twist (classification l) d.center ((z:ℝ)/2)
  have hc := (A.labels lc m d.center j).mp (A.center_of_block lc m E d j h.conjugate)
  let Z := Y.packets.spectrum.catalogue.cusps K d.a
  change Z.move j d.center = Z.dual d.center at hc
  let M := Z.finitePart d.center
  let τ := A.twistedClass d.center ((z:ℝ)/2)
  filter_upwards [good_family M,eventually_moved j (good_family M)] with v hv hw
  have hi := hr.transport d.center j v hw
  rw [hc,hr.dual d.center v hv] at hi
  change ((Z.finitePart (Z.move j τ)).raw v).val.charpoly =
      ((Angular.valueAt (χ.fin.comp (relNorm h)) v).val • ((Z.finitePart (Z.dual τ)).raw v).val).charpoly
  rw [hχ,hμ,hr.transport τ j v ((ht.level _).mp hw),ht.finite _ hw,normPower_move]
  let a := LocalWD.normPower v ((z:ℝ)/2)
  have hj : ((Z.finitePart τ).raw v).val.charpoly =
      (scaledUnit a (M.raw v)).val.charpoly := ht.finite v hv
  have hd := (hr.dual τ v ((ht.level _).mp hv)).trans
    (TracePairing.inverse_characteristic hj)
  refine Eq.trans ?_ (same_scaled d.pos _ hd).symm
  change _ = ((a ^ 2).val • (a⁻¹.val • (M.raw v)⁻¹.val)).charpoly
  rw [smul_smul,← Units.val_mul,pow_two,mul_inv_cancel_right]
  exact same_scaled d.pos _ hi.symm

#print axioms on_twist

end Precision
end Attach
end BUFM.LLC
end


/- Source CLStrict.lean -/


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

theorem sort_exponents {d : ℕ} (u : Fin d → Fin n) (hu : Function.Injective u) :
    ∃ e : Equiv.Perm (Fin d), StrictMono (u ∘ e) := by
  let e := Equiv.ofInjective u hu
  let o := Fintype.orderIsoFinOfCardEq (Set.range u)
    ((Fintype.card_congr e).symm.trans (Fintype.card_fin _))
  refine ⟨o.toEquiv.trans e.symm,fun x y h ↦ ?_⟩
  change u (e.symm (o x)) < u (e.symm (o y))
  have ht (x : Fin d) : u (e.symm (o x)) = (o x).val :=
    congrArg Subtype.val (e.apply_symm_apply (o x))
  rw [ht,ht]
  exact o.strictMono h

theorem adjusted_monotone {d : ℕ} {u : Fin d → Fin n} (hu : StrictMono u)
    {q : Fin n → ℤ} (hq : Antitone q) :
    Antitone (fun k : Fin d ↦ q (u k) - (u k).val + k.val) := by
  cases d with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ d =>
    change Monotone (fun k : Fin (d+1) ↦
      OrderDual.toDual (q (u k) - (u k).val + k.val))
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    change q (u k.succ) - (u k.succ).val + k.succ.val ≤
      q (u k.castSucc) - (u k.castSucc).val + k.castSucc.val
    have hv := hu (Fin.castSucc_lt_succ k)
    have hw := hq hv.le
    rw [Fin.val_succ,show k.castSucc.val = k.val from rfl]
    omega

def half_step (n d b : ℕ) (j : Fin b) : ℤ :=
  (d:ℤ) - n + b - 1 - 2 * j.val

theorem half_shift (n d b : ℕ) (j : Fin b) :
    (half_step n d b j : ℝ) / 2 = ((d:ℝ)-n)/2 + StringLabel.shift b j := by
  unfold half_step StringLabel.shift
  push_cast
  ring

theorem adjust_weight {d b : ℕ} {q : Fin n → ℤ} (hq : Antitone q)
    (j : Fin b) (z : Fin d → ℂ) (u : Fin d → Fin n) (hu : Function.Injective u)
    (hz : ∀ k, z k + Isobaric.Ranks.exponent b j =
      (q (u k):ℂ) + Isobaric.Ranks.exponent n (u k)) :
    ∃ c : Fin d → ℤ, Antitone c ∧ ∃ e : Equiv.Perm (Fin d), ∀ k,
      z (e k) + Complex.ofReal ((half_step n d b j:ℝ)/2) = Highest.infinitesimal c k := by
  obtain ⟨e,he⟩ := sort_exponents u hu
  let f := u ∘ e
  refine ⟨fun k ↦ -(q (f k.rev) - (f k.rev).val + k.rev.val),
    fun _ _ e ↦ neg_le_neg (adjusted_monotone he hq (Fin.rev_le_rev.mpr e)),e,fun k ↦ ?_⟩
  rw [Highest.infinitesimal,Fin.rev_rev,half_shift,eq_sub_of_add_eq (hz (e k))]
  unfold StringLabel.shift Isobaric.Ranks.exponent
  simp only [f,Function.comp_apply]
  push_cast
  ring

#print axioms adjust_weight

end Precision
end Attach
end BUFM.LLC
end


/- Source CLWeight.lean -/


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

theorem twist_weight (A : Published.CuspidalModel.Family Y.factors)
    (l : LocalClassification Y) (h : L.matchesWeight a) (ha : ∀ s, Antitone (a s))
    (i : L.I) (k : Fin (L.block i).b) :
    ∃ b : Highest.Weight K (L.block i).a,
      Highest.OfWeight (Y.packets.spectrum.systems K (L.block i).a).classes
        (A.twistedClass (L.block i).center
          ((half_step n (L.block i).a (L.block i).b k:ℝ)/2)) b := by
  let d := L.block i
  let r := (half_step n d.a d.b k:ℝ)/2
  let Z := Y.packets.spectrum.catalogue.cusps K d.a
  have hs (s : K →ₐ[ℚ] ℂ) :
      ∃ b : Fin d.a → ℤ, Antitone b ∧ ∃ e : Equiv.Perm (Fin d.a), ∀ j,
        Z.infinitesimal (A.twistedClass d.center r) s (e j) = Highest.infinitesimal b j := by
    obtain ⟨e,he⟩ := h s
    let p : Fin d.a → L.entries := fun j ↦ ⟨i,j,k⟩
    have hp : Function.Injective p := by
      intro x y h
      exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h).2)
    obtain ⟨b,hb,σ,hσ⟩ := adjust_weight (ha s) k (Z.infinitesimal d.center s)
      (e ∘ p) (e.injective.comp hp) (fun j ↦ he (p j))
    obtain ⟨t,ht⟩ := (A.twistedClass_twist l d.center r).infinity s
    exact ⟨b,hb,σ.trans t,fun j ↦ (ht (σ j)).trans (hσ j)⟩
  choose b hb he using hs
  exact ⟨b,hb,he⟩

#print axioms twist_weight

end Precision
end Attach
end BUFM.LLC
end


/- Source CLSignal.lean -/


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

theorem normalized_scalar (v : Place K) (n d b : ℕ) (k : Fin b) :
    Potential.normPower v d * (LocalWD.normPower v ((half_step n d b k:ℝ)/2)).val =
      Potential.normPower v n * (LocalWD.normPower v (StringLabel.shift b k)).val := by
  have hv : 0 < (Primes.norm v : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (Completions.positive_norm v))
  rw [half_shift]
  simp only [Potential.normPower,LocalWD.normPower,Units.val_mk0,
    Real.inv_rpow hv.le,← Real.rpow_neg hv.le,← Complex.ofReal_mul,← Real.rpow_add hv]
  have h : -((1 - (d:ℝ)) / 2) + -(((d:ℝ)-n)/2 + StringLabel.shift b k) =
      -((1 - (n:ℝ)) / 2) + -StringLabel.shift b k := by ring
  rw [h]

theorem signal {Z : Cusps K n} {π τ : Z.Rep} {d b : ℕ} {k : Fin b}
    (hn : 0 < n) (ht : Z.RealTwist π τ ((half_step d n b k:ℝ)/2)) :
    ∀ᶠ v : Place K in cofinite,
      Potential.normPower v n * ((Z.finitePart τ).raw v).val.trace =
        Potential.normPower v d * ((LocalWD.normPower v (StringLabel.shift b k)).val *
          ((Z.finitePart π).raw v).val.trace) := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  filter_upwards [good_family (Z.finitePart π)] with v hv
  rw [trace_eq_neg_charpoly_coeff,ht.finite v hv,← trace_eq_neg_charpoly_coeff,
    trace_smul,smul_eq_mul,← mul_assoc,normalized_scalar,mul_assoc]

#print axioms signal

end Precision
end Attach
end BUFM.LLC
end


/- Source CLAttach.lean -/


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

theorem by_dimension (D : Coefficient.Comparison V.D)
    (hr : CMAttachment Φ Y A) (e : Fintype.card ι = n)
    (π : (Y.factors.all K n).Rep) (hp : CMFunctions A π)
    (hw : Highest.OfWeight (Y.packets.spectrum.systems K n).classes π a) :
    ∃ B : GK K →* Matrix (Fin n) (Fin n) (Closure V.D),
      (letI := Valued.mk' D.A.valuation
       Continuous (fun g ↦ (B g).trace)) ∧
      ∀ᶠ v : Place K in cofinite, (B (reference v).φ⁻¹).trace =
        D.j (Potential.normPower v n *
          (((Y.packets.spectrum.systems K n).finitePart π).raw v).val.trace) := by
  subst n
  obtain ⟨s,_,hs,hf,_⟩ := cm_heights (ι:=ι) hr D π a hp hw
  let t := (Units.coeHom _).comp s
  letI := Valued.mk' D.A.valuation
  refine ⟨Isobaric.reorder (Fintype.equivFin ι) t,
    hs.matrix_trace.congr (fun g ↦ (Isobaric.trace_reorder _ t g).symm),?_⟩
  filter_upwards [hf] with v hv
  rw [Isobaric.trace_reorder]
  exact hv

theorem attach_slot (D : Coefficient.Comparison V.D) (hr : CMAttachment Φ Y A)
    (B : GlobalSymbol K (GK K)) (I : QuadraticReciprocity.{u}) (h : RealPart F j)
    (l : Y.localAndDefinite) (m : SatakeChoice.Independence Y.system)
    (E : ArtinInputs.{u}) (ha : ∀ s, Antitone (a s)) (hw : L.matchesWeight a)
    (i : L.I) (k : Fin (L.block i).b) :
    ∃ T : GK K →* Matrix (Fin (L.block i).a) (Fin (L.block i).a) (Closure V.D),
      (letI := Valued.mk' D.A.valuation
       Continuous (fun g ↦ (T g).trace)) ∧
      ∀ᶠ v : Place K in cofinite, (T (reference v).φ⁻¹).trace =
        D.j (Potential.normPower v n * ((LocalWD.normPower v
          (StringLabel.shift (L.block i).b k)).val * ((L.dataAt i).raw v).val.trace)) := by
  let d := L.block i
  let z := half_step n d.a d.b k
  have ht := A.twistedClass_twist (classification l) d.center ((z:ℝ)/2)
  have hp := on_twist B I h A l m E d z
  obtain ⟨a',hw'⟩ := twist_weight A (classification l) hw ha i k
  obtain ⟨T,hT,hf⟩ := by_dimension D hr (ι:=ULift.{u} (Fin d.a))
    (by simp) _ hp hw'
  refine ⟨T,hT,?_⟩
  filter_upwards [hf,signal d.pos (d:=n) (k:=k) ht] with v hv hv'
  exact hv.trans (congrArg D.j hv')

#print axioms attach_slot

end Precision
end Attach
end BUFM.LLC
end


/- Source CLSum.lean -/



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

theorem component_class {t : GK K →* Matrix (Fin n) (Fin n) (Closure V.D)} (a b : GK K) :
    (t (a*b*a⁻¹)).trace = (t b).trace := by
  rw [map_mul,map_mul,trace_mul_cycle,←map_mul,inv_mul_cancel,map_one,one_mul]

theorem sum_traces {I : Type v} [Fintype I] {d b : I → ℕ}
    (D : Coefficient.Comparison V.D) (dense : Chebotarev K)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (σ g).val)
    (T : ∀ i, Fin (b i) → GK K →* Matrix (Fin (d i)) (Fin (d i)) (Closure V.D))
    (ht : letI := Valued.mk' D.A.valuation
          ∀ i j, Continuous fun g ↦ (T i j g).trace)
    (he : ∀ᶠ v : Place K in cofinite, (σ (reference v).φ⁻¹).val.trace =
      ∑ i, ∑ j, (T i j (reference v).φ⁻¹).trace) :
    ∀ g, (σ g).val.trace = ∑ i, ∑ j, (T i j g).trace := by
  letI := Valued.mk' D.A.valuation
  have hl : Continuous fun g ↦ ∑ i, ∑ j, (T i j g).trace :=
    continuous_finset_sum _ (fun i _ ↦ continuous_finset_sum _ (fun j _ ↦ ht i j))
  have h := Scalar.points_dense dense (eventually_cofinite.mp he)
  refine congrFun (h.equalizer hc.matrix_trace hl ?_)
  funext y
  rcases y with ⟨⟨v,hv⟩,g⟩
  simp only [Function.comp_apply,Scalar.point,trace_class,component_class]
  exact not_not.mp hv

theorem trace_at_blocks
    (D : Coefficient.Comparison V.D) (hr : CMAttachment Φ Y A)
    (B : GlobalSymbol K (GK K)) (I : QuadraticReciprocity.{u}) (h : RealPart F j)
    (l : Y.localAndDefinite) (m : SatakeChoice.Independence Y.system)
    (E : ArtinInputs.{u}) (ha : ∀ s, Antitone (a s)) (hw : L.matchesWeight a)
    (dense : Chebotarev K) (hc : letI := Valued.mk' D.A.valuation
                               Continuous fun g ↦ (σ g).val)
    (hf : ∀ᶠ v : Place K in cofinite, (σ (reference v).φ⁻¹).val.trace =
      D.j (Potential.normPower v n * atBlocks L v)) :
    ∃ T : ∀ i, Fin (L.block i).b → GK K →*
      Matrix (Fin (L.block i).a) (Fin (L.block i).a) (Closure V.D),
      ∀ g, (σ g).val.trace = ∑ i, ∑ j, (T i j g).trace := by
  choose T ht hi using attach_slot D hr B I h l m E ha hw
  refine ⟨T,sum_traces D dense hc T ht ?_⟩
  filter_upwards [hf,eventually_all.mpr (fun i ↦ eventually_all.mpr (hi i))] with v hv hv'
  rw [hv]
  simp only [atBlocks, Finset.mul_sum,map_sum,hv']

#print axioms trace_at_blocks

end Precision
end Attach
end BUFM.LLC
end


/- Source CLTransfer.lean -/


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

/-- Multiplicity-one and a single cuspidal class are consequences of
the Frobenius traces of a discrete transfer of regular weight. -/
theorem discrete_to_cusp [Nonempty ι]
    (hr : CMAttachment Φ Y A)
    (B : ∀ (F : Type u) [Field F] [NumberField F], Y.symbols.FiniteLaw F)
    (h : RealPart F j) (l : Y.localAndDefinite)
    (m : SatakeChoice.Independence Y.system) (E : ArtinInputs.{u})
    {a : Highest.Weight K (Fintype.card ι)}
    (ha : ∀ s, Antitone (a s)) (hw : L.matchesWeight a)
    (hs : SingleBlock.Simple σ.range)
    (hc : letI := Valued.mk' D.A.valuation
          Continuous fun g ↦ (σ g).val)
    (hf : ∀ᶠ v : Place K in cofinite,
      (σ (reference v).φ⁻¹).val.trace =
      D.j (Potential.normPower v (Fintype.card ι) * atBlocks L v)) :
    ∃ π : (Y.factors.all K (Fintype.card ι)).Rep, CMFunctions A π ∧
      Highest.OfWeight (Y.packets.spectrum.systems K _).classes π (contra a) ∧
      frobeniusTrace Y D π σ := by
  let G := PlaceRing.DirectArtin.Global Y.symbols.family
    (PlaceRing.DirectArtin.LocalSymbols.assembled B E.split)
  let I : QuadraticReciprocity.{u} := GlobalArtin.Quadratic.reciprocity G E.split
  obtain ⟨T,ht⟩ := trace_at_blocks D hr ((G.symbol K).imaginary h.imaginary).toGlobalSymbol
    I h l m E ha hw (E.split K) hc hf
  exact cusp I h A ⟨l.1,l.2.1⟩ m E ha hw hs T ht hf

#print axioms discrete_to_cusp

end Precision
end Attach
end BUFM.LLC
end

