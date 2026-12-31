import CoreBatch00551
import CoreBatch00555
import BUFM.JacobianPoints
import BUFM.SeriesPresentation
import Positive.CoarseJoint
import Positive.CoarseWeights
import Positive.CoarseGenerators
import BUFM.Subbase
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import BUFM.FundamentalTranslation
import CoreBatch00312


-- Positive.ThePreciseRelativePresentationFromTheTwoCounts
section





/-! # A relative presentation at the dimension of the actual tangent space -/
noncomputable section
namespace BUFM.Series
open IsLocalRing MvPowerSeries Matrix Conormal Module Jet 
universe u
variable {Λ σ τ : Type u} [CommRing Λ] [IsLocalRing Λ] [Fintype σ] [Fintype τ]
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
  [Finite (ResidueField Λ)]
local notation "S₀" => MvPowerSeries σ Λ
local notation "κ₀" => ResidueField (MvPowerSeries σ Λ)
/-- A relative presentation with the exact number of parameters from
the tangent count and at most the dual group exponent in equations. -/
theorem presentation_from_counts (CA : CommutativeAlgebra.{u})
    {I : Ideal S₀} (hi : I ≠ ⊤) {s : Finset I} (hs : Full s)
    {width loss e Y : ℕ}
    (ht : Nat.card (LinearMap.ker (jacobian (residue S₀) s).mulVecLin) *
      Nat.card κ₀ ^ e * Nat.card κ₀ ^ loss = Y * Nat.card κ₀ ^ width)
    (hc : Nat.card κ₀ ^ s.card *
      Nat.card (LinearMap.ker (jacobian (residue S₀) s).mulVecLin) ≤
      Y * Nat.card κ₀ ^ Fintype.card σ) :
    ∃ (h : ℕ) (J T : Type u) (_ : Fintype J) (_ : Fintype T)
      (g : MvPowerSeries J Λ →+* S₀ ⧸ I) (w : T → MvPowerSeries J Λ),
      Y = Nat.card κ₀ ^ h ∧ Function.Surjective g ∧
      g.comp (C J Λ) = (Ideal.Quotient.mk I).comp (C σ Λ) ∧
      RingHom.ker g = Ideal.span (Set.range w) ∧
      Fintype.card J + loss + e = width + h ∧ Fintype.card T ≤ h := by
  classical
  let y : ↥s → S₀ := fun i ↦ i.val.val
  have hy : RingHom.ker (Ideal.Quotient.mk I) = Ideal.span (Set.range y) := by
    rw [Ideal.mk_ker]
    apply le_antisymm
    · intro z hz
      obtain ⟨c,hc'⟩ := hs ⟨z,hz⟩
      have he : ∑ i ∈ s, c i * i.val = z := by
        have he := congrArg I.subtype hc'
        rw [map_sum] at he
        exact he
      rw [← he]
      exact Ideal.sum_mem _ fun i h ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨i,h⟩,rfl⟩)
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact i.val.property
  obtain ⟨hn,ha⟩ := CA.complete Λ σ
  haveI := Polar.residue_series (Λ := Λ) (τ := σ)
  haveI := Ideal.Quotient.nontrivial hi
  haveI := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  haveI := Curves.quot_complete (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨J,T,_,_,g,w,hg,hc',hker,hJ,hT⟩ :=
    minimize_presentation CA _ Ideal.Quotient.mk_surjective y hy
  let D := (relativeLinear y).mulVecLin
  have hd : (relativeLinear y).rank + finrank κ₀ (LinearMap.ker D) = Fintype.card σ := by
    rw [← finrank_pi κ₀ (ι := σ)]
    exact D.finrank_range_add_finrank_ker
  have hu : Nat.card (LinearMap.ker (jacobian (residue S₀) s).mulVecLin) =
      Nat.card κ₀ ^ finrank κ₀ (LinearMap.ker D) := Module.natCard_eq_pow_finrank
  rw [hu] at ht hc
  obtain ⟨h,hY,hw,he⟩ := exponents_of_counts Finite.one_lt_card hd ht hc
  rw [Fintype.card_coe] at hT
  exact ⟨h,J,T,inferInstance,inferInstance,g,w,hY,hg,hc',hker,hJ ▸ hw,by omega⟩

end BUFM.Series

end
end


-- Positive.AnExactPresentationAtTheSameResidualArithmeticPoint
section





/-! # The exact exponents of dual classes and invariants at one residual point -/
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
open KernelSize
variable {A : Presentation w d ν K m a} [Finite Z] [Fintype ξ] [Fintype T] [Fintype J]
    {p : ℕ} [Fact p.Prime] {loss : ℕ} {sharp : Bool}
    {Q : Ideal (MvPowerSeries (Position ξ ι T J) Λ)} {x : MvPowerSeries (Position ξ ι T J) Λ}
open Curves Series

open Characters CompactSupport
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]

    {ys : Cells P → U} {k h c n : ℕ}
    (V : Site A.raw (K (σ n)) m A.old ys C p k h c loss)
local notation "κ" => ResidueField SeriesRing
local notation "t" => residue SeriesRing
local notation "resChar" => induced t (induced baseMap ν)
local notation "TW" => CompactSupport.cyclo (Additive Cˣ) V.ε k
local notation "Wᵣ" => A.raw.repr t (μ := resChar) (fun _ ↦ rfl)
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 300000
/-- The two exponents are those of the actual invariants and dual
classes at the same residual point. -/
def ExactAtResidual : Prop :=
  ∃ (ρ : V.G →* Point d resChar), Match V.p₀ V.q₁ Wᵣ ρ ∧
    ∃ (e h : ℕ) (F B : Type u) (_ : Fintype F) (_ : Fintype B)
      (g : MvPowerSeries F Λ →+* SeriesRing ⧸ A.ideal)
      (w : B → MvPowerSeries F Λ),
      Nat.card (invariants (dual ((restricted d resChar).comp ρ) TW)) =
        Nat.card κ ^ e ∧ e ≤ (Fintype.card ι)^2 ∧
      Nat.card (dualClasses ((restricted d resChar).comp ρ) TW V.Ω V.tr
        (localChoices V.s ρ (A.raw.marks t))) = Nat.card κ ^ h ∧
      Function.Surjective g ∧
      g.comp (MvPowerSeries.C F Λ) = (Ideal.Quotient.mk A.ideal).comp baseMap ∧
      RingHom.ker g = Ideal.span (Set.range w) ∧
      Fintype.card F + loss + e = Fintype.card ι * Fintype.card J + h ∧
      Fintype.card B ≤ h

variable [Finite (ResidueField Λ)] [IsNoetherianRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ]
    [Finite (ResidueField (MvPowerSeries (Position ξ ι T J) Λ))] [CharP (ResidueField (MvPowerSeries (Position ξ ι T J) Λ)) p] [CharP (ResidueField (ResidueField (MvPowerSeries (Position ξ ι T J) Λ))) p]
    {rel : Finset A.ideal} (D : Conormal.Joint rel (residue (MvPowerSeries (Position ξ ι T J) Λ)))

theorem residual_at_site (CA : CommutativeAlgebra.{u}) (hd : Diagonal K σ) (hs : D.Sizes d (induced baseMap ν) n)
    (bound : Bound p (5*k) ι D.R) (hp : Precision p k (0 : κ))
    (hi : A.ideal ≤ RingHom.ker t) (hf : Full rel)
    (hv : ∀ ρ : V.G →* Point d resChar, Match V.p₀ V.q₁ Wᵣ ρ →
      Nat.card (invariants (dual ((restricted d resChar).comp ρ) TW)) ≤ Nat.card κ ^ (Fintype.card ι)^2) :
    ExactAtResidual V := by
  obtain ⟨ρ,hm,H,hloss,hscore⟩ := V.common D A.dense A.relative
    (Raw.series_substitution A.c) hd hs A.tags bound hp hi
  have hc := stabilized hd H.precision V.links hs.2.1 V.kernel V.killed
    (V.residual_tag t (fun _ ↦ rfl) hm) (V.residual_matrix t (fun _ ↦ rfl) hm)
    V.residualCyclo (V.at_old t (μ := resChar) (fun _ ↦ rfl)) hm
  have he := jacobianEquiv hi hf hc
  let M := Nat.card (LinearMap.ker (jacobian t rel).mulVecLin)
  let Y := dualClasses ((restricted d resChar).comp ρ) TW V.Ω V.tr (localChoices V.s ρ (A.raw.marks t))
  let I := invariants (dual ((restricted d resChar).comp ρ) TW)
  haveI := H.tors_finite
  have ht : M * Nat.card I * Nat.card κ ^ loss =
      Nat.card Y * Nat.card κ ^ (Fintype.card ι * Fintype.card J) := by
    unfold M
    have ht := H.pt a
    rw [hloss] at ht
    rw [Nat.card_congr he]
    exact ht
  have hm₀ : 0 < M := Nat.card_pos
  have hi₀ : 0 < Nat.card I := Nat.card_pos
  haveI : Finite Y := Nat.finite_of_card_ne_zero fun hz ↦ by
    rw [hz,zero_mul] at ht
    exact (Nat.mul_pos (Nat.mul_pos hm₀ hi₀) (pow_pos Nat.card_pos _)).ne' ht
  obtain ⟨q,hq⟩ := hscore (inferInstanceAs (Finite Y))
  have hlin : ∀ (g : V.G) (b : κ) (x : Space P κ),
      (restricted d resChar).comp ρ g (b • x) =
        b • (restricted d resChar).comp ρ g x :=
    fun g b x ↦ Subtype.ext (map_smul (Point.adj d resChar (ρ g)) b x.val)
  obtain ⟨e,he'⟩ := dual_fixed_card TW hlin
  have heI : Nat.card I = Nat.card κ ^ e := he'
  have he₀ : e ≤ (Fintype.card ι)^2 :=
    (Nat.pow_le_pow_iff_right Finite.one_lt_card).mp (heI ▸ hv ρ hm)
  rw [heI] at ht
  obtain ⟨h,F,J',_,_,g,w,hu,hg,hb,hker,hx,hy⟩ :=
    presentation_from_counts CA A.proper_ideal hf ht (D.counts q hq)
  exact ⟨ρ,hm,e,h,F,J',inferInstance,inferInstance,g,w,heI,he₀,hu,hg,hb,hker,hx,hy⟩

end Presentation
end BUFM.Polar

end
end


-- Positive.ThePreciseVariableAndEquationCountsAtArbitrarilyDeepLevels
section



/-! # The minimal relative presentation at an arbitrarily deep stabilized level -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "VarsC2" => Position ξ ι T J
local notation "SeriesRingC2" => MvPowerSeries VarsC2 Λ
local notation "baseMapC2" => MvPowerSeries.C VarsC2 Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Jet
namespace Presentation
open KernelSize
variable {A : Presentation w d ν K m a} [Finite Z] [Fintype ξ] [Fintype T] [Fintype J]
    {p : ℕ} [Fact p.Prime] {loss : ℕ} {sharp : Bool}
    {Q : Ideal (MvPowerSeries (Position ξ ι T J) Λ)} {x : MvPowerSeries (Position ξ ι T J) Λ}
open Curves Series

open Characters CompactSupport
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    {ys : Cells P → U} {k : ℕ}
    {F : FixedBase d p} {H₀ : Subgroup F.Γ} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {e : U} {root : ∀ i, ℕ → L i}
    (D₀ : Tower F K m A.old e H₀ v u root C loss) (Y : Origin A.raw F v H₀)
    (hd : Diagonal K σ)
    [Finite (ResidueField Λ)] [CharP (ResidueField Λ) p]

local notation "κ₅" => ResidueField SeriesRingC2

variable [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 300000
include D₀ hd Y in
/-- At arbitrarily deep stabilized levels the presentation has the
exact relative variable count, with the bound from the dual classes
at that same level. -/
theorem exact_presentation (CA : CommutativeAlgebra.{u}) (lower : ℕ) :
    ∃ (i b : ℕ) (V : Site A.raw (K (σ i)) m A.old (fun _ ↦ 1) C p b 1 1 loss),
      lower ≤ σ i ∧ ExactAtResidual (A:=A) (σ:=σ) (n:=i) V := by
  haveI := residue_series (τ := VarsC2) (Λ := Λ)
  haveI : CharP κ₅ p := res_char (MvPowerSeries.constantCoeff VarsC2 Λ)
  haveI : CharP (ResidueField κ₅) p := residue_of_field
  obtain ⟨rel,hm⟩ := minimal_exists (residue SeriesRingC2) A.ideal
  obtain ⟨D⟩ := hm.diagram A.proper
  haveI : CharP (ResidueField D.R) p := res_char (D.π.comp D.U.pr)
  obtain ⟨k,_,_,bound,hp⟩ := BUFM.Polar.simultaneous (p := p) (ι := ι) (E := D.R)
    (precision_one (B := κ₅))
  obtain ⟨s,hs⟩ := D.all_sizes d (induced baseMapC2 ν)
  obtain ⟨i,hi,hdep,hr⟩ := D₀.move.deep_level Y A.dense (ys := fun _ ↦ 1)
    (fun _ ↦ by rw [map_one,map_one]) k (Nat.zero_lt_one) (Nat.zero_lt_one) hd lower s
  let M := D₀.levels (σ i)
  obtain ⟨tr,td,_⟩ := D₀.duality (σ i) k (precision_pos hp)
  have hj : A.ideal ≤ RingHom.ker (residue SeriesRingC2) :=
    fun _ h ↦ (residue_eq_zero_iff _).mpr (A.proper h)
  refine ⟨i,k,M.site hr td,hdep,residual_at_site (M.site hr td) D CA hd (hs _ hi) bound hp hj hm.full ?_⟩
  intro ρ hρ
  exact M.coarse_bound (ρ := ρ) hp

end Presentation
end BUFM.Polar

end
end


-- Positive.CompletenessOfTheChangedPresentationOverAnyCoefficientRing
section




/-! # Completeness and the residue field after the local change of base -/
noncomputable section
namespace BUFM.Series
open IsLocalRing MvPowerSeries
universe u
variable {Λ B R S σ τ : Type u} [CommRing Λ] [IsLocalRing Λ]
  [CommRing B] [IsLocalRing B] [CommRing R] [CommRing S] [Fintype σ]
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
/-- The transported equations still cut out a complete Noetherian
local coefficient algebra. -/
theorem change_ring (CA : CommutativeAlgebra.{u}) [Nontrivial R]
    [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)]
    (a : Λ →+* B) (f : MvPowerSeries σ Λ →+* R)
    (y : τ → MvPowerSeries σ Λ) (hy : RingHom.ker f = Ideal.span (Set.range y)) :
    let I := Ideal.span (Set.range ((MvPowerSeries.map σ a) ∘ y))
    let V := MvPowerSeries σ B ⧸ I
    I ≠ ⊤ ∧ ∃ _ : IsLocalRing V, IsNoetherianRing V ∧
      IsAdicComplete (maximalIdeal V) V ∧ Finite (ResidueField V) := by
  intro I V
  obtain ⟨hn,ha⟩ := CA.complete B σ
  haveI := Polar.residue_series (Λ := B) (τ := σ)
  haveI := toward_finite (MvPowerSeries.map σ a)
  have hs : I ≤ maximalIdeal _ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h : f (y i) = 0 := RingHom.mem_ker.mp
      ((show Ideal.span (Set.range y) ≤ RingHom.ker f from hy.symm.le)
        (Ideal.subset_span ⟨i,rfl⟩))
    exact map_nonunit (MvPowerSeries.map σ a) _ (fun hu ↦ (hu.map f).ne_zero h)
  have hp := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hs
  haveI := Ideal.Quotient.nontrivial hp
  let q := Ideal.Quotient.mk I
  haveI := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  haveI := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  exact ⟨hp,inferInstance,inferInstance,Curves.quot_complete q Ideal.Quotient.mk_surjective,
    Finite.of_surjective _ (Curves.surj_residue q Ideal.Quotient.mk_surjective)⟩

end BUFM.Series

end
end


-- Positive.LocalBaseChangeWithAllEquationsAndTheCompletePushoutIdentity
section


/-! # The presentation after extension of local coefficient rings -/
noncomputable section
namespace BUFM.Series
open IsLocalRing MvPowerSeries
universe u
variable {Λ B R S σ τ : Type u} [CommRing Λ] [IsLocalRing Λ]
  [CommRing B] [IsLocalRing B] [CommRing R] [CommRing S] [Fintype σ]
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 240000
/-- The same list of equations on the same set of variables gives
a complete local pushout. Its universal property is stated within the
category with finite residue fields. -/
def TransportedEquations (a : Λ →+* B) (f : MvPowerSeries σ Λ →+* R)
    (y : τ → MvPowerSeries σ Λ) : Prop :=
    let u := MvPowerSeries.map σ a
    let I := Ideal.span (Set.range (u ∘ y))
    let V := MvPowerSeries σ B ⧸ I
    let q := Ideal.Quotient.mk I
    Function.Surjective q ∧
    RingHom.ker q = Ideal.span (Set.range (u ∘ y)) ∧
    (∃ _ : IsLocalRing V, IsNoetherianRing V ∧
      IsAdicComplete (maximalIdeal V) V ∧ Finite (ResidueField V)) ∧
    ∃ j : R →+* MvPowerSeries σ B ⧸ I,
      j.comp f = q.comp u ∧
      j.comp (f.comp (C σ Λ)) = (q.comp (C σ B)).comp a ∧
      ∀ (S : Type u) [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
        [Finite (ResidueField S)] (r : R →+* S) (b : B →+* S),
        r.comp (f.comp (C σ Λ)) = b.comp a →
        ∃! v : MvPowerSeries σ B ⧸ I →+* S,
          v.comp j = r ∧ v.comp (q.comp (C σ B)) = b

/-- Minimality is only needed before the change of coefficients. -/
theorem transported_equations (CA : CommutativeAlgebra.{u}) [Nontrivial R]
    [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)]
    (a : Λ →+* B) (f : MvPowerSeries σ Λ →+* R) (hf : Function.Surjective f)
    (y : τ → MvPowerSeries σ Λ) (hy : RingHom.ker f = Ideal.span (Set.range y)) :
    TransportedEquations a f y :=
  ⟨Ideal.Quotient.mk_surjective,Ideal.mk_ker,(change_ring CA a f y hy).2,
    change_equations a f hf y hy⟩
end BUFM.Series

end
end


-- Extended755.E171
section




/-! # A finite product has the disjoint union of the geometric points. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal.Components
universe u
open scoped Classical
variable {I : Type} {R : Type u} [CommRing R]
set_option maxHeartbeats 2900000

theorem projective_pi (A : I → Type u) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ i, Module.Projective R (A i)] [Finite I] : Module.Projective R (∀ i, A i) := by
  letI := Fintype.ofFinite I
  apply Module.Projective.of_lifting_property
  intro M N _ _ _ _ f g hf
  have h (i : I) := Module.projective_lifting_property f (g.comp (LinearMap.single R A i)) hf
  choose t ht using h
  refine ⟨∑ i, (t i).comp (LinearMap.proj i), LinearMap.ext (fun a ↦ ?_)⟩
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply, map_sum]
  have h' (i : I) : f (t i (a i)) = g (Pi.single i (a i)) := DFunLike.congr_fun (ht i) (a i)
  simp only [h', ← map_sum, Finset.univ_sum_single]

end BUFM.PositiveBG.LinePaths.Diagonal.Components

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal.Components
universe u
open scoped Classical
variable {I : Type} {R : Type u} [CommRing R]
set_option maxHeartbeats 2900000

variable {A : I → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    {E : Type u} [Field E] [Algebra R E]

theorem coord_mul (a : ∀ i, A i) (i : I) :
    a * (Pi.single i (1:A i)) = Pi.single i (a i) := by
  funext j
  rw [Pi.mul_apply]
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same, mul_one]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]

theorem coordinate [Finite I] (x : (∀ i, A i) →ₐ[R] E) :
    ∃ i, x (Pi.single i (1:A i)) = 1 := by
  letI := Fintype.ofFinite I
  have h : ∑ i, x (Pi.single i (1:A i)) = 1 := by
    rw [← map_sum, Finset.univ_sum_single]
    exact map_one x
  obtain ⟨i,-,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.symm ▸ one_ne_zero)
  refine ⟨i, (mul_left_cancel₀ hi ?_)⟩
  rw [mul_one, ← map_mul, ← Pi.single_mul, one_mul]

def component (x : (∀ i, A i) →ₐ[R] E) (i : I) (h : x (Pi.single i (1:A i)) = 1) :
    A i →ₐ[R] E :=
  AlgHom.ofLinearMap (x.toLinearMap.comp (LinearMap.single R A i)) h (by
    intro a b
    change x (Pi.single i (a*b)) = x (Pi.single i a) * x (Pi.single i b)
    rw [Pi.single_mul, map_mul])

theorem through_coord [Finite I] (x : (∀ i, A i) →ₐ[R] E) :
    ∃ (i : I) (y : A i →ₐ[R] E), y.comp (Pi.evalAlgHom R A i) = x := by
  obtain ⟨i,h⟩ := coordinate x
  refine ⟨i,component x i h,AlgHom.ext (fun a ↦ ?_)⟩
  change x (Pi.single i (a i)) = x a
  rw [← coord_mul, map_mul,h,mul_one]

end BUFM.PositiveBG.LinePaths.Diagonal.Components

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal.Components
universe u
open scoped Classical
variable {I : Type} {R : Type u} [CommRing R]
set_option maxHeartbeats 2900000

variable {A : I → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    {E : Type u} [Field E] [Algebra R E]

theorem distinguish {i j : I} (x : A i →ₐ[R] E) (y : A j →ₐ[R] E)
    (h : x.comp (Pi.evalAlgHom R A i) = y.comp (Pi.evalAlgHom R A j)) :
    i = j := by
  by_contra he
  have e := DFunLike.congr_fun h (Pi.single i (1:A i))
  change x (Pi.single i (1:A i) i) = y (Pi.single i (1:A i) j) at e
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm he), map_one, map_zero] at e
  exact one_ne_zero e

theorem disjoint_union [Finite I] :
    Function.Bijective
      (fun x : Σ i, A i →ₐ[R] E ↦ x.2.comp (Pi.evalAlgHom R A x.1)) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain rfl := distinguish x y h
    suffices x = y from congrArg (Sigma.mk i) this
    apply AlgHom.ext
    intro b
    have e := DFunLike.congr_fun h (Pi.single i b)
    change x (Pi.single i b i) = y (Pi.single i b i) at e
    rwa [Pi.single_eq_same] at e
  · intro x
    obtain ⟨i,y,hy⟩ := through_coord x
    exact ⟨⟨i,y⟩,hy⟩

end BUFM.PositiveBG.LinePaths.Diagonal.Components

end
end


-- Extended755.E213
section





/-! # Minimizing the last nonzero coordinate along the standard flag. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

def leading (i : ι) (x : ι → F) : Prop := x i ≠ 0 ∧ ∀ k, i < k → x k = 0

def column (j : ι) (x : ι → F) : Prop := x j = 1 ∧ ∀ k, j < k → x k = 0

theorem exists_leading (g : GL ι F) {x : ι → F} {j : ι} (h : column j x) :
    ∃ i, leading i (g.val *ᵥ x) := by
  let s := Finset.univ.filter (fun i ↦ (g.val *ᵥ x) i ≠ 0)
  have hs : s.Nonempty := by
    by_contra hn
    have hz : g.val *ᵥ x = 0 := by
      funext i
      exact Classical.byContradiction fun e ↦ hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    letI := g.invertible
    have he := mulVec_injective_of_invertible g.val (hz.trans g.val.mulVec_zero.symm)
    exact one_ne_zero (h.1.symm.trans (congrFun he j))
  refine ⟨s.max' hs,(Finset.mem_filter.mp (s.max'_mem hs)).2,?_⟩
  intro k hk
  by_contra hne
  exact not_le.mpr hk (s.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩))

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

structure Pivot (g : GL ι F) (j i : ι) (x : ι → F) : Prop where
  admissible : column j x
  last : leading i (g.val *ᵥ x)
  least : ∀ {y : ι → F} {k : ι}, column j y → leading k (g.val *ᵥ y) → i ≤ k

theorem choose_pivot (g : GL ι F) (j : ι) : ∃ i x, Pivot g j i x := by
  let s := Finset.univ.filter (fun i ↦ ∃ y, column j y ∧ leading i (g.val *ᵥ y))
  have hs : s.Nonempty := by
    let x := fun i ↦ if i = j then (1:F) else 0
    have h : column j x := ⟨if_pos rfl,fun _ hk ↦ if_neg (ne_of_gt hk)⟩
    obtain ⟨i,hi⟩ := exists_leading g h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,h,hi⟩⟩
  obtain ⟨x,hx,h⟩ := (Finset.mem_filter.mp (s.min'_mem hs)).2
  refine ⟨s.min' hs,x,hx,h,?_⟩
  intro y k hy hk
  exact s.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,hk⟩)

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

theorem Pivot.distinct {g : GL ι F} {a b i j : ι} {x y : ι → F}
    (hx : Pivot g a i x) (hy : Pivot g b j y) (hab : a < b) : i ≠ j := by
  rintro rfl
  let t := (g.val *ᵥ y) i / (g.val *ᵥ x) i
  have h : column b (y - t • x) := by
    constructor
    · change y b - t * x b = _
      rw [hy.admissible.1,hx.admissible.2 b hab,mul_zero,sub_zero]
    intro k hk
    change y k - t * x k = _
    rw [hy.admissible.2 k hk, hx.admissible.2 k (hab.trans hk),mul_zero,sub_zero]
  obtain ⟨k,hk⟩ := exists_leading g h
  have he := hy.least h hk
  apply hk.1
  rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rcases he.eq_or_lt with rfl|hl
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hx.last.1).symm
  rw [hy.last.2 k hl,hx.last.2 k hl,mul_zero,sub_zero]

theorem pivot_permutation (g : GL ι F) :
    ∃ (σ : Equiv.Perm ι) (x : ι → ι → F), ∀ j, Pivot g j (σ j) (x j) := by
  choose s x h using choose_pivot g
  have hs : Function.Injective s := by
    intro i j e
    rcases lt_trichotomy i j with h'|h'|h'
    · exact ((h i).distinct (h j) h' e).elim
    · exact h'
    · exact ((h j).distinct (h i) h' e.symm).elim
  exact ⟨Equiv.ofBijective s ((Fintype.bijective_iff_injective_and_card s).mpr ⟨hs,rfl⟩),x,h⟩

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E214
section


/-! # The Bruhat decomposition by column operations. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

def permutation (σ : Equiv.Perm ι) : Matrix ι ι F :=
  Matrix.of (fun i j ↦ if i = σ j then 1 else 0)

theorem right_permutation (σ : Equiv.Perm ι) (A : Matrix ι ι F) (i j : ι) :
    (A * permutation (F:=F) σ) i j = A i (σ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · simp [permutation]
  · intro k _ hk
    simp [permutation,hk]
  simp

theorem left_permutation (σ : Equiv.Perm ι) (A : Matrix ι ι F) (i j : ι) :
    (permutation (F:=F) σ * A) (σ i) j = A i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [permutation]
  · intro k _ hk
    simp [permutation,Ne.symm hk]
  simp

theorem permutation_inverse (σ : Equiv.Perm ι) :
    permutation (F:=F) σ * permutation (F:=F) σ.symm = 1 := by
  apply Matrix.ext
  intro i j
  rw [right_permutation, permutation, of_apply, σ.apply_symm_apply, Matrix.one_apply]

def weyl (σ : Equiv.Perm ι) : GL ι F :=
  ⟨permutation (F:=F) σ,permutation (F:=F) σ.symm,permutation_inverse σ,permutation_inverse σ.symm⟩

theorem weyl_conjugate (σ : Equiv.Perm ι) (x : GL ι F) (i j : ι) :
    (weyl (F:=F) σ * x * (weyl (F:=F) σ)⁻¹).val (σ i) (σ j) = x.val i j := by
  change (permutation (F:=F) σ * x.val * permutation (F:=F) σ.symm) (σ i) (σ j) = _
  rw [right_permutation,σ.symm_apply_apply,left_permutation]

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

theorem pivot_basis (g : GL ι F) :
    ∃ (σ : Equiv.Perm ι) (a : GL ι F), a.val.BlockTriangular id ∧
      (∀ j, a.val j j = 1) ∧ ∀ j, leading (σ j) (fun i ↦ (g*a).val i j) := by
  obtain ⟨σ,x,h⟩ := pivot_permutation g
  let A : Matrix ι ι F := Matrix.of (fun i j ↦ x j i)
  have ha : A.BlockTriangular id := by
    intro i j hj
    exact (h j).admissible.2 _ hj
  have hd : ∀ j, A j j = 1 := fun j ↦ (h j).admissible.1
  have hn : A.det ≠ 0 := by
    rw [det_of_upperTriangular ha, Finset.prod_eq_one (fun i _ ↦ hd i)]
    exact one_ne_zero
  exact ⟨σ,GeneralLinearGroup.mkOfDetNeZero A hn,ha,hd,fun j ↦ (h j).last⟩

theorem bruhat (g : GL ι F) :
    ∃ (σ : Equiv.Perm ι) (b a : GL ι F),
      b.val.BlockTriangular id ∧ a.val.BlockTriangular id ∧ (∀ j, a.val j j = 1) ∧
      g = b * weyl σ * a⁻¹ := by
  obtain ⟨σ,a,h,h₁,hp⟩ := pivot_basis g
  refine ⟨σ,g * a * (weyl σ)⁻¹,a,?_,h,h₁,?_⟩
  · intro i j hj
    change ((g*a).val * permutation (F:=F) σ.symm) i j = 0
    rw [right_permutation]
    exact (hp (σ.symm j)).2 i (by rw [σ.apply_symm_apply]; exact hj)
  rw [mul_assoc (g*a), inv_mul_cancel,mul_one,mul_assoc,mul_inv_cancel,mul_one]

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E229
section



/-! # Triangularity in a second order and the support of the rectangular part. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

open BUFM.Control BUFM.Control.Rectangle BUFM.Control.TriangularLevel
variable {A : Set ι} [DecidablePred (· ∈ A)] {O : Subring F}
  {U K : Subgroup (Matrix ι ι F)ˣ} {s : (Matrix ι ι F)ˣ} {π : F} {k : Type u}
/-- Translate an arbitrary system of representatives so that its distinguished
digit lifts to zero. -/
def centered (d : Digits O π k) (o : k) : Digits O π k where
  lift x := d.lift x - d.lift o
  integral x := O.sub_mem (d.integral x) (d.integral o)
  cover x hx := by
    obtain ⟨y,hy⟩ := d.cover _ (O.add_mem hx (d.integral o))
    exact ⟨y,by rwa [show x - (d.lift y - d.lift o) = x + d.lift o - d.lift y by ring]⟩
  unique y z he := by
    apply d.unique
    rwa [sub_sub_sub_cancel_right] at he

theorem centered_lift (d : Digits O π k) (o : k) : (centered d o).lift o = 0 :=
  sub_self _

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

open BUFM.Control BUFM.Control.Rectangle BUFM.Control.TriangularLevel
variable {A : Set ι} [DecidablePred (· ∈ A)] {O : Subring F}
  {U K : Subgroup (Matrix ι ι F)ˣ} {s : (Matrix ι ι F)ˣ} {π : F} {k : Type u}
def ordered (σ : Equiv.Perm ι) (x : GL ι F) : Prop :=
  ∀ i j, σ j < σ i → x.val i j = 0

theorem ordered_iff (σ : Equiv.Perm ι) (x : GL ι F) :
    ordered σ x ↔ ∀ i j, j < i → (weyl (F:=F) σ * x * (weyl σ)⁻¹).val i j = 0 := by
  constructor
  · intro h i j
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := σ.surjective j
    rw [weyl_conjugate]
    exact h i j
  · intro h i j hij
    rw [← weyl_conjugate σ x i j]
    exact h _ _ hij

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

open BUFM.Control BUFM.Control.Rectangle BUFM.Control.TriangularLevel
variable {A : Set ι} [DecidablePred (· ∈ A)] {O : Subring F}
  {U K : Subgroup (Matrix ι ι F)ˣ} {s : (Matrix ι ι F)ˣ} {π : F} {k : Type u}
def sparse (σ : Equiv.Perm ι) (o : k) (z : Entries A k) : Prop :=
  ∀ i j, σ j.val < σ i.val → z i j = o

theorem ordered_section {σ : Equiv.Perm ι} {z : Entries A k}
    {d : Digits O π k} {o : k} (hd : d.lift o = 0) (hz : sparse σ o z) :
    ordered σ (unip (d.sectionOf z)) := by
  intro i j hij
  change (1 + block (d.sectionOf z)) i j = 0
  have hn : i ≠ j := fun e ↦ hij.ne (congrArg σ e.symm)
  rw [Matrix.add_apply,Matrix.one_apply,if_neg hn,zero_add]
  by_cases h : across A i j
  · rw [entry _ h.1 h.2]
    exact (congrArg d.lift (hz ⟨_,h.1⟩ ⟨_,h.2⟩ hij)).trans hd
  exact outside _ h

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

open BUFM.Control BUFM.Control.Rectangle BUFM.Control.TriangularLevel
variable {A : Set ι} [DecidablePred (· ∈ A)] {O : Subring F}
  {U K : Subgroup (Matrix ι ι F)ˣ} {s : (Matrix ι ι F)ˣ} {π : F} {k : Type u}
theorem sparse_part {σ : Equiv.Perm ι} {x : GL ι F} (hx : ordered σ x)
    (hy : ordered σ x⁻¹) : sparse σ 0 (part A x) := by
  intro i j hij
  unfold part
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  rcases lt_or_ge (σ l) (σ i.val) with h|h
  · simp only [strip,Matrix.of_apply,hx _ _ h,ite_self,zero_mul]
  · rw [hy _ _ (hij.trans_le h),mul_zero]

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E230
section


/-! # Residues of the rectangular part in a right coset. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

open BUFM.Control BUFM.Control.Rectangle BUFM.Control.TriangularLevel
variable {A : Set ι} [DecidablePred (· ∈ A)] {O : Subring F}
  {U K : Subgroup (Matrix ι ι F)ˣ} {s : (Matrix ι ι F)ˣ} {π : F} {k : Type u}

variable (H : TriangularLevel O U K) (ha : ∀ i ∈ A, ∀ j, j ∉ A → i < j)
  (P : DiagonalForm s) (hd : ∀ i, P.d i = if i ∈ A then π else 1)
  (d : Digits O π k)
include H ha hd in
theorem residue_of_coset (a : U) (z : Entries A k) {v : GL ι F} (hv : v ∈ U)
    (e : a.val*s = unip (d.sectionOf z)*s*v) :
    ∀ i j, (part A a.val i j - d.lift (z i j)) / π ∈ O := by
  let w := unip (part A a.val)
  let y := unip (d.sectionOf z)
  have h₁ : s⁻¹ * (w⁻¹*a.val) * s ∈ U := by
    apply (back H ha P hd (U.mul_mem (U.inv_mem
      (unip_mem H ha _ (part_mem H A a))) a.property)).mpr
    intro i hi j hj
    rw [clears H ha a i j hi hj,zero_div]
    exact O.zero_mem
  have h₂ : s⁻¹ * (y⁻¹*a.val) * s ∈ U := by
    rw [mul_assoc,mul_assoc,e,mul_assoc (unip (d.sectionOf z)),inv_mul_cancel_left,
      inv_mul_cancel_left]
    exact hv
  apply (equivalent H ha P hd (w := d.sectionOf z) (z := part A a.val)
    (fun _ _ ↦ d.integral _) (part_mem H A a)).mp
  simpa only [_root_.mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left,y,w]
    using U.mul_mem h₂ (U.inv_mem h₁)

end BUFM.PositiveBG.CellCalculation

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.CellCalculation
open Matrix
open scoped BigOperators Matrix Classical
universe u
variable {ι F : Type u} [LinearOrder ι] [Fintype ι] [Field F]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 360000

open BUFM.Control BUFM.Control.Rectangle BUFM.Control.TriangularLevel
variable {A : Set ι} [DecidablePred (· ∈ A)] {O : Subring F}
  {U K : Subgroup (Matrix ι ι F)ˣ} {s : (Matrix ι ι F)ˣ} {π : F} {k : Type u}

variable (H : TriangularLevel O U K) (ha : ∀ i ∈ A, ∀ j, j ∉ A → i < j)
  (P : DiagonalForm s) (hd : ∀ i, P.d i = if i ∈ A then π else 1)
  (d : Digits O π k)
include H ha hd in
theorem sparse_of_coset {σ : Equiv.Perm ι} {o : k} (ho : d.lift o = 0) (a : U)
    (hx : ordered σ a.val) (hy : ordered σ a.val⁻¹)
    (z : Entries A k) {v : GL ι F} (hv : v ∈ U)
    (e : a.val*s = unip (d.sectionOf z)*s*v) : sparse σ o z := by
  intro i j hij
  have h := residue_of_coset H ha P hd d a z hv e i j
  rw [sparse_part hx hy i j hij,← ho] at h
  exact (d.unique _ _ h).symm

end BUFM.PositiveBG.CellCalculation

end
end


-- Extended755.E314
section


/-! # Left translation between smooth inductions from conjugate subgroups -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control Filter
open scoped TensorProduct Multiplicative Topology
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Transport
variable {G F V W : Type u} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {P Q : Subgroup G} {ρ : P →* Module.End F V} {η : Q →* Module.End F W}

/-- Left translation and an intertwiner on the inducing space. The
smoothness condition is uniform in the argument of the function. -/
def pull (t : G) (e : W ≃ₗ[F] V)
    (h : ∀ a : P, ∃ b : Q, t * a.val = b.val * t ∧
      ∀ z, e (η b z) = ρ a (e z)) : smoothVectors η →ₗ[F] smoothVectors ρ where
  toFun x := ⟨fun g ↦ e (x.val (t*g)), by
    constructor
    · intro a g
      obtain ⟨b,hb,hb'⟩ := h a
      change e (x.val (t*(a.val*g))) = ρ a (e (x.val (t*g)))
      rw [← mul_assoc,hb,mul_assoc,x.prop.1 b,hb']
    · filter_upwards [x.prop.2] with y hy
      intro g
      rw [← mul_assoc,hy]⟩
  map_add' x y := Subtype.ext (funext fun g ↦ e.map_add (x.val (t*g)) (y.val (t*g)))
  map_smul' a x := Subtype.ext (funext fun g ↦ e.map_smul a (x.val (t*g)))

theorem equivalence (t : G) (e : W ≃ₗ[F] V)
    (h : ∀ a : P, t * a.val * t⁻¹ ∈ Q) (k : ∀ b : Q, t⁻¹ * b.val * t ∈ P)
    (ht : ∀ (a : P) (b : Q), t * a.val = b.val * t → ∀ z, e (η b z) = ρ a (e z)) :
    ∃ f : smoothVectors η ≃ₗ[F] smoothVectors ρ,
      ∀ g x, f (translate η g x) = translate ρ g (f x) := by
  have h₁ : ∀ a : P, ∃ b : Q, t * a.val = b.val * t ∧ ∀ z, e (η b z) = ρ a (e z) := by
    intro a
    let b : Q := ⟨_,h a⟩
    have h₀ : t * a.val = b.val * t := (inv_mul_cancel_right (t*a.val) t).symm
    exact ⟨b,h₀,ht a b h₀⟩
  have h₂ : ∀ b : Q, ∃ a : P, t⁻¹ * b.val = a.val * t⁻¹ ∧
      ∀ z, e.symm (ρ a z) = η b (e.symm z) := by
    intro b
    let a : P := ⟨_,k b⟩
    have h₀ : t * a.val = b.val * t := by
      change t * (t⁻¹ * b.val * t) = _
      rw [← mul_assoc, mul_inv_cancel_left]
    refine ⟨a,(mul_inv_cancel_right (t⁻¹*b.val) t).symm, fun z ↦ e.injective ?_⟩
    rw [LinearEquiv.apply_symm_apply,ht a b h₀,LinearEquiv.apply_symm_apply]
  let f : smoothVectors η ≃ₗ[F] smoothVectors ρ := LinearEquiv.ofLinear
    (pull t e h₁) (pull t⁻¹ e.symm h₂)
    (by
      ext x g
      change e (e.symm (x.val (t⁻¹ * (t*g)))) = x.val g
      rw [inv_mul_cancel_left,LinearEquiv.apply_symm_apply])
    (by
      ext x g
      change e.symm (e (x.val (t * (t⁻¹*g)))) = x.val g
      rw [mul_inv_cancel_left,LinearEquiv.symm_apply_apply])
  refine ⟨f,fun g x ↦ Subtype.ext (funext fun y ↦ ?_)⟩
  change e (x.val (t*y*g)) = e (x.val (t*(y*g)))
  rw [mul_assoc]
end Transport
end BUFM.Jacquet.Parabolic

end
end
