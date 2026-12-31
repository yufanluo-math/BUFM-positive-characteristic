import CoreBatch00105
import BUFM.PolarSum
import CoreBatch00402
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Positive.SimultaneousLine
import BUFM.FieldFlag
import BUFM.SingleDiagonal


-- Positive.WeilDataAtTheUpperPrime
section



/-! # Transport of a Weil–Deligne expansion through a local isomorphism -/
noncomputable section
namespace BUFM.Patch.Monodromy
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {H G F : Type u} {ι : Type w} [Group H] [Group G] [Fintype ι] [DecidableEq ι] [Field F]
    {r : H →* Matrix ι ι F} {χ : ι → H →* F}

namespace Expansion
variable {E : Expansion H F} {s : G →* Matrix ι ι F} {i : G →* H}

def along (E : Expansion H F) (i : G →* H) : Expansion G F :=
  ⟨E.ratio ∘ i,E.length,E.coefficient ∘ i⟩

structure WeilData (E : Expansion H F) (r : H →* Matrix ι ι F) where
  w : H →* Matrix ι ι F
  N : Matrix ι ι F
  nil : IsNilpotent N
  twist : ∀ g, N * w g = E.ratio g • (w g * N)
  comparison : ∀ g, r g =
    w g * (1 + ∑ i ∈ Finset.range E.length, E.coefficient g i • N^(i+1))
  ss : H →* Matrix ι ι F
  unip : ∀ g, ∃ U, Commute (ss g) U ∧ IsNilpotent (U-1) ∧ w g = ss g * U

def characters (χ : ι → H →* F) : H →* Matrix ι ι F where
  toFun g := diagonal (fun a ↦ χ a g)
  map_one' := by simp only [map_one,diagonal_one]
  map_mul' g h := by simp only [map_mul,diagonal_mul_diagonal]

theorem WeilData.model (D : WeilData (E.along i) s)
    (l : H →* G) (hil : ∀ g, i (l g) = g) (hr : ∀ g, s (l g) = r g)
    (U : GL ι F) (hp : D.ss = (Isobaric.basis U (characters χ)).comp i) :
    Nonempty (Model E r χ) := by
  refine ⟨⟨D.w.comp l,D.N,D.nil,?_,?_,D.ss.comp l,fun g ↦ D.unip (l g),U,?_⟩⟩
  · intro g
    have h := D.twist (l g)
    simp only [along,Function.comp_apply,hil] at h
    exact h
  · intro g
    have h := D.comparison (l g)
    simp only [along,Function.comp_apply,hil,hr] at h
    exact h
  · intro g
    rw [MonoidHom.comp_apply,hp,MonoidHom.comp_apply,hil]
    rfl

end Expansion
end BUFM.Patch.Monodromy

end
end


-- Positive.ConjugationPreservesEachWeightOfANormalSubgroup
section



/-! # Conjugation preserves each nonzero weight space of a normal subgroup -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Kolchin
open Finset
variable {D : Subgroup H} {V : Type u} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : H →* Module.End k V}

omit [FiniteDimensional k V] in
theorem through_conjugate (ρ : H →* Module.End k V) (g a : H) (v : V) :
    ρ a (ρ g v) = ρ g (ρ (g⁻¹*a*g) v) := by
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,
      ← mul_assoc,mul_inv_cancel_left]

theorem preserve_weight (h : (equations H).IsPrime) (hr : Regular ρ) (hn : D.Normal)
    {v : V} (hv : ∀ d ∈ D, ∃ c : k, ρ d v = c • v)
    (a : H) (ha : a ∈ D) (g : H) : ρ a (ρ g v) = ρ g (ρ a v) := by
  by_cases hz : v = 0
  · simp [hz]
  let T := (ρ a).finite_hasEigenvalue.toFinset
  let f : H → H := fun x ↦ x⁻¹*a*x
  have ht (x : H) (_ : x ∈ (⊤ : Subgroup H)) : ∃ c ∈ T, ρ (f x) v = c • v := by
    obtain ⟨c,hc⟩ := hv (f x) (hn.conj_mem' a ha x)
    refine ⟨c,Set.Finite.mem_toFinset _ |>.mpr ?_,hc⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=ρ x v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
    · rw [through_conjugate]
      change ρ x (ρ (f x) v) = _
      rw [hc,map_smul]
    intro he
    apply hz
    have hx := congrArg (ρ x⁻¹) he
    rwa [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_zero] at hx
  have hm : Morph (fun z ↦ z⁻¹*a.val*z) := (morph_id.inv.mul (morph_const _)).mul morph_id
  have he := (constant_top h).orbit hr hm f (fun _ ↦ rfl) v T ht g (Subgroup.mem_top _)
  rw [through_conjugate]
  rw [show f 1 = a by simp [f]] at he
  exact congrArg (ρ g) he

end Kolchin
end Components
end BUFM.SingleBlock

end
end


-- Positive.TheScalarCommutatorsOnAnInvariantSubspace
section


/-! # Scalar commutators on an invariant subspace have bounded order -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Kolchin
open Finset
variable {D : Subgroup H} {V : Type u} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : H →* Module.End k V}

def FixedSpace (ρ : H →* Module.End k V) (W : Submodule k V) :=
  ∀ g : H, ∀ v ∈ W, ρ g v ∈ W

def ScalarOn (ρ : H →* Module.End k V) (D : Subgroup H) (W : Submodule k V) :=
  ∀ x ∈ D, ∃ c : k, ∀ v ∈ W, ρ x v = c • v

variable {W : Submodule k V}

def FixedSpace.restrict (hW : FixedSpace ρ W) : H →* Module.End k W where
  toFun g := (ρ g).restrict (hW g)
  map_one' := LinearMap.ext (fun x ↦ Subtype.ext (by change ρ 1 x.val = x.val; rw [map_one]; rfl))
  map_mul' a b := LinearMap.ext (fun x ↦ Subtype.ext
    (by change ρ (a*b) x.val = ρ a (ρ b x.val); rw [map_mul]; rfl))

theorem scalar_order (hW : FixedSpace ρ W) (x y : H) (c : k)
    (hc : ∀ v ∈ W, ρ ⁅x,y⁆ v = c • v) : c ^ finrank k W = 1 := by
  let d : H →* k := LinearMap.det.comp hW.restrict
  have hd : d ⁅x,y⁆ = 1 := by
    rw [commutatorElement_def,map_mul,map_mul,map_mul,mul_right_comm (d x) (d y),
        ← map_mul d x, mul_inv_cancel, map_one,one_mul,← map_mul,mul_inv_cancel,map_one]
  have he : hW.restrict ⁅x,y⁆ = c • (1 : Module.End k W) :=
    LinearMap.ext fun v ↦ Subtype.ext (hc v.val v.property)
  change LinearMap.det (hW.restrict ⁅x,y⁆) = 1 at hd
  rwa [he,LinearMap.det_smul,map_one,mul_one] at hd

end Kolchin
end Components
end BUFM.SingleBlock

end
end


-- Positive.ScalarCommutatorsAreTrivialOnTheDerivedSeries
section



/-! # Commuting operators on the previous term of the derived series -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Kolchin
open Finset
variable {D : Subgroup H} {V : Type u} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : H →* Module.End k V}

variable {W : Submodule k V}

theorem commute_on (h : ConstantOnFinite D) (hr : Regular ρ)
    (hW : FixedSpace ρ W) (hn : W ≠ ⊥) (hs : ScalarOn ρ ⁅D,D⁆ W)
    (x : H) (hx : x ∈ D) (y : H) (hy : y ∈ D) (v : V) (hv : v ∈ W) :
    ρ x (ρ y v) = ρ y (ρ x v) := by
  let T := Polynomial.nthRootsFinset (finrank k W) (1:k)
  have hp : 0 < finrank k W := finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hn)
  let w := ρ y (ρ x v)
  have hw : w ∈ W := hW y _ (hW x _ hv)
  have ht (g : H) (hg : g ∈ D) : ∃ c ∈ T, ρ ⁅g,y⁆ w = c • w := by
    obtain ⟨c,hc⟩ := hs _ (Subgroup.commutator_mem_commutator hg hy)
    exact ⟨c,(Polynomial.mem_nthRootsFinset hp _).mpr (scalar_order hW g y c hc),hc _ hw⟩
  have hm : Morph (fun z ↦ ⁅z,y.val⁆) := by
    simp only [commutatorElement_def]
    exact ((morph_id.mul (morph_const _)).mul morph_id.inv).mul (morph_const _)
  have he := h.orbit hr hm (fun g ↦ ⁅g,y⁆) (fun _ ↦ rfl) w T ht x hx
  dsimp only at he
  rw [commutatorElement_one_left,map_one,Module.End.one_apply] at he
  change ρ ⁅x,y⁆ (ρ y (ρ x v)) = _ at he
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,
    commutatorElement_def,inv_mul_cancel_right,inv_mul_cancel_right,map_mul] at he
  exact he

theorem eigen_on [IsAlgClosed k] (h : ConstantOnFinite D) (hr : Regular ρ)
    (hW : FixedSpace ρ W) (hn : W ≠ ⊥) (hs : ScalarOn ρ ⁅D,D⁆ W) :
    ∃ v : V, v ≠ 0 ∧ ∀ d ∈ D, ∃ c : k, ρ d v = c • v := by
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨v,hv,he⟩ := Control.Adeles.simultaneous (B:=fun g : D ↦ hW.restrict g.val)
    (fun g a t ↦ Subtype.ext (commute_on h hr hW hn hs _ g.property _ a.property _ t.property))
  refine ⟨v.val,fun h ↦ hv (Subtype.ext h),?_⟩
  intro d hd
  obtain ⟨c,hc⟩ := he ⟨d,hd⟩
  exact ⟨c,congrArg Subtype.val hc⟩

end Kolchin
end Components
end BUFM.SingleBlock

end
end


-- Positive.InvariantSubspacesFromOneWeightOfANormalSubgroup
section


/-! # The invariant common eigenspace belonging to a single weight -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Kolchin
open Finset
variable {D : Subgroup H} {V : Type u} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : H →* Module.End k V}

def hasScalars (ρ : H →* Module.End k V) (D : Subgroup H) : Prop :=
  ∃ W : Submodule k V, FixedSpace ρ W ∧ W ≠ ⊥ ∧ ScalarOn ρ D W

theorem scalars_of_eigen (h : (equations H).IsPrime) (hr : Regular ρ) (hn : D.Normal)
    {v : V} (hv : v ≠ 0) (he : ∀ d ∈ D, ∃ c : k, ρ d v = c • v) :
    hasScalars ρ D := by
  choose c hc using fun x : D ↦ he x.val x.property
  let W : Submodule k V := ⨅ d : D, (ρ d.val).eigenspace (c d)
  have mem (z : V) : z ∈ W ↔ ∀ d : D, ρ d.val z = c d • z := by
    simp only [W,Submodule.mem_iInf,Module.End.mem_eigenspace_iff]
  refine ⟨W,?_,?_,fun a ha ↦ ⟨c ⟨a,ha⟩,fun z hz ↦ (mem z).mp hz ⟨a,ha⟩⟩⟩
  · intro g z hz
    apply (mem _).mpr
    intro d
    have hm (a : H) (ha : a ∈ D) : ∃ c : k, ρ a z = c • z :=
      ⟨_,(mem z).mp hz ⟨a,ha⟩⟩
    rw [preserve_weight h hr hn hm _ d.property g,(mem z).mp hz d,map_smul]
  intro hw
  have hmem := (mem v).mpr hc
  rw [hw,Submodule.mem_bot] at hmem
  exact hv hmem

theorem one_step [IsAlgClosed k] (h : (equations H).IsPrime) (hr : Regular ρ)
    (hn : D.Normal) (hd : ConstantOnFinite D) (hs : hasScalars ρ ⁅D,D⁆) :
    hasScalars ρ D := by
  obtain ⟨W,hW,h₁,h₂⟩ := hs
  obtain ⟨v,hv,he⟩ := eigen_on hd hr hW h₁ h₂
  exact scalars_of_eigen h hr hn hv he

end Kolchin
end Components
end BUFM.SingleBlock

end
end


-- Positive.ACommonEigenlineForEveryRegularRepresentationOfASolvableGroup
section


/-! # A common eigenline for a regular representation of a connected solvable group -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Kolchin
open Finset
variable {D : Subgroup H} {V : Type u} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : H →* Module.End k V}

theorem from_derived [IsAlgClosed k] (h : (equations H).IsPrime) (hr : Regular ρ)
    (n : ℕ) (hn : hasScalars ρ (derivedSeries H n)) :
    hasScalars ρ (⊤ : Subgroup H) := by
  induction n with
  | zero => exact hn
  | succ n ih => exact ih (one_step h hr (derivedSeries_normal H n) (constant_derived h n) hn)

theorem eigenline [IsAlgClosed k] [Nontrivial V] (h : (equations H).IsPrime)
    (hs : IsSolvable H) (hr : Regular ρ) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : H, ∃ c : k, ρ g v = c • v := by
  obtain ⟨n,hn⟩ := hs.solvable
  have hh : hasScalars ρ (derivedSeries H n) := by
    refine ⟨⊤,fun _ _ _ ↦ Submodule.mem_top,top_ne_bot,?_⟩
    rw [hn]
    intro x hx
    rw [Subgroup.mem_bot] at hx
    exact ⟨1,fun v _ ↦ by rw [hx,map_one,Module.End.one_apply,one_smul]⟩
  obtain ⟨W,_,hw,hc⟩ := from_derived h hr n hh
  obtain ⟨v,hv,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  refine ⟨v,hz,fun g ↦ ?_⟩
  obtain ⟨c,hc⟩ := hc g (Subgroup.mem_top _)
  exact ⟨c,hc v hv⟩

end Kolchin
end Components
end BUFM.SingleBlock

end
end


-- Positive.RegularityOfTheNaturalActionAndItsQuotients
section



/-! # Matrix coefficients of the natural representation and its quotients -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Kolchin
open Finset
variable {D : Subgroup H} {V : Type u} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : H →* Module.End k V}

theorem natural (H : Subgroup (GL ι k)) : Regular (action.comp H.subtype) := by
  intro v l
  let B := Pi.basisFun k ι
  refine ⟨∑ i, ((∑ j, X (false,i,j) * C (v j)) * C (l (B i))),?_⟩
  intro x
  change _ = l (action x.val v)
  rw [map_sum,← B.sum_repr (action x.val v),map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_smul,show plug x.val (C (l (B i))) = l (B i) from aeval_C _ _,
    map_sum,smul_eq_mul]
  dsimp only [B]
  rw [Pi.basisFun_repr,act,mulVec,dotProduct]
  congr 1
  refine sum_congr rfl (fun j _ ↦ ?_)
  rw [map_mul,show plug x.val (C (v j)) = v j from aeval_C _ _]
  exact congrArg (fun a ↦ a * v j) (aeval_X (coords x.val) (false,i,j))

omit [FiniteDimensional k V] in
theorem Regular.quotient (hr : Regular ρ) {U : Submodule k V} (hu : Reduction.Preserves ρ U) :
    Regular hu.quot := by
  intro v l
  obtain ⟨v,rfl⟩ := U.mkQ_surjective v
  obtain ⟨p,hp⟩ := hr v (l.comp U.mkQ)
  exact ⟨p,hp⟩

end Kolchin
end Components
end BUFM.SingleBlock

end
end


-- Positive.AnInvariantFullFlagFromRegularSuccessiveQuotients
section


/-! # Extending a stable flag through regular quotient representations -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Kolchin
open Finset
variable {D : Subgroup H} {V : Type u} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : H →* Module.End k V}

open Reduction
variable [IsAlgClosed k]

theorem enlarge (h : (equations H).IsPrime) (hs : IsSolvable H)
    (hr : Regular ρ) {U : Submodule k V} (hu : Preserves ρ U) (ht : U ≠ ⊤) :
    ∃ x : V, x ∉ U ∧ LineAbove ρ ⊥ U x := by
  haveI : Nontrivial (V ⧸ U) := by
    obtain ⟨x,hx⟩ : ∃ x : V, x ∉ U := by
      by_contra! hc
      exact ht (top_unique (fun y _ ↦ hc y))
    exact ⟨⟨U.mkQ x,0,fun he ↦ hx ((Submodule.Quotient.mk_eq_zero U).mp he)⟩⟩
  obtain ⟨y,hy,he⟩ := eigenline h hs (hr.quotient hu)
  obtain ⟨v,rfl⟩ := U.mkQ_surjective y
  refine ⟨v,fun hv ↦ hy ((Submodule.Quotient.mk_eq_zero U).mpr hv),fun g ↦ ?_⟩
  by_cases hg : g = 1
  · exact ⟨1,fun _ ↦ rfl,by rw [hg,map_one,Module.End.one_apply,one_smul,sub_self];exact U.zero_mem⟩
  obtain ⟨c,hc⟩ := he g
  refine ⟨c,fun h' ↦ (hg (Subgroup.mem_bot.mp h')).elim,?_⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  change U.mkQ (ρ g v - c • v) = 0
  rw [map_sub,map_smul,sub_eq_zero]
  exact hc

theorem initial (h : (equations H).IsPrime) (hs : IsSolvable H) (hr : Regular ρ)
    (n : ℕ) (hn : n ≤ finrank k V) : ∃ s : Fin n → V, Steps ρ ⊥ s := by
  induction n with
  | zero => exact ⟨Fin.elim0,linearIndependent_empty_type,fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨s,hs'⟩ := ih (Nat.le_of_succ_le hn)
    have hne : Submodule.span k (Set.range s) ≠ ⊤ := by
      have hf := finrank_span_eq_card hs'.independent
      intro hh
      rw [hh,finrank_top,Fintype.card_fin] at hf
      omega
    obtain ⟨x,hx,hL⟩ := enlarge h hs hr hs'.stable hne
    exact ⟨Fin.snoc s x,hs'.append hx hL⟩

theorem stable_flag (h : (equations H).IsPrime) (hs : IsSolvable H) (hr : Regular ρ)
    {n : ℕ} (hn : n = finrank k V) : ∃ B : Basis (Fin n) k V, FlagBasis ρ ⊥ B := by
  obtain ⟨t,ht⟩ := initial h hs hr n hn.le
  let B := Basis.mk ht.independent
    (ht.independent.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin n).trans hn)).ge
  have hb : ⇑B = t := funext fun i ↦ Basis.mk_apply _ _ i
  refine ⟨B,Steps.flag ?_⟩
  rw [hb]
  exact ht

end Kolchin
end Components
end BUFM.SingleBlock

end
end


-- Positive.LieKolchinInArbitraryCharacteristic
section


/-! # Lie–Kolchin over algebraically closed fields in arbitrary characteristic -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Kolchin
open Finset
variable {D : Subgroup H} {V : Type u} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : H →* Module.End k V}

open LinearMap

def frame (B : Basis ι k (ι → k)) : GL ι k where
  val := toMatrix B (Pi.basisFun k ι) LinearMap.id
  inv := toMatrix (Pi.basisFun k ι) B LinearMap.id
  val_inv := by rw [← toMatrix_comp,LinearMap.id_comp,toMatrix_id]
  inv_val := by rw [← toMatrix_comp,LinearMap.id_comp,toMatrix_id]

theorem change (B : Basis ι k (ι → k)) (g : GL ι k) :
    ((frame B)⁻¹ * g * frame B).val = toMatrix B B (action g) := by
  let C := Pi.basisFun k ι
  have he : toMatrix C C (action g) = g.val := by
    rw [show C = Pi.basisFun k ι from rfl,toMatrix_eq_toMatrix']
    exact LinearMap.toMatrix'_toLin' _
  change toMatrix C B LinearMap.id * g.val * toMatrix B C LinearMap.id = _
  conv_lhs => rw [← he]
  rw [← toMatrix_comp,← toMatrix_comp,LinearMap.id_comp,LinearMap.comp_id]

theorem triangular [IsAlgClosed k] (h : (equations H).IsPrime) (hs : IsSolvable H) :
    ∃ P : GL ι k, ∀ A ∈ H, (P⁻¹*A*P).val.BlockTriangular _root_.id := by
  obtain ⟨B,hB⟩ := stable_flag h hs (natural H) (finrank_pi k).symm
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  refine ⟨frame (B.reindex e.toEquiv),?_⟩
  intro A ha
  rw [change]
  intro i j hij
  have he := hB.1 ⟨A,ha⟩ _ _ (e.symm.strictMono (show j < i from hij))
  rw [toMatrix_apply] at he
  rw [toMatrix_apply,Basis.repr_reindex_apply,Basis.reindex_apply]
  exact he

end Kolchin
end Components
end BUFM.SingleBlock

end
end


-- Positive.TheDiagonalOfASolvableNormalSubgroupIsFixedByConjugation
section




/-! # Constancy on the conjugates of an element of a triangularizable normal subgroup -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 395000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Radical
open Finset
variable {P : GL ι k} {G : Subgroup (GL ι k)} {x y : GL ι k}

def entry (P : GL ι k) (i : ι) (x : GL ι k) := (P⁻¹*x*P).val i i

theorem regular_entry (P : GL ι k) (i : ι) :
    ∃ p : Pol ι k, ∀ x, plug x p = entry P i x := by
  obtain ⟨p,hp⟩ := (((morph_const P⁻¹).mul morph_id).mul (morph_const P)).pull
    (X (false,i,i))
  refine ⟨p,fun x ↦ ?_⟩
  rw [hp]
  exact aeval_X (coords (P⁻¹*x*P)) (false,i,i)

theorem root_entry (hr : ∀ r ∈ G, Upper (P⁻¹*r*P)) (i : ι)
    (a : GL ι k) (ha : a ∈ G) :
    entry P i a ∈ a.val.charpoly.roots.toFinset := by
  have hc : (P⁻¹*a*P).val.charpoly = a.val.charpoly :=
    Discriminant.poly_conj P⁻¹ a.val
  rw [Multiset.mem_toFinset,Polynomial.mem_roots a.val.charpoly_monic.ne_zero,← hc,
      Matrix.charpoly_of_upperTriangular _ (hr a ha)]
  apply Polynomial.dvd_iff_isRoot.mp
  exact Finset.dvd_prod_of_mem (fun j ↦ Polynomial.X - Polynomial.C ((P⁻¹*a*P).val j j)) (Finset.mem_univ i)

theorem entry_conj (h : (equations H).IsPrime) (hn : H ≤ G.normalizer)
    (hr : ∀ r ∈ G, Upper (P⁻¹*r*P)) (i : ι) (a : GL ι k) (ha : a ∈ G)
    (x : GL ι k) (hx : x ∈ H) : entry P i (x*a*x⁻¹) = entry P i a := by
  obtain ⟨p,hp⟩ := regular_entry P i
  have hm := (morph_id.mul (morph_const a)).mul morph_id.inv
  have ht (g : H) (_ : g ∈ (⊤ : Subgroup H)) :
      plug (g.val*a*g.val⁻¹) p ∈ a.val.charpoly.roots.toFinset := by
    rw [hp]
    have he : (g.val*a*g.val⁻¹).val.charpoly = a.val.charpoly := Discriminant.poly_conj g.val a.val
    rw [← he]
    exact root_entry hr _ _ ((Subgroup.mem_normalizer_iff.mp (hn g.property) a).mp ha)
  have he := (Kolchin.constant_top h).pull hm p a.val.charpoly.roots.toFinset
    ht ⟨x,hx⟩ (Subgroup.mem_top _)
  simpa only [id_eq,inv_one,one_mul,mul_one,hp] using he

end Radical
end Components
end BUFM.SingleBlock

end
end


-- Positive.UnitDiagonalOnTheMixedCommutatorSubgroup
section


/-! # The mixed commutator lies in the group with unit diagonal -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Radical
open Finset
variable {P : GL ι k} {G : Subgroup (GL ι k)} {x y : GL ι k}

theorem entry_mul (hr : ∀ r ∈ G, Upper (P⁻¹*r*P))
    (hx : x ∈ G) (hy : y ∈ G) (i : ι) :
    entry P i (x*y) = entry P i x * entry P i y := by
  unfold entry
  rw [← upper_mul (hr _ hx) (hr _ hy)]
  group

def unitDiagonal (hr : ∀ r ∈ G, Upper (P⁻¹*r*P)) : Subgroup (GL ι k) where
  carrier := {x | x ∈ G ∧ ∀ i, entry P i x = 1}
  one_mem' := ⟨G.one_mem,fun i ↦ by simp [entry]⟩
  mul_mem' {x y} hx hy := ⟨G.mul_mem hx.1 hy.1,fun i ↦ by
    rw [entry_mul hr hx.1 hy.1,hx.2,hy.2,one_mul]⟩
  inv_mem' {x} hx := by
    refine ⟨G.inv_mem hx.1,fun i ↦ ?_⟩
    have h := entry_mul hr hx.1 (G.inv_mem hx.1) i
    rw [hx.2,one_mul,mul_inv_cancel] at h
    exact h.symm.trans (by simp [entry])

theorem unit_commutator (h : (equations H).IsPrime) (hn : H ≤ G.normalizer)
    (hr : ∀ r ∈ G, Upper (P⁻¹*r*P)) : ⁅H,G⁆ ≤ unitDiagonal hr := by
  apply Subgroup.commutator_le.mpr
  intro x hx a ha
  have ht := (Subgroup.mem_normalizer_iff.mp (hn hx) a).mp ha
  rw [commutatorElement_def]
  refine ⟨G.mul_mem ht (G.inv_mem ha),fun i ↦ ?_⟩
  rw [entry_mul hr ht (G.inv_mem ha),entry_conj h hn hr _ _ ha _ hx,
      ← entry_mul hr ha (G.inv_mem ha),mul_inv_cancel]
  simp [entry]

end Radical
end Components
end BUFM.SingleBlock

end
end


-- Positive.NilpotenceOnTheEntireClosureOfTheMixedCommutator
section


/-! # Unipotence on the entire closure of the mixed commutator subgroup -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Radical
open Finset
variable {P : GL ι k} {G : Subgroup (GL ι k)} {x y : GL ι k}

theorem closed_unitDiagonal (hc : hull G = G) (hr : ∀ r ∈ G, Upper (P⁻¹*r*P)) :
    hull (unitDiagonal hr) = unitDiagonal hr := by
  refine le_antisymm ?_ (le_hull _)
  intro a ha
  have hg : unitDiagonal hr ≤ G := fun _ hx ↦ hx.1
  refine ⟨hc.le (hull_mono hg ha),fun i ↦ ?_⟩
  obtain ⟨p,hp⟩ := regular_entry P i
  have he : p-1 ∈ equations (unitDiagonal hr) := by
    intro x hx
    rw [map_sub,map_one,hp,hx.2 i,sub_self]
  have ht := ha _ he
  rwa [map_sub,map_one,hp,sub_eq_zero] at ht

theorem unipotent (hr : ∀ r ∈ G, Upper (P⁻¹*r*P)) (hx : x ∈ unitDiagonal hr) :
    IsNilpotent (action x - 1) := by
  have hc : x.val.charpoly = (Polynomial.X - 1) ^ Fintype.card ι := by
    have he : (P⁻¹*x*P).val.charpoly = x.val.charpoly := Discriminant.poly_conj P⁻¹ x.val
    rw [← he,Matrix.charpoly_of_upperTriangular _ (hr x hx.1)]
    simp only [show ∀ i, (P⁻¹*x*P).val i i = 1 from hx.2,map_one,prod_const,card_univ]
  have ha := Matrix.aeval_self_charpoly x.val
  rw [hc,map_pow,map_sub,Polynomial.aeval_X,map_one] at ha
  have h := congrArg (Matrix.toLinAlgEquiv' (R:=k) (n:=ι)) ha
  rw [map_pow,map_sub,map_one,map_zero] at h
  exact ⟨Fintype.card ι,h⟩

theorem commutator_unipotent (h : (equations H).IsPrime)
    (hn : H ≤ G.normalizer) (hc : hull G = G) (hr : ∀ r ∈ G, Upper (P⁻¹*r*P))
    (hx : x ∈ hull ⁅H,G⁆) : IsNilpotent (action x - 1) :=
  unipotent hr ((closed_unitDiagonal hc hr).le (hull_mono (unit_commutator h hn hr) hx))

end Radical
end Components
end BUFM.SingleBlock

end
end


-- Positive.CentralityOfEveryConnectedSolvableNormalSubgroup
section


/-! # Solvable connected normal subgroups when the unipotent radical is trivial -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Radical
open Finset
variable {P : GL ι k} {G : Subgroup (GL ι k)} {x y : GL ι k}

theorem normalized_mixed (hn : H ≤ G.normalizer) : H ≤ (hull ⁅H,G⁆).normalizer := by
  suffices H ≤ ⁅H,G⁆.normalizer from this.trans hull_normalizer
  have hc (a : GL ι k) (ha : a ∈ H) (t : GL ι k) (ht : t ∈ ⁅H,G⁆) :
      a * t * a⁻¹ ∈ ⁅H,G⁆ := by
    let f := (MulAut.conj a).toMonoidHom
    have h₁ : H.map f ≤ H := by
      rintro _ ⟨x,hx,rfl⟩
      exact H.mul_mem (H.mul_mem ha hx) (H.inv_mem ha)
    have h₂ : G.map f ≤ G := by
      rintro _ ⟨x,hx,rfl⟩
      exact (Subgroup.mem_normalizer_iff.mp (hn ha) x).mp hx
    have hm : (⁅H,G⁆).map f ≤ ⁅H,G⁆ := by
      rw [Subgroup.map_commutator]
      exact Subgroup.commutator_mono h₁ h₂
    exact hm ⟨t,ht,rfl⟩
  intro a ha
  apply Subgroup.mem_normalizer_iff.mpr
  intro t
  refine ⟨hc a ha t,fun ht ↦ ?_⟩
  have he := hc a⁻¹ (H.inv_mem ha) _ ht
  rwa [inv_inv,← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right] at he

theorem central [IsAlgClosed k] (hc : hull H = H) (h : (equations H).IsPrime)
    (hu : trivialUnipotentRadical H) (hs : geometricSoluble G) (hg : G ≤ H)
    (hn : H ≤ G.normalizer) : H ≤ Subgroup.centralizer (G : Set (GL ι k)) := by
  obtain ⟨P,hr⟩ := Kolchin.triangular hs.2.1 hs.2.2
  have hle : ⁅H,G⁆ ≤ H := by
    apply Subgroup.commutator_le.mpr
    intro a ha b hb
    rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem ha (hg hb)) (H.inv_mem ha)) (H.inv_mem (hg hb))
  have he := hu _ ((hull_mono hle).trans hc.le) (hull_closed _)
    (IrreducibleFamilies.commutator_prime h G) (normalized_mixed hn)
    (fun _ hx ↦ commutator_unipotent h hn hs.1 hr hx)
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp
    (bot_unique ((le_hull _).trans he.le))

end Radical
end Components
end BUFM.SingleBlock

end
end


-- Positive.TheSolvableRadicalIsTheConnectedCentre
section



/-! # The connected centre is the radical when the unipotent radical is trivial -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Radical
open Finset
open IrreducibleFamilies
variable {P : GL ι k} {G : Subgroup (GL ι k)} {x y : GL ι k}

def IsRadical (H G : Subgroup (GL ι k)) : Prop :=
  geometricSoluble G ∧ G ≤ H ∧ H ≤ G.normalizer ∧
  ∀ R : Subgroup (GL ι k), geometricSoluble R → R ≤ H → H ≤ R.normalizer → R ≤ G

theorem normal_of_central (hz : G ≤ Subgroup.centralizer (H : Set (GL ι k))) :
    H ≤ G.normalizer := by
  intro x hx
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  have he (r : GL ι k) (hr : r ∈ G) : x*r*x⁻¹ = r := by
    rw [Subgroup.mem_centralizer_iff.mp (hz hr) x hx,mul_inv_cancel_right]
  constructor
  · intro hy
    rwa [he _ hy]
  intro h
  have ht := he _ h
  have hf : x*y*x⁻¹ = y := by
    exact mul_left_cancel (mul_right_cancel ht)
  rwa [← hf]

theorem solvable_central (hle : G ≤ H) (hz : G ≤ Subgroup.centralizer (H : Set (GL ι k))) :
    IsSolvable G :=
  isSolvable_of_comm (fun x y ↦ Subtype.ext
    (Subgroup.mem_centralizer_iff.mp (hz y.property) _ (hle x.property)))

theorem connected_centre [IsAlgClosed k] (hc : hull H = H) (h : (equations H).IsPrime)
    (hu : trivialUnipotentRadical H) : IsRadical H (component (centre H)) := by
  have h₁ : component (centre H) ≤ H := (component_le _).trans inf_le_left
  have h₂ : component (centre H) ≤ Subgroup.centralizer (H : Set (GL ι k)) :=
    (component_le _).trans inf_le_right
  have he := centre_closed hc
  refine ⟨⟨component_closed he,prime_component he,solvable_central h₁ h₂⟩,
    h₁,normal_of_central h₂,?_⟩
  intro R hr hr' hn
  exact le_component hr.2.1
    (le_inf hr' (Subgroup.le_centralizer_iff.mp (central hc h hu hr hr' hn)))

end Radical
end Components
end BUFM.SingleBlock

end
end


-- Positive.BorelConjugacyCoveringAndTheCentralProduct
section



/-! # The remaining algebraic group inputs after simultaneous triangularization -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {H : Subgroup (GL ι k)}
namespace Components

structure BorelStructure.{a} : Prop where
  conjugate : ∀ {k ι : Type a} [Field k] [IsAlgClosed k]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (H : Subgroup (GL ι k)),
    hull H = H → (equations H).IsPrime → ∀ L S, geometricBorel H L →
    geometricBorel H S → ∃ x ∈ H, pre x S = L
  cover : ∀ {k ι : Type a} [Field k] [IsAlgClosed k]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (H : Subgroup (GL ι k)),
    hull H = H → (equations H).IsPrime → ∀ a ∈ H, ∃ B, geometricBorel H B ∧ a ∈ B
  product : ∀ {k ι : Type a} [Field k] [IsAlgClosed k]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (H : Subgroup (GL ι k)),
    hull H = H → (equations H).IsPrime → trivialUnipotentRadical H →
    ∀ a ∈ H, ∃ z ∈ H, (∀ y ∈ H, Commute z y) ∧ ∃ d ∈ ⁅H,H⁆, a = z*d

theorem BorelStructure.complete (h : BorelStructure.{u}) : GeometricLaws.{u} where
  triangular _ hb := Kolchin.triangular hb.2.1 hb.2.2
  conjugate := h.conjugate
  cover := h.cover
  product := h.product

end Components
end BUFM.SingleBlock

end
end


-- Positive.PerfectionOfTheSemisimpleQuotientSuffices
section


/-! # Central products from the perfect quotient by the solvable radical -/
noncomputable section
namespace BUFM.SingleBlock
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι] {H : Subgroup (GL ι k)}
namespace Components

namespace Radical
open Finset
variable {P : GL ι k} {G : Subgroup (GL ι k)} {x y : GL ι k}

theorem lift_commutator {A : Type u} [Group A] (N : Subgroup A) [N.Normal]
    (h : commutator (A ⧸ N) = ⊤) (a : A) :
    ∃ x ∈ commutator A, a / x ∈ N := by
  let f := QuotientGroup.mk' N
  have hs : Subgroup.map f (⊤ : Subgroup A) = ⊤ :=
    Subgroup.map_top_of_surjective f (QuotientGroup.mk'_surjective N)
  have he : (commutator A).map f = ⊤ := by
    rw [commutator_def,Subgroup.map_commutator,hs]
    exact h
  obtain ⟨x,hx,hy⟩ : f a ∈ (commutator A).map f := he.symm ▸ Subgroup.mem_top _
  exact ⟨x,hx,QuotientGroup.eq_iff_div_mem.mp hy.symm⟩

def PerfectQuotients.{a} : Prop :=
  ∀ {k ι : Type a} [Field k] [IsAlgClosed k] [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (H : Subgroup (GL ι k)), hull H = H → (equations H).IsPrime →
    ∀ (R : Subgroup (GL ι k)) (hr : IsRadical H R),
      letI := Subgroup.normal_subgroupOf_of_le_normalizer hr.2.2.1
      commutator (H ⧸ R.subgroupOf H) = ⊤

theorem central_product [IsAlgClosed k] [Nonempty ι]
    (hp : PerfectQuotients.{u}) (hc : hull H = H) (h : (equations H).IsPrime)
    (hu : trivialUnipotentRadical H) (a : GL ι k) (ha : a ∈ H) :
    ∃ z ∈ H, (∀ y ∈ H, Commute z y) ∧ ∃ d ∈ ⁅H,H⁆, a = z*d := by
  let R := IrreducibleFamilies.component (IrreducibleFamilies.centre H)
  have hr : IsRadical H R := connected_centre hc h hu
  letI := Subgroup.normal_subgroupOf_of_le_normalizer hr.2.2.1
  obtain ⟨x,hx,hz⟩ := lift_commutator (R.subgroupOf H) (hp H hc h R hr) ⟨a,ha⟩
  have ht : a/x.val ∈ IrreducibleFamilies.centre H := IrreducibleFamilies.component_le _ hz
  refine ⟨_,ht.1,fun y hy ↦ (Subgroup.mem_centralizer_iff.mp ht.2 y hy).symm,
    x.val,?_,(div_mul_cancel a x.val).symm⟩
  have hm : (commutator H).map H.subtype ≤ ⁅H,H⁆ := by
    rw [commutator_def,Subgroup.map_commutator]
    exact Subgroup.commutator_mono (Subgroup.map_subtype_le _) (Subgroup.map_subtype_le _)
  exact hm ⟨x,hx,rfl⟩

end Radical
end Components
end BUFM.SingleBlock

end
end
