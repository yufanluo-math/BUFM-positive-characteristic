import CoreBatch10007
import CoreBatch00639
import CoreBatch00256
import CoreBatch00610
import CoreBatch00615
import CoreBatch00259
import CoreBatch00425
import CoreBatch00604
import Mathlib.Data.Sigma.Order


-- ProjectedTuple
section




/-! # Simultaneous block projection and the topology of each factor -/

noncomputable section
namespace BUFM.Jacquet.Parabolic.Blocks.Nested
open Matrix Module Control
open scoped Classical TensorProduct Multiplicative
universe u
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {I : Type u} [LinearOrder I] [Fintype I] {J : I → Type u}
    [∀ i, LinearOrder (J i)] [∀ i, Fintype (J i)]
variable {ι : Type u} [LinearOrder ι] [Fintype ι]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (d : Blocks ι D) (P : Panel.Place.{u}) (v : P.Valuation)
    (T : PositiveBG.PlaceRing.PanelTopology P)
open Topology Filter
def tuple : d.group P →* ∀ i, GL (D i) P.F where
  toFun p i := d.project P i p
  map_one' := funext fun i ↦ (d.project P i).map_one
  map_mul' p q := funext fun i ↦ (d.project P i).map_mul p q

theorem tuple_put (u : ∀ i, GL (D i) P.F) : tuple d P (d.put P u) = u :=
  funext fun i ↦ d.project_put P u i

theorem normalized_locally {F : Type u} [Field F] (μ : Multiplicative ℤ →* Fˣ) :
    letI := T.top
    ∀ᶠ g in 𝓝 (1 : d.group P), μ (d.normalize P v 0 g) = 1 := by
  letI := T.top
  have h := d.normalize_open P v 0 T
  filter_upwards [h.mem_nhds ((d.normalize P v 0).ker.one_mem)] with g hg
  rw [MonoidHom.mem_ker.mp hg,map_one]

include v in
theorem compact : letI := T.top
    Iterated.CompactMod (d.group P) := by
  letI := T.top
  refine ⟨(P.hyp ι : Set _),T.compact_gl ι,fun g ↦ ?_⟩
  obtain ⟨x,y,he⟩ := BUFM.Isobaric.Chamber.iwasawa v ι g
  exact ⟨⟨x.val,d.upper P x.prop⟩,y.val,y.prop,he⟩

end BUFM.Jacquet.Parabolic.Blocks.Nested
end

end


-- JacquetPiece
section





/-! # A simple normalized quotient of a surviving Jacquet module -/

noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
open scoped Classical TensorProduct Multiplicative
universe u
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
open Blocks Blocks.Nested
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}}
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {r : GL ι P.F →* End F V}

namespace Cut

abbrev levi (C : Cut ι) (P : Panel.Place.{u}) := ∀ i, GL (C.D i) P.F

structure Piece (C : Cut ι) (P : Panel.Place.{u}) (v : P.Valuation)
    (μ : Multiplicative ℤ →* Fˣ) (r : GL ι P.F →* End F V) where
  W : Type u
  [add : AddCommGroup W]
  [mod : Module F W]
  [nz : Nontrivial W]
  R : C.levi P →* End F W
  simple : Factors.Simple R
  A : V →ₗ[F] W
  onto : Function.Surjective A
  acts : ∀ p : C.d.group P, ∀ x, A (r p.val x) =
    (μ (C.d.normalize P v 0 p)).val • R (tuple C.d P p) (A x)

attribute [instance] Piece.add Piece.mod Piece.nz

theorem generators (C : Cut ι) (v : P.Valuation) (T : PositiveBG.PlaceRing.PanelTopology P)
    (h : letI := T.top
         letI := T.ring
         Panel.Frame.IrreducibleSmooth (P:=P) r) :
    Factors.GeneratedByFinite (r.comp (C.d.group P).subtype) := by
  letI := T.top
  letI := T.ring
  haveI := h.nonzero
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  apply Factors.Simple.restrict h.simple hx _ (P.hyp ι : Set (GL ι P.F))
  · obtain ⟨L,hL,hl⟩ := h.on_compact _ (T.compact_gl ι) x
    apply (Set.finite_range fun a : P.hyp ι ⧸ L ↦ r a.out.val x).subset
    rintro _ ⟨k,hk,rfl⟩
    let z : P.hyp ι := ⟨k,hk⟩
    refine ⟨z,?_⟩
    obtain ⟨l,e⟩ := QuotientGroup.mk_out_eq_mul L z
    have ht : r l.val.val x = x := hl _ l.prop
    change r ((z : P.hyp ι ⧸ L).out.val) x = r z.val x
    rw [e,Subgroup.coe_mul,map_mul,End.mul_apply,ht]
  · intro g
    obtain ⟨p,k,he⟩ := BUFM.Isobaric.Chamber.iwasawa v ι g
    exact ⟨⟨p.val,C.d.upper P p.prop⟩,k.val,k.prop,he.symm⟩

theorem piece (C : Cut ι) (v : P.Valuation) (T : PositiveBG.PlaceRing.PanelTopology P)
    (μ : Multiplicative ℤ →* Fˣ)
    (h : letI := T.top
         letI := T.ring
         Panel.Frame.IrreducibleSmooth (P:=P) r)
    (hc : survives P r C) : Nonempty (Piece C P v μ r) := by
  let L := tuple C.d P
  let χ := μ.comp (C.d.normalize P v 0)
  have he (p : C.d.group P) : χ (C.d.put P (L p)) = χ p := by
    have eq : C.d.valDet P v (C.d.put P (L p)) = C.d.valDet P v p := by
      funext i
      unfold valDet
      rw [C.d.project_put]
      rfl
    unfold χ
    simp only [MonoidHom.comp_apply,Blocks.normalize,MonoidHom.coe_mk,OneHom.coe_mk,eq]
  have hn : coinvKer (r.comp (C.d.group P).subtype) L.ker ≠ ⊤ := by
    intro ht
    apply hc
    apply top_unique
    rw [← ht]
    apply Submodule.span_le.mpr
    rintro _ ⟨p,x,rfl⟩
    have hp : p.val.val ∈ C.d.unipotentPart P :=
      (C.d.mem_unipotentPart _).mpr ⟨p.val.prop,fun i ↦ congrFun (MonoidHom.mem_ker.mp p.prop) i⟩
    exact Submodule.subset_span ⟨⟨_,hp⟩,x,rfl⟩
  obtain ⟨M,hM,s,hs,ha⟩ := Factors.simple_piece (C.generators v T h) L (C.d.put P)
    (tuple_put C.d P) χ he hn
  exact ⟨⟨V ⧸ M,s,hs,M.mkQ,M.mkQ_surjective,ha⟩⟩

end Cut

end BUFM.Jacquet.Parabolic
end

end


-- FineRadical
section




/-! # The change of basis on refined Jacquet quotients -/

noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
open scoped Classical TensorProduct Multiplicative
universe u
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
open Blocks Blocks.Nested
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}}
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {r : GL ι P.F →* End F V}

namespace Cut

def Longest (P : Panel.Place.{u}) (r : GL ι P.F →* End F V) (C : Cut ι) : Prop :=
  ∀ D : Cut ι, survives P r D → D.size ≤ C.size

theorem unit_det (C : Cut ι) (g : GL ι P.F) (h : g ∈ C.d.unipotentPart P) :
    GeneralLinearGroup.det g = 1 := by
  let z : C.d.unipotentPart P := ⟨g,h⟩
  change GeneralLinearGroup.det (⟨z.val,C.d.contained P z.prop⟩ : C.d.group P).val = _
  rw [C.d.det_formula]
  simp only [C.d.identity_blocks,map_one,Finset.prod_const_one]

theorem unit_modulus (C : Cut ι) (v : P.Valuation) (B : ∀ i, Cut (C.D i))
    (p : C.d.group P) (hp : ∀ i, C.d.project P i p ∈ (B i).d.unipotentPart P) :
    C.d.normalize P v 0 p = 1 := by
  have he : C.d.valDet P v p = 0 := by
    funext i
    rw [valDet,(B i).unit_det _ (hp i),v.toDiscrete.one]
    rfl
  change Multiplicative.ofAdd (normalizedDegree _ _ (C.d.valDet P v p)) = 1
  rw [he,normalized_zero]
  rfl

variable {C : Cut ι} {v : P.Valuation} {μ : Multiplicative ℤ →* Fˣ}
  (Y : Piece C P v μ r)

theorem Piece.kill (h : Longest P r C) (B : ∀ i, Cut (C.D i))
    (k : C.I) (hk : Nontrivial (B k).I)
    {Z : Type u} [AddCommGroup Z] [Module F Z] (f : Y.W →ₗ[F] Z)
    (hf : ∀ g : C.levi P, (∀ i, g i ∈ (B i).d.unipotentPart P) →
      ∀ w, f (Y.R g w) = f w) (w : Y.W) : f w = 0 := by
  let a := C.perm B P
  let L := f.comp (Y.A.comp (r a))
  have he : coinvKer r ((C.refine B).d.unipotentPart P) = ⊤ :=
    Classical.byContradiction fun hh ↦ (not_le_of_gt (C.larger B k hk)) (h _ hh)
  have hk' : coinvKer r ((C.refine B).d.unipotentPart P) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,x,rfl⟩
    obtain ⟨p,hp,hs⟩ := C.moves_radical B P g
    change L (r g.val x - x) = 0
    rw [map_sub,sub_eq_zero]
    change f (Y.A (r (C.perm B P) (r g.val x))) = f (Y.A (r (C.perm B P) x))
    rw [← End.mul_apply,← map_mul,← hp,map_mul,End.mul_apply,Y.acts,
      C.unit_modulus v B p hs,map_one,Units.val_one,one_smul]
    exact hf (tuple C.d P p) hs _
  obtain ⟨x,rfl⟩ := Y.onto w
  have hL := LinearMap.mem_ker.mp (hk' (show r a⁻¹ x ∈ coinvKer r
      ((C.refine B).d.unipotentPart P) by rw [he]; trivial))
  change f (Y.A (r a (r a⁻¹ x))) = 0 at hL
  rwa [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] at hL

end Cut

end BUFM.Jacquet.Parabolic
end

end


-- SmoothPiece
section




/-! # Local constancy of the quotient and compact open subgroups at one vector -/

noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
open scoped Classical TensorProduct Multiplicative
universe u
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
open Blocks Blocks.Nested
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}}
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {r : GL ι P.F →* End F V}

open Filter Topology
namespace Cut
variable {C : Cut ι} {v : P.Valuation} {μ : Multiplicative ℤ →* Fˣ}
  (Y : Piece C P v μ r)


theorem Piece.smooth (T : PositiveBG.PlaceRing.PanelTopology P)
    (h : letI := T.top
         letI := T.ring
         Panel.Frame.IrreducibleSmooth (P:=P) r) :
    letI := T.top
    letI := T.ring
    Factors.LocallyFixed Y.R := by
  letI := T.top
  letI := T.ring
  intro y
  obtain ⟨x,rfl⟩ := Y.onto y
  obtain ⟨U,hu⟩ := h.smooth x
  have ht : Tendsto (C.d.put P) (𝓝 1) (𝓝 1) := by
    simpa using (C.d.put_cont P).tendsto 1
  have he : ∀ᶠ p : C.d.group P in 𝓝 1, r p.val x = x := by
    filter_upwards [(continuous_subtype_val.tendsto (1 : C.d.group P))
      (U.isOpen.mem_nhds U.one_mem)] with p hp using hu _ hp
  filter_upwards [ht.eventually he,ht.eventually (normalized_locally C.d P v T μ)] with g hg hc
  have hr := Y.acts (C.d.put P g) x
  rw [hg,hc,Units.val_one,one_smul,tuple_put] at hr
  exact hr.symm

end Cut

namespace Slot

variable {I : Type u} [DecidableEq I] {D : I → Type u}
    [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    {R : (∀ i, GL (D i) P.F) →* End F V}

theorem local_action (T : PositiveBG.PlaceRing.PanelTopology P)
    (h : letI := T.top
         letI := T.ring
         Factors.LocallyFixed R) (i : I) :
    letI := T.top
    letI := T.ring
    Factors.LocallyFixed (Factors.slot R i) := by
  letI := T.top
  letI := T.ring
  exact Factors.LocallyFixed.pull h (MonoidHom.mulSingle _ i) (continuous_mulSingle (π:=fun j ↦ GL (D j) P.F) i)

theorem compact_open (T : PositiveBG.PlaceRing.PanelTopology P)
    (h : letI := T.top
         letI := T.ring
         Factors.LocallyFixed r) (x : V) :
    letI := T.top
    ∃ K : Subgroup (GL ι P.F), IsOpen (K : Set (GL ι P.F)) ∧
      IsCompact (K : Set (GL ι P.F)) ∧ ∀ g ∈ K, r g x = x := by
  letI := T.top
  letI := T.ring
  obtain ⟨U,hU⟩ := Factors.LocallyFixed.open_fix h x
  refine ⟨P.hyp ι ⊓ U.toSubgroup,?_,?_,fun _ hg ↦ hU _ hg.2⟩
  · exact (T.open_gl ι).isOpen_range.inter U.isOpen
  exact (T.compact_gl ι).inter_right U.isClosed

end Slot

end BUFM.Jacquet.Parabolic
end

end


-- CuspidalSlots
section



/-! # Cuspidality at each individual coordinate of a maximal quotient -/

noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
open scoped Classical TensorProduct Multiplicative
universe u
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
open Blocks Blocks.Nested
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}}
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {r : GL ι P.F →* End F V}

namespace Cut
variable {C : Cut ι} {v : P.Valuation} {μ : Multiplicative ℤ →* Fˣ}
  (Y : Piece C P v μ r)

theorem Piece.cuspidal (h : Longest P r C) (k : C.I)
    (D : Cut (C.D k)) (hd : Nontrivial D.I) :
    Subsingleton (Y.W ⧸ coinvKer (Factors.slot Y.R k) (D.d.unipotentPart P)) := by
  let B := Function.update (fun i ↦ single (C.D i)) k D
  have e : B k = D := Function.update_self ..
  have hk : Nontrivial (B k).I := by rw [e]; exact hd
  let N := D.d.unipotentPart P
  let Q := coinvKer (Factors.slot Y.R k) N
  have hf (g : C.levi P) (hg : ∀ i, g i ∈ (B i).d.unipotentPart P)
      (w : Y.W) : Q.mkQ (Y.R g w) = Q.mkQ w := by
    have hgk : g k ∈ N := by
      have ht := hg k
      rwa [e] at ht
    have ge : Pi.mulSingle k (g k) = g := by
      funext i
      by_cases hi : i = k
      · subst i; exact Pi.mulSingle_eq_same _ _
      rw [Pi.mulSingle_eq_of_ne hi]
      have ht := hg i
      unfold B at ht
      rw [Function.update_of_ne hi] at ht
      exact (single_radical ht).symm
    have hi := Torus.fixed (H:=N) (Factors.slot Y.R k) hgk w
    change Q.mkQ (Y.R (Pi.mulSingle k (g k)) w) = Q.mkQ w at hi
    rwa [ge] at hi
  have hz (z : Y.W ⧸ Q) : z = 0 := by
    obtain ⟨w,rfl⟩ := Q.mkQ_surjective z
    exact Y.kill h B k hk Q.mkQ hf w
  exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩

end Cut

end BUFM.Jacquet.Parabolic
end

end


-- ModulusRectangle
section



/-! # The cross terms in the normalization of a refined parabolic -/

noncomputable section
namespace BUFM.Jacquet.Parabolic.Blocks.Nested
open Matrix Module Control
open scoped Classical TensorProduct Multiplicative
universe u
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {I : Type u} [LinearOrder I] [Fintype I] {J : I → Type u}
    [∀ i, LinearOrder (J i)] [∀ i, Fintype (J i)]

theorem sum_lex (f : (Σₗ i, J i) → ℤ) : ∑ t, f t = ∑ i, ∑ j : J i, f ⟨i,j⟩ := by
  rw [← (toLex : (Σ i, J i) ≃ _).sum_comp f,Fintype.sum_sigma]
  rfl

def slot (i : I) (j : J i) : Σₗ i, J i := ⟨i,j⟩

theorem earlier {i k : I} (h : i < k) (j : J i) (l : J k) :
    slot i j < slot k l := Sigma.Lex.lt_def.mpr (Or.inl h)

theorem within (i : I) (j l : J i) :
    (slot i j < slot i l) ↔ j < l := by
  rw [Sigma.Lex.lt_def]
  constructor
  · rintro (h|⟨h,hl⟩)
    · exact (lt_irrefl i h).elim
    exact hl
  exact fun h ↦ Or.inr ⟨rfl,h⟩

variable (a : ∀ i, J i → ℕ) (m : ∀ i, J i → ℤ)

def rectangle (i k : I) : ℤ :=
  ∑ j : J i, ∑ l : J k, if slot i j < slot k l
    then (a i j:ℤ)*m k l - (a k l:ℤ)*m i j else 0

theorem rectangle_sum (i k : I) :
    rectangle a m i k =
      (if i < k then ((∑ j, a i j : ℕ) : ℤ)*(∑ l, m k l) -
        ((∑ l, a k l : ℕ) : ℤ)*(∑ j, m i j) else 0) +
      if i = k then modulusDegree (a i) (m i) else 0 := by
  rcases lt_trichotomy i k with he|rfl|he
  · rw [if_pos he,if_neg he.ne,add_zero]
    simp only [rectangle,if_pos (earlier he _ _),Nat.cast_sum,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← Finset.sum_mul]
  · simp only [rectangle,within,lt_self_iff_false,if_false,if_true,zero_add,modulusDegree]
  · rw [if_neg (not_lt_of_gt he),if_neg he.ne',add_zero]
    have no (j : J i) (l : J k) : ¬ slot i j < slot k l := not_lt_of_gt (earlier he l j)
    simp only [rectangle,if_neg (no _ _),Finset.sum_const_zero]

theorem modulus_split :
    modulusDegree (fun t : Σₗ i, J i ↦ a t.1 t.2) (fun t ↦ m t.1 t.2) =
      modulusDegree (fun i ↦ ∑ j, a i j) (fun i ↦ ∑ j, m i j) +
      ∑ i, modulusDegree (a i) (m i) := by
  have h : modulusDegree (fun t : Σₗ i, J i ↦ a t.1 t.2) (fun t ↦ m t.1 t.2) =
      ∑ i, ∑ k, rectangle a m i k := by
    unfold modulusDegree
    rw [sum_lex]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [sum_lex]
    rw [Finset.sum_comm]
    rfl
  rw [h]
  simp only [rectangle_sum,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

theorem degree_split :
    normalizedDegree (fun t : Σₗ i, J i ↦ a t.1 t.2) 0 (fun t ↦ m t.1 t.2) =
      normalizedDegree (fun i ↦ ∑ j, a i j) 0 (fun i ↦ ∑ j, m i j) +
      ∑ i, normalizedDegree (a i) 0 (m i) := by
  simp only [normalizedDegree,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,modulus_split]

end BUFM.Jacquet.Parabolic.Blocks.Nested
end

end


-- RefinedDegrees
section




/-! # The valuation of each block determinant and the positive half modulus -/

noncomputable section
namespace BUFM.Jacquet.Parabolic.Blocks.Nested
open Matrix Module Control
open scoped Classical TensorProduct Multiplicative
universe u
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {I : Type u} [LinearOrder I] [Fintype I] {J : I → Type u}
    [∀ i, LinearOrder (J i)] [∀ i, Fintype (J i)]
variable {ι : Type u} [LinearOrder ι] [Fintype ι]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    {A : ∀ i, J i → Type u} [∀ i j, LinearOrder (A i j)] [∀ i j, Fintype (A i j)]
    (d : Blocks ι D) (b : ∀ i, Blocks (D i) (A i))
    (P : Panel.Place.{u})
variable (v : P.Valuation)
theorem order_prod {L : Type u} (a : L → P.Fˣ) (s : Finset L) :
    v.order (∏ i ∈ s, a i) = ∑ i ∈ s, v.order (a i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,v.toDiscrete.one]
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,v.mul,ih]

variable [∀ i j, Nonempty (A i j)]

theorem total_orders (p : d.group P) (s : ∀ i, (b i).group P)
    (hs : ∀ i, d.project P i p = (s i).val) (i : I) :
    d.valDet P v p i = ∑ j, (b i).valDet P v (s i) j := by
  rw [valDet,hs i,(b i).det_formula (s i),order_prod]
  rfl

theorem refinement (p : d.group P) (q : (refineBlocks d b).group P)
    (s : ∀ i, (b i).group P)
    (h : p.val * changeMatrix d b P = changeMatrix d b P * q.val)
    (hs : ∀ i, d.project P i p = (s i).val) :
    (refineBlocks d b).normalize P v 0 q =
        d.normalize P v 0 p * (∏ i, (b i).normalize P v 0 (s i)) := by
  let a := fun i j ↦ Fintype.card (A i j)
  let m := fun i ↦ (b i).valDet P v (s i)
  have hs₁ : (fun i ↦ ∑ j, a i j) = (fun i ↦ Fintype.card (D i)) := by
    funext i
    exact (Fintype.card_congr (b i).e |>.trans Fintype.card_sigma).symm
  have hs₂ : (fun i ↦ ∑ j, m i j) = d.valDet P v p :=
    funext fun i ↦ (total_orders d b P v p s hs i).symm
  have ht : (refineBlocks d b).valDet P v q = fun t ↦ m t.1 t.2 := by
    funext t
    obtain ⟨i,j⟩ := t
    rw [valDet,projects d b P s h hs]
    rfl
  have e := degree_split a m
  rw [hs₁,hs₂,← ht] at e
  have eq := congrArg (Multiplicative.ofAdd : ℤ → Multiplicative ℤ) e
  rw [ofAdd_add,ofAdd_sum] at eq
  exact eq

theorem scale {F : Type u} [Field F] (μ : Multiplicative ℤ →* Fˣ)
    (p : d.group P) (q : (refineBlocks d b).group P) (s : ∀ i, (b i).group P)
    (h : p.val * changeMatrix d b P = changeMatrix d b P * q.val)
    (hs : ∀ i, d.project P i p = (s i).val) :
    (μ ((refineBlocks d b).normalize P v 0 q)).val =
      (μ (d.normalize P v 0 p)).val * ∏ i, (μ ((b i).normalize P v 0 (s i))).val := by
  rw [refinement d b P v p q s h hs,map_mul,map_prod,Units.val_mul]
  exact congrArg ((μ (d.normalize P v 0 p)).val * ·)
    (map_prod (Units.coeHom F) _ _)

end BUFM.Jacquet.Parabolic.Blocks.Nested
end

end
