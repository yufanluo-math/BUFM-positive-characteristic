import CoreBatch10819
import RedEResidual
import CoreBatch18159
import CoreBatch18184
import CoreBatch18136
import CoreBatch18101
import CoreBatch10596


-- PencilPoleSlice
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes
open RealCohomology RealCohomology.Transvection
open IntegralPencil IntegralPencil.RealLabels
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace SinglePlace.Middle Control.Adeles.Pieces
open Mirror Transvection.Slice Matrix Module
open LinePaths.GeometricLine.Base.GeometricPoint Meridians.ComplexPoints
open Descent.ProjectiveBetti Circles Eigenlines
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
namespace Pole
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 520000
variable {K E : Type u} [Field K] [CharZero K] [Field E] [CharZero E]
    {m n : ℕ} [NeZero m] {C : Betti m K}
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m) (hd : n+2 < m)

theorem slice (j : AlgebraicClosure K →+* E) {B D : GL C.W ℤ}
    (d : Data (Specialize.cast (AlgebraicClosure K) C.Q)
      (Actual.flip hω hd C).idempotent (Specialize.cast (AlgebraicClosure K) B)
      (Specialize.cast (AlgebraicClosure K) D) (Specialize.cast (AlgebraicClosure K) D⁻¹) m n)
    (ht : (Actual.flip hω hd C).idempotent.trace = n)
    {a : ℕ} (ha : 0 < a) :
    Summand.regular ((C.stalk E).projector hω (Betti.chosenAt j hω) n)
      (((Int.castRingHom E).mapMatrix ((D⁻¹).val * B.val))^a) n := by
  have hx : (C.stalk (AlgebraicClosure K)).projector hω (Betti.chosen hω) n =
      (Actual.flip hω hd C).idempotent :=
    (Actual.flip hω hd C).real_sum (Mirror.evaluation hω (Betti.chosen_primitive hω))
  rw [← Betti.projectorAt,hx,map_mul]
  have hm := d.map j
  rw [Specialize.map_cast,Specialize.map_cast,Specialize.map_cast,Specialize.map_cast] at hm
  exact regular hm (C.Q.isUnit.map (Int.castRingHom E).mapMatrix)
    (NeZero.pos m) (by rw [← Specialize.trace_map,ht,map_natCast]) ha

end Pole
end BUFM.PoleProof
end


end


-- PencilSpectrumBetti
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Finset Module BUFM.PositiveBG BUFM.Primes
open RealCohomology RealCohomology.Transvection
open IntegralPencil IntegralPencil.RealLabels
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace SinglePlace.Middle Control.Adeles.Pieces
open Mirror Transvection.Slice Descent.ProjectiveBetti
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
namespace MirrorArithmetic
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 520000
variable {K E L : Type u} [Field K] [CharZero K] [Field E] [Field L] [CharZero L]
    {m n : ℕ} [NeZero m] (Y : IntegralPencil.Reversal m K)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ho : Odd m) (he : Even n) (hd : n+2 < m)

include hω in
theorem betti_column (t : RealLabels.Lines.{u} m) :
    ∃ x : Y.L.W → AlgebraicClosure K, x ≠ 0 ∧
      ∀ z, Fourier.act (AlgebraicClosure K) (onFinite Y.L) z *ᵥ x =
        Descent.tuple _ z t.down • x := by
  let B := (Y.ranked hω).complex hω
  obtain ⟨U,D,_,hu,heq⟩ := B.basis.descend (fun i k h ↦
    ULift.ext _ _ (Descent.distinct (Betti.chosen_primitive hω) h))
  refine ⟨Uᵀ t,?_,fun z ↦ ?_⟩
  · intro e
    have h : (D * U) t t = (D *ᵥ Uᵀ t) t := rfl
    rw [hu,Matrix.one_apply_eq,e,mulVec_zero,Pi.zero_apply] at h
    exact one_ne_zero h
  funext l
  change (bettiAt (AlgebraicClosure K) B.a z * U) l t = _
  rw [heq,Matrix.mul_diagonal,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

include hω in
theorem betti_weight (i : Fin n) :
    ∃ x : Y.L.W → AlgebraicClosure K, x ≠ 0 ∧
      x ∈ Diamond.weight (linear (Y.betti.stalk (AlgebraicClosure K)).ρ)
        (Mirror.character n hω (Betti.chosen_primitive hω)) ∧
      ∀ g, Fourier.act (AlgebraicClosure K) (pull Y.L.action) g *ᵥ x =
        Diamond.value (Descent.label (RingHom.id _)
          (markedTuple ho he hd Equiv.ulift i).val) g • x := by
  let t := RealLabels.line.{u} ho he hd i
  obtain ⟨x,hx,heq⟩ := betti_column Y hω t
  refine ⟨x,hx,?_,?_⟩
  · have he' : restricted (F:=AlgebraicClosure K) t.down.val =
        Mirror.character n hω (Betti.chosen_primitive hω) :=
      ((translates hω).mpr ⟨RealLabels.shift m i,fun _ ↦ rfl⟩).trans (real_character hω n)
    rw [← he']
    intro g
    change Fourier.act _ (onFinite Y.L) g.val *ᵥ x = (restricted t.down.val g).val • x
    rw [heq,RealLabels.evaluation]
  intro g
  obtain ⟨z,rfl⟩ := coordinates_surjective Equiv.ulift g
  rw [show (markedTuple ho he hd Equiv.ulift i).val =
      t.down.val ∘ Equiv.ulift.{u} from rfl, value_relabel]
  exact heq z

theorem project_nonzero {V G L : Type u} [Field L] [CharZero L]
    [CommGroup G] [Fintype G] [Fintype V] [DecidableEq V]
    {ρ : G →* Matrix V V L} {χ : G →* Lˣ}
    (P : Middle.Reversal ρ χ) {x : V → L}
    (hx : x ≠ 0) (hy : x ∈ Diamond.weight (linear ρ) χ) :
    P.idempotent *ᵥ x ≠ 0 := by
  intro h
  rw [P.applied,cut_fixed hy,cut_applied,Diamond.vanishes P.distinct hy,add_zero] at h
  have h' := (smul_eq_zero.mp h).resolve_left (inv_ne_zero (by norm_num))
  have hc := congrArg (Middle.cut ρ χ).mulVec h'
  rw [mulVec_add,cut_fixed hy,cut_applied,Diamond.vanishes P.distinct.symm (P.reverse_mem hy),
    add_zero,mulVec_zero] at hc
  exact hx hc

theorem betti_projected (i : Fin n) :
    ∃ x : Y.L.W → AlgebraicClosure K,
      (Y.betti.stalk (AlgebraicClosure K)).projector hω (Betti.chosen hω) n *ᵥ x ≠ 0 ∧
      ∀ g, Fourier.act (AlgebraicClosure K) (pull Y.L.action) g *ᵥ x =
        Diamond.value (Descent.label (RingHom.id _)
          (markedTuple ho he hd Equiv.ulift i).val) g • x := by
  obtain ⟨x,hx,hy,h⟩ := betti_weight Y hω ho he hd i
  refine ⟨x,?_,h⟩
  have heq : (Y.betti.stalk (AlgebraicClosure K)).projector hω (Betti.chosen hω) n =
      (Actual.flip hω hd Y.betti).idempotent :=
    (Actual.flip hω hd Y.betti).real_sum (Mirror.evaluation hω (Betti.chosen_primitive hω))
  rw [heq]
  exact project_nonzero _ hx hy

end MirrorArithmetic
end BUFM.PoleProof
end


end


-- PencilSpectrumTransport
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Finset Module BUFM.PositiveBG BUFM.Primes
open RealCohomology RealCohomology.Transvection
open IntegralPencil IntegralPencil.RealLabels
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace SinglePlace.Middle Control.Adeles.Pieces
open Mirror Transvection.Slice Descent.ProjectiveBetti
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
namespace MirrorArithmetic
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 520000
variable {K E L : Type u} [Field K] [CharZero K] [Field E] [Field L] [CharZero L]
    {m n : ℕ} [NeZero m] (Y : IntegralPencil.Reversal m K)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ho : Odd m) (he : Even n) (hd : n+2 < m)
theorem projected_line (j : AlgebraicClosure K →+* L) (i : Fin n) :
    ∃ x : Y.L.W → L, (Y.betti.stalk L).projector hω (Betti.chosenAt j hω) n *ᵥ x ≠ 0 ∧
      ∀ g, Fourier.act L (pull Y.L.action) g *ᵥ x =
        Diamond.value (Descent.label j (markedTuple ho he hd Equiv.ulift i).val) g • x := by
  obtain ⟨x,hx,heq⟩ := betti_projected Y hω ho he hd i
  refine ⟨j ∘ x,?_,fun g ↦ ?_⟩
  · rw [← Betti.projectorAt j hω Y.betti n]
    intro h
    apply hx
    funext l
    apply j.injective
    rw [RingHom.map_mulVec,Pi.zero_apply,_root_.map_zero]
    exact congrFun h l
  have h : Fourier.act L (pull Y.L.action) g =
      (Fourier.act (AlgebraicClosure K) (pull Y.L.action) g).map j := by
    ext l k
    exact (_root_.map_intCast j (pull Y.L.action g l k)).symm
  rw [h]
  funext l
  rw [← RingHom.map_mulVec,heq,Pi.smul_apply,smul_eq_mul,_root_.map_mul]
  rfl

theorem cardinal_unit (L : Type*) (K J : Type u) [Field L] [CharZero L] [Field K] [Fintype J]
    (m : ℕ) [NeZero m] : IsUnit (Fintype.card (J → rootsOfUnity m K):L) := by
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem fermat_scalar {J : Type u} [Fintype J] (Z : Lattice K J m)
    (j : K →+* L) (ρ : rootsOfUnity m K ≃* rootsOfUnity m E)
    (t : Characters J m) (q : ℕ) (x : Z.W → L)
    (h : ∀ g, Fourier.act L (pull Z.action) g *ᵥ x =
      Diamond.value (Descent.label j t.val) g • x) :
    Fermat.fermatEnd Z (cardinal_unit L _ _ _) ρ q *ᵥ x =
      Jacobi.scalar j ρ q t • x :=
  Fourier.reconstructed_line (cardinal_unit L K J m) (pull Z.action)
    (fun g ↦ Fermat.middle q (Fermat.change J ρ g)) h

theorem projected_scalar (j : AlgebraicClosure K →+* L) (i : Fin n)
    (ρ : rootsOfUnity m (AlgebraicClosure K) ≃* rootsOfUnity m E)
    (q : ℕ) :
    ∃ x : Y.L.W → L, (Y.betti.stalk L).projector hω (Betti.chosenAt j hω) n *ᵥ x ≠ 0 ∧
      Fermat.fermatEnd Y.L (cardinal_unit L _ _ _) ρ q *ᵥ x =
        Jacobi.scalar j ρ q (markedTuple ho he hd Equiv.ulift.{u} i) • x := by
  obtain ⟨x,hx,h⟩ := projected_line Y hω ho he hd j i
  exact ⟨x,hx,fermat_scalar Y.L j ρ (markedTuple ho he hd Equiv.ulift i) q x h⟩

end MirrorArithmetic
end BUFM.PoleProof
end

end


-- PencilPoleBoundary
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes
open RealCohomology RealCohomology.Transvection
open IntegralPencil IntegralPencil.RealLabels
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace SinglePlace.Middle Control.Adeles.Pieces
open Mirror Transvection.Slice Matrix Module
open LinePaths.GeometricLine.Base.GeometricPoint Meridians.ComplexPoints
open Descent.ProjectiveBetti Circles Eigenlines
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
namespace Pole
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 520000
variable {K E : Type u} [Field K] [CharZero K] [Field E] [CharZero E]
    {m n : ℕ} [NeZero m] {C : Betti m K}
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m) (hd : n+2 < m)
open Compass
variable {Y : IntegralPencil.Reversal m K} (T : EvenFrame.Frame Y)
variable [Fact m.Prime]

theorem boundary (hm : 2 < m) (ho : Odd m) (he : Even n)
    (hd : n + 2 < m) (hω : IsPrimitiveRoot ω m) (ha : EvenFrame.acts T)
    (h : FermatDisc (Y.ranked hω) T.matrix) :
    ∃ B : GL Y.L.W ℤ, B.val^m = 1 ∧ T.integral.Rotates B.val ∧
      ∀ (j : AlgebraicClosure K →+* E) (a : ℕ), 0 < a →
        Summand.regular ((Y.betti.stalk E).projector hω (Betti.chosenAt j hω) n)
          (((Int.castRingHom E).mapMatrix ((T.matrix⁻¹).val * B.val))^a) n := by
  let X := Y.ranked hω
  obtain ⟨F,hF⟩ := Eigenlines.exists_compatible hω (X.complex hω)
  obtain ⟨z,hz⟩ := BUFM.Singular.Pencil.Lattice.find_root Y.L.j hω (primitive m).pow_eq_one
  have hz' : IsPrimitiveRoot z.val.val m := by
    refine ⟨(mem_rootsOfUnity' _ _).mp z.prop,fun j he ↦ (primitive m).dvd_of_pow_eq_one _ ?_⟩
    rw [← hz,← map_pow,he,map_one]
  have hv := Node.variation ((h.toSeparated.one hω).all hω) hω ho
  have hu := Eigenlines.angles hm hω F z hz' (Nodal.coordinates m) T
    (Marked.coordinates T ha F hF hz) n
  obtain ⟨d,ht⟩ := Actual.equations hω hd X ho he F hF z hz' (Marked.full Y hω) hv hu
  let B := Eigenlines.rotate F z (Mirror.center m)
  have hb : B.val ^ m = 1 := by
    have hh : (axis z (Mirror.center m))^m = 1 := by
      funext i
      rw [Pi.pow_apply]
      exact Subtype.ext ((mem_rootsOfUnity _ _).mp (axis z (Mirror.center m) i).property)
    change (F.a (axis z (Mirror.center m)))^m = 1
    rw [←map_pow,hh,map_one]
  refine ⟨B,hb,Marked.deck_rotation T ha F hF hz,fun j a hpos ↦ ?_⟩
  have h₀ := ht 0
  simp only [pow_zero,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h₀
  exact slice (C:=Y.betti) (B:=B) (D:=T.matrix) hω hd j d h₀ hpos


end Pole
end BUFM.PoleProof
end


end


-- KDGlobalExact
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1500000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {W : Action G (Mu K p 1)} {x y : Additive Kˣ} {c f : Segment.HOne W}
variable {D D' : KRam.Div S}
variable (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W)
lemma fromOne_zero (c : Segment.HOne W) :
    fromOne q hp h c = 0 ↔ ∃ v, toOne q hp h v = c := by
  constructor
  · intro hc
    obtain ⟨D,hd⟩ := exists_divisible q hp h c
    have hz := (fromOne_eq q hp h hd).symm.trans (congrArg Subtype.val hc)
    obtain ⟨v,hv⟩ := (class_zero _).mp hz
    obtain ⟨x,hx,hx'⟩ := hd
    let u : SUnits S := ⟨x - p • v,by
      change principal S (x-p • v) = 0
      rw [map_sub,map_nsmul,hv,hx',sub_self]⟩
    refine ⟨take p _ u,sub_eq_zero.mp ?_⟩
    apply ((lifts_unit q hp h u).sub hx).zero q h |>.mpr
    exact ⟨-v,by change p • (-v) = x-p • v - x;exact (map_neg (Slice.times p (Additive Kˣ)) v).trans (by change -(p • v) = _;abel)⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨u,rfl⟩ := take_surj p v
    apply Subtype.ext
    refine (fromOne_eq q hp h (D:=0) ⟨u.val,lifts_unit q hp h u,?_⟩).trans (map_zero _)
    exact (smul_zero p).trans (show principal S u.val = 0 from u.prop).symm
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDGlobalOrbit
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1500000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {W : Action G (Mu K p 1)} {x y : Additive Kˣ} {c f : Segment.HOne W}
variable {D D' : KRam.Div S}
structure OrbitData (π : GK K →* G) (σ : E →* RingAut K) (W : Action G (Mu K p 1)) where
  zero : Action E (Mu K p 1)
  first : Action E (Segment.HOne W)
  second : Action E (HTwo W)
  U : E → AlgebraicClosure K ≃+* AlgebraicClosure K
  θ : E → GK K →* GK K
  base : ∀ (g : E) (x : K), U g (algebraMap K (AlgebraicClosure K) x) =
    algebraMap K (AlgebraicClosure K) (σ g x)
  intertwine : ∀ g l a, U g (actOn (θ g l) a) = actOn l (U g a)
  kernels : ∀ g i k, π i = π k → π (θ g i) = π (θ g k)
  h₀ : ∀ g t, valSc (zero g t).val = U g (valSc t.val)
  h₁ : ∀ g (z : cocycles W), ∃ z' : cocycles W,
    first g (qOne W z) = qOne W z' ∧ ∀ i, valSc (z'.val (π i)).val =
      U g (valSc (z.val (π (θ g i))).val)
  h₂ : ∀ g (z : ZTwo W), ∃ z' : ZTwo W, second g (qTwo W z) = qTwo W z' ∧
    ∀ i j, valSc (z'.val (π i) (π j)).val =
      U g (valSc (z.val (π (θ g i)) (π (θ g j))).val)

variable (o : OrbitData π σ W)

lemma Lifts.translate (g : E) (a : Lifts π x c) :
    Lifts π (Dvr.unitAction σ g x) (o.first g c) := by
  obtain ⟨z,u,rfl,hu,hz⟩ := a
  obtain ⟨w,hw,he⟩ := o.h₁ g z
  let y := (Units.map (o.U g).toMonoidHom).toAdditive u
  have hy : valSc y = o.U g (valSc u) := rfl
  refine ⟨w,y,hw.symm,?_,fun i => ?_⟩
  · apply sc_injective
    rw [val_n,hy,← map_pow,← val_n,hu]
    exact o.base g x.toMul.val
  · apply sc_injective
    rw [he,hz,valSc_sub,map_div₀,valSc_sub,hy]
    exact congrArg (· / _) (o.intertwine g i _)

lemma DivisibleOne.translate (s : Stable S σ) (g : E) (a : DivisibleOne π c D) :
    DivisibleOne π (o.first g c) (s.divisors g D) := by
  obtain ⟨x,hx,hx'⟩ := a
  refine ⟨_,hx.translate o g,?_⟩
  rw [s.equiv,← map_nsmul,hx']
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDOneOrbit
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 350000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {W : Action G (Mu K p 1)} {x y : Additive Kˣ} {c f : Segment.HOne W}
variable {D D' : KRam.Div S}
variable (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W)
variable (o : OrbitData π σ W) (s : Stable S σ) (d : FiniteReciprocity.{u})
lemma OrbitData.one_exact : Exact (rem p s.units) o.first (tor p s.classes)
    (toOne q hp h) (fromOne q hp h) := by
  refine ⟨?_,?_,toOne_inj _ _ _,fromOne_sur _ _ _,fromOne_zero _ _ _⟩
  · intro g v
    obtain ⟨u,rfl⟩ := take_surj p v
    rw [rem_take,toOne_eq,toOne_eq]
    exact (lifts_unit q hp h (s.units g u)).functional q h
      ((lifts_unit q hp h u).translate o g)
  · intro g c
    obtain ⟨D,hd⟩ := exists_divisible q hp h c
    apply Subtype.ext
    change _ = s.classes g (fromOne q hp h c).val
    rw [fromOne_eq q hp h (hd.translate o s g),fromOne_eq q hp h hd,s.to_class]

lemma mu_killed (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Killed p (Mu K p 1) := fun m => Subtype.ext (mu_zero m)

include q hp h s in
lemma OrbitData.first_mass [Finite S] [Finite E] (F : Mass E p) :
    Finite (Segment.HOne W) ∧ F.value o.first =
      F.value (rem p s.units) * F.value (tor p s.classes) := by
  haveI := (s.unit_rate F).1.right
  haveI := class_finite S
  have e := OrbitData.one_exact q hp h o s
  haveI : Finite (Segment.HOne W) := exact_finite (X:=Slice.mod p (SUnits S)) (Z:=tors p (ClassS S)) (toOne (W:=W) q hp h) (fromOne (W:=W) q hp h) (AddSubgroup.ext e.exact)
  exact ⟨this,F.add e (Tunnel.one_killed W (mu_killed K p))⟩

lemma first_bound [Finite M] [Finite (Segment.HOne A)] (hc : IsLocallyConstant A) :
    Finite (cocycles A) := by
  apply exact_finite (bd hc) (qOne A)
  apply AddSubgroup.ext
  intro z
  exact (zero_iff _).trans ⟨fun ⟨m,hm⟩ => ⟨m,Subtype.ext hm⟩,
    fun ⟨m,hm⟩ => ⟨m,congrArg Subtype.val hm⟩⟩
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDZeroMass
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {W : Action G (Mu K p 1)} {x y : Additive Kˣ} {c f : Segment.HOne W}
variable {D D' : KRam.Div S}
variable (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W)
variable (o : OrbitData π σ W) (s : Stable S σ) (d : FiniteReciprocity.{u})
def scalarOf (S : Set (Place K)) (p : ℕ) [Fact p.Prime] :
    tors p (SUnits S) →+ Mu K p 1 :=
  ((includeK K).comp ((SUnits S).subtype.comp (tors p _).subtype)).codRestrict _
    (fun u => by
      change p^1 • includeK K u.val.val = 0
      rw [pow_one,← map_nsmul,show p • u.val.val = 0 from
        congrArg Subtype.val (show p • u.val = 0 from u.prop),map_zero])

lemma scalar_injective : Function.Injective (scalarOf S p) := by
  intro x y e
  exact Subtype.ext (Subtype.ext (includeK_inj K (congrArg Subtype.val e)))

include h in
lemma scalar_surjective (t : W = 1) : Function.Surjective (scalarOf S p) := by
  intro m
  obtain ⟨x,hx⟩ := base_onto (a:=m.val) (fun g => (h g m).symm.trans (by rw [t];rfl))
  let y := Additive.ofMul x
  have e : p • y = 0 := includeK_inj K (by
    rw [map_nsmul,map_zero,show includeK K y = m.val from hx.symm,mu_zero])
  have h' : y ∈ SUnits S := by
    change principal S y = 0
    apply div_inj p
    rw [← map_nsmul,e,map_zero,smul_zero]
  exact ⟨⟨⟨y,h'⟩,show p • (⟨y,h'⟩ : SUnits S) = 0 from Subtype.ext e⟩,Subtype.ext hx.symm⟩

lemma OrbitData.zero_eq :
    LocalRank.Equivariant (tor p s.units) o.zero (scalarOf S p) := by
  intro g u
  apply Subtype.ext
  apply sc_injective
  rw [o.h₀]
  exact (o.base g u.val.val.toMul.val).symm

include h in
lemma OrbitData.mass_zero [Finite S] [Finite E] (F : Mass E p) (t : W = 1) :
    F.value (tor p s.units) = F.value o.zero := by
  haveI := (s.unit_rate F).1.left
  haveI : Finite (Mu K p 1) := Nat.finite_of_card_ne_zero ((mu_card K p).symm ▸ NeZero.ne p)
  exact F.iso (mu_killed K p) (OrbitData.zero_eq o s) ⟨scalar_injective,scalar_surjective h t⟩
end Earth
end BUFM.PositiveBG.Signed
end

end


-- RedKKummer
section

/-! # Kummer isomorphism on continuous characters -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

namespace Root
variable (Z : Root n K)

def radical {n : ℕ} [NeZero n] (x : Kˣ) : Scalars K := (sc_divisible n (pointUnit x)).choose
theorem radical_spec (x : Kˣ) : n • radical (n:=n) x = pointUnit x :=
  (sc_divisible n (pointUnit x)).choose_spec

def κ (x : Kˣ) : Ch n (GK K) :=
  (Z.char_of_point x (radical_spec (n:=n) x)).choose

theorem κ_val (x : Kˣ) (g : GK K) :
    Z.coeff ((Z.κ x).val g) = d₀ (Sc K) (radical (n:=n) x) g :=
  (Z.char_of_point x (radical_spec (n:=n) x)).choose_spec g

theorem κ_at (x : Kˣ) {b : Scalars K} (hb : n • b = pointUnit x) (g : GK K) :
    Z.coeff ((Z.κ x).val g) = d₀ (Sc K) b g := by
  rw [Z.κ_val]
  have he : n • (radical (n:=n) x - b) = 0 := by rw [nsmul_sub,radical_spec,hb,sub_self]
  obtain ⟨c,hc⟩ := Z.image _ he
  have h := Z.fixed g c
  rw [hc,map_sub] at h
  rw [d₀,d₀]
  rw [eq_add_of_sub_eq h]
  abel

theorem κ_mul (x y : Kˣ) : Z.κ (x*y) = Z.κ x + Z.κ y := by
  apply Subtype.ext
  funext g
  apply Z.injective
  change Z.coeff ((Z.κ (x*y)).val g) = Z.coeff ((Z.κ x).val g + (Z.κ y).val g)
  have he : n • (radical (n:=n) x + radical (n:=n) y) = pointUnit (x*y) := by
    rw [nsmul_add,radical_spec,radical_spec,point_add]
  rw [Z.κ_at _ he,map_add,Z.κ_val,Z.κ_val,d₀,d₀,d₀,map_add]
  abel

theorem κ_pow (x : Kˣ) : Z.κ (x^n) = 0 := by
  apply Subtype.ext
  funext g
  apply Z.injective
  change Z.coeff ((Z.κ (x^n)).val g) = Z.coeff 0
  rw [Z.κ_at _ (point_pow x n).symm,d₀,point_fixed,sub_self,map_zero]

theorem κ_onto [CharZero K] : Function.Surjective Z.κ := by
  intro χ
  obtain ⟨x,b,hb,hχ⟩ := Z.point_of_char χ
  refine ⟨x,Subtype.ext (funext fun g ↦ Z.injective ?_)⟩
  exact (Z.κ_at x hb g).trans (hχ g).symm

theorem κ_zero [CharZero K] (x : Kˣ) : Z.κ x = 0 ↔ ∃ y : Kˣ, y^n = x := by
  constructor
  · intro hz
    have he (g : GK K) :
        Sc K g (radical (n:=n) x) = radical (n:=n) x := by
      apply sub_eq_zero.mp
      change d₀ (Sc K) (radical (n:=n) x) g = 0
      rw [←Z.κ_val,hz]
      exact map_zero _
    obtain ⟨y,hy⟩ := from_base (radical (n:=n) x) he
    have hy' : radical (n:=n) x = pointUnit y := hy
    exact ⟨y,point_inj (by rw [point_pow,←hy',radical_spec])⟩
  rintro ⟨y,rfl⟩
  exact Z.κ_pow y
end Root

end BUFM.PositiveBG.ProPresentation
end

end


-- RedQOrientation
section


/-! # The maximal root and its first Kummer coordinate -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

open Polynomial IntermediateField
variable {m k : ℕ}

structure Orientation (p m : ℕ) (K : Type u) [Field K] where
  depth : Depth p m
  ζ : Kˣ
  primitive : IsPrimitiveRoot ζ.val (p^m)
  maximal : ∀ n, (∃ z : K, IsPrimitiveRoot z (p^n)) → n ≤ m

namespace Orientation
variable (A : Orientation p m K)

def Z : Root p K :=
  ⟨A.ζ.val ^ (p^(m-1)),A.primitive.pow (NeZero.pos _)
    (show p^m = p^(m-1)*p by rw [←pow_succ,Nat.sub_add_cancel A.depth.positive])⟩

include A in
theorem fourth (h : p = 2) : Nonempty (Root 4 K) := by
  have hm := A.depth.two h
  subst p
  exact ⟨⟨A.ζ.val ^ (2^(m-2)),A.primitive.pow (NeZero.pos _)
    (show 2^m = 2^(m-2)*4 by rw [show 4 = 2^2 from rfl,←pow_add,Nat.sub_add_cancel hm])⟩⟩

include A in
theorem minus : ∃ ω : K, ω^p = -1 := by
  by_cases hp : p = 2
  · obtain ⟨W⟩ := A.fourth hp
    subst p
    exact ⟨W.z,(W.primitive.pow (by decide : 0 < 4)
      (show 4 = 2*2 from rfl)).eq_neg_one_of_two_right⟩
  exact ⟨-1,((Fact.out : p.Prime).odd_of_ne_two hp).neg_one_pow⟩

theorem irreducible (k : ℕ) : Irreducible (X^(p^k) - C A.ζ.val) := by
  obtain ⟨ω,hω⟩ := A.minus
  exact cyclotomic_poly hω (no_lift A.depth.positive A.primitive A.maximal) k

def a : Ch p (GK K) := A.Z.κ A.ζ

theorem nonzero [CharZero K] : A.a ≠ 0 := by
  intro e
  obtain ⟨b,hb⟩ := (A.Z.κ_zero A.ζ).mp e
  exact no_lift A.depth.positive A.primitive A.maximal b.val
    ((Units.val_pow_eq_pow_val b p).symm.trans (congrArg Units.val hb))

theorem minimal {E : Type u} [Field E] [Algebra K E] {t : E} (h : t^(p^k) = algebraMap K E A.ζ.val) :
    minpoly K t = X^(p^k) - C A.ζ.val := by
  symm
  exact minpoly.eq_of_irreducible_of_monic (A.irreducible k)
    (by rw [map_sub,map_pow,aeval_X,aeval_C,h,sub_self])
    (monic_X_pow_sub_C _ (NeZero.ne _))
end Orientation

end BUFM.PositiveBG.ProPresentation
end

end


-- RedQApex
section

/-! # The full cyclotomic layer and a geometric generator -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

open Polynomial IntermediateField
variable {m k : ℕ}

structure Apex (A : Orientation p m K) (k : ℕ) where
  t : AlgebraicClosure K
  root : t^(p^k) = algebraMap K _ A.ζ.val
  y : GK K
  motion : actOn y⁻¹ t = t / t^(p^m)

theorem Orientation.apex (A : Orientation p m K) (k : ℕ) : Nonempty (Apex A k) := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K (AlgebraicClosure K) A.ζ.val) (NeZero.pos (p^k))
  have he : aeval (t / t^(p^m)) (minpoly K t) = 0 := by
    rw [A.minimal ht,map_sub,map_pow,aeval_X,aeval_C,div_pow,
      ←pow_mul,mul_comm (p^m),pow_mul,ht,←map_pow,A.primitive.pow_eq_one,map_one,div_one,sub_self]
  obtain ⟨b,hb⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic t) he
  refine ⟨⟨t,ht,b⁻¹,?_⟩⟩
  change (b⁻¹)⁻¹ t = _
  rw [inv_inv]
  exact hb

namespace Apex
variable {A : Orientation p m K} (E : Apex A k)

theorem prim : IsPrimitiveRoot E.t (p^(m+k)) := by
  apply primitive_lift A.depth.positive
  rw [E.root]
  exact A.primitive.map_of_injective (algebraMap K _).injective

theorem ne : E.t ≠ 0 := E.prim.ne_zero (NeZero.ne _)

def U : Subgroup (GK K) := K⟮E.t⟯.fixingSubgroup

omit [Fact p.Prime] in
theorem mem (g : GK K) : g ∈ E.U ↔ actOn g E.t = E.t := by
  rw [U,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · exact fun h ↦ h _ (mem_adjoin_simple_self _ _)
  intro h x hx
  have he : (actOn g).toAlgHom.comp K⟮E.t⟯.val = K⟮E.t⟯.val := by
    apply adjoin_algHom_ext
    intro a ha
    obtain rfl : a = E.t := ha
    exact h
  exact DFunLike.congr_fun he ⟨x,hx⟩

theorem opened : IsOpen (E.U : Set (GK K)) := by
  letI := adjoin.finiteDimensional (show IsIntegral K E.t from Algebra.IsIntegral.isIntegral E.t)
  exact fixingSubgroup_isOpen _

theorem conjugate (g : GK K) : ∃ j : ℕ, actOn g E.t = E.t^j := by
  obtain ⟨j,_,hj⟩ := E.prim.eq_pow_of_pow_eq_one
    (show (actOn g E.t)^(p^(m+k)) = 1 by rw [←map_pow,E.prim.pow_eq_one,map_one])
  exact ⟨j,hj.symm⟩

theorem normal : E.U.Normal := by
  constructor
  intro g hg b
  have he := (E.mem _).mp hg
  obtain ⟨j,hj⟩ := E.conjugate b⁻¹
  apply (E.mem _).mpr
  change actOn b (actOn g (actOn b⁻¹ E.t)) = E.t
  rw [hj,map_pow,he,←hj]
  exact (actOn b).apply_symm_apply _
end Apex

end BUFM.PositiveBG.ProPresentation
end

end


-- RedQNorm
section

/-! # The norm of the upper primitive root modulo pth powers -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

open Polynomial IntermediateField
variable {m k : ℕ}

namespace Apex
variable {A : Orientation p m K} (E : Apex A k)

omit [Fact p.Prime] in
theorem range [CharZero K] {L : Type u} [Field L] [Algebra K L] (J : FieldView K L)
    (hJ : J.emb.range = E.U) : J.subfield.fieldRange = K⟮E.t⟯ := by
  rw [J.range_eq,U] at hJ
  simpa only [InfiniteGalois.fixedField_fixingSubgroup] using
    congrArg IntermediateField.fixedField hJ

theorem norm_gen :
    Algebra.norm K (AdjoinSimple.gen K E.t) = (-1)^(p^k) * (-A.ζ.val) := by
  have hi : IsIntegral K E.t := Algebra.IsIntegral.isIntegral _
  have hh : 0 < p^k := NeZero.pos _
  rw [←adjoin.powerBasis_gen hi,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  simp [minpoly_gen,A.minimal E.root,hh.ne]

theorem norm [CharZero K] {L : Type u} [Field L] [Algebra K L] (J : FieldView K L)
    (hJ : J.emb.range = E.U) :
    ∃ x : Lˣ, J.subfield x.val = E.t ∧ ∃ b : Kˣ,
      Units.map (Algebra.norm K) x = b^p * A.ζ := by
  let e : L ≃ₐ[K] J.subfield.fieldRange := AlgEquiv.ofInjectiveField J.subfield
  have ht : E.t ∈ J.subfield.fieldRange := by rw [E.range J hJ];exact mem_adjoin_simple_self _ _
  let g : J.subfield.fieldRange := ⟨E.t,ht⟩
  let a := e.symm g
  have ha : J.subfield a = E.t := congrArg Subtype.val (e.apply_symm_apply g)
  have ha' : a ≠ 0 := by
    intro h
    exact E.ne (ha.symm.trans (by rw [h,_root_.map_zero]))
  have hn : Algebra.norm K a = (-1)^(p^k) * (-A.ζ.val) := by
    rw [←Algebra.norm_eq_of_algEquiv e a]
    change Algebra.norm K (e (e.symm g)) = _
    rw [e.apply_symm_apply]
    suffices hs : ∀ M : IntermediateField K (AlgebraicClosure K), M = K⟮E.t⟯ →
        ∀ h : E.t ∈ M, Algebra.norm K (⟨E.t,h⟩ : M) = (-1)^(p^k) * (-A.ζ.val) from
      hs _ (E.range J hJ) ht
    intro M hM h
    subst M
    exact E.norm_gen
  obtain ⟨ω,hω⟩ := A.minus
  have ho : ω ≠ 0 := by
    intro h
    rw [h,zero_pow (NeZero.ne p)] at hω
    exact neg_ne_zero.mpr one_ne_zero hω.symm
  let b := Units.mk0 (ω^(p^k)*ω) (mul_ne_zero (pow_ne_zero _ ho) ho)
  refine ⟨Units.mk0 a ha',ha,b,Units.ext ?_⟩
  rw [Units.val_mul,Units.val_pow_eq_pow_val]
  exact hn.trans (sign_power hω _ _)
end Apex

end BUFM.PositiveBG.ProPresentation
end

end


-- RedQLift
section

/-! # Lifting a normalizer to an automorphism of the finite base field -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

variable {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L]

theorem lift_normal [CharZero K] (J : FieldView K L) (hN : J.emb.range.Normal)
    (y : GK K) : ∃ e : L ≃ₐ[K] L, ∀ x, J.subfield (e x) = actOn y (J.subfield x) := by
  let i := J.subfield
  let f := (actOn y).toAlgHom.comp i
  have hm (x : L) : f x ∈ i.fieldRange := by
    rw [←InfiniteGalois.fixedField_fixingSubgroup i.fieldRange,IntermediateField.mem_fixedField_iff]
    intro (g : GK K) hg
    have h : g ∈ J.emb.range := J.range_eq.ge hg
    have hz := (J.mem_range _).mp (hN.conj_mem' g h y) x
    apply (actOn y).symm.injective
    change actOn (y⁻¹*g*y) (J.subfield x) = (actOn y).symm (actOn y (J.subfield x))
    rw [hz,AlgEquiv.symm_apply_apply]
  let e : L ≃ₐ[K] i.fieldRange := AlgEquiv.ofInjectiveField i
  let h : L →ₐ[K] L := e.symm.toAlgHom.comp (f.codRestrict i.fieldRange.toSubalgebra hm)
  have hs : Function.Surjective h := (LinearMap.injective_iff_surjective (f:=h.toLinearMap)).mp
    h.injective
  refine ⟨AlgEquiv.ofBijective h ⟨h.injective,hs⟩,?_⟩
  intro x
  exact congrArg Subtype.val (e.apply_symm_apply ⟨f x,hm x⟩)

def shifted (J : FieldView K L) (y : GK K) : AlgebraicClosure L ≃+* AlgebraicClosure L :=
  (J.e.symm.toRingEquiv.trans (actOn y).toRingEquiv).trans J.e.toRingEquiv

omit [FiniteDimensional K L] in
theorem shifted_extends (J : FieldView K L) {e : L ≃ₐ[K] L} {y : GK K}
    (he : ∀ x, J.subfield (e x) = actOn y (J.subfield x)) (x : L) :
    shifted J y (algebraMap L (AlgebraicClosure L) x) = algebraMap L (AlgebraicClosure L) (e x) := by
  have h := J.over (e x)
  rw [he] at h
  exact h

end BUFM.PositiveBG.ProPresentation
end

end


-- RedQIntegers
section


/-! # A lifted automorphism preserves the integral subring -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open IntegralBoundary

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)


open LocalSymbols.Comparison

section Integers
variable (B : LocalSymbols.Comparison.Over R)

theorem integral_image :
    letI := B.f.toAlgebra
    ∀ e : FractionRing B.S ≃ₐ[F₀] FractionRing B.S, ∀ x : B.S,
      ∃ y : B.S, into B.S y = e (into B.S x) := by
  letI := B.f.toAlgebra
  intro e x
  letI := B.j.toAlgebra
  have he (r : R) : e (into B.S (B.j r)) = into B.S (B.j r) := by
    rw [←B.over]
    exact e.commutes _
  let f : B.S →ₐ[R] FractionRing B.S :=
    { (e.toRingEquiv.toRingHom.comp (into B.S)) with commutes' := he }
  have hi : IsIntegral R x := B.finite.to_isIntegral x
  exact IsIntegrallyClosed.algebraMap_eq_of_integral ((hi.map f).tower_top)

theorem integral_action :
    letI := B.f.toAlgebra
    ∀ e : FractionRing B.S ≃ₐ[F₀] FractionRing B.S,
      ∃ j : B.S →+* B.S, IsLocalHom j ∧ ∀ x, e (into B.S x) = into B.S (j x) := by
  letI := B.f.toAlgebra
  intro e
  choose f hf using integral_image B e
  let j : B.S →+* B.S :=
    { toFun := f
      map_one' := into_inj (by rw [hf,map_one,map_one])
      map_zero' := into_inj (by rw [hf,map_zero,map_zero])
      map_mul' := fun x y ↦ into_inj (by rw [hf,map_mul,map_mul,map_mul,hf,hf])
      map_add' := fun x y ↦ into_inj (by rw [hf,map_add,map_add,map_add,hf,hf]) }
  have hj : Function.Surjective j := by
    intro y
    obtain ⟨x,hx⟩ := integral_image B e.symm y
    exact ⟨x,into_inj ((hf x).trans ((congrArg e hx).trans (e.apply_symm_apply _)))⟩
  exact ⟨j,FiniteDVR.is_local (RingHom.Finite.of_surjective j hj).to_isIntegral,
    fun x ↦ (hf x).symm⟩
end Integers

end BUFM.PositiveBG.ProPresentation
end

end


-- RedQShift
section

/-! # The closure embedding for the conjugated local field -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

variable {L : Type u} [Field L] [Algebra K L]

variable (J : FieldView K L) (e : L ≃ₐ[K] L) (y : GK K)
  (he : ∀ x, J.subfield (e x) = actOn y (J.subfield x))

def viewOfEquiv {A B : Type u} [Field A] [Field B] (f : A ≃+* B)
    (j : AlgebraicClosure A ≃+* AlgebraicClosure B)
    (h : ∀ x : A, j (algebraMap A _ x) = algebraMap B _ (f x)) :
    letI := f.toRingHom.toAlgebra
    FieldView A B := by
  letI := f.toRingHom.toAlgebra
  exact ⟨{ j with commutes' := h }⟩

theorem view_compat {A B : Type u} [Field A] [Field B] (f : A ≃+* B)
    (j : AlgebraicClosure A ≃+* AlgebraicClosure B)
    (h : ∀ x : A, j (algebraMap A _ x) = algebraMap B _ (f x)) (γ : GK B)
    (z : AlgebraicClosure A) :
    j (actOn (@FieldView.emb A B _ _ f.toRingHom.toAlgebra (viewOfEquiv f j h) γ) z) = actOn γ (j z) := by
  letI := f.toRingHom.toAlgebra
  exact (viewOfEquiv f j h).compat γ z

def shiftedView :
    letI := e.toRingEquiv.toRingHom.toAlgebra
    FieldView L L :=
  viewOfEquiv e.toRingEquiv (shifted J y) (shifted_extends J he)

theorem shifted_emb (γ : GK L) :
    J.emb (@FieldView.emb L L _ _ e.toRingEquiv.toRingHom.toAlgebra (shiftedView J e y he) γ) = y⁻¹ * J.emb γ * y := by
  have ht (z : AlgebraicClosure K) : shifted J y (J.e z) = J.e (actOn y z) := by
    change J.e (actOn y (J.e.symm (J.e z))) = _
    rw [AlgEquiv.symm_apply_apply]
  apply AlgEquiv.ext
  intro x
  apply (actOn y).injective
  apply J.e.injective
  change J.e (actOn y (actOn (J.emb (@FieldView.emb L L _ _ e.toRingEquiv.toRingHom.toAlgebra (shiftedView J e y he) γ)) x)) =
    J.e (actOn y ((actOn y).symm (actOn (J.emb γ) (actOn y x))))
  unfold shiftedView
  rw [AlgEquiv.apply_symm_apply,←ht,J.compat,view_compat,ht,J.compat]

theorem norm_equiv {K L : Type u} [Field K] [Field L] (e : K ≃+* L) :
    letI := e.toRingHom.toAlgebra
    ∀ x, Algebra.norm K (e x) = x := by
  letI := e.toRingHom.toAlgebra
  intro x
  let f : K ≃ₐ[K] L := { e with commutes' := fun _ ↦ rfl }
  have he : Module.finrank K L = 1 := f.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self K)
  change Algebra.norm K (algebraMap K L x) = _
  rw [Algebra.norm_algebraMap,he,pow_one]


end BUFM.PositiveBG.ProPresentation
end

end


-- RedQTransfer
section


/-! # Compatibility of the finite reciprocity symbols under field equivalences -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.ProPresentation
open scoped Classical
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

open Primes Reduction CompactSupport CompactSupport.Segment NormSymbol IntegralBoundary LocalBrauer
variable {K : Type u} [Field K] {p n : ℕ} [NeZero n] [Fact p.Prime]

open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open IntegralBoundary

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions
open AlgebraicUnits AlgebraicUnits.Chart IsLocalRing LocalSymbols LocalSymbols.Comparison
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)


open LocalSymbols.Comparison

variable {S : Type u}
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsTopologicalRing S]

def artin (d : FiniteReciprocity.{u}) (R : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R] :=
  (d R).finiteLaws.symbol.art

theorem transfer (d : FiniteReciprocity.{u}) (j : R →+* S) [IsLocalHom j]
    (f : F₀ →+* FractionRing S) (hf : f.Finite) (he : ∀ x, f (into R x) = into S (j x)) :
    letI := f.toAlgebra
    ∀ (J : FieldView F₀ (FractionRing S)) (u : (FractionRing S)ˣ) (γ : LocalGroup S),
      projection _ γ = artin d S u →
      projection _ (J.emb γ) = artin d R (Units.map (Algebra.norm F₀) u) := by
  letI := f.toAlgebra
  intro J u γ hγ
  exact (congrArg (mapAb J.emb J.continuous) hγ).trans
    (CompleteSymbol.PrimeTest.norm (d R).finiteLaws.prime (d S).finiteLaws.prime j f hf he J u)

theorem transfer_equiv (d : FiniteReciprocity.{u}) (j : R →+* S) [IsLocalHom j]
    (e : F₀ ≃+* FractionRing S) (he : ∀ x, e (into R x) = into S (j x))
    (J : letI := e.toRingHom.toAlgebra; FieldView F₀ (FractionRing S))
    (u : (FractionRing S)ˣ) (γ : LocalGroup S) (hγ : projection _ γ = artin d S u)
    (v : F₀ˣ) (hv : e v.val = u.val) :
    projection _ (@FieldView.emb F₀ (FractionRing S) _ _ e.toRingHom.toAlgebra J γ) =
      artin d R v := by
  letI := e.toRingHom.toAlgebra
  have he' : Units.map (Algebra.norm F₀) u = v := by
    apply Units.ext
    change Algebra.norm F₀ u.val = v.val
    rw [←hv,norm_equiv e]
  exact (transfer d j e.toRingHom (RingHom.Finite.of_surjective _ e.surjective) he J u γ hγ).trans
    (congrArg (artin d R) he')

end BUFM.PositiveBG.ProPresentation
end

end
