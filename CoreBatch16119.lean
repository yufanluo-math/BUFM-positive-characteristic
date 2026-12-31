import CoreBatch16112
import CoreBatch16116
import CoreBatch16118
import ObservedTransitions
import CoreBatch16101
import CoreBatch16114
import CoreBatch10462
import CoreBatch16105
import CoreBatch16109


-- SingleAddition
section


/-! # Descent of addition independently of all other coefficient levels -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}

theorem Sample.plus_single (Y : Sample P c B R a) (hc : generates c) :
    ∃ t : productCover Y.Y Y.Y ⟶ Y.Y,
      ∀ x y, (fibre (chosen L m)).map t (paired (Y.j x) (Y.j y)) = Y.j (x+y) := by
  let f := fibre (chosen L m)
  let F : f.obj (productCover Y.Y Y.Y) → f.obj Y.Y :=
    fun z ↦ Y.j (Y.j.symm (f.map (first Y.Y Y.Y) z) + Y.j.symm (f.map (second Y.Y Y.Y) z))
  have he (x y) : F (paired (Y.j x) (Y.j y)) = Y.j (x+y) := by
    simp only [F,f,pair_first,pair_second,Equiv.symm_apply_apply]
  have h₀ := Recovered.everywhere (permutations P Y.j) (permutations_lc Y.j)
    (Recovered.matrices W _) P.sections.proj hc
    (fun g ↦ ⟨(toZModPow a).mapMatrix (R g), fun v ↦ Y.j.injective
      ((permutations_apply Y.j _ _).trans (Y.zero g v))⟩)
    (fun i ↦ ⟨(Int.castRingHom _).mapMatrix (B i), fun v ↦ Y.j.injective
      ((permutations_apply Y.j _ _).trans (Y.circle i v))⟩)
  obtain ⟨t,ht⟩ := descend P F (by
    intro g z
    obtain ⟨x,hx⟩ := Y.j.surjective (f.map (first Y.Y Y.Y) z)
    obtain ⟨y,hy⟩ := Y.j.surjective (f.map (second Y.Y Y.Y) z)
    have hz : z = paired (Y.j x) (Y.j y) := by
      apply pair_ext
      · rw [pair_first,hx]
      rw [pair_second,hy]
    obtain ⟨A,h⟩ := h₀ g
    have hA (v) : P.identify g • Y.j v = Y.j (A *ᵥ v) :=
      (permutations_apply Y.j g v).symm.trans (congrArg Y.j (h v))
    rw [hz,paired_smul,hA,hA,he,he,hA,mulVec_add])
  exact ⟨t,fun x y ↦ (ht _).trans (he x y)⟩

theorem sum_at_zero {C : U.CoverOn} (q : Path U (initial L m))
    (t : productCover C C ⟶ C) (x y : (fibre U).obj C) :
    q.atPoint C ((fibre U).map t (paired x y)) =
      sumPoint C t (q.atPoint C x) (q.atPoint C y) := by
  letI := (U.evaluate (initial L m)).toRingHom.toAlgebra
  let z := q.atPoint _ (paired x y)
  have h₁ : push (ht:=initial L m) (first C C) z = q.atPoint C x := by
    unfold z
    rw [← q.natural, pair_first]
  have h₂ : push (ht:=initial L m) (second C C) z = q.atPoint C y := by
    unfold z
    rw [← q.natural, pair_second]
  rw [q.natural,← h₁,← h₂]
  let f := Algebra.TensorProduct.lift
    (push (ht:=initial L m) (first C C) z) (push (ht:=initial L m) (second C C) z)
    (fun _ _ ↦ Commute.all _ _)
  have h (w : C.A ⊗[U.R] C.A) : z w = f w := by
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add u v hu hv => rw [map_add,map_add,hu,hv]
    | tmul u v =>
      dsimp only [f]
      rw [Algebra.TensorProduct.lift_tmul]
      change z _ = z (u ⊗ₜ[U.R] (1:C.A)) * z ((1:C.A) ⊗ₜ[U.R] v)
      rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  let δ : C.A →ₐ[U.R] (C.A ⊗[U.R] C.A) := t
  exact points_equal fun b ↦ h (δ b)

namespace Level

theorem additive_of_linear (T : Level β V p a) (P : PointedLine L m)
    (g₀ : Compass.AnalyticAt β m) (h : 2 < m) (hv : V.Acts M)
    (hl : ∀ g, T.linear g) : T.hasAddition := by
  let Y := T.over P g₀ h
  let Z := Y.asLabelled hv
  have hZ (g) : Z.linear g := by
    change ∀ v, (T.over P g₀ h).perm g v = (T.over P g₀ h).columns g *ᵥ v
    rw [T.at_zero,T.columns_eq]
    exact hl g
  obtain ⟨t,ht⟩ := (Z.asSample hZ).plus_single ((Compass.standard P g₀ h).realize.dense P)
  refine ⟨t,fun x y ↦ ?_⟩
  let C := (Z.asSample hZ).Y
  have hz (v) : P.paths.zero.atPoint C (Z.j v) = T.zero v :=
    (P.paths.zero.atPoint C).apply_symm_apply _
  have he := sum_at_zero P.paths.zero t (Z.j x) (Z.j y)
  have hh : (fibre (chosen L m)).map t (paired (Z.j x) (Z.j y)) = Z.j (x+y) := ht x y
  rw [hh,hz,hz,hz] at he
  exact he
end Level
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end


-- RebuiltTowers
section






/-! # Recovering the tower from separate cohomological realizations -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}

/-- Reconstruction takes place on the original covers, including at the small primes.
No congruence on coefficients is imposed. -/
theorem Levels.reconstruct {T : Levels β V p}
    (E : Chebotarev L) (h : 2 < m) (hv : V.Acts M)
    (hρ : Ranks (bettiAt Cplx.{u} r) (label j) survives)
    (hz : IsPrimitiveRoot ζ n) (hp : ¬p ∣ n)
    (J : GL W ℤ) (hc : ∀ a ha, (T a ha).cupFunction J.val)
    (hf : (∀ a ha, (T a ha).hasAddition) →
      ∃ D, T.fits D r) : T.Tower := by
  let P := (generic_gives_all GenericSets.affine_sites).line L m
  let s := Compass.analytic β m
  have ha (a) (h₀ : 0 < a) : (T a h₀).hasAddition :=
    (T a h₀).additive_of_linear P s h hv ((hc a h₀).linear _)
  obtain ⟨D,e⟩ := hf ha
  exact ⟨e.transitions P s h hv E hρ hz hp,ha⟩

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

open Hypersurface

open Meridians.ComplexPoints

theorem oddAtZero.tower {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W} {T : Levels β X p}
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (hv : X.Acts O.circleMatrix) (E : Chebotarev L) (hp : ¬p ∣ D.m)
    (h : oddAtZero O Q T) : T.Tower := by
  refine Levels.reconstruct E (slot_dimension D) hv O.ranks (anchor_primitive hz) hp O.J
    (fun a ha ↦ (h.choose_spec a ha).2.1) ?_
  intro add
  obtain ⟨Z,hZ⟩ := odd_at_origin Q hr hn d O (h.separate hr hn d add)
  exact ⟨Z,hZ.1⟩

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

open Dwork.Fermat

open Meridians.ComplexPoints

theorem Reversal.tower [NumberField K] [Fact m.Prime]
    (Y : Reversal m K) (hω : IsPrimitiveRoot ω m)
    {X : Compass.Integral m Y.betti.W} {T : Levels Y.L.j X p}
    {b : ZMod m → GL Y.betti.W ℤ} (hr : RealBase K) (ht : RootTrace m K) (hm : 2 < m)
    (hv : X.Acts (fun i ↦ (b i).val)) (E : Chebotarev K) (hp : ¬p ∣ m)
    (h : T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val)
    (hJ : Y.overBase T) : T.Tower := by
  refine Levels.reconstruct E hm hv (Y.entire hω).ranks (Betti.chosen_primitive hω)
    hp Y.L.Q (fun a ha ↦ (h.choose_spec a ha).2.1) ?_
  intro add
  have hs : Fintype.card (ULift.{u} (Fin m)) = m := by simp
  obtain ⟨Z,hZ⟩ := even_at_origin hr ht Y hω (h.separate hs add) hJ
  exact ⟨Z,hZ.1⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- ScalarQuotient
section


/-! # Extending the map on a successive quotient in fixed coordinates -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module
open scoped Classical TensorProduct
open BUFM.Periods.Weil.RationalDescent Trivialization
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
namespace Columns
variable {L F : Type u} [Field L] [Field F] (i : L →+* F)
    {W V : Type u} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]


def change (q : (W → L) →ₗ[L] (V → L)) : (W → F) →ₗ[F] (V → F) :=
  ((LinearMap.toMatrix' q).map i).mulVecLin

omit [Fintype V] [DecidableEq V] in
theorem change_apply (q : (W → L) →ₗ[L] (V → L)) (x : W → L) :
    change i q (i ∘ x) = i ∘ (q x) := by
  have e : (LinearMap.toMatrix' q) *ᵥ x = q x := by
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  rw [← e]
  exact (funext (i.map_mulVec _ _)).symm

theorem image_linear (q : (W → L) →ₗ[L] (V → L)) (D : Submodule L (W → L)) :
    (over i D).map (change i q) = over i (D.map q) := by
  rw [over,over,Submodule.map_span,Submodule.map_coe,Set.image_image,Set.image_image]
  exact congrArg (Submodule.span F) (congrArg (fun f ↦ Set.image f (D : Set (W → L)))
    (funext (change_apply i q)))

theorem vanishes {D : Submodule L (W → L)} {q : (W → L) →ₗ[L] (V → L)}
    (h : ∀ x ∈ D, q x = 0) : over i D ≤ LinearMap.ker (change i q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,change_apply,h x hx]
  exact funext fun j ↦ map_zero _

theorem intertwines (D : Submodule L (W → L)) (q : (W → L) →ₗ[L] (V → L))
    (A : Matrix W W L) (B : Matrix V V L)
    (h : ∀ x ∈ D, q (A *ᵥ x) = B *ᵥ q x) :
    ∀ y ∈ over i D, change i q (A.map i *ᵥ y) = B.map i *ᵥ change i q y := by
  let a := (change i q).comp (A.map i).mulVecLin
  let b := (B.map i).mulVecLin.comp (change i q)
  have hle : over i D ≤ LinearMap.ker (a - b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    change change i q (A.map i *ᵥ (i ∘ x)) = B.map i *ᵥ change i q (i ∘ x)
    rw [← show i ∘ (A *ᵥ x) = A.map i *ᵥ (i ∘ x) from funext (i.map_mulVec A x),
      change_apply,change_apply,h x hx]
    exact funext (i.map_mulVec B _)
  exact fun _ hy ↦ sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hy))

omit [DecidableEq W] [DecidableEq V] in
theorem quotient {D N : Submodule F (W → F)} {R : Submodule F (V → F)}
    (q : (W → F) →ₗ[F] (V → F)) (h : N ≤ D) (hn : N ≤ LinearMap.ker q)
    (hr : D.map q = R) (hd : finrank F R + finrank F N = finrank F D) :
    ∃ e : (D ⧸ N.comap D.subtype) ≃ₗ[F] R,
      ∀ x : D, (e ((N.comap D.subtype).mkQ x)).val = q x.val := by
  let f := (q.comp D.subtype).codRestrict R (fun x ↦ hr ▸
    (show q x.val ∈ D.map q from ⟨x.val,x.property,rfl⟩))
  let g := (N.comap D.subtype).liftQ f (by
    intro x hx
    exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp (hn hx))))
  have hg : Function.Surjective g := by
    intro y
    have h₀ : y.val ∈ D.map q := by rw [hr]; exact y.property
    obtain ⟨x,hx,he⟩ := h₀
    exact ⟨(N.comap D.subtype).mkQ ⟨x,hx⟩,Subtype.ext he⟩
  have eq : finrank F (Stages.slice N D) = finrank F R :=
    Nat.add_right_cancel ((Stages.slice_rank h).trans hd.symm)
  exact ⟨LinearEquiv.ofBijective g ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr hg,hg⟩,
    fun x ↦ rfl⟩

end Columns
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered
end

end


-- FiltrationColumns
section


/-! # Formation of the graded pieces after an embedding of fields -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module
open scoped Classical TensorProduct
open BUFM.Periods.Weil.RationalDescent Trivialization
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
namespace Comparison
open Columns
variable {L F : Type u} [Field L] [Field F] (i : L →+* F)
    {W V : Type u} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]


variable {A H : Type u} [CommRing A] [CommGroup H]
    {a : H →* Matrix W W L} {a' : H →* Matrix W W F}
    {B : HodgeAction H V A} {g : A →+* L} {g' : A →+* F}
    (T : Comparison a B g)

theorem extend_range (j : ℤ) :
    (T.fil j).map (T.extend j) = LinearMap.range (g.mapMatrix (B.d j)).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [T.restrict j x hx]
    exact Subtype.property _
  intro y hy
  obtain ⟨z,he⟩ := (T.graded j).surjective ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := (nextPart T.fil j).mkQ_surjective z
  exact ⟨x.val,x.property,(T.restrict j x.val x.property).trans (congrArg Subtype.val he)⟩

theorem extend_action (j : ℤ) (h : H) (x : W → L) (hx : x ∈ T.fil j) :
    T.extend j (a h *ᵥ x) = g.mapMatrix (B.a h) *ᵥ T.extend j x := by
  rw [T.restrict j _ (T.stable j h x hx),T.restrict j x hx]
  exact T.natural j h x hx

theorem grade_over (j : ℤ) :
    ∃ e : (over i (T.fil j) ⧸ nextPart (fun k ↦ over i (T.fil k)) j) ≃ₗ[F]
      LinearMap.range ((i.comp g).mapMatrix (B.d j)).mulVecLin,
      ∀ x : over i (T.fil j),
        (e ((nextPart (fun k ↦ over i (T.fil k)) j).mkQ x)).val = Columns.change i (T.extend j) x.val := by
  have h := T.decreasing (show j ≤ j+1 by omega)
  have hr : LinearMap.range ((i.comp g).mapMatrix (B.d j)).mulVecLin =
      over i (LinearMap.range (g.mapMatrix (B.d j)).mulVecLin) :=
    Columns.range i (g.mapMatrix (B.d j))
  refine Columns.quotient (Columns.change i (T.extend j)) (over_mono i h)
    (vanishes i (T.extend_zero j)) ?_ ?_
  · rw [image_linear,T.extend_range,hr]
  rw [hr,dimension,dimension,dimension,← (T.graded j).finrank_eq]
  exact Stages.slice_rank h

end Comparison
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered
end

end


-- ScalarFiltration
section


/-! # Extending an equivariant comparison of associated graded spaces -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module
open scoped Classical TensorProduct
open BUFM.Periods.Weil.RationalDescent Trivialization
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
namespace Comparison
open Columns
variable {L F : Type u} [Field L] [Field F] (i : L →+* F)
    {W V : Type u} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]


variable {A H : Type u} [CommRing A] [CommGroup H]
    {a : H →* Matrix W W L} {a' : H →* Matrix W W F}
    {B : HodgeAction H V A} {g : A →+* L} {g' : A →+* F}
    (T : Comparison a B g)


def scalar (ha : ∀ h, a' h = i.mapMatrix (a h)) (T : Comparison a B g) :
    Comparison a' B (i.comp g) where
  fil j := over i (T.fil j)
  decreasing := fun _ _ h ↦ over_mono i (T.decreasing h)
  stable := by
    intro j h x hx
    rw [ha]
    have hs : (T.fil j).map (a h).mulVecLin ≤ T.fil j := by
      rintro _ ⟨y,hy,rfl⟩
      exact T.stable j h y hy
    have hc := over_mono i hs
    rw [← Columns.image] at hc
    exact hc ⟨x,hx,rfl⟩
  graded j := (T.grade_over i j).choose
  natural := by
    intro j h x hx
    rw [(T.grade_over i j).choose_spec,(T.grade_over i j).choose_spec]
    simp only [ha]
    exact Columns.intertwines i (T.fil j) (T.extend j) (a h) (g.mapMatrix (B.a h))
      (T.extend_action j h) x hx

theorem scalar_fil (ha : ∀ h, a' h = i.mapMatrix (a h)) (j : ℤ) :
    (T.scalar i ha).fil j = over i (T.fil j) := rfl

end Comparison
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered
end

end


-- TransitiveGrading
section


/-! # Two scalar extensions of the same graded comparison at zero -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.PrimitiveDescent.Native
open Matrix Module TensorProduct TensorProduct.AlgebraTensorModule
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 410000
variable {R L E V : Type u} [Field R] [Field L] [Field E] [Algebra R L]
    [Algebra L E] [Algebra R E] [IsScalarTower R L E] [AddCommGroup V] [Module R V]

theorem on_composite (f : Module.End R V) (x : E ⊗[L] (L ⊗[R] V)) :
    cancelBaseChange R L E E V (((f.baseChange L).baseChange E) x) =
      (f.baseChange E) (cancelBaseChange R L E E V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul a v =>
    rw [LinearMap.baseChange_tmul]
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,tmul_add,tmul_add,map_add,map_add,map_add,hx,hy]
    | tmul b v => rw [LinearMap.baseChange_tmul,cancelBaseChange_tmul,cancelBaseChange_tmul,LinearMap.baseChange_tmul]

variable {N W : Type u} [Field N] [Algebra N L] [Algebra N E]
    [IsScalarTower N L E] [AddCommGroup W] [Module N W]

def composite (E : Type u) [Field E] [Algebra L E] [Algebra R E] [Algebra N E]
    [IsScalarTower R L E] [IsScalarTower N L E]
    (e : (L ⊗[R] V) ≃ₗ[L] (L ⊗[N] W)) : (E ⊗[R] V) ≃ₗ[E] (E ⊗[N] W) :=
  ((cancelBaseChange R L E E V).symm.trans
    (LinearEquiv.baseChange L E _ _ e)).trans (cancelBaseChange N L E E W)

theorem composite_intertwines (e : (L ⊗[R] V) ≃ₗ[L] (L ⊗[N] W))
    (f : Module.End R V) (g : Module.End N W)
    (h : ∀ x, e (f.baseChange L x) = g.baseChange L (e x)) (x : E ⊗[R] V) :
    composite E e (f.baseChange E x) = g.baseChange E (composite E e x) := by
  obtain ⟨y,rfl⟩ := (cancelBaseChange R L E E V).surjective x
  have eq (y : E ⊗[L] (L ⊗[R] V)) :
      composite E e (cancelBaseChange R L E E V y) =
        cancelBaseChange N L E E W (e.toLinearMap.baseChange E y) := by
    rw [composite,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
    rfl
  rw [← on_composite,eq,eq,← on_composite]
  apply congrArg (cancelBaseChange N L E E W)
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul a b =>
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul,LinearEquiv.coe_coe,h]

end BUFM.PositiveBG.AtCoefficient.PrimitiveDescent.Native
end

end


-- CrystalOverLabels
section


/-! # Relabelling the prime-field crystal by the original diagonal group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open Ground Ground.Projective Ground.Projective.FermatRank.ScalarChange Native
open scoped TensorProduct
variable {N : Type u} [Field N] {ζ : N}
    {C₀ : Graded (Line N m) (symmetry s N)} {r₀ : Full C₀}
    {j₀ : N →+* ℂ}
set_option maxHeartbeats 10000000


namespace GradedCrystal
variable (G₀ : GradedCrystal p s N) (hz : IsPrimitiveRoot ζ m) (j : N →+* E)

abbrev liftRoots (s : ι → ZMod m) (hz : IsPrimitiveRoot ζ m) (j : N →+* E) :=
  Diagonal.relabel s hz (anchor_primitive (hz.map_of_injective j.injective))

def relabel : GradedCrystal p s E :=
  let f := (liftRoots s hz j).symm.toMonoidHom
  { W := G₀.W
    a := G₀.a.comp f
    φ := G₀.φ
    invertible := G₀.invertible
    commute := fun z ↦ G₀.commute (f z)
    J := G₀.J
    U := {
      a := G₀.U.a.comp f
      d := G₀.U.d
      square := G₀.U.square
      comm := fun k z ↦ G₀.U.comm k (f z) }
    comparison := {
      fil := G₀.comparison.fil
      decreasing := G₀.comparison.decreasing
      stable := fun k z ↦ G₀.comparison.stable k (f z)
      graded := G₀.comparison.graded
      natural := fun k z ↦ G₀.comparison.natural k (f z) }
    bottom := G₀.bottom
    top := G₀.top
    weak := G₀.weak }

omit [DecidableEq ι] [Algebra ℚ_[p] E] in
theorem action (z : Slots s → rootsOfUnity m N) :
    (G₀.relabel hz j).a (liftRoots s hz j z) = G₀.a z := by
  change G₀.a ((liftRoots s hz j).symm (liftRoots s hz j z)) = _
  rw [MulEquiv.symm_apply_apply]

omit [DecidableEq ι] [Algebra ℚ_[p] E] in
theorem on_hodge (z : Slots s → rootsOfUnity m N) :
    (G₀.relabel hz j).U.a (liftRoots s hz j z) = G₀.U.a z := by
  change G₀.U.a ((liftRoots s hz j).symm (liftRoots s hz j z)) = _
  rw [MulEquiv.symm_apply_apply]

def localMatch (t : PrimeField.{u} p →+* L) (r : N →+* L) (r₀ : Full C₀) : Prop :=
  letI := (atZero N m).toAlgebra
  letI := r.toAlgebra
  letI := t.toAlgebra
  ∃ u : L ⊗[PrimeField.{u} p] (G₀.J → PrimeField.{u} p) ≃ₗ[L] L ⊗[N] (N ⊗[Line N m] C₀.V),
    (∀ z x, u (((G₀.U.a z).mulVecLin).baseChange L x) = (r₀ z).baseChange L (u x)) ∧
    ∀ k x, u (((G₀.U.d k).mulVecLin).baseChange L x) =
      ((C₀.d k).baseChange N).baseChange L (u x)

end GradedCrystal
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end

end


-- LocalGrading
section


/-! # Extending the identification of the graded pieces at the Fermat fibre -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open Ground Ground.Projective Ground.Projective.FermatRank.ScalarChange Native
open scoped TensorProduct
variable {N : Type u} [Field N] {ζ : N}
    {C₀ : Graded (Line N m) (symmetry s N)} {r₀ : Full C₀}
    {j₀ : N →+* ℂ}
set_option maxHeartbeats 10000000


namespace GradedCrystal
variable (G₀ : GradedCrystal p s N) (hz : IsPrimitiveRoot ζ m)
    (r : N →+* L) (b : L →+* E) (t : PrimeField.{u} p →+* L)

omit [DecidableEq ι] in
theorem localMatch.extend (hc : ∀ x, via i x = b (t x))
    (h : G₀.localMatch t r r₀) :
    (G₀.relabel hz (b.comp r)).matchesGrading i hz (b.comp r) r₀ := by
  letI := (atZero N m).toAlgebra
  letI := r.toAlgebra
  letI := t.toAlgebra
  letI := b.toAlgebra
  letI := (b.comp r).toAlgebra
  letI := (via i).toAlgebra
  letI : IsScalarTower N L E := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  letI ht := IsScalarTower.of_algebraMap_eq (R:=PrimeField.{u} p) (S:=L) (A:=E) hc
  obtain ⟨u,hu,hk⟩ := h
  refine ⟨Native.composite E u,?_,?_⟩
  · intro z x
    change Native.composite E u ((((G₀.relabel hz (b.comp r)).U.a
      (liftRoots s hz (b.comp r) z)).mulVecLin).baseChange E x) = _
    rw [on_hodge]
    exact composite_intertwines u _ _ (hu z) x
  intro k x
  exact composite_intertwines u _ _ (hk k) x

end GradedCrystal
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end

end


-- SectionFibre
section



/-! # The two comparisons over the field of the section -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

variable {B : PlaceData p E K₀} {x : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x) D.m}

open Ground
variable {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} (hz : IsPrimitiveRoot ζ D.m) (hξ : IsPrimitiveRoot ξ₀ D.m)
    {t : K} (ht : t ^ D.m ≠ 1) (Y : Ground.Family (labels D e) N)
    (b : K →+* B.L)

namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E]
open Filtered.Conjugate
set_option maxHeartbeats 14800000
set_option synthInstance.maxHeartbeats 930000
variable {hz hξ ht Y b} {hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m}

open Ground.Projective FermatRank.ScalarChange
variable [CharZero N] {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ}


structure SectionFibre (t₀ : PrimeField.{u} p →+* L)
    (hz : IsPrimitiveRoot ζ D.m) (ht : t ^ D.m ≠ 1) (H : marked j₀ C₀ r₀)
    (b : K →+* L) where
  crystal : GradedCrystal p (labels D e) N
  matchZero : crystal.localMatch t₀ (b.comp (algebraMap N K)) r₀
  deRham : Filtered.Comparison
    ((t₀.mapMatrix.toMonoidHom.comp crystal.a).comp (symmetry (labels D e) N).subtype)
    (FermatRank.family hz C₀ (H.complex.formula hz j₀ C₀)).coordinates.B
    (b.comp (atSection (algebraMap N K) ht))

variable {H : marked j₀ C₀ r₀}

def SectionFibre.above (X : SectionFibre (via B.t) hz ht H b) :
    SharedFibre B hz ht H b := by
  let j := (B.base.toRingHom.comp b).comp (algebraMap N K)
  refine ⟨X.crystal.relabel hz j,?_,?_⟩
  · exact GradedCrystal.localMatch.extend B.embed X.crystal hz (b.comp (algebraMap N K))
      B.base.toRingHom (via B.t) (fun _ ↦ rfl) X.matchZero
  refine X.deRham.scalar B.base.toRingHom ?_
  intro z
  change (via B.embed).mapMatrix
    ((X.crystal.relabel hz j).a (GradedCrystal.liftRoots (labels D e) hz j z.val)) =
      B.base.toRingHom.mapMatrix ((via B.t).mapMatrix (X.crystal.a z.val))
  rw [GradedCrystal.action]
  rfl

theorem SectionFibre.filtration (X : SectionFibre (via B.t) hz ht H b) (k : ℤ) :
    (X.above (B:=B)).deRham.fil k =
      Filtered.Columns.over B.base.toRingHom (X.deRham.fil k) := rfl

end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end


end


-- LocalFirst
section


/-! # The rational comparison with the filtration written over the local field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open CommonFibre Weil.Splitting.CrystalInput Projected
open RationalDescent Trivialization
variable {W : Type u} [Fintype W] [DecidableEq W]
    (Z : Crystalline.RationalPeriods ℚ_[p] G)
    {B : PlaceData p E Z.F} {x₀ : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x₀) D.m}

    (u : symmetry (labels D e) E →* Matrix W W E)
    (V₁ : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
set_option maxHeartbeats 11000000

open Crystalline
set_option maxHeartbeats 16000000

variable {φ : Z.R →ₐ[ℚ_[p]] Z.R} {z : Z.Rˣ}
    (P : AtPlace Z B.L B.t B.σ φ z)
    (hφ : ∀ y, φ (Z.j y) = Z.j (B.σ y))
    (U : symmetry (labels D e) E →* Matrix W W ℚ_[p])

open Ground
namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E] {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} {hz : IsPrimitiveRoot ζ D.m} {hξ : IsPrimitiveRoot ξ₀ D.m}
    {t : K} {ht : t ^ D.m ≠ 1} {Y : Ground.Family (labels D e) N}
    {b : K →+* B.L} {hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m}
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) 
open Ground.Projective FermatRank.ScalarChange
variable [CharZero N] {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} {H : marked j₀ C₀ r₀}

def sectionFirst {L : Type u} [Field L] [Algebra ℚ_[p] L]
    (e₀ : Z.F →ₐ[ℚ_[p]] L) (σ : Z.F ≃ₐ[ℚ_[p]] Z.F)
    (P : AtPlace Z L e₀ σ φ z) (hφ : ∀ y, φ (Z.j y) = Z.j (σ y))
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) {b₀ : K →+* L}
    (X : SectionFibre (via e₀) hz ht H b₀) : Prop :=
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := e₀.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  let F := FilteredField.data P hφ
  ∃ C : CoefficientFields.PrimeComparison Z
      (F.wholeTest.comparison (degree_mul p) (degree_fixed σ))
      ((down p).toRingHom.mapMatrix X.crystal.φ) V₁
      (fun _ : PUnit.{u+1} ↦ RingHom.id L)
      (fun _ ↦ X.deRham.fil),
    ∀ a x, value C.e ((algebraMap ℚ_[p] Z.F).mapMatrix (((down p).toRingHom.mapMatrix) (X.crystal.a a.val)) *ᵥ x) =
      (U₀ a).mulVecLin.baseChange Z.R (value C.e x)


theorem sectionFirst.above
    (X : SectionFibre (via B.t) hz ht H b)
    (hc : sectionFirst Z V₁ B.t B.σ P hφ U₀ X) :
    nativeFirst Z V₁ P hφ U₀ ((X.above (B:=B)).base hs) := by
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := B.t.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  obtain ⟨C,hC⟩ := hc
  refine ⟨{ f := C.f, flags := ?_, anti := C.anti, lo := C.lo, hi := C.hi, e := C.e,
            galois := C.galois, filtered := C.filtered },?_⟩
  · intro s k
    change (X.above (B:=B)).deRham.fil k = Copies.flag B.base.toRingHom (C.f k)
    rw [SectionFibre.filtration,← Filtered.Columns.flag]
    exact congrArg (Filtered.Columns.over B.base.toRingHom) (C.flags s k)
  intro a x
  let j := (B.base.toRingHom.comp b).comp (algebraMap N K)
  have he : (X.above (B:=B)).crystal.a (baseRoots B e hz b a.val) = X.crystal.a a.val :=
    GradedCrystal.action X.crystal hz j a.val
  change value C.e ((algebraMap ℚ_[p] Z.F).mapMatrix (((down p).toRingHom.mapMatrix)
    ((X.above (B:=B)).crystal.a (baseRoots B e hz b a.val))) *ᵥ x) =
      (U₀ a).mulVecLin.baseChange Z.R (value C.e x)
  rw [he]
  exact hC a x

end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end


end


-- LocalFirstBasis
section



/-! # An invariant basis from the same rational comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open CommonFibre Weil.Splitting.CrystalInput Projected
open RationalDescent Trivialization
variable {W : Type u} [Fintype W] [DecidableEq W]
    (Z : Crystalline.RationalPeriods ℚ_[p] G)
    {B : PlaceData p E Z.F} {x₀ : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x₀) D.m}

    (u : symmetry (labels D e) E →* Matrix W W E)
    (V₁ : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
set_option maxHeartbeats 11000000

open Crystalline
set_option maxHeartbeats 16000000

variable {φ : Z.R →ₐ[ℚ_[p]] Z.R} {z : Z.Rˣ}
    (P : AtPlace Z B.L B.t B.σ φ z)
    (hφ : ∀ y, φ (Z.j y) = Z.j (B.σ y))
    (U : symmetry (labels D e) E →* Matrix W W ℚ_[p])

open Ground
namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E] {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} {hz : IsPrimitiveRoot ζ D.m} {hξ : IsPrimitiveRoot ξ₀ D.m}
    {t : K} {ht : t ^ D.m ≠ 1} {Y : Ground.Family (labels D e) N}
    {b : K →+* B.L} {hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m}
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) 
open Ground.Projective FermatRank.ScalarChange
variable [CharZero N] {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} {H : marked j₀ C₀ r₀}

omit [DecidableEq ι] [CharZero K] in
theorem sectionFirst.basis {L : Type u} [Field L] [Algebra ℚ_[p] L]
    (e₀ : Z.F →ₐ[ℚ_[p]] L) (σ : Z.F ≃ₐ[ℚ_[p]] Z.F)
    (P : AtPlace Z L e₀ σ φ z) (hφ : ∀ y, φ (Z.j y) = Z.j (σ y))
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) {b₀ : K →+* L}
    (X : SectionFibre (via e₀) hz ht H b₀)
    (hc : sectionFirst Z V₁ e₀ σ P hφ U₀ X) :
    Z.invariantBasis (fun g ↦ V₁ g) := by
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := e₀.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  obtain ⟨C,_⟩ := hc
  exact Z.of_matched_basis _ C.e C.galois

end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end


end


-- PointOverLocalField
section


/-! # Local graded comparison without any choice of an algebraic closure of the coefficient field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

open PlaceRing RealCohomology.LocalParameter

open PrimitiveDescent
set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)

open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)

variable (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open scoped TensorProduct
open Ground.Projective TateFixed.Inertial
variable (O₁ : Operators e hz) (ρ : GK K →* Matrix O₁.W O₁.W ℤ_[p])

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)


open SinglePlace.OrdinaryGrading

def pointSection (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Hc : marked j₀ C₀ r₀)
    {x : K} (ht : x ^ D.m ≠ 1) : Prop :=
  ∀ (v : atPrime K p) (a : O v.val), atField v.val x = into (O v.val) a →
    a ∈ maximalIdeal (O v.val) → IsUnit (1-a^D.m) →
    ∀ (w : RootIdeal K) (hw : Above w v.val),
      let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
      let d₀ := position w₀
      let Z := localPeriods (h₀ p) d₀
      letI : IsDomain (PlaceRing.O w₀.v) := (SinglePlace.OrdinaryGrading.integral w₀).domain
      letI : Field (localField w₀) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral w₀).domain
      letI := structureMap w₀
      let T := completionOver d₀ (h₀ p)
      let σ := constantOperator d₀ (h₀ p) (H₀.all.stable p)
      ∃ X : ReferenceLabel.SectionFibre (via T) hz ht Hc (PlaceRing.atField w₀.v),
        ReferenceLabel.sectionFirst Z
          (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix).toMonoidHom.comp (ρ.comp (decomp w).subtype))
          T σ (P₀ w₀)
          (fun y ↦ (operator_identifies d₀ (h₀ p) (H₀.all.stable p) y).symm)
          (originalAction p O₁) X

variable {R₀ H₀ h₀ P₀ ht Hc}
omit [DecidableEq ι] in
theorem pointSection.graded (h : pointSection O₁ ρ R₀ H₀ h₀ P₀ Hc ht) :
    pointGraded O₁ ρ R₀ H₀ h₀ P₀ Hc ht := by
  intro E _ _ _ v a ha hm hu w hw w₀ d₀ Z B b hs
  obtain ⟨X,hX⟩ := h v a ha hm hu w hw
  refine ⟨X.above (B:=B),?_⟩
  exact ReferenceLabel.sectionFirst.above (B:=B) Z _
    (deRhamPlace.realize d₀ R₀ H₀ h₀ E (P₀ w₀))
    (constant_compatibility d₀ R₀ H₀ h₀ E) (originalAction p O₁) X hX

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG
end

end


-- FibreSymmetries
section


/-! # Transport of a symmetry from the marked fibre into every special fibre -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}

variable {E F : Type u} [Field E] [NumberField E] [Algebra L E] [Field F] [NumberField F]
    {u₀ : FieldView L E} {t : E} {ht : t^m ≠ 1}

namespace Levels
variable {T : Levels β V p}
open BUFM.PositiveBG

open IntermediateField
variable {η η' : Between u₀ t ht}
namespace Transport


variable {A : FiniteMonodromy P.Γ W p} {s : Compass.AnalyticAt β m}

theorem marks.origin (u : marks T s h P A) (g : GK L) :
    T.atOrigin g (A.action (P.sections.zero g)) := by
  intro a ha x
  rw [← (T a ha).at_zero P s h]
  apply ((T a ha).over P s h).generic.injective
  exact (permutations_apply _ _ _).trans (u a ha _ _)

theorem origin_commutes {g : GK L} {X : Matrix W W ℤ} {Z : Matrix W W ℤ_[p]}
    (e : T.atOrigin g Z)
    (hX : ∀ a ha v, (T a ha).origin g ((Int.castRingHom _).mapMatrix X *ᵥ v) =
      (Int.castRingHom _).mapMatrix X *ᵥ (T a ha).origin g v) :
    Z * (Int.castRingHom _).mapMatrix X = (Int.castRingHom _).mapMatrix X * Z := by
  apply detect
  intro a ha v
  have ht : (toZModPow a).mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix X) =
      (Int.castRingHom _).mapMatrix X := by
    ext i j
    exact map_intCast (toZModPow a) (X i j)
  rw [truncation,map_mul,map_mul,ht,
    ← mulVec_mulVec,← mulVec_mulVec]
  exact ((e a ha _).symm.trans (hX a ha v)).trans
    (congrArg ((Int.castRingHom _).mapMatrix X *ᵥ ·) (e a ha v))

omit [NumberField E] in
theorem transported_element (η : Between u₀ t ht) (g : GK E) :
    P.pr (Paths.via P.identify (basedPath P η) g) = u₀.emb g := by
  change projection (chosen L m) (P.identify _) = _
  rw [Paths.along_path,(basedPath P η).restrict (over P η)]

omit [NumberField E] in
theorem marks.fibre_commutes (u : marks T s h P A) (hv : V.Acts M)
    {X : Matrix W W ℤ} (hx : ∀ i, M i * X = X * M i)
    (η : Between u₀ t ht) (g : GK E)
    {Z : Matrix W W ℤ_[p]} (e : T.entries η g Z)
    (hX : ∀ a ha v, (T a ha).origin (u₀.emb g) ((Int.castRingHom _).mapMatrix X *ᵥ v) =
      (Int.castRingHom _).mapMatrix X *ᵥ (T a ha).origin (u₀.emb g) v) :
    Z * (Int.castRingHom _).mapMatrix X = (Int.castRingHom _).mapMatrix X * Z := by
  let z := Paths.via P.identify (basedPath P η) g
  let x := P.sections.zero (u₀.emb g)
  let k : P.pr.ker := ⟨z*x⁻¹,by
    change P.pr (z*x⁻¹) = 1
    dsimp only [z,x]
    rw [map_mul,map_inv,transported_element,P.sections.proj,mul_inv_cancel]⟩
  have hZ : Z = A.action k.val * A.action x := by
    rw [← map_mul]
    change Z = A.action (z*x⁻¹*x)
    rw [inv_mul_cancel_right]
    exact e.unique (u.specialize η g)
  have hc := origin_commutes (u.origin (u₀.emb g)) hX
  change A.action x * _ = _ * A.action x at hc
  rw [hZ,mul_assoc,hc,← mul_assoc,u.centralizes hv k hx,mul_assoc]

end Transport
end Levels
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end


-- FibreCovariance
section


/-! # Galois transport of conjugate operators on every marked fibre -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}

variable {E F : Type u} [Field E] [NumberField E] [Algebra L E] [Field F] [NumberField F]
    {u₀ : FieldView L E} {t : E} {ht : t^m ≠ 1}

namespace Levels
variable {T : Levels β V p}
open BUFM.PositiveBG

open IntermediateField
variable {η η' : Between u₀ t ht}
namespace Transport


variable {A : FiniteMonodromy P.Γ W p} {s : Compass.AnalyticAt β m}

theorem origin_covariance {g : GK L} {X Y : Matrix W W ℤ} {Z : Matrix W W ℤ_[p]}
    (e : T.atOrigin g Z)
    (hX : ∀ a ha v, (T a ha).origin g ((Int.castRingHom _).mapMatrix X *ᵥ v) =
      (Int.castRingHom _).mapMatrix Y *ᵥ (T a ha).origin g v) :
    Z * (Int.castRingHom _).mapMatrix X = (Int.castRingHom _).mapMatrix Y * Z := by
  apply detect
  intro a ha v
  have ht (X : Matrix W W ℤ) : (toZModPow a).mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix X) =
      (Int.castRingHom _).mapMatrix X := by
    ext i j
    exact map_intCast (toZModPow a) (X i j)
  rw [truncation,map_mul,map_mul,ht,ht,
    ← mulVec_mulVec,← mulVec_mulVec]
  exact ((e a ha _).symm.trans (hX a ha v)).trans
    (congrArg ((Int.castRingHom _).mapMatrix Y *ᵥ ·) (e a ha v))

omit [NumberField E] in
theorem marks.fibre_covariance (u : marks T s h P A) (hv : V.Acts M)
    {X Y : Matrix W W ℤ} (hx : ∀ i, M i * Y = Y * M i)
    (η : Between u₀ t ht) (g : GK E)
    {Z : Matrix W W ℤ_[p]} (e : T.entries η g Z)
    (hX : ∀ a ha v, (T a ha).origin (u₀.emb g) ((Int.castRingHom _).mapMatrix X *ᵥ v) =
      (Int.castRingHom _).mapMatrix Y *ᵥ (T a ha).origin (u₀.emb g) v) :
    Z * (Int.castRingHom _).mapMatrix X = (Int.castRingHom _).mapMatrix Y * Z := by
  let z := Paths.via P.identify (basedPath P η) g
  let x := P.sections.zero (u₀.emb g)
  let k : P.pr.ker := ⟨z*x⁻¹,by
    change P.pr (z*x⁻¹) = 1
    dsimp only [z,x]
    rw [map_mul,map_inv,transported_element,P.sections.proj,mul_inv_cancel]⟩
  have hZ : Z = A.action k.val * A.action x := by
    rw [← map_mul]
    change Z = A.action (z*x⁻¹*x)
    rw [inv_mul_cancel_right]
    exact e.unique (u.specialize η g)
  have hc := origin_covariance (u.origin (u₀.emb g)) hX
  change A.action x * _ = _ * A.action x at hc
  rw [hZ,mul_assoc,hc,← mul_assoc,u.centralizes hv k hx,mul_assoc]

end Transport
end Levels
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end


-- HodgeExtension
section


/-! # Moving the Hodge–Tate comparison above one embedding of the coefficient field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

open PlaceRing RealCohomology.LocalParameter

open PrimitiveDescent
set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)

open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)

variable (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open scoped TensorProduct
open Ground.Projective TateFixed.Inertial

variable {O₁ : Operators e hz} {ρ ρ' : GK K →* Matrix O₁.W O₁.W ℤ_[p]}
    {S : GL O₁.W ℤ_[p]}




def framedHodge (O₁ : Operators e hz) (ρ : GK K →* Matrix O₁.W O₁.W ℤ_[p])
    (D₀ : Ground.Projective.Relative (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)
    (C : Cp.{u} p) (s : AlgebraicClosure K →+* TateFixed.A p) (f : K →+* C.C) : Prop :=
  letI := (atSection (algebraMap N K) ht).toAlgebra
  letI := f.toAlgebra
  let V := K ⊗[Line N D.m] D₀.C.V
  ∃ U : (C.C ⊗[K] V) ≃ₗ[C.C] (O₁.W → C.C),
    (∀ (z : symmetry (labels D e) N) (v : V),
      (Int.castRingHom C.C).mapMatrix (O₁.a z.val) *ᵥ U (1 ⊗ₜ[K] v) =
        U (1 ⊗ₜ[K] (D₀.C.ρ z).baseChange K v)) ∧
    ∀ (a : stabilizer s) (j : ℤ) (v : V),
      let y := (D₀.C.d j).baseChange K v
      ((emb C).comp (algebraMap ℚ_[p] (TateFixed.A p))).mapMatrix
        ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (ρ (atEmbedding s a))) *ᵥ
        (TateFixed.operation C a.val ∘ U (1 ⊗ₜ[K] y)) =
          Inertial.factor C a.val (-j) • U (1 ⊗ₜ[K] y)



def centralSymmetry (O₁ : Operators e hz) (ρ : GK K →* Matrix O₁.W O₁.W ℤ_[p]) : Prop :=
  ∀ g, ∀ a : symmetry (labels D e) N, ρ g * (Int.castRingHom ℤ_[p]).mapMatrix (O₁.a a.val) =
      (Int.castRingHom ℤ_[p]).mapMatrix (O₁.a a.val) * ρ g

omit [NumberField N] [DecidableEq ι] in
theorem pointHodge.aligned {D₀ : Ground.Projective.Relative (labels D e) N}
    {C : Cp.{u} p} {s τ : AlgebraicClosure K →+* TateFixed.A p}
    (h₁ : centralSymmetry O₁ ρ)
    (he : ∀ x : K, s (algebraMap K _ x) = τ (algebraMap K _ x))
    (h : pointHodge O₁ ρ D₀ ht C s) : pointHodge O₁ ρ D₀ ht C τ := by
  let f := (ULift.ringEquiv : ULift.{u} (TateFixed.A p) ≃+* _).symm.toRingHom
  obtain ⟨γ₀,hγ⟩ := PlaceRing.DirectArtin.Tower.compare (K:=K) (f.comp s) (f.comp τ)
    (RingHom.id _) (fun x ↦ congrArg f (he x))
  let γ : GK K := γ₀
  have hi (x) : s x = τ (actOn γ x) := f.injective (hγ x)
  let S := ρ.toHomUnits γ
  have hS : ∀ a : symmetry (labels D e) N, S.val * (Int.castRingHom ℤ_[p]).mapMatrix (O₁.a a.val) =
      (Int.castRingHom ℤ_[p]).mapMatrix (O₁.a a.val) * S.val := h₁ γ
  have hi₀ : valuesOnK C s = valuesOnK C τ := RingHom.ext (fun x ↦ congrArg (emb C) (he x))
  change framedHodge O₁ ρ D₀ ht C s (valuesOnK C s) at h
  rw [hi₀] at h
  unfold framedHodge at h
  letI := (atSection (algebraMap N K) ht).toAlgebra
  letI := (valuesOnK C τ).toAlgebra
  let f := algebraMap ℤ_[p] ℚ_[p]
  let i := rationalOnCp C
  let B := f.mapMatrix S.val
  let Z := GeneralLinearGroup.map (i.comp f) S
  obtain ⟨U,hU,hg⟩ := h
  refine ⟨U.trans (GeneralLinearGroup.toLin Z).toLinearEquiv,?_,?_⟩
  · intro a v
    change (Int.castRingHom C.C).mapMatrix (O₁.a a.val) *ᵥ ((i.comp f).mapMatrix S.val *ᵥ U (1 ⊗ₜ[K] v)) =
      (i.comp f).mapMatrix S.val *ᵥ U _
    rw [mulVec_mulVec,← symmetry_rational _ hS,← mulVec_mulVec]
    exact congrArg ((i.comp f).mapMatrix S.val *ᵥ ·) (hU a v)
  intro a j v
  let y := (D₀.C.d j).baseChange K v
  let d : stabilizer s := ⟨a.val,fun x ↦ by
    change a.val (s (algebraMap K _ x)) = s (algebraMap K _ x)
    rw [he x]
    exact a.property x⟩
  let g := atEmbedding s d
  have htau : γ * g = atEmbedding τ a * γ := by
    apply AlgEquiv.ext
    intro x
    apply τ.injective
    change τ (actOn γ (actOn g x)) = τ (actOn (atEmbedding τ a) (actOn γ x))
    rw [← hi]
    change s (actOn (atEmbedding s d) x) = _
    rw [← embedding_apply,← embedding_apply,hi]
  have hρ : S.val * ρ g = ρ (atEmbedding τ a) * S.val := by
    change ρ γ * ρ g = ρ (atEmbedding τ a) * ρ γ
    rw [← map_mul,← map_mul,htau]
  let z := U (1 ⊗ₜ[K] y)
  have hB : B * f.mapMatrix (ρ g) = f.mapMatrix (ρ (atEmbedding τ a)) * B :=
    (map_mul f.mapMatrix _ _).symm.trans ((congrArg f.mapMatrix (hρ)).trans (map_mul f.mapMatrix _ _))
  have e : i.mapMatrix (f.mapMatrix (ρ g)) *ᵥ (TateFixed.operation C a.val ∘ z) =
      Inertial.factor C a.val (-j) • z := hg d j v
  change i.mapMatrix (f.mapMatrix (ρ (atEmbedding τ a))) *ᵥ
      (TateFixed.operation C a.val ∘ (i.mapMatrix B *ᵥ z)) =
      Inertial.factor C a.val (-j) • (i.mapMatrix B *ᵥ z)
  rw [operate_rational,mulVec_mulVec,← map_mul,← hB,map_mul,← mulVec_mulVec,e,mulVec_smul]

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG
end

end
