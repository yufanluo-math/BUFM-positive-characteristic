import CoreBatch18130
import CoreBatch18118
import CoreBatch00728
import CoreBatch18159
import CoreBatch16118
import CoreBatch16101
import CoreBatch16141
import CoreBatch18132
import CoreBatch16124
import CoreBatch10337
import CoreBatch10112
import CoreBatch16119
import CoreBatch16121


-- PencilTop
section


/-! The penultimate homology of the Fermat hypersurface is free. -/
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

open BUFM.Singular
open Integral Fermat Ambient
open Central Central.Join
open Finset

variable {X : Type u} [TopologicalSpace X] {J : Type u} [Fintype J] {m : ℕ} [NeZero m]

theorem closed_dual [CompactSpace X] [T2Space X] {d p q : ℕ}
    (h : LocallyEuclidean X (d+1)) {w : H X d} (hw : Supports.Fundamental w)
    (e : p+1+q=d) : Nonempty (Coh X p ≃+ H X q) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries X d) w
  obtain ⟨U,_⟩ := Germ.comparison (Germ.retract_full X)
    (Germ.duality h hw isCompact_univ) e
  let l := pullEquiv p (Homeomorph.Set.univ X)
  let r := AddEquiv.ofBijective _ (Pair.restrict_full_complement (X:=X) q)
  exact ⟨(l.trans U).trans r.symm⟩

theorem first_cohom_zero (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m)
    (h : 0 < m-3) : Subsingleton (Coh (Fibre m J) 0) := by
  haveI := Project.connected (J:=J) (by omega)
  obtain ⟨x⟩ := Milnor.inhabit hm ho hc
  have h₀ : BelowMiddle (includePoint m J) 0 :=
    ⟨⟨Milnor.inject_zero hm hc,Components.onto _ x⟩,Components.cyclic (includePoint m J x)⟩
  have e (v : H (Fibre m J) 0) : v = 0 := by
    apply (Milnor.inclusion_bij hm hc h).1
    rw [map_zero]
    exact Project.odd_vanish Even.zero _
  constructor
  intro a b
  apply kronecker_injective h₀.free
  apply AddMonoidHom.ext
  intro v
  rw [e v,map_zero,map_zero]

theorem before_top_zero (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m)
    (h : 0 < m-3) :
    Subsingleton (H (Fibre m J) ((m-3)+(m-3))) := by
  haveI : T2Space (Fibre m J) := Lines.hausdorff
  haveI : CompactSpace (Fibre m J) := ⟨Lines.compact⟩
  obtain ⟨z,hz⟩ := Milnor.fundamental hm ho hc
  obtain ⟨U⟩ := closed_dual (FermatChart.real_charts (by omega)) hz
    (show 0 + 1 + (m-3+(m-3)) = top (m-3) by unfold top; omega)
  haveI := first_cohom_zero hm ho hc h
  exact ⟨fun _ _ ↦ U.symm.injective (Subsingleton.elim _ _)⟩

theorem top_free (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m)
    {W : Type v} [Fintype W] (B : (W → ℤ) ≃+ H (Fibre m J) (m-3)) :
    LowerFree (Fibre m J) (top (m-3)) := by
  rw [show top (m-3) = (m-3+(m-3)) + 1 by unfold top; omega,LowerFree]
  by_cases he : m-3 = 0
  · rw [he,zero_add]
    rw [he] at B
    exact Module.Free.of_equiv B.toIntLinearEquiv
  haveI := before_top_zero hm ho hc (Nat.pos_of_ne_zero he)
  exact Module.Free.of_subsingleton _ _

end BUFM.PoleProof
end


end


-- PencilVolume
section



/-! Evaluation and orientation in the finite-coefficient top degree. -/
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

open BUFM.Singular
open Integral
open Finset

variable {X : Type u} [TopologicalSpace X] {n d : ℕ}
    {R : Type v} [AddCommGroup R]

theorem cyclic_evaluation (z : H X n) (h : LowerFree X n)
    (hz : Surjective (fun a : ℤ ↦ a • z)) (L : H X n →+ ℤ) (hL : L z ≠ 0) :
    Bijective (fun x : WithValues.Coh R X n ↦ WithValues.kronecker n x z) := by
  constructor
  · intro x y hxy
    apply WithValues.kronecker_injective h
    apply AddMonoidHom.ext
    intro t
    obtain ⟨a,rfl⟩ := hz t
    rw [map_zsmul,map_zsmul]
    exact congrArg (fun b ↦ a • b) hxy
  · intro b
    have hi : Injective (zmultiplesHom (H X n) z) := by
      intro k l he
      change k • z = l • z at he
      have e := congrArg L he
      simp only [map_zsmul,zsmul_eq_mul,Int.cast_id] at e
      exact mul_right_cancel₀ hL e
    let U := AddEquiv.ofBijective (zmultiplesHom (H X n) z) ⟨hi,hz⟩
    obtain ⟨x,hx⟩ := WithValues.kronecker_surjective X n
      ((zmultiplesHom R b).comp U.symm.toAddMonoidHom)
    refine ⟨x,?_⟩
    change WithValues.kronecker n x z = b
    rw [hx]
    have eu : U 1 = z := one_smul ℤ z
    change U.symm z • b = b
    rw [← eu,U.symm_apply_apply,one_smul]

def volume (z : H X n) (h : LowerFree X n)
    (hz : Surjective (fun a : ℤ ↦ a • z)) (L : H X n →+ ℤ) (hL : L z ≠ 0) :
    WithValues.Coh R X n ≃+ R :=
  AddEquiv.ofBijective ((AddMonoidHom.eval z).comp (WithValues.kronecker n))
    (cyclic_evaluation z h hz L hL)

theorem cap_primitive {W : Type v} [Nonempty W] (P : Poincare X d)
    (B : (W → ℤ) ≃+ H X d)
    (z : H X (top d)) (hz : Surjective (fun a : ℤ ↦ a • z)) :
    Surjective (fun a : ℤ ↦ a • P.fundamental) := by
  obtain ⟨k,hk⟩ := hz P.fundamental
  change k • z = P.fundamental at hk
  let w : W := Classical.arbitrary W
  obtain ⟨x,hx⟩ := P.iso.2 (B (fun _ ↦ 1))
  rw [←hk,map_zsmul,AddMonoidHom.smul_apply] at hx
  let b := B.symm (cap (degree d) z x) w
  have e := congrArg B.symm hx
  rw [map_zsmul,B.symm_apply_apply] at e
  have hb : k * b = 1 := by
    have := congrFun e w
    simpa only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id] using this
  intro y
  obtain ⟨a,ha⟩ := hz y
  refine ⟨a*b,?_⟩
  change (a*b) • P.fundamental = _
  rw [←hk,←mul_smul,mul_assoc,mul_comm b,hb,mul_one]
  exact ha


theorem covariance_all {W : Type v} (P : Poincare X d)
    (B : (W → ℤ) ≃+ H X d) (z : H X (top d))
    (hz : Surjective (fun a : ℤ ↦ a • z))
    {b : ℕ} (x y x' y' : WithValues.Coh (ZMod b) X d) (u : ZMod b)
    (he : WithValues.cupEval (degree d) P.fundamental x' y' =
      u * WithValues.cupEval (degree d) P.fundamental x y) :
    WithValues.cupEval (degree d) z x' y' = u * WithValues.cupEval (degree d) z x y := by
  cases isEmpty_or_nonempty W with
  | inl h =>
    have e (v : H X d) : v = 0 := B.symm.injective (Subsingleton.elim _ _)
    have f (c : WithValues.Coh (ZMod b) X d) : c = WithValues.red b d 0 := by
      apply WithValues.kronecker_injective P.lower
      apply AddMonoidHom.ext
      intro v
      rw [e v,map_zero,map_zero]
    rw [f x',f y',f x,f y,WithValues.cupEval_red,map_zero,AddMonoidHom.zero_apply,
      Int.cast_zero,mul_zero]
  | inr h =>
    obtain ⟨k,hk⟩ := cap_primitive P B z hz z
    rw [←hk]
    unfold WithValues.cupEval at he ⊢
    rw [map_zsmul,map_zsmul,he,zsmul_eq_mul,zsmul_eq_mul,mul_left_comm]

end BUFM.PoleProof
end


end


-- PencilTopComparison
section




/-! Top-degree comparison from covariance on the middle pairing. -/
set_option Elab.async false
set_option autoImplicit false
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


open BUFM.Singular
open BUFM.Singular.Integral
open BUFM.Singular.Integral.WithValues
variable {Y : Type u} [TopologicalSpace Y] {d : ℕ}
    {B₀ : (W → ℤ) ≃+ H Y d} {D₀ : Poincare Y d}


open BUFM.Singular.Fermat BUFM.Singular.Central
open BUFM.PositiveBG.RealCohomology.Descent.ProjectiveBetti

variable {J : Type u} [Fintype J] (O : Central.Orientation m J)
    {B₁ : (W → ℤ) ≃+ H (Fibre m J) (m-3)}


open BUFM.Singular.LocalSystem
attribute [local instance] Compass.PencilCharts.localPaths
open Compass.PencilCharts
variable {U₁ : Frame m J W}

namespace PencilCheck

open BUFM.PoleProof
open BUFM.Singular.Central.Join

omit [Fintype W] [DecidableEq W] in
theorem from_pair (T : BettiLevel β V B₀ D₀ p a)
    (hm : d+1+2=m) (hzf : LowerFree Y (Integral.top d))
    (z : H Y (Integral.top d)) (hz : Function.Surjective (fun t : ℤ ↦ t • z))
    (f : H Y (Integral.top d) →+ ℤ) (hf : f z ≠ 0) (h : T.pairing) :
    Nonempty (TopComparison T) := by
  let E := WithValues.Coh (ZMod (p^a)) Y (Integral.top d)
  let τ : E ≃+ ZMod (p^a) := volume z hzf hz f hf
  let u := fun g : GK L ↦ toZModPow a (((epsilon L p g)⁻¹)^(d+1)).val
  refine ⟨{
    E := E
    compareTop := AddEquiv.refl _
    trace := τ
    act := fun g y ↦ τ.symm (u g * τ y)
    tate := fun g y ↦ τ.apply_symm_apply _
    etaleCup := fun x y ↦ productClass (degree d) (T.comparison.symm x) (T.comparison.symm y)
    equivariant := ?_
    respectsCup := ?_
  }⟩
  · intro g x y
    let v := T.comparison.symm x
    let w := T.comparison.symm y
    have he := h g v w
    rw [show (2:ℤ)-m = -((d+1:ℕ) : ℤ) by omega,
      _root_.zpow_neg,_root_.zpow_natCast,← _root_.inv_pow] at he
    apply τ.injective
    rw [τ.apply_symm_apply]
    have ht := covariance_all D₀ B₀ z hz v w (T.action g v) (T.action g w) (u g) he
    simp only [BettiLevel.action,v,w,Equiv.apply_symm_apply] at ht
    exact ht.symm
  · intro x y
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rfl

omit [DecidableEq W] in
theorem top_iff (T : BettiLevel β V B₁ O.P p a) (hm : 2 < m) (ho : Odd m)
    (hc : Fintype.card J = m) :
    Nonempty (TopComparison T) ↔ T.pairing := by
  constructor
  · rintro ⟨u⟩
    exact u.covariance T (by omega)
  intro h
  obtain ⟨z,hz,η,hη⟩ := Milnor.oriented_degree hm ho hc
  refine from_pair T (by omega) (top_free hm ho hc B₁) z hz.generates
    (Integral.kronecker _ (Integral.pullCoh _ (Ambient.includePoint m J) η)) ?_ h
  rw [hη]
  exact Nat.cast_ne_zero.mpr (NeZero.ne m)

omit [Fintype α] in
theorem compatible_iff (T : BettiCovers β V B₁ O p) (e : J ≃ α)
    (φ : K →+* AlgebraicClosure L) (hm : 2 < m) (ho : Odd m) (hc : Fintype.card J = m) :
    compatible O T e φ ↔ BettiCovers.natural O T e φ := by
  refine ⟨compatible.natural O T e φ hm,?_⟩
  intro h a ha
  obtain ⟨hr,hp,hd⟩ := h a ha
  exact ⟨hr,(top_iff O (T a ha) hm ho hc).mpr hp,hd⟩



end PencilCheck
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end


end


-- PencilLocalTests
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

open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork
open Reduction Primes PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open Dwork.DualPair.Integral.Diagonal RealCohomology.Descent RealCohomology.Descent.ProjectiveBetti
open PadicInt
namespace Fermat
open BUFM.Singular BUFM.Singular.Integral
open BUFM.Singular.Central BUFM.Singular.Fermat
variable {K L J α : Type u} [Field K] [Field L] [NumberField L]
    {m : ℕ} [NeZero m] {p a : ℕ} [Fact p.Prime]
    {β : AlgebraicClosure L →+* ℂ} [Fintype J] [Fintype α]
    (O : Central.Orientation m J)
    {e : J ≃ α} (D : Central.Marking K m e)
    {V : Compass.Integral m D.W}
    (T : BettiCovers β V D.U.basis O p) (o : Odd (m-3+1))
    (φ : K →+* AlgebraicClosure L) {ζ : K}

def split (a : ℕ) (ha : 0 < a) (z : Frobenius L) : Prop :=
  ∀ g, Commute (((T a ha).level o).columns z.φ⁻¹)
    ((Int.castRingHom (ZMod (p^a))).mapMatrix (pull D.projective.action g))

def tests : Prop :=
  ∀ a ha, (T a ha).atReal (conjugation m J) ∧
    ∀ z : Frobenius L, z.v ∉ atPrime L p → z.v ∉ atPrime L m → fixesRoots m z.φ⁻¹ →
      ((T a ha).level o).linear z.φ⁻¹ ∧ split O D T o a ha z

theorem tests_of_compatible (hm : 2 < m) (hz : IsPrimitiveRoot ζ m)
    (hj : D.j = β.comp φ)
    (h : PencilCheck.compatible O T e φ) :
    tests O D T o := by
  intro a ha
  obtain ⟨h₁,h₂,h₃⟩ := PencilCheck.compatible.natural O T e φ hm h a ha
  have hq := (T a ha).regular_pairing o h₂
  have hl := Level.cupFunction.linear (J:=(O.P.lattice o).intersection.unitGram D.U.basis) _ hq
  rw [← hj] at h₃
  have hd := BettiLevel.diagonal_formula O (T a ha) o e D.j φ hz h₃
  exact ⟨h₁,fun z _ _ hf ↦ ⟨hl _,commute _ hd (hl _) hf⟩⟩

theorem tests_linear (E : Chebotarev L) (hh : atMostTwo L m)
    (hf : (atPrime L m).Finite) {τ : GK L} (hτ : realOn β τ)
    (h : tests O D T o) (a : ℕ) (ha : 0 < a) :
    ∀ g, ((T a ha).level o).linear g := by
  obtain ⟨hr,hs⟩ := h a ha
  exact linear_extend _ E hh hf hτ (linear_infinity _ o hr hτ)
    (fun z hp hv hg ↦ (hs z hp hv hg).1)

theorem compatible_of_tests (E : Chebotarev L) (hr : RealBase L) (hh : atMostTwo L m)
    (hf : (atPrime L m).Finite)
    (hp : ¬p ∣ m) (hm : 2 < m) (ho : Odd m) (hz : IsPrimitiveRoot ζ m)
    (hj : D.j = β.comp φ) (hQ : D.P = (O.P.lattice o).intersection)
    (hs : ∀ a ha, ∀ z : Frobenius L, z.v ∉ atPrime L p → z.v ∉ atPrime L m →
      fixesRoots m z.φ⁻¹ → split O D T o a ha z →
        let X := ((T a ha).level o).columns z.φ⁻¹
        let B := (Int.castRingHom (ZMod (p^a))).mapMatrix D.projective.Q.val
        Xᵀ * B * X = (Primes.norm z.v : ZMod (p^a))^(m-2) • B)
    (h : tests O D T o) : PencilCheck.compatible O T e φ := by
  apply (PencilCheck.compatible_iff O T e φ hm ho D.U.card).mpr
  obtain ⟨τ,hτ⟩ := real_origin β _ (hr _) rfl
  intro a ha
  have hl := tests_linear O D T o E hh hf (τ:=τ) hτ h a ha
  obtain ⟨hc,ht⟩ := h a ha
  have hd := functorial_diagonal O (T a ha) e φ o E hh hf (τ:=τ) hc hτ hl (by
    rw [←hj]
    exact fun z hu hv hg ↦ (ht z hu hv hg).2)
  refine ⟨hc,linear_pairing _ o hl ?_,hd⟩
  rw [←hj] at hd
  have hor := BettiLevel.diagonal_formula O (T a ha) o e D.j φ hz hd
  have hq : (O.P.lattice o).intersection.gram D.U.basis = D.projective.Q.val := by
    rw [←hQ]
    rfl
  intro g
  dsimp only
  rw [hq]
  refine sim_extend _ E hh hf (τ:=τ) hτ hl ?_ ?_ g
  · rw [sim,at_real_factor hτ hm.le ho,neg_smul,one_smul]
    exact at_infinity D.projective hz hp (square _ (hl _) hτ) (reverse _ hor (hl _) hτ)
  · intro z hu hv hg
    rw [sim,frob_factor z hu hm.le]
    exact hs a ha z hu hv hg (ht z hu hv hg).2


theorem full_compatible (E : Chebotarev L) (hr : RealBase L) (hh : atMostTwo L m)
    (hf : (atPrime L m).Finite)
    (hp : ¬p ∣ m) (hm : 2 < m) (ho : Odd m) (hz : IsPrimitiveRoot ζ m)
    (hj : D.j = β.comp φ) (hQ : D.P = (O.P.lattice o).intersection)
    (ht : (BettiCovers.levels T o).fullTraceZero φ (pull D.projective.action))
    (h : tests O D T o) :
    PencilCheck.compatible O T e φ ∧
      ∀ s : Equiv.Perm J, (∀ i, s (s i) = i) → ∀ a ha, BettiLevel.reversed O (T a ha) s := by
  have hn := (Fintype.card_congr e).symm.trans D.U.card
  constructor
  · refine compatible_of_tests O D T o φ E hr hh hf hp hm ho hz hj hQ ?_ h
    intro a ha z hu hv hg hs
    exact of_residue_action D.projective hz hp ho hm.le hn φ z hv hg hs (ht a ha z hu hv hg)
  obtain ⟨τ,hτ⟩ := real_origin β _ (hr _) rfl
  intro s hs a ha
  refine functorial_reversal O (T a ha) o E hh hf (h a ha).1 (τ:=τ) hτ
    (tests_linear O D T o E hh hf (τ:=τ) hτ h a ha) s hs ?_
  intro z hu hv hg
  let σ : Equiv.Perm α := (e.symm.trans s).trans e
  refine permutation_split D.projective hz hp ho hm.le hn φ z hv hg
    ((h a ha).2 z hu hv hg).2 (ht a ha z hu hv hg) σ (reverseMatrix D.U.basis s) ?_
  intro g
  change pull (projectiveAction D.U.basis D.j e) g * _ =
    _ * pull (projectiveAction D.U.basis D.j e) (g ∘ σ)
  rw [projectiveAction_apply,reverseMatrix_flip _ _ _ hs,projectiveAction_apply]
  have he : (g ∘ e) ∘ s = (g ∘ σ) ∘ e := by
    funext i
    simp only [Function.comp_apply,σ,Equiv.trans_apply,Equiv.symm_apply_apply]
  rw [he]

end Fermat
end BUFM.PoleProof
end


end


-- PencilCM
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

open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork
open Reduction Primes PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open Dwork.DualPair.Integral.Diagonal RealCohomology.Descent RealCohomology.Descent.ProjectiveBetti
open PadicInt
namespace Fermat
open BUFM.Singular BUFM.Singular.Integral
open BUFM.Singular.Central BUFM.Singular.Fermat

open BUFM.Dwork.Fermat BUFM.Dwork.Matching
variable {L N ι : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
  [Algebra L N] [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
  {β : AlgebraicClosure L →+* ℂ} {D : Numbers} {e : ι ≃ Index D.r}
  (Q : FieldView L N) {ζ : N} (hz : IsPrimitiveRoot ζ D.m)
  (O : Central.Orientation D.m (Slots (labels D e)))
  (Y : Central.Marking N D.m (Equiv.refl (Slots (labels D e))))
  {V : Compass.Integral D.m Y.W}
  (T : BettiCovers β V Y.U.basis O p)
  (o : Odd (D.m-3+1))

set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 520000

theorem odd_compatible (E : Chebotarev L) (hr : RealBase L)
    (hn : Nonreal N) (d : finrank L N = 2)
    (hp : ¬ p ∣ D.m)
    (hj : Y.j = β.comp Q.subfield.toRingHom) (hQ : Y.P = (O.P.lattice o).intersection)
    (ht : oddMapsOrigin ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz)
      Q (BettiCovers.levels T o))
    (h : tests O Y T o) : PencilCheck.compatible O T (Equiv.refl _) Q.subfield.toRingHom := by
  refine compatible_of_tests O Y T o Q.subfield.toRingHom E hr (cm_roots Q hr hn d hz)
    (bad_places L D) hp (oddDegree D) D.odd hz hj hQ ?_ h
  intro a ha z hu hv hg hs
  obtain ⟨f,he,hq,hg'⟩ := fixedAbove Q hr hn d hz z hg
  have hw := awayAbove he hv
  haveI := res_max f.v
  have H := ht.charts.lift.trace a ha f (awayAbove he hu) hw
  rw [hg'] at H
  rw [←hq]
  exact of_matching_roots Y.projective hz hp D.odd (oddDegree D).le
    (slot_count (admissible D e).injective) f.v hw hs H



end Fermat
end BUFM.PoleProof
end


end


-- PencilReal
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

open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork
open Reduction Primes PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open Dwork.DualPair.Integral.Diagonal RealCohomology.Descent RealCohomology.Descent.ProjectiveBetti
open PadicInt
namespace Fermat
open BUFM.Singular BUFM.Singular.Integral
open BUFM.Singular.Central BUFM.Singular.Fermat

open RealCohomology.IntegralPencil
open BUFM.PositiveBG.SinglePlace
variable {K : Type u} [Field K] [NumberField K]
  {m p : ℕ} [Fact m.Prime] [Fact p.Prime]
  (O : Central.Orientation m (Circles.EvenFrame.Coordinates.{u} m))
  (Y : Central.EvenMarking m K)
  {V : Compass.Integral m Y.W}
  (T : BettiCovers Y.reversal.L.j V Y.U.basis O p)
  (o : Odd (m-3+1))

set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 520000

theorem even_compatible (E : Chebotarev K) (hr : RealBase K)
    (ht : RootTrace m K) (hm : 2 < m) (ho : Odd m) (hp : ¬ p ∣ m)
    (hQ : Y.P = (O.P.lattice o).intersection)
    (ht₁ : (BettiCovers.levels T o).fullMapsOrigin (RingHom.id _)
      (Y.reversal.entire ht.choose_spec.1).a)
    (h : tests O Y T o) :
    PencilCheck.compatible O T (Central.evenLabels m) (RingHom.id (AlgebraicClosure K)) ∧
      (∀ a ha, BettiLevel.reversed O (T a ha)
        (Circles.Nodal.reverseSlots (Circles.Nodal.coordinates m))) := by
  obtain ⟨h₀,h₁⟩ := full_compatible O Y T o (RingHom.id _) E hr (atMostTwo.of_trace ht)
    (atPrime_finite K m) hp hm ho ht.choose_spec.1 rfl hQ (ht₁.charts.lift.trace hm ho) h
  exact ⟨h₀,h₁ _ Central.inverseSlots⟩



end Fermat
end BUFM.PoleProof
end


end


-- PencilWordTrace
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

open Matrix Finset Module BUFM.PositiveBG BUFM.PositiveBG.Hypersurface
open Geometric CoordinatePower Pullbacks
open BUFM.Dwork.Fermat
namespace Word
variable {I F G : Type u} [Field F] [Fintype I]
    {V : Type v} [Fintype V] [DecidableEq V] {k : Type w} [Field k] [CharZero k]
    {m q n : ℕ} {x : F} {w : G → Twist I F}
    {R : Matrix V V k} {a : G → Matrix V V k}

variable {C : Cohomology.{v} I m n x k}

theorem formula (Z : C.Mark q w R a) (H : Generates m q x w)
    (hD : C.Degree) (ht : C.lefschetz) (hn : Odd n) (l : List (Option G))
    (h : FixedWord.scheme w q m x l) :
    (Nat.card (FixedWord.locus w q m x l):k) = number R a n q l := by
  have hd : (Cohomology.letters Z H).Degree := by
    obtain ⟨v,hv⟩ := hD
    exact ⟨v,by rw [Cohomology.power_eq]; exact hv⟩
  rw [Cohomology.word_trace Z H ht l h,←hd.trace hn,(hd.system hn).formula hn]

theorem single [IsAlgClosed F] (Z : C.Mark q w R a) (H : Generates m q x w)
    (hD : C.Degree) (ht : C.lefschetz) (hn : Odd n) (hq : (q:F)=0)
    (hw : Geometric.normalized true w) (g : G) :
    (R * a g).trace = ((∑ j ∈ range (n+1),(q:ℤ)^j) - Nat.card ((w g).geometric m x q):ℤ) := by
  have h := formula Z H hD ht hn (twists true 1 g)
    (FixedWord.etale_of_frobenius hq (by exact Nat.zero_lt_one)).represents
  rw [FixedWord.locus_eq (evaluation hw g q 1),pow_one] at h
  change (Nat.card ((w g).geometric m x q) : k) = number R a n q [some g,none] at h
  simp only [number,lengthOfFrobenius,word,one_mul,zero_add,pow_one] at h
  rw [Int.cast_sub,Int.cast_sum]
  simp only [Int.cast_natCast,Int.cast_pow]
  rw [h,sub_sub_cancel]

theorem at_diagonal [IsAlgClosed F] {z : G → I → rootsOfUnity m F}
    (Z : C.Mark q (fun g ↦ Hypersurface.diagonal (z g)) R a)
    (H : Generates m q x (fun g ↦ Hypersurface.diagonal (z g)))
    (hD : C.Degree) (ht : C.lefschetz) (hn : Odd n) (hq : (q:F)=0) (hx : x = 0)
    (g : G) : (R * a g).trace =
      ((∑ j ∈ range (n+1),(q:ℤ)^j) - Nat.card (FixedLine q (z g)):ℤ) := by
  let t := Hypersurface.diagonal (z g)
  let eq := Equiv.ofBijective _ (t.bijective (m:=m) (q:=q) (x:=0))
  rw [single Z H hD ht hn hq (fun _ _ ↦ rfl) g,hx,←origin_points,←Nat.card_congr eq]

end Word
end BUFM.PoleProof
end


end


-- PencilWordActions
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

open Matrix Finset Module BUFM.PositiveBG BUFM.PositiveBG.Hypersurface
open Geometric CoordinatePower Pullbacks
namespace Word
variable {I F G : Type u} [Field F] [Fintype I]
    {V : Type v} [Fintype V] [DecidableEq V] {k : Type w} [Field k] [CharZero k]
    {m q n : ℕ} {x : F} {w : G → Twist I F}
    {R : Matrix V V k} {a : G → Matrix V V k}

variable {C : Cohomology.{v} I m n x k} (β : (V → k) ≃ₗ[k] C.H n)
    (H : Generates m q x w)

def matrix (g : maps I m x) : Matrix V V k :=
  LinearMap.toMatrix' (β.symm.toLinearMap.comp
    ((C.back n (MulOpposite.op g)).comp β.toLinearMap))

theorem matrix_spec (g : maps I m x) (y : V → k) :
    C.back n (MulOpposite.op g) (β y) = β (matrix β g *ᵥ y) := by
  rw [matrix,←Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  exact (β.apply_symm_apply _).symm

theorem matrix_mul (g h : maps I m x) :
    matrix β (g*h) = matrix β h * matrix β g := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro y
  rw [Matrix.toLin'_mul_apply]
  apply β.injective
  simp only [Matrix.toLin'_apply,←matrix_spec,MulOpposite.op_mul,map_mul,Module.End.mul_apply]

def mark : C.Mark q w (matrix β (H.generator none)) (fun g ↦ matrix β (H.generator (some g))) where
  beta := β
  frobenius _ y := matrix_spec β _ y
  symmetry _ _ y := matrix_spec β _ y

def remark (Z : C.Mark q w R a) {Y S : Matrix V V k} {b : G → Matrix V V k}
    (hu : IsUnit S) (hR : R * S = S * Y) (ha : ∀ g, a g * S = S * b g) :
    C.Mark q w Y b where
  beta := (Matrix.toLin'OfInv hu.val_inv_mul hu.mul_val_inv).trans Z.beta
  frobenius h y := by
    change C.back _ _ (Z.beta (S *ᵥ y)) = Z.beta (S *ᵥ Y *ᵥ y)
    rw [Z.frobenius,Matrix.mulVec_mulVec,hR,Matrix.mulVec_mulVec]
  symmetry g h y := by
    change C.back _ _ (Z.beta (S *ᵥ y)) = Z.beta (S *ᵥ b g *ᵥ y)
    rw [Z.symmetry,Matrix.mulVec_mulVec,ha,Matrix.mulVec_mulVec]

variable {K : Type u} [Field K] (ρ : rootsOfUnity m K ≃* rootsOfUnity m F)

def diag (ρ : rootsOfUnity m K ≃* rootsOfUnity m F) (g : I → rootsOfUnity m K) :=
  Hypersurface.diagonal (ρ ∘ g)

theorem diag_mul (h : Generates m q x (diag (I:=I) ρ)) (g z : I → rootsOfUnity m K) :
    h.generator (some (g*z)) = h.generator (some z) * h.generator (some g) := by
  apply Subtype.ext
  change twist (diag ρ (g*z)) = twist (diag ρ z) * twist (diag ρ g)
  ext <;> simp [CoordinatePower.mul_def,twist,diag,Hypersurface.diagonal,mul_comm]

theorem diag_frob (h : Generates m q x (diag (I:=I) ρ)) (d : m ∣ q-1) (hq : 0 < q)
    (g : I → rootsOfUnity m K) :
    h.generator (some g) * h.generator none = h.generator none * h.generator (some g) := by
  have e (i : I) : (ρ (g i)).val.val^q = (ρ (g i)).val.val := by
    obtain ⟨t,ht⟩ := d
    have h₁ : (ρ (g i)).val.val ^ m = 1 :=
      (mem_rootsOfUnity' m (ρ (g i)).val).mp (ρ (g i)).property
    rw [show q = m*t+1 by omega,pow_succ,pow_mul,h₁,one_pow,one_mul]
  apply Subtype.ext
  change twist (diag ρ g) * frob I F q = frob I F q * twist (diag ρ g)
  ext <;> simp [CoordinatePower.mul_def,twist,diag,Hypersurface.diagonal,frob,e]

end Word
end BUFM.PoleProof
end


end


-- PencilUnmarked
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

open Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open ProjectiveBetti
namespace Fermat
variable {J K E F : Type u} [Fintype J] {m : ℕ} [NeZero m]
    [Field K] [Field E] [Field F] [Fintype F] {ζ : K} {p a : ℕ} [Fact p.Prime]
    (Y : Lattice K J m) (hz : IsPrimitiveRoot ζ m)

open BUFM.PositiveBG.Hypersurface.Geometric CoordinatePower
variable {k : Type w} [Field k] [CharZero k] [IsAlgClosed E] (ρ : rootsOfUnity m K ≃* rootsOfUnity m E)

include hz in
theorem mark_of_rank
    (hG : IsUnit (Fintype.card (J → rootsOfUnity m K):k))
    (ho : Odd m) (hm : 2 ≤ m) (hj : Fintype.card J = m)
    (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    (C : Cohomology.{u} J m (m-2) (0:E) k) (hD : C.Degree) (ht : C.lefschetz)
    (β : (Y.W → k) ≃ₗ[k] C.H (m-2)) :
    Nonempty (C.Mark (Fintype.card F) (Word.diag ρ)
      (fermatEnd Y hG ρ (Fintype.card F)) (Fourier.act k (pull Y.action))) := by
  have hg : Generates m (Fintype.card F) (0:E) (Word.diag (I:=J) ρ) := by
    rw [←Nat.card_eq_fintype_card]
    exact ⟨residuePower_zero f,fun _ ↦ plain _ (.inl rfl)⟩
  let B := fun g ↦ Word.matrix β (hg.generator (some g))
  let X := Word.matrix β (hg.generator none)
  have hb (g h) : B (g*h) = B g * B h := by
    unfold B
    rw [Word.diag_mul ρ hg,Word.matrix_mul]
  have hc (g) : Commute X (B g) := by
    show _ * _ = _ * _
    unfold X B
    rw [← Word.matrix_mul,Word.diag_frob ρ hg d Fintype.card_pos,Word.matrix_mul]
  have ht' (g) : (X * B g).trace = (middle (Fintype.card F) (change J ρ g):k) := by
    have hn : Odd (m-2) := by rw [Nat.odd_iff] at ho ⊢; omega
    have hq : (Fintype.card F:E) = 0 := by
      rw [←map_natCast f,FiniteField.cast_card_eq_zero,map_zero]
    exact Word.at_diagonal (z:=change J ρ) (Word.mark β hg) hg hD ht hn hq rfl g
  obtain ⟨T⟩ := table Y hz
  have hq : IsUnit (Fintype.card F:k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  obtain ⟨S,hS,h₁,h₂⟩ := Fourier.complete_conjugacy T hb
    (fermatEnd_isUnit Y hz hG ρ hm hj f d ho hq)
    (fermatEnd_commutes Y hG ρ (Fintype.card F)) hc _
    (fermatEnd_trace Y hz hG ρ hm hj f d) ht'
  exact ⟨Word.remark (Word.mark β hg) hS h₁ h₂⟩

open BUFM.PositiveBG.Hypersurface

def unmarked (J : Type u) [Fintype J] (m : ℕ) (E : Type u) [Field E]
    (V : Type u) [Fintype V] (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ C : Cohomology.{u} J m (m-2) (0:E) ℚ_[p], C.Degree ∧ C.lefschetz ∧
    Nonempty ((V → ℚ_[p]) ≃ₗ[ℚ_[p]] C.H (m-2))

include hz in
theorem padic_unit (J : Type u) [Fintype J] (hp : ¬ p ∣ m) :
    IsUnit (Fintype.card (J → rootsOfUnity m K):ℤ_[p]) := by
  rw [Fintype.card_fun,(anchor_primitive hz).card_rootsOfUnity',Nat.cast_pow]
  apply IsUnit.pow
  by_contra h
  have he : (m : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := h
  rw [← PadicInt.ker_toZMod,RingHom.mem_ker,map_natCast,CharP.cast_eq_zero_iff (ZMod p) p] at he
  exact hp he

include hz in
theorem geometric_of_rank (hp : ¬ p ∣ m)
    (ho : Odd m) (hm : 2 ≤ m) (hj : Fintype.card J = m)
    (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    (h : unmarked J m E Y.W p)
    {G : Type u} (b : G → J → rootsOfUnity m K) :
    FixedWord.geometricOrigin p a m (Fintype.card F) 0 (fun g ↦ Word.diag ρ (b g))
      (fermatEnd Y (reduced_unit hz J hp a) ρ (Fintype.card F)) (fun g ↦ pull Y.action (b g)) := by
  obtain ⟨C,hD,ht,⟨β⟩⟩ := h
  let hG : IsUnit (Fintype.card (J → rootsOfUnity m K):ℚ_[p]) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  obtain ⟨Z⟩ := mark_of_rank Y hz ρ hG ho hm hj f d C hD ht β
  refine ⟨fermatEnd Y (padic_unit hz J hp) ρ (Fintype.card F),
    fermatEnd_map Y _ _ _ _ _,?_⟩
  intro _ _ _
  refine ⟨C,hD,ht,?_⟩
  change Nonempty (C.Mark (Fintype.card F) (fun g ↦ Word.diag ρ (b g))
    ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (fermatEnd Y (padic_unit hz J hp) ρ (Fintype.card F)))
    (fun g ↦ Fourier.act ℚ_[p] (pull Y.action) (b g)))
  rw [fermatEnd_map Y _ _ hG]
  exact ⟨⟨Z.beta,Z.frobenius,fun g ↦ Z.symmetry (b g)⟩⟩

end Fermat
end BUFM.PoleProof
end


end


-- PencilObserved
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

open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork
open Reduction Primes PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open Dwork.DualPair.Integral.Diagonal RealCohomology.Descent RealCohomology.Descent.ProjectiveBetti
open PadicInt
namespace Fermat
open BUFM.Singular BUFM.Singular.Integral
open BUFM.Singular.Central BUFM.Singular.Fermat
variable {K L J α : Type u} [Field K] [Field L] [NumberField L]
    {m : ℕ} [NeZero m] {p a : ℕ} [Fact p.Prime]
    {β : AlgebraicClosure L →+* ℂ} [Fintype J] [Fintype α]
    (O : Central.Orientation m J)
    {e : J ≃ α} (D : Central.Marking K m e)
    {V : Compass.Integral m D.W}
    (T : BettiCovers β V D.U.basis O p) (o : Odd (m-3+1))
    {ζ : K}
open RealCohomology.Descent.TwistedTrace
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.Based

def atSplit (z : Frobenius L) : Prop :=
  (∀ a ha, ((T a ha).level o).linear z.φ⁻¹ ∧ split O D T o a ha z) ∧
    ∀ t, ∃ b : ℤ, ∀ a ha,
    (((T a ha).level o).columns z.φ⁻¹ * Fourier.act (ZMod (p^a)) (pull D.projective.action) t).trace =
      (b:ZMod (p^a))

theorem atSplit_of_formula (hz : IsPrimitiveRoot ζ m) (hp : ¬ p ∣ m)
    (hm : 2 ≤ m) (z : Frobenius L)
    {E F : Type u} [Field E] [Field F] [IsAlgClosed E] [Finite F]
    (ρ : rootsOfUnity m K ≃* rootsOfUnity m E) (f : F →+* E)
    (d : m ∣ Nat.card F - 1)
    (h : ∀ a ha v, ((T a ha).level o).origin z.φ⁻¹ v =
      fermatEnd D.projective (reduced_unit hz α hp a) ρ (Nat.card F) *ᵥ v) :
    atSplit O D T o z := by
  letI := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at h d
  have eqn (a ha) : ((T a ha).level o).columns z.φ⁻¹ =
      fermatEnd D.projective (reduced_unit hz α hp a) ρ (Fintype.card F) :=
    Based.Recovered.columns_of_matrix (h a ha)
  constructor
  · intro a ha
    constructor
    · intro v
      rw [eqn,h]
    intro g
    rw [eqn]
    exact fermatEnd_commutes _ _ _ _ _
  intro t
  refine ⟨middle (Fintype.card F) (change α ρ t),fun a ha ↦ ?_⟩
  rw [eqn]
  exact fermatEnd_trace D.projective hz _ ρ hm ((Fintype.card_congr e).symm.trans D.U.card) f d t

def recorded : Prop :=
  ∀ z : Frobenius L, z.v ∉ atPrime L p → z.v ∉ atPrime L m → fixesRoots m z.φ⁻¹ →
    ∀ t, ∃ b : ℤ, ∀ a ha,
    (((T a ha).level o).columns z.φ⁻¹ * Fourier.act (ZMod (p^a)) (pull D.projective.action) t).trace =
      (b:ZMod (p^a))

theorem observed_tower (E : Chebotarev L) (hr : RealBase L) (hh : atMostTwo L m)
    (hf : (atPrime L m).Finite) (hp : ¬ p ∣ m) (hm : 2 < m)
    (hz : IsPrimitiveRoot ζ m) {M : ZMod m → Matrix D.W D.W ℤ} (hv : V.Acts M)
    (h : tests O D T o) (he : recorded O D T o) :
    (BettiCovers.levels T o).Tower := by
  let P := (generic_gives_all GenericSets.affine_sites).line L m
  let s := Compass.analytic β m
  let U := BettiCovers.levels T o
  obtain ⟨τ,hτ⟩ := real_origin β _ (hr _) rfl
  have hl := tests_linear O D T o E hh hf (τ:=τ) hτ h
  have ha (a) (h₀ : 0 < a) : (U a h₀).hasAddition :=
    (U a h₀).additive_of_linear P s hm hv (hl a h₀)
  obtain ⟨hop,hcov⟩ := hh.cover (τ:=τ) (β:=β) hτ
  choose! b hb using he
  let C := WithValues.cohomologyMatrix D.U.basis O.P (conjugation m J)
  let Z : Observations L (α → rootsOfUnity m K) D.W :=
    ⟨_,hop,τ,hcov,_,(atPrime_finite L p).union hf,C,b⟩
  have hZ : U.fits Z (pull D.projective.action) := by
    intro a ha
    refine ⟨fun g _ ↦ hl a ha g,((T a ha).infinity o (h a ha).1).columns_eq _ hτ,?_⟩
    intro z hq hu t
    have h₁ := fun hv ↦ hq (Or.inl hv)
    have h₂ := fun hv ↦ hq (Or.inr hv)
    exact ⟨((h a ha).2 z h₁ h₂ hu).2 t,hb z h₁ h₂ hu t a ha⟩
  have hρ := (dimensions.iff D.projective.action
    (std.symm.toRingHom.comp D.projective.j) (anchor_primitive hz)).mp D.projective.ranks
  exact ⟨hZ.transitions P s hm hv E hρ (anchor_primitive hz) hp,ha⟩

theorem assemble (E : Chebotarev L) (hr : RealBase L) (hh : atMostTwo L m)
    (hf : (atPrime L m).Finite) (hp : ¬ p ∣ m) (hm : 2 < m)
    (hz : IsPrimitiveRoot ζ m) {M : ZMod m → Matrix D.W D.W ℤ} (hv : V.Acts M)
    (h : ∀ a ha, (T a ha).atReal (conjugation m J))
    (he : ∀ z : Frobenius L, z.v ∉ atPrime L p → z.v ∉ atPrime L m → fixesRoots m z.φ⁻¹ →
      atSplit O D T o z) :
    tests O D T o ∧ (BettiCovers.levels T o).Tower := by
  have h₁ : tests O D T o := fun a ha ↦ ⟨h a ha,fun z hp hm hq ↦ (he z hp hm hq).1 a ha⟩
  exact ⟨h₁,observed_tower O D T o E hr hh hf hp hm hz hv h₁
    (fun z hp hm hq ↦ (he z hp hm hq).2)⟩

open BUFM.PositiveBG.Hypersurface Geometric
theorem rank_of_moving {F G W : Type u} [Field F] [IsAlgClosed F] [Fintype W]
    {q : ℕ} {w : G → Twist α F} {x : F} {Y : Matrix W W ℤ_[p]} {b : G → Matrix W W ℤ}
    (hm : Fintype.card α = m) (hd : (m:F) ≠ 0) (hx : x = 0)
    (h : FixedWord.geometricPullbacks p m q x w Y b) :
    unmarked α m F W p := by
  subst x
  have he : (0:F)^m ≠ 1 := by rw [zero_pow (NeZero.ne m)]; exact zero_ne_one
  obtain ⟨C,h₁,h₂,⟨Z⟩⟩ := h inferInstance hm (Charts.atlas hm (jacobian hm hd he))
  exact ⟨C,h₁,h₂,⟨Z.beta⟩⟩

theorem origin_of_rank {E F G : Type u} [Field E] [Field F] [IsAlgClosed E] [Finite F]
    (hz : IsPrimitiveRoot ζ m) (ρ : rootsOfUnity m K ≃* rootsOfUnity m E)
    (hp : ¬ p ∣ m) (ho : Odd m) (hm : 2 ≤ m)
    (f : F →+* E) (d : m ∣ Nat.card F - 1)
    (h : unmarked α m E D.W p)
    (b : G → α → rootsOfUnity m K) (w : G → Twist α E)
    (hw : ∀ g, w g = Word.diag ρ (b g))
    (X : Equiv.Perm (D.W → ZMod (p^a)))
    (hX : ∀ v, X v = fermatEnd D.projective (reduced_unit hz α hp a) ρ (Nat.card F) *ᵥ v) :
    FixedWord.geometricOrigin p a m (Nat.card F) 0 w (Based.Recovered.columns X)
      (fun g ↦ pull D.projective.action (b g)) := by
  letI := Fintype.ofFinite F
  rw [Based.Recovered.columns_of_matrix hX,funext hw,Nat.card_eq_fintype_card]
  rw [Nat.card_eq_fintype_card] at d
  exact geometric_of_rank D.projective hz ρ hp ho hm ((Fintype.card_congr e).symm.trans D.U.card) f d h b

open GoodPencil
def zeroReduction {v : Place K} (hv : v ∉ atPrime K m) {t : K} (ht : t = 0) :
    ReductionAt v t m where
  good := hv
  a := 0
  b := 1
  integral := fun h ↦ v.prop.1.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  represents := by simp [ht]
  smooth := by
    rw [zero_pow (NeZero.ne m),one_pow,zero_sub,Ideal.neg_mem_iff]
    exact fun h ↦ v.prop.1.ne_top ((Ideal.eq_top_iff_one _).mpr h)

theorem zeroReduction_value {v : Place K} [v.val.IsMaximal] (hv : v ∉ atPrime K m)
    {t : K} (ht : t = 0) : (zeroReduction hv ht).value = 0 := by
  simp [ReductionAt.value,zeroReduction]

end Fermat
end BUFM.PoleProof
end


end


-- PencilExplicitOdd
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

open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork
open Reduction Primes PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open Dwork.DualPair.Integral.Diagonal RealCohomology.Descent RealCohomology.Descent.ProjectiveBetti
open PadicInt
namespace Fermat
open BUFM.Singular BUFM.Singular.Integral
open BUFM.Singular.Central BUFM.Singular.Fermat

open BUFM.Dwork.Fermat BUFM.Dwork.Matching
variable {L N ι : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
  [Algebra L N] [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
  {β : AlgebraicClosure L →+* ℂ} {D : Numbers} {e : ι ≃ Index D.r}
  (Q : FieldView L N) {ζ : N} (hz : IsPrimitiveRoot ζ D.m)
  (O : Central.Orientation D.m (Slots (labels D e)))
  (Y : Central.Marking N D.m (Equiv.refl (Slots (labels D e))))
  {V : Compass.Integral D.m Y.W}
  (T : BettiCovers β V Y.U.basis O p)
  (o : Odd (D.m-3+1))

set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 520000


attribute [local instance] PositiveBG.CharacterPair.atResidue
open GoodPencil
def oddExplicit : Prop :=
  ∀ a ha, (T a ha).atReal (conjugation D.m (Slots (labels D e))) ∧
    ∀ (hp : ¬ p ∣ D.m) (f : Frobenius N), f.v ∉ atPrime N p → ∀ hv : f.v ∉ atPrime N D.m,
      haveI := res_max f.v
      ∀ v, ((T a ha).level o).origin (Q.emb f.φ⁻¹) v =
        fermatEnd Y.projective (reduced_unit hz _ hp a)
          (matchRoots (PositiveBG.Orientation.tag_primitive hz hv) (anchor_primitive hz)).symm
          (Primes.norm f.v) *ᵥ v

theorem odd_assemble (E : Chebotarev L) (hr : RealBase L)
    (hn : Nonreal N) (d : finrank L N = 2)
    (hp : ¬ p ∣ D.m)
    {M : ZMod D.m → Matrix Y.W Y.W ℤ} (hV : V.Acts M)
    (h : oddExplicit Q hz O Y T o) :
    tests O Y T o ∧ (BettiCovers.levels T o).Tower := by
  refine assemble O Y T o E hr (cm_roots Q hr hn d hz) (bad_places L D)
    hp (oddDegree D) hz hV (fun a ha ↦ (h a ha).1) ?_
  intro z hu hv hg
  obtain ⟨f,he,hq,hg'⟩ := fixedAbove Q hr hn d hz z hg
  have hw := awayAbove he hv
  haveI := res_max f.v
  haveI := res_finite f.v
  let ρ := matchRoots (PositiveBG.Orientation.tag_primitive hz hw) (anchor_primitive hz)
  let k := algebraMap (residueAt f.v) (AlgebraicClosure (residueAt f.v))
  refine atSplit_of_formula O Y T o hz hp (oddDegree D).le z ρ.symm k
    (PositiveBG.congruent hz f.v hw) ?_
  intro a ha
  rw [←hg']
  exact (h a ha).2 hp f (awayAbove he hu) hw

theorem odd_unmarked (hr : RealBase L) (d : finrank L N = 2)
    (c : (BettiCovers.levels T o).Tower)
    (h : oddMapsTrace ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz)
      Q (BettiCovers.levels T o) c) (f : Frobenius N)
    (hu : f.v ∉ atPrime N p) (hv : f.v ∉ atPrime N D.m) :
    haveI := res_max f.v
    unmarked (Slots (labels D e)) D.m (AlgebraicClosure (residueAt f.v)) Y.W p := by
  haveI := res_max f.v
  have hc : FieldView.Rigidity.Constants Q (FieldView.identity L) Q := by
    intro z
    exact Q.e.apply_symm_apply _
  have ht : (0:L)^D.m ≠ 1 := by rw [zero_pow (NeZero.ne _)]; exact zero_ne_one
  let r := zeroReduction hv (map_zero (algebraMap L N))
  have hx : r.geometric = 0 := by
    rw [ReductionAt.geometric,zeroReduction_value,map_zero]
  have he := h (FieldView.identity L) Q hr d hc 0 ht f hu r
  exact rank_of_moving (slot_count (admissible D e).injective)
    (Hypersurface.degree_nonzero (algebraMap (residueAt f.v) _) hv) hx he

theorem odd_geometric (hr : RealBase L) (d : finrank L N = 2) (hp : ¬p ∣ D.m)
    (h : oddExplicit Q hz O Y T o) (c : (BettiCovers.levels T o).Tower)
    (ht : oddMapsTrace ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz)
      Q (BettiCovers.levels T o) c) :
    oddMapsOrigin ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz)
      Q (BettiCovers.levels T o) := by
  intro a ha f hu hv
  haveI := res_max f.v
  haveI := res_finite f.v
  let ρ := matchRoots (PositiveBG.Orientation.tag_primitive hz hv) (anchor_primitive hz)
  let k := algebraMap (residueAt f.v) (AlgebraicClosure (residueAt f.v))
  refine origin_of_rank Y hz ρ.symm hp D.odd (oddDegree D).le k (PositiveBG.congruent hz f.v hv)
    (odd_unmarked Q hz O Y T o hr d c ht f hu hv)
    (fun g ↦ ρ ∘ g) Hypersurface.diagonal ?_ _ ((h a ha).2 hp f hu hv)
  intro g
  have e : ρ.symm ∘ (ρ ∘ g) = g := funext fun i ↦ ρ.symm_apply_apply _
  rw [Word.diag,e]

end Fermat
end BUFM.PoleProof
end


end


-- PencilRelabel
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

open Matrix Finset Module BUFM.PositiveBG BUFM.PositiveBG.Hypersurface
open Geometric CoordinatePower
namespace Relabel
variable {I : Type u} {J : Type v} {F : Type w} [Field F] [Fintype I] [Fintype J]
    {B : Type w} [CommRing B] {m n : ℕ} {x : F} (e : J ≃ I)

def pull : CoordinatePower I F →* CoordinatePower J F where
  toFun A := ⟨A.degree, e.symm ∘ A.index ∘ e, A.coeff ∘ e⟩
  map_one' := by ext <;> simp [CoordinatePower.one_def]
  map_mul' := by intro X Y; ext <;> simp [CoordinatePower.mul_def]

theorem eval (A : CoordinatePower I F) (f : F →+* B) (y : I → B) :
    (pull e A).evaluate f (y ∘ e) = A.evaluate f y ∘ e := by
  funext j
  simp [CoordinatePower.evaluate,pull]

theorem eqn (y : I → B) (b : B) :
    equation m b (y ∘ e) ↔ equation m b y := by
  simp only [equation,Function.comp_apply,Equiv.sum_comp e (fun i ↦ y i ^ m),Equiv.prod_comp e y]

theorem admiss (A : maps I m x) : admissible m x (pull e A.val) := by
  refine ⟨A.prop.1,e.symm.bijective.comp (A.prop.2.1.comp e.bijective),
    fun i ↦ A.prop.2.2.1 (e i),?_⟩
  intro B _ f y h
  have e₁ : (y ∘ e.symm) ∘ e = y := by funext i; simp
  rw [←e₁,eval,eqn]
  exact A.prop.2.2.2 f _ ((eqn e.symm y _).mpr h)

def transport : maps I m x →* maps J m x where
  toFun A := ⟨pull e A.val,admiss e A⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem equal [Algebra F B] (A : maps I m x) (j : J) (y : I → B) :
    equalizer (transport e A) j (y ∘ e) ↔ equalizer A (e j) y := by
  have q : (transport e A).val.evaluate (algebraMap F B) (y ∘ e) =
      A.val.evaluate (algebraMap F B) y ∘ e := eval e _ _ _
  simp only [equalizer,Charts.chart,Twist.form,Function.comp_apply,Equiv.sum_comp e (fun i ↦ y i ^ m),
    Equiv.prod_comp e y,q]
  refine and_congr_right fun _ ↦ exists_congr fun c ↦ ?_
  constructor
  · intro h
    funext i
    simpa using congrFun h (e.symm i)
  exact fun h ↦ congrArg (· ∘ e) h

def relabel (Z : Charts.Model I F) : Charts.Model J F where
  R := Z.R
  z := Z.z ∘ e

theorem transverse_transport (A : maps I m x) (h : transverse A) :
    transverse (transport e A) := by
  intro j
  obtain ⟨Z,hf,he,hZ⟩ := h (e j)
  refine ⟨relabel e Z,hf,he,?_⟩
  intro B _ _
  constructor
  · intro f
    exact (equal e A j (f ∘ Z.z)).mpr (hZ.1 f)
  intro y hy
  have e₁ : (y ∘ e.symm) ∘ e = y := by funext i; simp
  have h₁ : equalizer A (e j) (y ∘ e.symm) :=
    (equal e A j _).mp (e₁.symm ▸ hy)
  obtain ⟨f,hf,hu⟩ := hZ.2 _ h₁
  refine ⟨f,?_,?_⟩
  · exact (congrArg (fun g ↦ g ∘ e) hf).trans e₁
  intro g hg
  apply hu
  funext i
  simpa [relabel] using congrFun hg (e.symm i)

theorem inverse (A : maps I m x) : transport e.symm (transport e A) = A := by
  apply Subtype.ext
  change pull e.symm (pull e A.val) = A.val
  ext <;> simp [pull]

def line : Projectivization F (I → F) → Projectivization F (J → F) :=
  Projectivization.map (LinearEquiv.funCongrLeft F F e).toLinearMap
    (LinearEquiv.funCongrLeft F F e).injective

theorem line_mk (y : I → F) (hy : y ≠ 0) :
    line e (Projectivization.mk F y hy) =
      Projectivization.mk F (y ∘ e) ((LinearEquiv.funCongrLeft F F e).map_ne_zero_iff.mpr hy) :=
  Projectivization.map_mk _ _ _ _

theorem line_inverse (z : Projectivization F (I → F)) :
    line e.symm (line e z) = z := by
  induction z using Projectivization.ind with
  | h y hy =>
    rw [line_mk,line_mk]
    congr 1
    funext i
    simp

theorem fixed_forward (A : maps I m x) (z : fixedSet A) :
    ∃ r : fixedSet (transport e A), r.val = line e z.val := by
  obtain ⟨y,hy,hc,he,hh⟩ := z.prop
  have h₀ : y ∘ e ≠ 0 := (LinearEquiv.funCongrLeft F F e).map_ne_zero_iff.mpr hy
  refine ⟨⟨line e z.val,y ∘ e,h₀,(eqn e _ _).mpr hc,?_,?_⟩,rfl⟩
  · rw [←he,line_mk]
  rw [←hh,line_mk]
  congr 1
  exact eval e _ _ _

def fixedEquiv (A : maps I m x) : fixedSet A ≃ fixedSet (transport e A) :=
  Equiv.ofBijective (fun z ↦ (fixed_forward e A z).choose) (by
    constructor
    · intro a b h
      dsimp only at h
      apply Subtype.ext
      rw [←line_inverse e a.val,←line_inverse e b.val,←(fixed_forward e A a).choose_spec,
        ←(fixed_forward e A b).choose_spec,h]
    intro z
    have h : ∃ y : fixedSet A, y.val = line e.symm z.val := by
      have h₁ := fixed_forward e.symm (transport e A) z
      rw [inverse] at h₁
      exact h₁
    obtain ⟨y,hy⟩ := h
    exact ⟨y,Subtype.ext ((fixed_forward e A y).choose_spec.trans
      ((congrArg (line e) hy).trans (line_inverse e.symm z.val)))⟩)

variable {k : Type*} [Field k] (C : Cohomology.{u} J m n x k)

def transfer : Cohomology.{u} I m n x k where
  H := C.H
  back i := (C.back i).comp (transport e).op
  weak := C.weak
  duality := C.duality
  one := C.one
  unit _ := C.unit _
  cup := C.cup
  degree _ hj A y := C.degree _ hj (transport e A) y

theorem power (a : ℕ) : (transfer e C).power a = C.power a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change C.cup a ((transfer e C).power a) = C.cup a (C.power a)
    rw [ih]

theorem degree (h : C.Degree) : (transfer e C).Degree := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,by rw [power]; exact hf⟩

theorem lefschetz (h : C.lefschetz) : (transfer e C).lefschetz := by
  intro A ht
  rw [Nat.card_congr (fixedEquiv e A)]
  exact h (transport e A) (transverse_transport e A ht)

end Relabel
end BUFM.PoleProof
end


end


-- PencilExplicitEven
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

open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork
open Reduction Primes PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open Dwork.DualPair.Integral.Diagonal RealCohomology.Descent RealCohomology.Descent.ProjectiveBetti
open PadicInt
namespace Fermat
open BUFM.Singular BUFM.Singular.Integral
open BUFM.Singular.Central BUFM.Singular.Fermat

open RealCohomology.IntegralPencil
open BUFM.PositiveBG.SinglePlace
variable {K : Type u} [Field K] [NumberField K]
  {m p : ℕ} [Fact m.Prime] [Fact p.Prime]
  (O : Central.Orientation m (Circles.EvenFrame.Coordinates.{u} m))
  (Y : Central.EvenMarking m K)
  {V : Compass.Integral m Y.W}
  (T : BettiCovers Y.reversal.L.j V Y.U.basis O p)
  (o : Odd (m-3+1))

set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 520000


open GoodPencil
def evenExplicit (ht : RootTrace m K) : Prop :=
  ∀ a ha, (T a ha).atReal (conjugation m _) ∧
    ∀ (hp : ¬ p ∣ m) (z : Frobenius K), z.v ∉ atPrime K p → ∀ hv : z.v ∉ atPrime K m,
      fixesRoots m z.φ⁻¹ →
      let φ := RingHom.id (AlgebraicClosure K)
      let ρ := MulEquiv.ofBijective (redHom z φ) (red_bijective z φ ht.choose_spec.1 hv)
      ∀ v, ((T a ha).level o).origin z.φ⁻¹ v =
        fermatEnd Y.projective (reduced_unit ht.choose_spec.1 _ hp a)
          ρ (Primes.norm z.v) *ᵥ v

theorem even_assemble (E : Chebotarev K) (hr : RealBase K)
    (ht : RootTrace m K) (hm : 2 < m) (hp : ¬ p ∣ m)
    {M : ZMod m → Matrix Y.W Y.W ℤ} (hV : V.Acts M)
    (h : evenExplicit O Y T o ht) :
    tests O Y T o ∧ (BettiCovers.levels T o).Tower := by
  refine assemble O Y T o E hr (atMostTwo.of_trace ht) (atPrime_finite K m)
    hp hm ht.choose_spec.1 hV (fun a ha ↦ (h a ha).1) ?_
  intro z hu hv hg
  haveI := res_max z.v
  haveI := res_finite z.v
  letI := Ideal.Quotient.field z.v.val
  let φ := RingHom.id (AlgebraicClosure K)
  let ρ := MulEquiv.ofBijective (redHom z φ) (red_bijective z φ ht.choose_spec.1 hv)
  exact atSplit_of_formula O Y T o ht.choose_spec.1 hp hm.le z ρ (Mirror.down z)
    (norm_condition z φ ht.choose_spec.1 hv hg) (fun a ha ↦ (h a ha).2 hp z hu hv hg)

theorem even_unmarked (hr : RealBase K) (ht : RootTrace m K)
    (c : (BettiCovers.levels T o).Tower)
    (h : evenMapsTrace (C:=Y.reversal.betti) (BettiCovers.levels T o) ht.choose_spec.1 c)
    (z : Frobenius K) (hu : z.v ∉ atPrime K p) (hv : z.v ∉ atPrime K m) :
    unmarked (ULift.{u} (Fin m)) m (Mirror.geometric z) Y.W p := by
  haveI := res_max z.v
  letI := Ideal.Quotient.field z.v.val
  have hx : (0:K)^m ≠ 1 := by rw [zero_pow (NeZero.ne _)]; exact zero_ne_one
  let r := zeroReduction hv (rfl : (0:K)=0)
  have he := h (FieldView.identity K) hr 0 hx z hu r
  have hr₀ : Mirror.down z r.value = 0 := by rw [zeroReduction_value,map_zero]
  rw [hr₀] at he
  have h₀ : (0:Mirror.geometric z)^m ≠ 1 := by rw [zero_pow (NeZero.ne m)]; exact zero_ne_one
  have hs := Hypersurface.jacobian (Fintype.card_fin m) (Hypersurface.degree_nonzero (Mirror.down z) hv) h₀
  obtain ⟨C,hD,hL,⟨Z⟩⟩ := he inferInstance (Fintype.card_fin m) (Hypersurface.Charts.atlas (Fintype.card_fin m) hs)
  let e := (Equiv.ulift.{u} (α:=Fin m)).symm
  exact ⟨Relabel.transfer e C,Relabel.degree e C hD,Relabel.lefschetz e C hL,⟨Z.beta⟩⟩

theorem even_geometric (hr : RealBase K) (ht : RootTrace m K) (hm : 2 < m)
    (ho : Odd m) (hp : ¬ p ∣ m)
    (h : evenExplicit O Y T o ht) (c : (BettiCovers.levels T o).Tower)
    (hu : evenMapsTrace (C:=Y.reversal.betti) (BettiCovers.levels T o) ht.choose_spec.1 c) :
    (BettiCovers.levels T o).fullMapsOrigin (RingHom.id _) (Y.reversal.entire ht.choose_spec.1).a := by
  intro a ha z hv₁ hv₂ hf
  haveI := res_max z.v
  haveI := res_finite z.v
  letI := Ideal.Quotient.field z.v.val
  let φ := RingHom.id (AlgebraicClosure K)
  let ρ := MulEquiv.ofBijective (redHom z φ) (red_bijective z φ ht.choose_spec.1 hv₂)
  exact origin_of_rank Y ht.choose_spec.1 ρ hp ho hm.le (Mirror.down z)
    (norm_condition z φ ht.choose_spec.1 hv₂ hf)
    (even_unmarked O Y T o hr ht c hu z hv₁ hv₂)
    id (residueAction z φ) (fun _ ↦ rfl) _ ((h a ha).2 hp z hv₁ hv₂ hf)

end Fermat
end BUFM.PoleProof
end


end


-- SpBasics
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

instance arch_nontrivial : Nontrivial (realRing K) :=
  (evalAt (K:=K) ((Classical.arbitrary (InfinitePlace K)).embedding.toRatAlgHom)).domain_nontrivial

def realScalar (K : Type u) [Field K] [NumberField K] : ℝ →+* realRing K where
  toFun r := ⟨fun _ ↦ (r : ℂ),fun _ ↦ (Complex.conj_ofReal r).symm⟩
  map_zero' := Subtype.ext (funext fun _ ↦ Complex.ofReal_zero)
  map_one' := Subtype.ext (funext fun _ ↦ Complex.ofReal_one)
  map_add' x y := Subtype.ext (funext fun _ ↦ Complex.ofReal_add x y)
  map_mul' x y := Subtype.ext (funext fun _ ↦ Complex.ofReal_mul x y)

instance realNormed : NormedAlgebra ℝ (realRing K) where
  toAlgebra := (realScalar K).toAlgebra
  norm_smul_le r x := by
    change ‖r • x.val‖ ≤ ‖r‖ * ‖x.val‖
    exact norm_smul_le r x.val

theorem scalar_eval (r : ℝ) (x : realRing K) (s : Emb K) :
    (r • x).val s = (r : ℂ) * x.val s := rfl

def archCoords (K : Type u) [Field K] [NumberField K] :
    realRing K →ₗ[ℝ] (Emb K → ℂ) where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance finite_arch : FiniteDimensional ℝ (realRing K) :=
  FiniteDimensional.of_injective (archCoords K) Subtype.val_injective

instance proper_arch : ProperSpace (realRing K) :=
  FiniteDimensional.proper ℝ _

abbrev O (K : Type u) [Field K] [NumberField K] := integral K

theorem range_eq (K : Type u) [Field K] [NumberField K] :
    (O K : Set (FiniteRing K)) = Set.range (FiniteUnits.inclusion K) := by
  apply Set.Subset.antisymm (fun t ht ↦ AdditiveBox.integral_range t ht)
  rintro _ ⟨x,rfl⟩ v
  exact (integral_entry _ v).mpr (x v).property

theorem compact_int (K : Type u) [Field K] [NumberField K] :
    IsCompact (O K : Set (FiniteRing K)) := by
  haveI (v : Place K) := FiniteUnits.compact_ring v
  rw [range_eq]
  exact isCompact_range (FiniteUnits.inclusion_open K).continuous

theorem open_int (K : Type u) [Field K] [NumberField K] :
    IsOpen (O K : Set (FiniteRing K)) := by
  rw [range_eq]
  exact (FiniteUnits.inclusion_open K).isOpen_range

theorem mul_int {a b : FiniteRing K} (ha : a ∈ O K) (hb : b ∈ O K) :
    a*b ∈ O K := by
  have h : ∀ z : FiniteRing K, z ∈ O K ↔ z ∈ Set.range (FiniteUnits.inclusion K) :=
    fun z ↦ Set.ext_iff.mp (range_eq K) z
  obtain ⟨x,rfl⟩ := (h _).mp ha
  obtain ⟨y,rfl⟩ := (h _).mp hb
  exact (h _).mpr ⟨x*y,map_mul _ x y⟩

theorem mem_int (a : 𝓞 K) : adele K (algebraMap (𝓞 K) K a) ∈ O K :=
  fun v ↦ ⟨PlaceRing.incl v.val a,(diagonal_integral v a).symm⟩

theorem one_int (K : Type u) [Field K] [NumberField K] : (1 : FiniteRing K) ∈ O K := by
  simpa using mem_int (K:=K) 1

theorem finite_diagonal (K : Type u) [Field K] [NumberField K] {s : Set (AdditiveBox.Adeles K)}
    (hs : IsCompact s) : {x | AdditiveBox.diag K x ∈ s}.Finite := by
  haveI := AdditiveBox.discrete K
  let f := (AdditiveBox.diag K).rangeRestrict
  have hi : Function.Injective f := by
    intro x y h
    exact (original K).injective (congrArg (fun z ↦ z.val.1) h)
  let r := (AdditiveBox.diag K).range
  have hf : IsClosedEmbedding (r.subtype : r → AdditiveBox.Adeles K) :=
    IsClosed.isClosedEmbedding_subtypeVal (AdditiveBox.closed K)
  exact Set.Finite.preimage (f:=f) hi.injOn (hf.isCompact_preimage hs).finite_of_discrete
end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end


-- SpReturn
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

theorem compact_return {G : Type u} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {s V : Set G} (hs : IsCompact s) (hV : V ∈ 𝓝 (0:G)) :
    ∃ Q : ℕ, ∀ x : ℕ → G, (∀ i, x i ∈ s) → ∃ i j, i < j ∧ j ≤ Q ∧ x j - x i ∈ V := by
  have h (y : G) : ∃ W ∈ 𝓝 y, ∀ a ∈ W, ∀ b ∈ W, a - b ∈ V := by
    have h : (fun z : G × G ↦ z.1 - z.2) ⁻¹' V ∈ 𝓝 (y,y) :=
      (continuous_fst.sub continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hV)
    obtain ⟨U,hu,W,hw,hh⟩ := mem_nhds_prod_iff.mp h
    exact ⟨U ∩ W,inter_mem hu hw,fun a ha b hb ↦ hh (show (a,b) ∈ U ×ˢ W from ⟨ha.1,hb.2⟩)⟩
  choose W hW hd using h
  obtain ⟨t,_,ht⟩ := hs.elim_nhds_subcover W (fun y _ ↦ hW y)
  refine ⟨t.card,fun x hx ↦ ?_⟩
  have hy (i) : ∃ y ∈ t, x i ∈ W y := by simpa only [Set.mem_iUnion,exists_prop] using ht (hx i)
  choose y hyt hyw using hy
  obtain ⟨i,hi,j,hj,hij,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=Finset.range (t.card+1)) (t:=t) (by simp) (f:=y) (fun k _ ↦ hyt k)
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rcases lt_or_gt_of_ne hij with hl|hl
  · exact ⟨i,j,hl,by omega,hd _ _ (hyw j) _ (he ▸ hyw i)⟩
  exact ⟨j,i,hl,by omega,hd _ _ (hyw i) _ (he.symm ▸ hyw j)⟩

theorem positive_int_small {V : Set (FiniteRing K)} (hV : V ∈ 𝓝 (0 : FiniteRing K)) :
    ∃ q : ℕ, 0 < q ∧ (q : FiniteRing K) ∈ V := by
  obtain ⟨_,h⟩ := compact_return (compact_int K) hV
  have hi (i : ℕ) : (i : FiniteRing K) ∈ O K := by
    simpa using (O K).nsmul_mem (one_int K) i
  obtain ⟨i,j,hl,_,hv⟩ := h (fun i ↦ (i : FiniteRing K)) hi
  exact ⟨j-i,by omega,by rw [Nat.cast_sub hl.le];exact hv⟩

theorem compact_multiple {C V : Set (FiniteRing K)} (hc : IsCompact C)
    (hv : IsOpen V) (hz : 0 ∈ V) :
    ∃ q : ℕ, 0 < q ∧ ∀ z ∈ C, (q : FiniteRing K) * z ∈ V := by
  have he : ({0} : Set (FiniteRing K)) ×ˢ C ⊆
      (fun y : FiniteRing K × FiniteRing K ↦ y.1*y.2) ⁻¹' V := by
    rintro ⟨x,y⟩ ⟨hx,_⟩
    change x * y ∈ V
    rw [show x = 0 from hx,zero_mul]
    exact hz
  obtain ⟨U,W,hu,_,hu',hw,h⟩ := generalized_tube_lemma isCompact_singleton hc
    (hv.preimage (continuous_fst.mul continuous_snd)) he
  obtain ⟨q,hq,hq'⟩ := positive_int_small (hu.mem_nhds (hu' (Set.mem_singleton _)))
  exact ⟨q,hq,fun z hZ ↦ h (show ((q:FiniteRing K),z) ∈ U ×ˢ W from ⟨hq',hw hZ⟩)⟩

theorem finite_dense (K : Type u) [Field K] [NumberField K] : DenseRange (adele K) := by
  intro y
  apply mem_closure_iff.mpr
  intro V hv hy
  obtain ⟨q,hq,hm⟩ := compact_multiple (compact_int K)
    (hv.preimage (continuous_const (y:=y) |>.sub continuous_id)) (by simpa using hy)
  let a := ((q:K)⁻¹)
  obtain ⟨x,hx⟩ := mod_integers (adele K a * y)
  have he : (q:FiniteRing K) * adele K a = 1 := by
    rw [← map_natCast (adele K), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'),map_one]
  have h := hm _ hx
  change y - (q:FiniteRing K) * (adele K a * y - adele K x) ∈ V at h
  rw [mul_sub,← mul_assoc,he,one_mul,sub_sub_cancel] at h
  exact ⟨_,h,⟨(q:K)*x,by rw [map_mul,map_natCast]⟩⟩

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

end
