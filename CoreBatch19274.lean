import PencilPoleExterior
import CoreBatch16132
import CoreBatch18200
import PencilFilteredFlag
import PencilWittEigen
import PencilWittFiltered
import PencilSpectrumFiltration
import PencilSpectrumApply
import CoreBatch19250
import CoreBatch18159


-- PencilPoleStable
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
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [Fact p.Prime] {U : Base K m}
    {P : PointedLine K m}

open Meridians Meridians.ComplexPoints PadicInt PlaceRing
open BUFM.PositiveBG.Based CharacterPair
open IntegralLine.SeparateLevels IntegralLine.SeparateLevels.Levels
open IntegralLine.SeparateLevels.Levels.Transport
variable {β : AlgebraicClosure K →+* ℂ} {s : Compass.AnalyticAt β m}
    {hm : 2 < m} {W L : Type u} [Fintype W] [DecidableEq W] [Field L] [NumberField L] [Algebra K L]
    {V : Compass.Integral m W} {T : Levels β V p} {A : FiniteMonodromy P.Γ W p}
    {v : Place L} {t : L}
set_option maxHeartbeats 3200000

open Matrix RealCohomology RealCohomology.IntegralPencil Descent.ProjectiveBetti
open BUFM.Dwork.DualPair.Integral.Diagonal SinglePlace Mirror Control.Adeles.Pieces
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 560000

theorem covariance (e : marks T s hm P A)
    {M : ZMod m → Matrix W W ℤ} (hv : V.Acts M) (g : P.Γ)
    {X Y : Matrix W W ℤ} (hx : ∀ i, M i * Y = Y * M i)
    (hX : ∀ a ha v, (T a ha).origin (P.pr g) ((Int.castRingHom _).mapMatrix X *ᵥ v) =
      (Int.castRingHom _).mapMatrix Y *ᵥ (T a ha).origin (P.pr g) v) :
    A.action g * (Int.castRingHom _).mapMatrix X =
      (Int.castRingHom _).mapMatrix Y * A.action g := by
  let x := P.sections.zero (P.pr g)
  let k : P.pr.ker := ⟨g*x⁻¹,by
    change P.pr (g*x⁻¹) = 1
    rw [map_mul,map_inv,P.sections.proj,mul_inv_cancel]⟩
  have hZ : A.action g = A.action k.val * A.action x := by
    rw [← map_mul]
    change _ = A.action (g*x⁻¹*x)
    rw [inv_mul_cancel_right]
  have hc := origin_covariance (e.origin (P.pr g)) hX
  change A.action x * _ = _ * A.action x at hc
  rw [hZ,mul_assoc,hc,← mul_assoc,e.centralizes hv k hx,mul_assoc]

theorem stable [Fact m.Prime] (Y : IntegralPencil.Reversal m K)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    {X : Compass.Integral m Y.betti.W} {T : Levels Y.L.j X p}
    {b : ZMod m → GL Y.betti.W ℤ} (ht : RootTrace m K)
    (hv : X.Acts (fun i ↦ (b i).val))
    (h : T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val)
    (hJ : Y.overBase T) (u : (Circles.onBetti Y.betti b).Geometric)
    {s : Compass.AnalyticAt Y.L.j m} {A : FiniteMonodromy P.Γ Y.betti.W p}
    (e : marks T s hm P A) {F : Type u} [Field F] (f : ℤ_[p] →+* F)
    {a : Fˣ} (ha : IsPrimitiveRoot a m) {n : ℕ} (dim : n + 2 < m) (g : P.Γ) :
    Commute ((Y.betti.stalk F).projector hω a n) (f.mapMatrix (A.action g)) := by
  apply Commute.symm
  refine Betti.commute_projector (C:=Y.betti) f hω ha dim ht (P.pr g) ?_ ?_
  · refine covariance e hv g (fun i ↦ u.reversal i) ?_
    intro l hl v
    exact (T l hl).covariance (z:=⟨()⟩) (w:=⟨()⟩) (hJ l hl) (fun i ↦ i.elim) v
  intro d r H
  refine covariance e hv g (fun i ↦ u.natural i r) ?_
  intro l hl v
  exact (T l hl).covariance (z:=d.val ∘ Equiv.ulift) (w:=r.val ∘ Equiv.ulift)
    (h.choose_spec l hl).2.2.1 (fun i ↦ H i.down) v

end Pole
end BUFM.PoleProof
end


end


-- PencilPoleSpecialized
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
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [Fact p.Prime] {U : Base K m}
    {P : PointedLine K m}

open Meridians Meridians.ComplexPoints PadicInt PlaceRing
open BUFM.PositiveBG.Based CharacterPair
open IntegralLine.SeparateLevels IntegralLine.SeparateLevels.Levels
open IntegralLine.SeparateLevels.Levels.Transport
variable {β : AlgebraicClosure K →+* ℂ} {s : Compass.AnalyticAt β m}
    {hm : 2 < m} {W L : Type u} [Fintype W] [DecidableEq W] [Field L] [NumberField L] [Algebra K L]
    {V : Compass.Integral m W} {T : Levels β V p} {A : FiniteMonodromy P.Γ W p}
    {v : Place L} {t : L}
set_option maxHeartbeats 3200000

open Matrix RealCohomology RealCohomology.IntegralPencil Descent.ProjectiveBetti
open BUFM.Dwork.DualPair.Integral.Diagonal SinglePlace Mirror Control.Adeles.Pieces
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 560000
open BUFM.Dwork.Correction Coefficient Completions
open IntegralPencil.PrimeAction RealCohomology.Sheaf

theorem specialized (e : marks T s hm P A) (c : T.Tower)
    (B C : GL W ℤ) (hb : B.val^m = 1) (hr : V.Rotates B.val)
    (hc : ∀ v, V.turn 0 v = C.val *ᵥ v)
    {R : Curves.Valuation.{u} p} (κ : ℤ_[p] →+* R.D)
    (J : Matrix W W (world R)) (n : ℕ)
    (hj : ∀ g : P.Γ, Commute J (((toWorld R).comp κ).mapMatrix (A.action g)))
    (hreg : ∀ a : ℕ, 0 < a →
      Summand.regular J (((Int.castRingHom (world R)).mapMatrix ((C⁻¹).val * B.val))^a) n)
    (Y : FieldView K L) (ht : t^m ≠ 1) :
    pointPole (c.stalk (Between.chosenPath Y t ht)) m t κ J n := by
  intro v _ hv hp _ hx
  obtain ⟨w,hw,d,hd,g,u,hg⟩ := at_stalk e c Y ht hv hp hx
  refine ⟨w,hw,g,?_⟩
  let f := (toWorld R).comp κ
  have hu : IsUnit (f.mapMatrix (A.action u)) :=
    ((Group.isUnit u).map A.action).map f.mapMatrix
  refine transfer (hreg (m*d) (Nat.mul_pos (NeZero.pos _) hd)) (hj u) hu ?_
  have eq := congrArg f.mapMatrix hg
  have hf (Z : Matrix W W ℤ) :
      f.mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix Z) =
      (Int.castRingHom (world R)).mapMatrix Z := Matrix.ext fun i j ↦ map_intCast f (Z i j)
  rw [map_mul,map_mul,map_pow,orbit e B C hb hr hc,hf,map_pow] at eq
  rw [pointFull,pow_zero,one_smul,pow_mul]
  exact eq
end Pole
end BUFM.PoleProof
end


end


-- PencilPolePeriods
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
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [Fact p.Prime] {U : Base K m}
    {P : PointedLine K m}

open Meridians Meridians.ComplexPoints PadicInt PlaceRing
open BUFM.PositiveBG.Based CharacterPair
open IntegralLine.SeparateLevels IntegralLine.SeparateLevels.Levels
open IntegralLine.SeparateLevels.Levels.Transport
variable {β : AlgebraicClosure K →+* ℂ} {s : Compass.AnalyticAt β m}
    {hm : 2 < m} {W L : Type u} [Fintype W] [DecidableEq W] [Field L] [NumberField L] [Algebra K L]
    {V : Compass.Integral m W} {T : Levels β V p} {A : FiniteMonodromy P.Γ W p}
    {v : Place L} {t : L}
set_option maxHeartbeats 3200000

open Matrix RealCohomology RealCohomology.IntegralPencil Descent.ProjectiveBetti
open BUFM.Dwork.DualPair.Integral.Diagonal SinglePlace Mirror Control.Adeles.Pieces
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 560000
open BUFM.Dwork.Correction Coefficient Completions
open IntegralPencil.PrimeAction RealCohomology.Sheaf

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD RealCohomology.Descent
open IntegralPencil.Circles
variable [Fact m.Prime] {ω : AlgebraicClosure K} {n : ℕ}

theorem point_at_pole (Y : IntegralPencil.Reversal m K) (U : EvenFrame.Frame Y)
    (hω : IsPrimitiveRoot ω m) (hr : RealBase K) (ht : RootTrace m K) (hm : 2 < m)
    (ho : Odd m) (he : Even n) (dim : n+2 < m)
    (ha : EvenFrame.acts U) (hnod : FermatDisc (Y.ranked hω) U.matrix)
    (E : Chebotarev K) (hp : ¬p ∣ m)
    {T : Levels Y.L.j U.integral p} (c : T.Tower)
    (h : T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val)
    (hJ : Y.overBase T)
    {R : Curves.Valuation.{u} p} [CharZero R.D] (κ : ℤ_[p] →+* R.D)
    (j : AlgebraicClosure K →+* world R) (w : FieldView K L) (ht' : t^m ≠ 1) :
    pointPole (c.stalk (Between.chosenPath w t ht')) m t κ
      ((Y.betti.stalk (world R)).projector hω (Betti.chosenAt j hω) n) n := by
  let P := (generic_gives_all GenericSets.affine_sites).line K m
  let s := Compass.analytic Y.L.j m
  obtain ⟨b,hv,e₀,hrot⟩ := EvenFrame.loops U hω ha
  have hn₀ : FermatDisc (Y.ranked hω) (b 0) := by rw [e₀]; exact hnod
  have hn₁ := (hn₀.toSeparated.one hω).all hω
  have hg := (from_rotation Y hω U.integral (onBetti Y.betti b) hv hrot hn₁).geometric hω ho
  have hs : Fintype.card (ULift.{u} (Fin m)) = m := by simp
  obtain ⟨Z,hZ⟩ := even_at_origin hr ht Y hω (h.separate hs c.addition) hJ
  obtain ⟨A,hA⟩ := Levels.realize P s hm hv E (Y.entire hω).ranks
    (Betti.chosen_primitive hω) hp hZ.1
  change marks T s hm P A at hA
  obtain ⟨B,hb,hrot,hreg⟩ := boundary (E:=world R) U hm ho he dim hω ha hnod
  exact specialized hA c B U.matrix hb hrot U.meridian κ _ n
    (stable Y hω ht hv h hJ hg hA ((toWorld R).comp κ) (Betti.primitiveAt j hω) dim)
    (hreg j) w ht'


end Pole
end BUFM.PoleProof
end


end


-- PencilSmoothPeriods
section

set_option autoImplicit false
set_option Elab.async false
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

open LinePaths.GeometricLine.Base CategoryTheory
open Specialization.RadicalCover.Generic.Splitting
variable [NumberField K] {P : PointedLine K m} {U₀ : Circles C P.pr}
    {F : FermatCoefficients C p} {a : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Untwisted PrimeAction Induction LocalParameter DirectArtin

open Descent.TwistedTrace
attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PrimeAction

variable {Z₀ : EvenValues C} {B₀ : AllCoordinates C}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure K →+* ℂ} {s₁ : Compass.AnalyticAt β m}
    {X : Compass.Integral m C.W} {ht : 2 < m} {b₀ : ZMod m → GL C.W ℤ}

open Levels.Transport


open SinglePlace.BaseChange.Satake.Cuspidal
open Descent.ProjectiveBetti Meridians Dwork.Fermat
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 740000
def smoothPeriods {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
     (M : Rational.Models)
    (hω : IsPrimitiveRoot ω m) (n : ℕ) (c : T.Tower) :
    Prop :=
  m ∣ p-1 →
    let V := (fixedLattice.{u} p).valn
    haveI := (fixedLattice.{u} p).char
    let κ := (fixedLattice.{u} p).identify
    let j := fieldChoice p K
    let A := (C.stalk (world V)).projector hω (Betti.chosenAt j hω) n
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    let η := Between.chosenPath Y x hx
    let ρ := c.stalk η
    (∀ v : atPrime L p, (atField v.val x)^m ≠ 1 →
      ∀ a : O v.val, atField v.val x = into (O v.val) a → IsUnit (a^m-1) →
      Rational.Completion.oneBasis ρ (M p) v) ∧
    (∀ (z : Place L) (hz : Primes.below z = p), (atField z x)^m ≠ 1 →
      ∀ a : O z, atField z x = into (O z) a → a ∈ IsLocalRing.maximalIdeal (O z) →
      ∃ (w : RootIdeal L) (hw : Above w z),
        powerFlag ρ m κ.toRingHom A n ⟨z,w,hz,hw⟩)


theorem smooth_restore [Fact m.Prime] (Y : Reversal m K) (U₁ : Circles.EvenFrame.Frame Y)
    (hω : IsPrimitiveRoot ω m) (hr : RealBase K) (ht : RootTrace m K) (hm : 2 < m)
    (ho : Odd m) {n : ℕ} (he : Even n) (dim : n+2 < m)
    (ha : Circles.EvenFrame.acts U₁) (hnod : Circles.FermatDisc (Y.ranked hω) U₁.matrix)
    (E : Chebotarev K) (hp : ¬p ∣ m)
    {T : Levels Y.L.j U₁.integral p} (c : T.Tower)
    (h : T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val)
    (hJ : Y.overBase T) {M : Rational.Models}
    (hlocal : smoothPeriods (C:=Y.betti) T M hω n c) :
    evenStalkLocalPeriods (C:=Y.betti) T M hω n c := by
  intro hm'
  dsimp only
  intro L _ _ _ w hr' x hx
  let V := (fixedLattice.{u} p).valn
  haveI := (fixedLattice.{u} p).char
  let κ := (fixedLattice.{u} p).identify
  exact ⟨BUFM.PoleProof.Pole.point_at_pole Y U₁ hω hr ht hm ho he dim ha hnod E hp c h hJ
    (R:=V) κ.toRingHom (fieldChoice p K) w hx,hlocal hm' w hr' x hx⟩


end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- PencilFilteredSummand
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
open Matrix Module Finset
namespace Ordinary
universe r
variable {F : Type v} {C : Type w} {K : Type r} [Field F] [Field C] [Field K]
  {W : Type u} [Fintype W] [DecidableEq W] {n : ℕ}
  {i : F →+* C} {j : K →+* C} {τ : ℕ → AddSubgroup C}
  {y : Fin n → C} {P : Matrix W (Fin n) C}

open BUFM.PositiveBG RealCohomology.IntegralPencil Summand
variable {E : Type u} [Field E] {G : Type u} [Group G]
  {A : Matrix W W E} {R : G →* Matrix W W E}
  {V : Matrix W (Fin n) E} {D : Matrix (Fin n) W E}
  {M : G →* Matrix (Fin n) (Fin n) E}
def columns (h : A * V = V) : (Fin n → E) →ₗ[E] Summand.image A :=
  V.mulVecLin.codRestrict (Summand.image A) fun x ↦ by
    refine ⟨V *ᵥ x,?_⟩
    rw [toLin'_apply, mulVec_mulVec, h, mulVecLin_apply]

theorem columns_injective (h : A * V = V) (hd : D * V = 1) :
    Injective (columns h) := by
  intro x y e
  have he : V *ᵥ x = V *ᵥ y := congrArg Subtype.val e
  have hz := congrArg (fun z ↦ D *ᵥ z) he
  simpa only [mulVec_mulVec,hd,one_mulVec] using hz

def onImage (h : ∀ g, Commute A (R g)) (g : G) : Module.End E (Summand.image A) :=
  (R g).mulVecLin.restrict fun x hx ↦ by
    obtain ⟨x,rfl⟩ := hx
    refine ⟨R g *ᵥ x,?_⟩
    simp only [toLin'_apply, mulVecLin_apply,mulVec_mulVec,(h g).eq]

theorem through (h : ∀ g, Commute A (R g)) (ha : A * V = V)
    (he : ∀ g, R g * V = V * M g) (g : G) (x : Fin n → E) :
    onImage h g (columns ha x) = columns ha (M g *ᵥ x) := by
  apply Subtype.ext
  change R g *ᵥ (V *ᵥ x) = V *ᵥ (M g *ᵥ x)
  rw [mulVec_mulVec,he,mulVec_mulVec]

def flag (h : ∀ g, Commute A (R g)) (hd : D * V = 1) (ha : A * V = V)
    (he : ∀ g, R g * V = V * M g) (hu : ∀ g, (M g).BlockTriangular id) :
    Summand.Flag A R n where
  T := onImage h
  applied _ _ := rfl
  H j := (initial E n j).map (columns ha)
  decreasing _ _ hij := Submodule.map_mono (initial_decreasing hij)
  dimension j := ((initial E n j).equivMapOfInjective _ (columns_injective ha hd)).finrank_eq.symm.trans
    (initial_rank _)
  stable := by
    rintro j g _ ⟨x,hx,rfl⟩
    rw [through h ha he]
    exact ⟨_,initial_stable (hu g) hx,rfl⟩
  χ := character M hu
  lines := by
    rintro k g _ ⟨x,hx,rfl⟩
    rw [through h ha he]
    refine ⟨_,initial_character (hu g) k hx,?_⟩
    rw [map_sub,map_smul]
    rfl

theorem normalized_flag {A₀ : Matrix W W F} {R₀ : G →* Matrix W W F}
    {σ : G → C →+* C} (h : comparison i j τ P y) (ha : A₀.map i * P = P)
    (hs : ∀ g x, σ g (i x) = i x) (hg : ∀ g, (R₀ g).map i * P.map (σ g) = P)
    (b : F →+* E) (ε : G →* Fˣ) (d : ℕ)
    (hc : ∀ g, Commute (A₀.map b) (twisted R₀ b ε d g)) :
    ∃ H : Summand.Flag (A₀.map b) (twisted R₀ b ε d) n,
      ∀ g k, σ g (y (Fin.rev k)) = i (ε g).val^(d+k.rev.val) * y k.rev →
        (H.χ k g).val = b (ε g).val ^ ((k.val:ℤ)+1-n) := by
  obtain ⟨V,D,M,hd,ha',he,hu,hy⟩ := h.action ha hs hg
  obtain ⟨hd',ha'',_⟩ := lift_action hd ha' he hu b
  obtain ⟨he',hu'⟩ := lifted_twist he hu b ε d
  refine ⟨flag hc hd' ha'' he' hu',?_⟩
  intro g k hk
  have hx : (k.val:ℤ)+1-n = -(k.rev.val:ℤ) := by rw [Fin.val_rev]; omega
  rw [hx]
  exact inertia_diagonal b ε d (hy g k.rev) (h.nonzero _) hk

end Ordinary
end BUFM.PoleProof
end


end


-- PencilWittColumn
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
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes IsLocalRing Module
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational Crystalline.Rational.Logarithm.Change OverUnramified
open Ground.Radicals Ground.Radicals.Tilt
namespace Ordinary
variable {p : ℕ} [Fact p.Prime]

open Matrix
open RealCohomology.IntegralPencil
attribute [local instance] Ground.LogField.base
variable {B : Model p} {D : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} D t)
    {Γ W E : Type u} [Group Γ] [Fintype W] [DecidableEq W] [Field E]
    {d n : ℕ} {R : Γ →* Matrix W W ℚ_[p]} {A : Matrix W W ℚ_[p]}
    {μ : Γ →* G p}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000
theorem not_inverse : (X.V.ι t.val)⁻¹ ∉ X.O := by
  intro hi
  let a : X.O := ⟨X.V.ι t.val,X.positive⟩
  have ha : a ∈ RingHom.ker X.θ := by rw [X.generator]; exact Ideal.subset_span (Set.mem_singleton _)
  have h₀ : X.θ a = 0 := ha
  have he : a * (⟨(X.V.ι t.val)⁻¹, hi⟩ : X.O) = 1 := by
    exact Subtype.ext (mul_inv_cancel₀ (t.isUnit.map X.V.ι).ne_zero)
  have h₁ := congrArg X.θ he
  rw [_root_.map_mul,h₀,zero_mul,_root_.map_one] at h₁
  exact zero_ne_one h₁

def eigenvalue (a : ℤ_[p]ˣ) (d : ℕ) : ℚ_[p] :=
  algebraMap ℤ_[p] ℚ_[p] a.val * (p:ℚ_[p])^d

theorem tate_eigen (ht : D.φ t.val = (p:B.R)*t.val)
    {a : ℤ_[p]ˣ} {b : B.Rˣ}
    (hb : D.φ b.val = algebraMap ℚ_[p] _ (algebraMap ℤ_[p] ℚ_[p] a.val) * b.val) :
    D.φ (b*t^d).val = algebraMap ℚ_[p] _ (eigenvalue a d) * (b*t^d).val := by
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,eigenvalue,_root_.map_mul,_root_.map_pow,
    _root_.map_natCast,hb,ht,mul_pow]
  ring

theorem ground_scalar (x : ℚ_[p]) :
    algebraMap ℚ_[p] X.V.Y x = X.V.ι (algebraMap ℚ_[p] B.R x) :=
  X.V.constant_copy _

theorem tate_inertia {g : G p} {b : B.Rˣ} (hb : B.σ g b.val = b.val) (d : ℕ) :
    X.ρ g (X.V.ι (b*t^d).val) =
      algebraMap ℚ_[p] _ (algebraMap ℤ_[p] ℚ_[p] (χ g).val) ^ d * X.V.ι (b*t^d).val := by
  rw [X.onC]
  rw [ground_scalar]
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,_root_.map_mul,_root_.map_pow,hb,X.onTate,mul_pow,PadicInt.algebraMap_apply]
  ring

def localEpsilon (μ : Γ →* G p) : Γ →* ℚ_[p]ˣ :=
  (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom).comp
    ((CyclotomicCharacter (SinglePlace.Hodge.TateFixed.A p) p).comp {
      toFun g := (μ g).toRingEquiv
      map_one' := by rw [_root_.map_one]; rfl
      map_mul' g h := by rw [_root_.map_mul]; rfl })

/-- Comparison restricted to the summand cut out by A. Frobenius has the
indicated integral slopes. The only filtration test is a lower bound on
the dimensions of the columns with specified vanishing order. -/
def ordinaryPeriods (d n : ℕ) (μ : Γ →* G p) (A : Matrix W W ℚ_[p])
    (R : Γ →* Matrix W W ℚ_[p]) : Prop :=
  ∃ (a : Fin n → ℤ_[p]ˣ) (P : Matrix W (Fin n) B.R),
    (∀ k l, D.φ (P l k) = algebraMap ℚ_[p] _ (eigenvalue (a k) (d+k.val)) * P l k) ∧
    (∀ g, (R g).map (algebraMap ℚ_[p] B.R) *
      P.map ((B.σ (μ g)).toRingEquiv.toRingHom) = P) ∧
    A.map (algebraMap ℚ_[p] B.R) * P = P ∧
    (∀ x : Fin n → X.V.Y, P.map X.V.ι *ᵥ x = 0 → x = 0) ∧
    ∃ (K : Type u) (_ : Field K) (j : K →+* X.V.Y),
      (∀ z, j z ∈ X.O) ∧
      supported j (fun l ↦ depth X.O.toSubring (X.V.ι t.val) (d+l)) (P.map X.V.ι)

theorem ordinaryPeriods.flag
    (h : ordinaryPeriods X d n μ A R) (ht : D.φ t.val = (p:B.R)*t.val)
    (he : ∀ a : ℤ_[p]ˣ, ∃ b : B.Rˣ,
      D.φ b.val = algebraMap ℚ_[p] _ (algebraMap ℤ_[p] ℚ_[p] a.val) * b.val ∧
      (∀ g : G p, Inertia g → B.σ g b.val = b.val) ∧
      X.V.ι b.val ∈ X.O ∧ X.V.ι (b⁻¹).val ∈ X.O)
    (f : ℚ_[p] →+* E) (hc : ∀ g, Commute (A.map f) (twisted R f (localEpsilon μ) d g)) :
    ∃ H : Summand.Flag (A.map f) (twisted R f (localEpsilon μ) d) n,
      ∀ g, Inertia (μ g) → ∀ k, (H.χ k g).val =
        f (localEpsilon μ g).val ^ ((k.val:ℤ)+1-n) := by
  obtain ⟨a,P,hφ,hg,hA,hP,K,_,j,hj,hS⟩ := h
  choose b hb hg' _ hu using he
  have hv (k : Fin n) : (X.V.ι (b (a k)).val)⁻¹ ∈ X.O.toSubring := by
    have hx : X.V.ι ((b (a k))⁻¹).val = (X.V.ι (b (a k)).val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← _root_.map_mul,Units.inv_mul,_root_.map_one]
    rw [← hx]
    exact hu _
  have H := filtered_comparison (ι:=X.V.ι) (φ:=D.φ) (u:=t) (d:=d)
    (b:=fun k ↦ b (a k)) (a₀:=fun k ↦ eigenvalue (a k) (d+k.val))
    (fun z ↦ (ground_scalar X z) ▸ X.O.algebraMap_mem z) hj X.positive (not_inverse X)
    X.constants hv (fun k ↦ tate_eigen ht (hb _)) hφ hP hS
  let σ := fun g ↦ (X.ρ (μ g)).toRingEquiv.toRingHom
  have hm (M : Matrix W W ℚ_[p]) : M.map (X.V.ι.comp (algebraMap ℚ_[p] B.R)) =
      (M.map (algebraMap ℚ_[p] B.R)).map X.V.ι := by ext; rfl
  have h₁ : A.map (X.V.ι.comp (algebraMap ℚ_[p] B.R)) * P.map X.V.ι = P.map X.V.ι := by
    rw [hm,← Matrix.map_mul,hA]
  have h₂ (g : Γ) : (R g).map (X.V.ι.comp (algebraMap ℚ_[p] B.R)) *
      (P.map X.V.ι).map (σ g) = P.map X.V.ι := by
    have ha : (P.map X.V.ι).map (σ g) =
        (P.map (B.σ (μ g)).toRingEquiv.toRingHom).map X.V.ι := by
      ext k l
      exact X.onC _ _
    rw [ha]
    rw [hm,← Matrix.map_mul,hg]
  obtain ⟨H',hH⟩ := normalized_flag (σ:=σ) H h₁
    (fun g x ↦ by have hc := (X.ρ (μ g)).commutes x; rw [ground_scalar] at hc; exact hc) h₂ f (localEpsilon μ) d hc
  refine ⟨H',fun g hi k ↦ hH g k ?_⟩
  have hw := tate_inertia X (hg' (a k.rev) _ hi) (d+k.rev.val)
  rw [ground_scalar] at hw
  exact hw


end Ordinary
end BUFM.PoleProof
end


end


-- PencilWittPoint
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
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes IsLocalRing Module
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational Crystalline.Rational.Logarithm.Change OverUnramified
open Ground.Radicals Ground.Radicals.Tilt
namespace Ordinary
variable {p : ℕ} [Fact p.Prime]

open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading Coefficient
open RealCohomology.Sheaf RealCohomology.IntegralPencil
open PrimeAction RealCohomology.Untwisted OrderedFlag Control.Adeles.Pieces
open Matrix
variable {L W : Type u} [Field L] [NumberField L] [Fintype W] [DecidableEq W]
  {V : Curves.Valuation.{u} p} [CharZero V.D] {m n : ℕ}
  {ρ : GK L →* Matrix W W ℤ_[p]} {κ : ℤ_[p] →+* V.D}
  {v : PointAt L p} {A₀ : Matrix W W ℚ_[p]}
  {T : Ground.Rings.{u}}
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 560000
def localMatrix (ρ : GK L →* Matrix W W ℤ_[p]) (v : PointAt L p) :
    decomp v.w →* Matrix W W ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp (ρ.comp (decomp v.w).subtype)

theorem closure_scalar (a : ℤ_[p]) :
    closureScalar κ (algebraMap ℤ_[p] ℚ_[p] a) = ((toWorld V).comp κ) a := by
  rw [closureScalar,RingHom.comp_apply,Crystalline.rationalScalar,IsFractionRing.lift_algebraMap]
  rfl

theorem local_cyclotomic (x : Position v) (g : decomp v.w) :
    closureScalar κ (localEpsilon x.lift g).val =
      ((toWorld V).comp κ) (epsilon L p g.val).val := by
  change closureScalar κ (algebraMap ℤ_[p] ℚ_[p] (χ (x.lift g)).val) = _
  rw [x.cyclotomic,closure_scalar]

theorem local_twist (x : Position v) (d : ℕ) (g : decomp v.w) :
    twisted (localMatrix ρ v) (closureScalar κ) (localEpsilon x.lift) d g =
      pointFull ρ κ d g.val := by
  ext a b
  change closureScalar κ (localEpsilon x.lift g).val ^ d *
    closureScalar κ (algebraMap ℤ_[p] ℚ_[p] (ρ g.val a b)) =
    ((toWorld V).comp κ) ((epsilon L p g.val).val ^ d * ρ g.val a b)
  rw [local_cyclotomic,closure_scalar, _root_.map_mul, _root_.map_pow]

theorem ordinary_power (hT : T.base.rings.BaseLaws) (he : eigenUnits T p)
    (x : Position v)
    (h : ordinaryPeriods (T.atPrime p) (degree m n) n x.lift A₀ (localMatrix ρ v))
    (hc : ∀ g : decomp v.w, Commute (A₀.map (closureScalar κ)) (pointFull ρ κ 0 g.val)) :
    powerFlag ρ m κ (A₀.map (closureScalar κ)) n v := by
  have hcomm (g : decomp v.w) :
      Commute (A₀.map (closureScalar κ))
        (twisted (localMatrix ρ v) (closureScalar κ) (localEpsilon x.lift) (degree m n) g) := by
    have hs := hc g
    rw [← local_twist x] at hs
    simp only [twisted,MonoidHom.coe_mk,OneHom.coe_mk,pow_zero,one_smul] at hs ⊢
    exact hs.smul_right _
  obtain ⟨H,hH⟩ := ordinaryPeriods.flag (T.atPrime p) h (hT.tate p).frobenius he (closureScalar κ) hcomm
  have hw : (fun g : decomp v.w ↦ pointFull ρ κ (degree m n) g.val) =
      ⇑(twisted (localMatrix ρ v) (closureScalar κ) (localEpsilon x.lift) (degree m n)) :=
    funext (fun g ↦ (local_twist x _ g).symm)
  unfold powerFlag
  rw [hw]
  refine ⟨H,⊤,?_⟩
  intro k g _
  have hi : Inertia (x.lift (AtCoefficient.incl v.w g)) := (x.inertial _).mpr g.property
  rw [hH _ hi,local_cyclotomic]
  rfl


end Ordinary
end BUFM.PoleProof
end

end


-- PencilWittProjector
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
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes IsLocalRing Module
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational Crystalline.Rational.Logarithm.Change OverUnramified
open Ground.Radicals Ground.Radicals.Tilt
namespace Ordinary
variable {p : ℕ} [Fact p.Prime]

open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading Coefficient
open RealCohomology.Sheaf RealCohomology.IntegralPencil
open PrimeAction RealCohomology.Untwisted OrderedFlag Control.Adeles.Pieces
open Matrix
variable {L W : Type u} [Field L] [NumberField L] [Fintype W] [DecidableEq W]
  {V : Curves.Valuation.{u} p} [CharZero V.D] {m n : ℕ}
  {ρ : GK L →* Matrix W W ℤ_[p]} {κ : ℤ_[p] →+* V.D}
  {v : PointAt L p} {A₀ : Matrix W W ℚ_[p]}
  {T : Ground.Rings.{u}}
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 560000
open BUFM.PositiveBG.Mirror SinglePlace.Middle
variable [NeZero m] {K E : Type u} [Field K] [Field E]
  {ω : AlgebraicClosure K}
theorem root_in_range (f : ℚ_[p] →+* E) (hd : m ∣ p-1)
    {a : Eˣ} (ha : IsPrimitiveRoot a m) : a.val ∈ f.fieldRange := by
  obtain ⟨ζ,hζ⟩ := AtCoefficient.split_primitive hd
  have h := (hζ.map_of_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])).map_of_injective f.injective
  obtain ⟨b,_,hb⟩ := h.eq_pow_of_pow_eq_one (IsPrimitiveRoot.coe_units_iff.mpr ha).pow_eq_one
  exact RingHom.mem_fieldRange.mpr ⟨(algebraMap ℤ_[p] ℚ_[p] ζ)^b, by rw [_root_.map_pow]; exact hb⟩

theorem split_projector (C : Betti m K) (f : ℚ_[p] →+* E) (hd : m ∣ p-1)
    (hω : IsPrimitiveRoot ω m) {a : Eˣ} (ha : IsPrimitiveRoot a m) (n : ℕ) :
    ∃ A₀ : Matrix C.W C.W ℚ_[p], A₀.map f = (C.stalk E).projector hω a n := by
  have hr := root_in_range f hd ha
  have hw (g : Bool × diagonals m (AlgebraicClosure K)) :
      realWeight a (power n hω) g ∈ f.fieldRange := by
    simp only [realWeight,symmetric,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val]
    apply f.fieldRange.div_mem
    · exact f.fieldRange.add_mem (f.fieldRange.pow_mem hr _)
        (f.fieldRange.inv_mem (f.fieldRange.pow_mem hr _))
    exact RingHom.mem_fieldRange.mpr ⟨2 * (Fintype.card (diagonals m (AlgebraicClosure K)) : ℚ_[p]),
      by rw [_root_.map_mul,map_ofNat,map_natCast]⟩
  have he (l k : C.W) : ((C.stalk E).projector hω a n) l k ∈ f.fieldRange := by
    rw [Stalk.projector,Matrix.sum_apply]
    refine f.fieldRange.sum_mem ?_
    intro g _
    rw [Matrix.smul_apply,smul_eq_mul,← C.twist_map]
    exact f.fieldRange.mul_mem (hw g) (f.fieldRange.intCast_mem _)
  choose M hM using fun l k ↦ RingHom.mem_fieldRange.mp (he l k)
  exact ⟨Matrix.of M,Matrix.ext hM⟩

def rational_cut (C : Betti m K) (f : ℚ_[p] →+* E) (hd : m ∣ p-1)
    (hω : IsPrimitiveRoot ω m) {a : Eˣ} (ha : IsPrimitiveRoot a m) (n : ℕ) :=
  (split_projector C f hd hω ha n).choose

theorem rational_cut_map (C : Betti m K) (f : ℚ_[p] →+* E) (hd : m ∣ p-1)
    (hω : IsPrimitiveRoot ω m) {a : Eˣ} (ha : IsPrimitiveRoot a m) (n : ℕ) :
    (rational_cut C f hd hω ha n).map f = (C.stalk E).projector hω a n :=
  (split_projector C f hd hω ha n).choose_spec

end Ordinary
end BUFM.PoleProof
end


end


-- PencilSpectrumLocal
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
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes IsLocalRing Module
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational Crystalline.Rational.Logarithm.Change OverUnramified
open Ground.Radicals Ground.Radicals.Tilt
namespace Ordinary
variable {p : ℕ} [Fact p.Prime]

open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading Coefficient
open RealCohomology.Sheaf RealCohomology.IntegralPencil
open PrimeAction RealCohomology.Untwisted OrderedFlag Control.Adeles.Pieces
open Matrix
variable {L W : Type u} [Field L] [NumberField L] [Fintype W] [DecidableEq W]
  {V : Curves.Valuation.{u} p} [CharZero V.D] {m n : ℕ}
  {ρ : GK L →* Matrix W W ℤ_[p]} {κ : ℤ_[p] →+* V.D}
  {v : PointAt L p} {A₀ : Matrix W W ℚ_[p]}
  {T : Ground.Rings.{u}}
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 560000

variable {B : Model p} {Γ : Type u} [Group Γ] {μ : Γ →* G p}
    {R : Γ →* Matrix W W ℚ_[p]}

/-- An invariant period frame in the common Betti coordinates. -/
def crystalFrame (B : Model p) (μ : Γ →* G p) (R : Γ →* Matrix W W ℚ_[p]) : Prop :=
  ∃ M : GL W B.R, ∀ g, (R g).map (algebraMap ℚ_[p] B.R) *
      M.val.map (B.σ (μ g)).toRingEquiv.toRingHom = M.val

open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
theorem frame_basis (x : Position v) (h : crystalFrame B x.lift (localMatrix ρ v)) :
    Completion.localBasis B x
      (fun σ ↦ (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (ρ (Completion.localMap x σ))) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M,fun σ ↦ ?_⟩
  let e := x.C.onto v.above
  have hs := hM (e σ)
  have he : x.lift (e σ) = x.i.push σ := by
    change x.i.push (e.symm (e σ)) = _
    rw [e.symm_apply_apply]
  rw [he] at hs
  exact hs

theorem unit_at_zero {R₀ : Type*} [CommRing R₀] [IsLocalRing R₀] {a : R₀}
    [NeZero m] (ha : a ∈ maximalIdeal R₀) : IsUnit (a^m-1) := by
  have h := isUnit_one_sub_self_of_mem_nonunits _
    ((mem_maximalIdeal _).mp ((maximalIdeal R₀).pow_mem_of_mem ha m (NeZero.pos m)))
  simpa only [neg_sub] using h.neg

end Ordinary
end BUFM.PoleProof
end


end


-- PencilHodgeGeneric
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
open Matrix Module Finset
namespace Ordinary
variable {C : Type w} {K : Type v} [Field C] [Field K]
    {W : Type u} [Fintype W] [DecidableEq W] {n d : ℕ}
    {j : K →+* C} {O : Subring C} {t : C} {A : Matrix W W K} {M : Matrix W W C}
theorem depth.weaken {k l : ℕ} {z : C} (ht : t ∈ O) (ht₀ : t ≠ 0) (h : k ≤ l)
    (hz : z ∈ depth O t l) : z ∈ depth O t k := by
  have hs : z / t ^ l ∈ O := hz
  have he : z / t ^ k = (z / t ^ l) * t^(l-k) := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h
    rw [hb,Nat.add_sub_cancel_left,pow_add]
    field_simp; ring
  change z / t ^ k ∈ O
  rw [he]
  exact O.mul_mem hs (O.pow_mem ht _)

theorem depth.map_apply (hj : ∀ z, j z ∈ O) {x : W → C}
    (hx : ∀ l, x l ∈ depth O t d) (l : W) :
    (A.map j *ᵥ x) l ∈ depth O t d := by
  rw [Matrix.mulVec,dotProduct]
  exact AddSubgroup.sum_mem _ fun k _ ↦ depth.scale (hj _) (hx _)

theorem depth.projected (hj : ∀ z, j z ∈ O) (ha : Commute (A.map j) M)
    {x : W → K} (hx : ∀ l, (M *ᵥ (j ∘ x)) l ∈ depth O t d) (l : W) :
    (M *ᵥ (j ∘ (A *ᵥ x))) l ∈ depth O t d := by
  have he : j ∘ (A *ᵥ x) = A.map j *ᵥ (j ∘ x) := funext (RingHom.map_mulVec j A x)
  rw [he,mulVec_mulVec,← ha.eq,← mulVec_mulVec]
  exact depth.map_apply hj hx _

theorem onSummand_of_vectors (hj : ∀ z, j z ∈ O) (ht : t ∈ O) (ht₀ : t ≠ 0)
    (ha : Commute (A.map j) M) (hid : A*A = A)
    (v : Fin n → W → K) (hl : LinearIndependent K fun i ↦ A *ᵥ v i)
    (hf : ∀ i l, (M *ᵥ (j ∘ v i)) l ∈ depth O t (d+i.val)) :
    onSummand j (fun l ↦ depth O t (d+l)) n A M := by
  intro a h
  let e : Fin (n-a) → Fin n := fun i ↦ ⟨a+i.val,by omega⟩
  have hi : Injective e := by
    intro i k he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he : a+i.val = a+k.val))
  let w := fun i ↦ A *ᵥ v (e i)
  refine ⟨Submodule.span K (Set.range w),?_,?_⟩
  · have hli : LinearIndependent K w := hl.comp e hi
    rw [finrank_span_eq_card hli,Fintype.card_fin]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    refine ⟨?_,fun l ↦ depth.projected hj ha (fun k ↦
      depth.weaken ht ht₀ (Nat.add_le_add_left (show a ≤ (e i).val by dsimp [e]; omega) d)
        (hf (e i) k)) l⟩
    dsimp only [w]
    rw [mulVec_mulVec,hid]
  | zero =>
    have he : j ∘ (0 : W → K) = 0 := funext fun _ ↦ _root_.map_zero _
    rw [mulVec_zero,he,mulVec_zero]
    exact ⟨rfl,fun _ ↦ AddSubgroup.zero_mem _⟩
  | add x y _ _ hx hy =>
    have he : j ∘ (x+y) = j ∘ x + j ∘ y := funext fun _ ↦ _root_.map_add _ _ _
    rw [mulVec_add,hx.1,hy.1,he,mulVec_add]
    exact ⟨rfl,fun l ↦ AddSubgroup.add_mem _ (hx.2 l) (hy.2 l)⟩
  | smul c x _ hx =>
    have he : j ∘ (c • x) = j c • (j ∘ x) := funext fun _ ↦ _root_.map_mul _ _ _
    rw [mulVec_smul,hx.1,he,mulVec_smul]
    exact ⟨rfl,fun l ↦ depth.scale (hj _) (hx.2 l)⟩

end Ordinary
end BUFM.PoleProof
end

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

open Sand BUFM.Singular.Central.Fourier
variable {J : Type u} [Fintype J] (s : J ≃ Fin m) (u : (ZMod m)ˣ)

def twistedTerms (i : Fin n) : Characters J m :=
  let y := markedTuple ho he hd s i
  ⟨fun l ↦ u.val * y.val l,
   fun l ↦ fun h ↦ y.prop.1 l (u.isUnit.mul_right_eq_zero.mp h),
   by rw [← Finset.mul_sum,y.prop.2,mul_zero]⟩

theorem twisted_injective : Injective (twistedTerms ho he hd s u) := by
  intro i k e
  have h := congrArg (fun z : Characters J m ↦ z.val (s.symm (Mirror.center m))) e
  apply shift_injective ho he hd
  change u.val * (RealLabels.exponents n (s (s.symm (Mirror.center m))) + RealLabels.shift m i) =
    u.val * (RealLabels.exponents n (s (s.symm (Mirror.center m))) + RealLabels.shift m k) at h
  exact add_left_cancel (u.isUnit.mul_left_cancel h)

theorem total_index (hm : Fintype.card J = m) (z : Characters J m) :
    (∑ i, (z.val i).val) =
      m * (poleDegree hm z + 1) := by
  have h (i : J) : (z.val i).val = numerator z i + 1 := (exponent z i).symm
  simp only [h,Finset.sum_add_distrib,Finset.sum_const,
    (poleDegree_spec hm z).2.1,Finset.card_univ,
    hm,smul_eq_mul,mul_one]
  ring

theorem twisted_order :
    ∃ e : Equiv.Perm (Fin n), ∀ i,
      Ground.index (twistedTerms ho he hd s u (e i)) = (Mirror.width m n : ℤ) + i.val := by
  obtain ⟨e,he'⟩ := sequence ho he hd u
  refine ⟨Fin.revPerm.trans e.symm,fun i ↦ ?_⟩
  let k := e.symm i.rev
  let z := twistedTerms ho he hd s u k
  have hm := (Fintype.card_congr s).trans (Fintype.card_fin m)
  have h : m*(poleDegree hm z + 1) =
      m*(Mirror.width m n + (e k).val + 1) := by
    rw [← total_index hm,← he' k]
    exact Fintype.sum_equiv s _ _ (fun _ ↦ rfl)
  rw [show e k = i.rev from e.apply_symm_apply _, Fin.val_rev] at h
  have h' := Nat.eq_of_mul_eq_mul_left (NeZero.pos m) h
  have hz := (poleDegree_spec hm z).2.2
  have hs := RealLabels.size ho he hd
  change Ground.index z = _
  omega

variable (κ : AlgebraicClosure K →+* E) {a : Eˣ} (ha : IsPrimitiveRoot a m)

include hω ha in
theorem unit_change : ∃ u : (ZMod m)ˣ, (κ ω)^u.val.val = a.val := by
  have h₁ := hω.map_of_injective κ.injective
  have h₂ := IsPrimitiveRoot.coe_units_iff.mpr ha
  obtain ⟨k,hk,he'⟩ := h₁.eq_pow_of_pow_eq_one h₂.pow_eq_one
  have hc := (h₁.pow_iff_coprime (NeZero.pos m) k).mp (he'.symm ▸ h₂)
  refine ⟨ZMod.unitOfCoprime k hc,?_⟩
  change κ ω ^ (k : ZMod m).val = _
  rw [ZMod.val_natCast_of_lt hk,he']


theorem twisted_character (hu : (κ ω)^u.val.val = a.val) (i : Fin n)
    (g : diagonals m (AlgebraicClosure K)) :
    Diamond.value (Descent.label κ (twistedTerms ho he hd s u i).val)
      (Descent.ProjectiveBetti.coordinates s m _ g.val) = (Mirror.character n hω ha g).val := by
  let r := (mirrorTuple ho he hd i).val
  have hr : restricted (F:=AlgebraicClosure K) r =
      Mirror.character n hω (Betti.chosen_primitive hω) :=
    ((translates hω).mpr ⟨RealLabels.shift m i,fun _ ↦ rfl⟩).trans (real_character hω n)
  have heq : ∏ l, (g.val l).val.val ^ (r l).val = ω^Orientation.index hω (Mirror.weight n g) := by
    have e := (RealLabels.evaluation r g).symm
    rw [hr] at e
    exact e
  rw [show (twistedTerms ho he hd s u i).val = (fun l ↦ u.val * r l) ∘ s from rfl,
    value_relabel]
  change κ (∏ l, (g.val l).val.val ^ (u.val * r l).val) =
     a.val ^ Orientation.index hω (Mirror.weight n g)
  have h (l : Fin m) :
      (g.val l).val.val ^ (u.val * r l).val = ((g.val l).val.val ^ (r l).val)^u.val.val := by
    have hp : (g.val l).val.val ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val,(g.val l).property,Units.val_one]
    have hz : (u.val * r l).val = ((r l).val*u.val.val)%m := by
      rw [← ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,mul_comm]
    rw [hz,← pow_eq_pow_mod _ hp,pow_mul]
  simp only [h,Finset.prod_pow,heq,_root_.map_pow]
  rw [← hu,← pow_mul,mul_comm,pow_mul]

end MirrorArithmetic
end BUFM.PoleProof
end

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

open Sand Ordinary
variable [CharZero E] {a : Eˣ} (ha : IsPrimitiveRoot a m)
    {F : Type u} [Field F]
    (κ : AlgebraicClosure K →+* E) (j : E →+* F)
    {O : Subring F} {t : F} {M : Matrix Y.L.W Y.L.W F}


theorem projected_independent {V G L : Type u} [Field L] [CharZero L]
    [CommGroup G] [Fintype G] [Fintype V] [DecidableEq V]
    {ρ : G →* Matrix V V L} {χ : G →* Lˣ}
    (P : Middle.Reversal ρ χ) {v : Fin n → V → L}
    (hi : LinearIndependent L v)
    (hv : ∀ i, v i ∈ Diamond.weight (linear ρ) χ) :
    LinearIndependent L fun i ↦ P.idempotent *ᵥ v i := by
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro f hf
  apply hi
  by_contra he
  apply project_nonzero P he (Submodule.sum_mem _ (fun i _ ↦
    Submodule.smul_mem _ _ (hv i)))
  change P.idempotent.toLin' (∑ i, f i • v i) = _
  rw [_root_.map_sum]
  simp only [_root_.map_smul]
  exact hf

include hω in
theorem full_count :
    Fintype.card (Characters (ULift.{u} (Fin m)) m) = Fintype.card Y.L.W := by
  obtain ⟨T,_⟩ := betti_coordinates Y.L hω
  simpa only [finrank_pi] using T.finrank_eq

end MirrorArithmetic
end BUFM.PoleProof
end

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

open Sand Ordinary
variable [CharZero E] {a : Eˣ} (ha : IsPrimitiveRoot a m)
    {F : Type v} [Field F]
    (κ : AlgebraicClosure K →+* E) (j : E →+* F)
    {O : Subring F} {t : F} {M : Matrix Y.L.W Y.L.W F}


abbrev liftedAction (g : diagonals m (AlgebraicClosure K)) :=
  Descent.ProjectiveBetti.coordinates Equiv.ulift.{u} m _ g.val

theorem lifted_product (g : diagonals m (AlgebraicClosure K)) :
    ∏ i, liftedAction g i = 1 :=
  (Equiv.prod_comp Equiv.ulift g.val).trans g.property

/-- Homogeneous residue lifts on a smooth Dwork fibre. Equivariance is
required only under its product-one diagonal symmetry. -/
def filteredResidues (x : E) (O : Subring F) (t : F) (M : Matrix Y.L.W Y.L.W F) : Prop :=
  ∃ U : ∀ q : ℕ, MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin m)) E (q*m) →ₗ[E]
      (Y.L.W → E),
    Sand.Descends x U ∧ Sand.Spans U ∧
    (∀ (g : diagonals m (AlgebraicClosure K)) q, q ≤ m-2 → ∀ P Q,
      Q.val = Singular.Central.Fourier.Residue.substitute (Sand.scaleAt κ (liftedAction g)) P.val →
      (Y.betti.stalk E).ρ g *ᵥ U q P = U q Q) ∧
    ∀ q ≤ m-2, ∀ P l, (M *ᵥ (j ∘ U q P)) l ∈ depth O t (m-2-q)

include ho he hd ha in
theorem hodge_on_cut {x : E} (hx : x^m ≠ 1)
    (hj : ∀ z, j z ∈ O) (ht : t ∈ O) (ht₀ : t ≠ 0)
    {A : Matrix Y.L.W Y.L.W E}
    (hm : Commute (A.map j) M)
    (hA : A = (Y.betti.stalk E).projector hω a n)
    (h : filteredResidues Y κ j x O t M) :
    onSummand j (fun l ↦ depth O t (Mirror.width m n+l)) n A M := by
  obtain ⟨u,hu⟩ := unit_change hω κ ha
  obtain ⟨e,he'⟩ := twisted_order ho he hd Equiv.ulift.{u} u
  obtain ⟨U,hU,hs,hz,hf⟩ := h
  have hc : Fintype.card (ULift.{u} (Fin m)) = m := by
    rw [Fintype.card_ulift,Fintype.card_fin]
  obtain ⟨B,hB⟩ := Sand.period_basis hc U hx hU hs (full_count Y hω)
  let z := twistedTerms ho he hd Equiv.ulift.{u} u ∘ e
  let v := fun i ↦ B (z i)
  let P := Y.betti.flipData hω ha hd
  have hp : A = P.idempotent := hA.trans (P.real_sum (Mirror.evaluation hω ha))
  refine onSummand_of_vectors hj ht ht₀ hm (by rw [hp,P.idem]) v ?_ ?_
  · rw [hp]
    apply projected_independent P (B.linearIndependent.comp z
      ((twisted_injective ho he hd Equiv.ulift.{u} u).comp e.injective))
    intro i g
    change (Y.betti.stalk E).ρ g *ᵥ B (z i) = (Mirror.character n hω ha g).val • B (z i)
    rw [hB, Sand.period_scale hc U κ (liftedAction g) (lifted_product g) _ (hz g)]
    rw [show Diamond.value (Descent.label κ (z i).val) (liftedAction g) =
      (Mirror.character n hω ha g).val from
        twisted_character hω ho he hd Equiv.ulift u κ ha hu (e i) g]
    rfl
  intro i l
  have he₁ : Ground.index (z i) = _ := he' i
  have he₂ := (poleDegree_spec hc (z i)).2.2
  have he₃ : Mirror.width m n + i.val = m-2-poleDegree hc (z i) := by omega
  dsimp only [v]
  rw [hB,he₃]
  exact hf _ (poleDegree_spec hc (z i)).1 (monomialClass E (term hc (z i))) _



end MirrorArithmetic
end BUFM.PoleProof
end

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

open Ordinary
variable {p : ℕ} [Fact p.Prime]
    (f : ℚ_[p] →+* L) (b : ℚ_[p] →+* E)
    (C : Betti m K) {A : Matrix C.W C.W ℚ_[p]}

def coefficient (a : ℚ_[p]) (n : ℕ) (g : Bool × diagonals m (AlgebraicClosure K)) :=
  let z := a ^ Mirror.power n hω g.2
  (z + z⁻¹) / (2 * Fintype.card (diagonals m (AlgebraicClosure K)) : ℚ_[p])

def rationalProjector (a : ℚ_[p]) (n : ℕ) : Matrix C.W C.W ℚ_[p] :=
  ∑ g, coefficient hω a n g • (Int.castRingHom ℚ_[p]).mapMatrix (C.integral_twist g)

theorem rationalProjector_map {a : ℚ_[p]} {v : Eˣ} (he : b a = v.val) (n : ℕ) :
    b.mapMatrix (rationalProjector hω C a n) =
      (C.stalk E).projector hω v n := by
  rw [rationalProjector,Stalk.projector,_root_.map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hw : b (coefficient hω a n g) = realWeight v (Mirror.power n hω) g := by
    simp only [coefficient, realWeight, symmetric, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, _root_.map_div₀, _root_.map_add, _root_.map_pow, map_inv₀,
      _root_.map_mul,map_ofNat,map_natCast,he]
  have ht : b.mapMatrix ((Int.castRingHom ℚ_[p]).mapMatrix (C.integral_twist g)) =
      (C.stalk E).act g := by
    rw [← C.twist_map]
    ext l k
    exact map_intCast b _
  rw [Fourier.map_smul,hw,ht]

theorem move_cut {v : Lˣ} (hv : IsPrimitiveRoot v m) (hp : m ∣ p-1)
    (hA : A.map f = (C.stalk L).projector hω v n) :
    ∃ v' : Eˣ, IsPrimitiveRoot v' m ∧ A.map b = (C.stalk E).projector hω v' n := by
  obtain ⟨a,ha⟩ := RingHom.mem_fieldRange.mp (root_in_range f hp hv)
  have hr : IsPrimitiveRoot (f a) m := by
    rw [ha]; exact IsPrimitiveRoot.coe_units_iff.mpr hv
  have hp' : IsPrimitiveRoot a m := by
    constructor
    · apply f.injective
      rw [_root_.map_pow,hr.pow_eq_one,_root_.map_one]
    · intro k hk
      exact hr.dvd_of_pow_eq_one k (by rw [← _root_.map_pow,hk,_root_.map_one])
  have he : A = rationalProjector hω C a n :=
    Matrix.map_injective f.injective (hA.trans (rationalProjector_map hω f C ha n).symm)
  let w := Units.mk0 (b a) ((map_ne_zero b).mpr (hp'.ne_zero (NeZero.ne m)))
  refine ⟨w,IsPrimitiveRoot.coe_units_iff.mp (hp'.map_of_injective b.injective),?_⟩
  rw [he]
  exact rationalProjector_map hω b C rfl _

end MirrorArithmetic
end BUFM.PoleProof
end

end


-- PencilSpectrumCrystal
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
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes IsLocalRing Module
open SinglePlace.Hodge.TateFixed Inertial
open Crystalline.Rational Crystalline.Rational.Logarithm.Change OverUnramified
open Ground.Radicals Ground.Radicals.Tilt
namespace Ordinary
variable {p : ℕ} [Fact p.Prime]

open Matrix
open RealCohomology.IntegralPencil
attribute [local instance] Ground.LogField.base
variable {B : Model p} {D : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} D t)
    {Γ W E : Type u} [Group Γ] [Fintype W] [DecidableEq W] [Field E]
    {d n : ℕ} {R : Γ →* Matrix W W ℚ_[p]} {A : Matrix W W ℚ_[p]}
    {μ : Γ →* G p}
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

variable {Φ : Matrix W W ℚ_[p]} {M : GL W B.R}
/-- The raw ambient crystalline comparison in a rational frame, at a
section reducing to the split Fermat point. There is no slope, flag,
eigenspace, or restricted-column hypothesis in this condition. -/
def ambientCrystal (d n : ℕ) (μ : Γ →* G p) (A Φ : Matrix W W ℚ_[p])
    (R : Γ →* Matrix W W ℚ_[p]) : Prop :=
  ∃ M : GL W B.R,
    M.val.map D.φ.toRingHom = M.val * Φ.map (algebraMap ℚ_[p] B.R) ∧
    (∀ g, (R g).map (algebraMap ℚ_[p] B.R) *
      M.val.map (B.σ (μ g)).toRingEquiv.toRingHom = M.val) ∧
    Commute (A.map (algebraMap ℚ_[p] B.R)) M.val ∧
    ∃ (K : Type u) (_ : Field K) (b : ℚ_[p] →+* K) (j : K →+* X.V.Y),
      (∀ z, j (b z) = X.V.ι (algebraMap ℚ_[p] _ z)) ∧ (∀ z, j z ∈ X.O) ∧
      onSummand j (fun l ↦ depth X.O.toSubring (X.V.ι t.val) (d+l))
        n (A.map b) (M.val.map X.V.ι)

theorem scalar_mapped {σ : B.R →+* B.R}
    (hs : ∀ z, σ (algebraMap ℚ_[p] _ z) = algebraMap ℚ_[p] _ z)
    {I : Type*} (V : Matrix W I ℚ_[p]) :
    (V.map (algebraMap ℚ_[p] B.R)).map σ = V.map (algebraMap ℚ_[p] B.R) :=
  Matrix.ext fun _ _ ↦ hs _

theorem ambientCrystal.commutes (h : ambientCrystal X d n μ A Φ R) : Commute Φ A := by
  obtain ⟨M,hφ,_,ha,_⟩ := h
  let ι := algebraMap ℚ_[p] B.R
  have he := congrArg (fun N : Matrix W W B.R ↦ N.map D.φ.toRingHom) ha.eq
  dsimp only at he
  rw [Matrix.map_mul,Matrix.map_mul,scalar_mapped (σ:=D.φ.toRingHom)
    (fun z ↦ D.φ.commutes z),hφ,← Matrix.mul_assoc,ha.eq,
    Matrix.mul_assoc, Matrix.mul_assoc] at he
  show Φ*A = A*Φ
  apply Matrix.map_injective ι.injective
  change (Φ*A).map ι = (A*Φ).map ι
  rw [Matrix.map_mul,Matrix.map_mul]
  exact M.isUnit.mul_left_cancel he.symm

theorem eigen_column {a : Fin n → ℚ_[p]} {V : Matrix W (Fin n) ℚ_[p]}
    (hφ : M.val.map D.φ.toRingHom = M.val * Φ.map (algebraMap ℚ_[p] B.R))
    (he : Φ * V = V * diagonal a) (k : Fin n) (l : W) :
    D.φ ((M.val * V.map (algebraMap ℚ_[p] B.R)) l k) =
      algebraMap ℚ_[p] _ (a k) * (M.val * V.map (algebraMap ℚ_[p] B.R)) l k := by
  let ι := algebraMap ℚ_[p] B.R
  change ((M.val * V.map ι).map D.φ.toRingHom) l k = _
  have hd : (diagonal a).map ι = diagonal (ι ∘ a) := by
    ext k r
    by_cases h : k = r <;> simp [h]
  rw [Matrix.map_mul,scalar_mapped (σ:=D.φ.toRingHom) (fun z ↦ D.φ.commutes z),hφ,
    Matrix.mul_assoc,← Matrix.map_mul,he,Matrix.map_mul,hd,← Matrix.mul_assoc,
    Matrix.mul_diagonal,mul_comm]
  rfl

theorem ambientCrystal.columns (h : ambientCrystal X d n μ A Φ R)
    {a : Fin n → ℤ_[p]ˣ} {V : Matrix W (Fin n) ℚ_[p]} {U : Matrix (Fin n) W ℚ_[p]}
    (hu : U*V = 1) (hv : V*U = A)
    (he : Φ * V = V * diagonal fun i ↦ eigenvalue (a i) (d+i.val)) :
    ordinaryPeriods X d n μ A R := by
  obtain ⟨M,hφ,hg,hA,K,_,b,j,hj,hz,hS⟩ := h
  let ι := algebraMap ℚ_[p] B.R
  let P := M.val * V.map ι
  refine ⟨a,P,eigen_column hφ he,?_,?_,?_,K,_,j,hz,?_⟩
  · intro g
    dsimp only [P,ι]
    rw [Matrix.map_mul,scalar_mapped (σ:=(B.σ (μ g)).toRingEquiv.toRingHom)
      (fun z ↦ (B.σ (μ g)).commutes z),← Matrix.mul_assoc,hg]
  · have ha : A*V = V := by rw [← hv,Matrix.mul_assoc,hu,Matrix.mul_one]
    dsimp only [P,ι]
    rw [← Matrix.mul_assoc,hA.eq,Matrix.mul_assoc,← Matrix.map_mul,ha]
  · intro x hx
    have hl : (U.map ι * (M⁻¹).val) * P = 1 := by
      dsimp only [P]
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (M⁻¹).val,Units.inv_mul,Matrix.one_mul,
        ← Matrix.map_mul,hu,Matrix.map_one] <;> simp
    have h₀ := congrArg ((U.map ι * (M⁻¹).val).map X.V.ι).mulVec hx
    rw [mulVec_mulVec,← Matrix.map_mul,hl,Matrix.map_one,one_mulVec,mulVec_zero] at h₀ <;>
      simp_all only [_root_.map_zero,_root_.map_one]
  · dsimp only [P]
    rw [Matrix.map_mul]
    exact supported_mapped (i:=X.V.ι.comp ι) hS hv hj



end Ordinary
end BUFM.PoleProof
end


end


-- PencilWittStable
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
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [Fact p.Prime] {U : Base K m}
    {P : PointedLine K m}

open Meridians Meridians.ComplexPoints PadicInt PlaceRing
open BUFM.PositiveBG.Based CharacterPair
open IntegralLine.SeparateLevels IntegralLine.SeparateLevels.Levels
open IntegralLine.SeparateLevels.Levels.Transport
variable {β : AlgebraicClosure K →+* ℂ} {s : Compass.AnalyticAt β m}
    {hm : 2 < m} {W L : Type u} [Fintype W] [DecidableEq W] [Field L] [NumberField L] [Algebra K L]
    {V : Compass.Integral m W} {T : Levels β V p} {A : FiniteMonodromy P.Γ W p}
    {v : Place L} {t : L}
set_option maxHeartbeats 3200000

open Matrix RealCohomology RealCohomology.IntegralPencil Descent.ProjectiveBetti
open BUFM.Dwork.DualPair.Integral.Diagonal SinglePlace Mirror Control.Adeles.Pieces
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 560000
open BUFM.Dwork.Correction Coefficient Completions
open IntegralPencil.PrimeAction RealCohomology.Sheaf

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD RealCohomology.Descent
open IntegralPencil.Circles
variable [Fact m.Prime] {ω : AlgebraicClosure K} {n : ℕ}

theorem point_stable (Y : IntegralPencil.Reversal m K) (U : EvenFrame.Frame Y)
    (hω : IsPrimitiveRoot ω m) (hr : RealBase K) (ht : RootTrace m K) (hm : 2 < m)
    (ho : Odd m) (dim : n+2 < m)
    (ha : EvenFrame.acts U) (hnod : FermatDisc (Y.ranked hω) U.matrix)
    (E : Chebotarev K) (hp : ¬p ∣ m)
    {T : Levels Y.L.j U.integral p} (c : T.Tower)
    (h : T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val)
    (hJ : Y.overBase T)
    {R : Curves.Valuation.{u} p} [CharZero R.D] (κ : ℤ_[p] →+* R.D)
    (j : AlgebraicClosure K →+* world R) (w : FieldView K L) (ht' : t^m ≠ 1) :
    ∀ g : GK L, Commute ((Y.betti.stalk (world R)).projector hω (Betti.chosenAt j hω) n)
      (pointFull (c.stalk (Between.chosenPath w t ht')) κ 0 g) := by
  let P := (generic_gives_all GenericSets.affine_sites).line K m
  let s := Compass.analytic Y.L.j m
  obtain ⟨b,hv,e₀,hrot⟩ := EvenFrame.loops U hω ha
  have hn₀ : FermatDisc (Y.ranked hω) (b 0) := by rw [e₀]; exact hnod
  have hn₁ := (hn₀.toSeparated.one hω).all hω
  have hg := (from_rotation Y hω U.integral (onBetti Y.betti b) hv hrot hn₁).geometric hω ho
  have hs : Fintype.card (ULift.{u} (Fin m)) = m := by simp
  obtain ⟨Z,hZ⟩ := even_at_origin hr ht Y hω (h.separate hs c.addition) hJ
  obtain ⟨A,hA⟩ := Levels.realize P s hm hv E (Y.entire hω).ranks
    (Betti.chosen_primitive hω) hp hZ.1
  change marks T s hm P A at hA
  intro g
  rw [pointFull,pow_zero,one_smul]
  erw [(c.entries (Between.chosenPath w t ht') g).unique (hA.specialize (Between.chosenPath w t ht') g)]
  exact stable Y hω ht hv h hJ hg hA ((toWorld R).comp κ) (Betti.primitiveAt j hω) dim _


end Pole
end BUFM.PoleProof
end

end
