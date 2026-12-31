import CoreBatch16116
import Lean
import Verify
import CoreBatch16109
import CoreBatch13104
import CoreBatch10463


-- EvenRationalTrace
section



/-! # The rational trace on the even pencil -/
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

attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PadicInt
open ComplexPoints
open Levels.Transport
variable [NumberField K] {β : AlgebraicClosure K →+* ℂ} {X : Compass.Integral m C.W} {T : Levels β X p}


def evenRationalPoints {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
    (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      let η := Between.chosenPath Y x hx
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          ∀ a ha, Hypersurface.Geometric.FixedWord.formula p a m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) (Recovered.columns ((T a ha).action η z.φ⁻¹))
            (fun g ↦ C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))


theorem evenRationalPoints.counts (hn : Odd (m-2)) {hω : IsPrimitiveRoot ω m}
    (h : evenRationalPoints (C:=C) T hω) : evenCountPoints (C:=C) T hω := by
  intro L _ _ _ Y hr t ht η f hp r a ha
  exact Hypersurface.Geometric.FixedWord.formula.counts hn (h Y hr t ht f hp r a ha)

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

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

open Hypersurface Completions
open GoodPencil
open Geometric
open scoped BigOperators

variable {r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ} {φ : K →+* AlgebraicClosure L}
    {J : Matrix W W ℤ} {T : Levels β V p}

namespace Levels
def fermatRationalZero (T : Levels β V p) (φ : K →+* AlgebraicClosure L)
    (r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ) (J : Matrix W W ℤ) : Prop :=
  ∃ B, ∀ a ha, (T a ha).integralAtInfinity B ∧
    (T a ha).cupFunction J ∧
    (T a ha).restrictedOperators (labelledRoot φ) r₁ ∧
    ∀ z : Frobenius L, z.v ∉ Reduction.atPrime L p → z.v ∉ Reduction.atPrime L m →
      fixesRoots m z.φ⁻¹ →
        FixedWord.formula p a m (Primes.norm z.v) 0 (residueAction z φ)
          ((T a ha).columns z.φ⁻¹) (fun t ↦ r₁ t)


theorem fermatRationalZero.counts (hn : Odd (m-2)) (h : T.fermatRationalZero φ r₁ J) : T.fermatCountZero φ r₁ J := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,fun a ha ↦ ⟨(h a ha).1,(h a ha).2.1,(h a ha).2.2.1,?_⟩⟩
  intro z hp hv hf
  exact FixedWord.formula.counts hn ((h a ha).2.2.2 z hp hv hf)

end Levels
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint


end
end


-- SlitTransport
section






/-! # Integral transport between arbitrary points of a slit plane -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}
variable {I : Type v} {X : Type w}
namespace Cuts

universe w'
variable {J : Type w'} [Finite J]
    {D : Cuts S I} {hp : IsCoveringMap p} {b : X ≃ Fibre p 0}
    {q : ℂ × (J → Y)} {a d : J → X}
theorem join_at (D : Cuts S I) (hp : IsCoveringMap p) (b : X ≃ Fibre p 0)
    {C : Set (ℂ × (J → Y))} (hc : IsPreconnected C)
    (hs : ∀ q ∈ C, q.1 ∈ S ∧ ∀ j, (p (q.2 j)).val = q.1)
    (ha : (C ∩ D.throughAll hp b a).Nonempty)
    (hd : (C ∩ D.throughAll hp b d).Nonempty) :
    Relation.EqvGen (D.Step hp b) a d := by
  let O (T : (J → X) → Prop) := {q | ∃ z, T z ∧ q ∈ D.throughAll hp b z}
  have ho (T) : IsOpen (O T) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro q ⟨z,hz,he⟩
    exact ⟨_,fun _ ht ↦ ⟨z,hz,ht⟩,D.throughAll_open hp b z,he⟩
  let T := Relation.EqvGen (D.Step hp b) a
  let F := fun z ↦ ¬ T z
  have h : C ⊆ O T ∪ O F := by
    intro q hq
    obtain ⟨z,hz⟩ := D.throughAll_cover hp b (hs q hq).1 (hs q hq).2
    by_cases ht : T z
    · exact Or.inl ⟨z,ht,hz⟩
    · exact Or.inr ⟨z,ht,hz⟩
  obtain ⟨u,hu,ha⟩ := ha
  obtain ⟨v,hv,hd⟩ := hd
  by_contra hn
  obtain ⟨q,hq,⟨x,hx,h₁⟩,⟨y,hy,h₂⟩⟩ := hc (O T) (O F) (ho T) (ho F) h
    ⟨_,hu,a,.refl _,ha⟩ ⟨_,hv,d,hn,hd⟩
  exact hy (.trans _ _ _ hx (throughAll_overlap (hs q hq).2 h₁ h₂))


end Cuts
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v w
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
namespace Compass
open Analytic.Radial Analytic.Rotation
variable {m : ℕ} [NeZero m] {k : ZMod m}
open Matrix
variable {W : Type u} [Fintype W] [DecidableEq W]

namespace Integral
variable {V : Integral m W} {A : Matrix W W ℤ} {Γ : Type u} [Group Γ]


theorem word_on_tuple {J : Type v} (r : Γ →* Matrix W W ℤ)
    (h : ∀ i, ∃ g, ∀ x, V.turn i x = r g *ᵥ x)
    {a d : J → (W → ℤ)}
    (e : Relation.EqvGen ((separated m).cuts.Step V.cover V.base) a d) :
    ∃ g, ∀ j, r g *ᵥ a j = d j := by
  induction e with
  | rel a d e =>
    obtain ⟨i,hi⟩ := e
    obtain ⟨g,hg⟩ := h i.down
    exact ⟨g,fun j ↦ (hg (a j)).symm.trans (hi j)⟩
  | refl a => exact ⟨1,fun j ↦ by rw [map_one,one_mulVec]⟩
  | symm a d _ ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨g⁻¹,fun j ↦ by rw [← hg j,mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,one_mulVec]⟩
  | trans a d f _ _ ih₁ ih₂ =>
    obtain ⟨g,hg⟩ := ih₁
    obtain ⟨k,hk⟩ := ih₂
    exact ⟨k*g,fun j ↦ by rw [map_mul,← mulVec_mulVec,hg,hk]⟩



omit [Fintype W] [DecidableEq W] in
theorem covers_slit (V : Integral m W) {z : ↥(slit (ray.{u} m))} {y : V.Y}
    (hy : (V.p y).val = z.val) : ∃ x, y = V.readAt z x := by
  have h : (V.p y).val ∈ slit (ray.{u} m) := hy.symm ▸ z.property
  obtain ⟨s,hs⟩ := (separated m).cuts.main.through V.cover (x:=y) h
  refine ⟨((separated m).cuts.mark V.cover V.base).symm s,?_⟩
  rw [readAt,Equiv.apply_symm_apply]
  exact hs.symm.trans (congrArg s.f (Subtype.ext hy))

open Real

/-- The same word works for every vector, without assuming that the total
space carries addition. Adjoin one test vector to the coordinate vectors. -/
theorem common_transport (V : Integral m W)
    (r : Γ →* Matrix W W ℤ) (h : ∀ i, ∃ g, ∀ x, V.turn i x = r g *ᵥ x)
    {T : Type v} [TopologicalSpace T] [PreconnectedSpace T]
    (z z' : ↥(slit (ray.{u} m))) (t₁ t₀ : T) (p : T → ℂ)
    (hp : Continuous p) (h₁ : p t₁ = z.val) (h₀ : p t₀ = z'.val)
    (F : (W → ℤ) → T → V.Y) (hc : ∀ x, Continuous (F x))
    (he : ∀ x t, (V.p (F x t)).val = p t) (ha : ∀ x, F x t₁ = V.readAt z x) :
    ∃ g, ∀ x, F x t₀ = V.readAt z' (r g *ᵥ x) := by
  choose d hd using fun x ↦ V.covers_slit ((he x t₀).trans h₀)
  have joint {J : Type u} [Finite J] (a : J → W → ℤ) :
      ∃ g, ∀ j, r g *ᵥ a j = d (a j) := by
    let f := fun t ↦ (p t,fun j ↦ F (a j) t)
    have hf : Continuous f := hp.prodMk (continuous_pi fun j ↦ hc (a j))
    apply word_on_tuple r h
    apply (separated m).cuts.join_at V.cover V.base (isPreconnected_range hf)
    · rintro _ ⟨t,rfl⟩
      exact ⟨by change p t ∈ _;rw [← he 0 t];exact (V.p (F 0 t)).property,fun j ↦ he (a j) t⟩
    · refine ⟨(z.val,fun j ↦ V.readAt z (a j)),⟨t₁,Prod.ext h₁ (funext fun j ↦ ha (a j))⟩,?_⟩
      exact Or.inl ⟨z.property,fun j ↦ ⟨z,rfl⟩⟩
    · refine ⟨(z'.val,fun j ↦ V.readAt z' (d (a j))),⟨t₀,Prod.ext h₀ (funext fun j ↦ hd (a j))⟩,?_⟩
      exact Or.inl ⟨z'.property,fun j ↦ ⟨z',rfl⟩⟩
  let a : W → (W → ℤ) := fun i ↦ Pi.single i 1
  obtain ⟨g,hg⟩ := joint a
  refine ⟨g,fun x ↦ ?_⟩
  obtain ⟨k,hk⟩ := joint (fun i : Option W ↦ Option.elim i x a)
  have ek : r g = r k := Matrix.ext_of_mulVec_single fun j ↦ (hg j).trans (hk (some j)).symm
  rw [ek]
  exact (hd x).trans (congrArg (V.readAt z') (hk none).symm)

theorem circle_generated (V : Integral m W)
    (r : Γ →* Matrix W W ℤ) (h : ∀ i, ∃ g, ∀ x, V.turn i x = r g *ᵥ x)
    (z : ↥(slit (ray.{u} m))) (hz : 1 < ‖z.val‖) :
    ∃ g, V.CircleAt z (r g) := by
  choose F hc he ha using V.extend_circle z hz
  obtain ⟨g,hg⟩ := V.common_transport r h z z (2*π) 0 (fun t ↦ phase t * z.val)
    (phase_continuous.mul continuous_const) (by simp only [phase_end,one_mul])
    (by simp only [phase_zero,one_mul]) F hc he ha
  exact ⟨g,fun x ↦ ⟨F x,hc x,he x,ha x,hg x⟩⟩

end Integral
end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

end


-- JordanLine
section


/-! # From the Jordan description of local monodromy to the invariant line -/

noncomputable section
namespace BUFM.PositiveBG
open Module
universe u v
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
set_option maxHeartbeats 2600000

/-- In one basis the nilpotent part of a unipotent operator is the upper shift. -/
def JordanChain (A : Module.End K V) : Prop :=
  ∃ (n : ℕ) (e : V ≃ₗ[K] (Fin (n+1) → K)), ∀ x i,
    e (A x) i = if h : i.val + 1 < n+1 then e x ⟨i.val+1,h⟩ else 0

variable {A : Module.End K V}

theorem JordanChain.nil (h : JordanChain A) : IsNilpotent A := by
  obtain ⟨n,e,he⟩ := h
  have vanish (d : ℕ) (i : Fin (n+1)) (hd : n+1 ≤ i.val + d) (x : V) :
      e ((A^d) x) i = 0 := by
    induction d generalizing i with
    | zero => omega
    | succ d ih =>
      rw [pow_succ',Module.End.mul_apply,he]
      split
      · exact ih _ (by dsimp; omega)
      · rfl
  refine ⟨n+1,LinearMap.ext fun x ↦ e.injective ?_⟩
  rw [LinearMap.zero_apply,map_zero]
  exact funext fun i ↦ vanish _ _ (by omega) x

theorem JordanChain.line (h : JordanChain A) : finrank K (LinearMap.ker A) = 1 := by
  obtain ⟨n,e,he⟩ := h
  let l : LinearMap.ker A →ₗ[K] K :=
    (LinearMap.proj (0 : Fin (n+1))).comp (e.toLinearMap.comp (LinearMap.ker A).subtype)
  have hzero (x : LinearMap.ker A) (i : Fin (n+1)) (hi : i ≠ 0) :
      e x.val i = 0 := by
    have hp : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
    let j : Fin (n+1) := ⟨i.val-1,by omega⟩
    have hj : j.val + 1 = i.val := Nat.sub_add_cancel hp
    have hk : j.val + 1 < n+1 := hj.symm ▸ i.isLt
    have hx := he x.val j
    rw [LinearMap.mem_ker.mp x.property,map_zero,Pi.zero_apply,dif_pos hk] at hx
    exact (congrArg (e x.val) (Fin.ext hj.symm)).trans hx.symm
  have hl : Function.Bijective l := by
    constructor
    · intro x y hxy
      refine Subtype.ext (e.injective (funext fun i ↦ ?_))
      by_cases hi : i = 0
      · subst i; exact hxy
      exact (hzero x i hi).trans (hzero y i hi).symm
    · intro a
      let x := e.symm (Pi.single 0 a)
      have hx : e x = Pi.single 0 a := e.apply_symm_apply _
      have hk : x ∈ LinearMap.ker A := by
        apply LinearMap.mem_ker.mpr
        apply e.injective
        ext i
        rw [he,hx,map_zero,Pi.zero_apply]
        split
        · apply Pi.single_eq_of_ne
          intro h
          exact Nat.succ_ne_zero _ (congrArg Fin.val h)
        · rfl
      exact ⟨⟨x,hk⟩,show e x 0 = a by rw [hx,Pi.single_eq_same]⟩
  rw [(LinearEquiv.ofBijective l hl).finrank_eq,Module.finrank_self]

end BUFM.PositiveBG
end

end


-- BasedReturn
section


/-! # Reduction of the monodromy of a based path -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v w
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
namespace Compass
open Analytic.Radial Analytic.Rotation
variable {m : ℕ} [NeZero m] {k : ZMod m}
open Matrix
variable {W : Type u} [Fintype W] [DecidableEq W]

namespace Integral

variable (T : Integral m W) (γ : C(unitInterval,Plane.{u} m))
    (h₀ : (γ 0).val = 0) (h₁ : (γ 1).val = 0)

def travel (h₀ : (γ 0).val = 0) (x : W → ℤ) : C(unitInterval,T.Y) :=
  T.cover.liftPath γ (T.base x).val (Subtype.ext (h₀.trans (T.base x).property.symm))

omit [Fintype W] [DecidableEq W] in
theorem travel_over (x : W → ℤ) (t : unitInterval) : T.p (T.travel γ h₀ x t) = γ t :=
  congrFun (T.cover.liftPath_lifts γ (T.base x).val
    (Subtype.ext (h₀.trans (T.base x).property.symm))) t

omit [Fintype W] [DecidableEq W] in
theorem depart (x : W → ℤ) : T.travel γ h₀ x 0 = (T.base x).val :=
  T.cover.liftPath_zero _ _ _

def returnTo (h₀ : (γ 0).val = 0) (h₁ : (γ 1).val = 0) (x : W → ℤ) : W → ℤ :=
  T.base.symm ⟨T.travel γ h₀ x 1,(congrArg Subtype.val (T.travel_over γ h₀ x 1)).trans h₁⟩

omit [Fintype W] [DecidableEq W] in
theorem arrive (x : W → ℤ) : T.travel γ h₀ x 1 = (T.base (T.returnTo γ h₀ h₁ x)).val := by
  rw [returnTo,Equiv.apply_symm_apply]

/-- A based loop acts on the entire lattice by a single integral automorphism. -/
theorem integral_return (h₀ : (γ 0).val = 0) (h₁ : (γ 1).val = 0)
    {b : ZMod m → GL W ℤ} (hv : T.Acts fun i ↦ (b i).val) :
    ∃ A : GL W ℤ, T.circuit A.val ∧ ∀ x, T.returnTo γ h₀ h₁ x = A.val *ᵥ x := by
  let z : ↥(slit (ray.{u} m)) := ⟨0,(separated m).cuts.base⟩
  have h (x) : T.readAt z x = (T.base x).val :=
    (separated m).cuts.at_origin T.cover T.base x
  obtain ⟨A,hA⟩ := T.common_transport (Units.coeHom _ : GL W ℤ →* Matrix W W ℤ)
    (fun i ↦ ⟨b i,hv i⟩) z z 0 1 (fun t ↦ (γ t).val)
    (continuous_subtype_val.comp γ.continuous) h₀ h₁ (fun x ↦ T.travel γ h₀ x)
    (fun x ↦ (T.travel γ h₀ x).continuous)
    (fun x t ↦ congrArg Subtype.val (T.travel_over γ h₀ x t))
    (fun x ↦ (T.depart γ h₀ x).trans (h x).symm)
  have hc (x) : T.travel γ h₀ x 1 = (T.base (A.val *ᵥ x)).val :=
    (hA x).trans (h _)
  refine ⟨A,⟨γ,h₀,h₁,fun x ↦ ⟨T.travel γ h₀ x,T.travel_over γ h₀ x,T.depart γ h₀ x,hc x⟩⟩,?_⟩
  exact fun x ↦ T.base.injective (Subtype.ext ((T.arrive γ h₀ h₁ x).symm.trans (hc x)))

/-- Extension of the transport on the marked basis to the coefficient ring. -/
def onScalars {R : Type v} [CommRing R] (h₀ : (γ 0).val = 0) (h₁ : (γ 1).val = 0)
    (x : W → R) (i : W) : R :=
  ∑ j, (T.returnTo γ h₀ h₁ (Pi.single j 1) i : R) * x j

theorem extends_return {R : Type v} [CommRing R]
    {A : GL W ℤ} (h : ∀ x, T.returnTo γ h₀ h₁ x = A.val *ᵥ x) (x : W → R) :
    T.onScalars γ h₀ h₁ x = (Int.castRingHom R).mapMatrix A.val *ᵥ x := by
  funext i
  simp only [onScalars,h,mulVec_single_one]
  rfl

end Integral
end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

end


-- GeneratorTrace
section



/-! # Trace comparison with fixed integral symmetries -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe v w b t
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 310000

variable {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {m q r : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {w : G → Twist I F} {x : F} {l : List (Option G)}
    {T : Twist I F}

open Pullbacks PadicInt Twist.FixedChart

namespace FixedWord
open BUFM.Jet

variable {p a : ℕ} [Fact p.Prime] {X : Matrix V V (ZMod (p^a))}
    {b : G → Matrix V V ℤ}

/-- The identification at the middle degree is imposed on the individual
pullbacks. The formula is used on the actual fixed scheme of the word. -/
def lefschetz (p m q : ℕ) [Fact p.Prime] (x : F) (w : G → Twist I F)
    (Y : Matrix V V ℤ_[p]) (b : G → Matrix V V ℤ) : Prop :=
  IsAlgClosed F → Fintype.card I = m → Nonsingular I m x →
    ∃ C : FibreClasses (m-2) q (rational p Y) (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (b g)),
      C.Degree ∧ ∀ l : List (Option G), etale w q m x l →
        (Nat.card (locus w q m x l) : ℚ_[p]) = C.alternating l

/-- At the Fermat fibre the only lift to be supplied is that of Frobenius
at the specified finite precision. -/
def origin (p a m q : ℕ) [Fact p.Prime] (x : F) (w : G → Twist I F)
    (X : Matrix V V (ZMod (p^a))) (b : G → Matrix V V ℤ) : Prop :=
  ∃ Y : Matrix V V ℤ_[p], (toZModPow a).mapMatrix Y = X ∧ lefschetz p m q x w Y b

theorem integral_symmetry (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S]
    (f : ℤ_[p] →+* S) (A : Matrix V V ℤ) :
    f.mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix A) = (Int.castRingHom S).mapMatrix A := by
  ext i j
  exact map_intCast f _

theorem lefschetz.reduce {Y : Matrix V V ℤ_[p]} (h : lefschetz p m q x w Y b)
    (hn : Odd (m-2)) (he : (toZModPow a).mapMatrix Y = X) : formula p a m q x w X b := by
  intro ha hc hs
  obtain ⟨C,hd,hC⟩ := h ha hc hs
  refine ⟨Y,fun g ↦ (Int.castRingHom ℤ_[p]).mapMatrix (b g),he,
    fun g ↦ integral_symmetry p _ _,?_⟩
  have e : (fun g ↦ rational p ((Int.castRingHom ℤ_[p]).mapMatrix (b g))) =
      fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (b g) :=
    funext fun g ↦ integral_symmetry p _ _
  rw [e]
  exact ⟨hd.system hn,fun l hl ↦ (hC l hl).trans (hd.trace hn l).symm⟩

theorem origin.reduce (h : origin p a m q x w X b) (hn : Odd (m-2)) :
    formula p a m q x w X b := by
  obtain ⟨Y,he,h⟩ := h
  exact h.reduce hn he

end FixedWord
end BUFM.PositiveBG.Hypersurface.Geometric
end

end


-- SmoothWord
section



/-! # The trace input on smooth hypersurfaces with finite étale fixed loci -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe v w b t
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 310000

variable {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {m q r : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I]
    {w : G → Twist I F} {x : F} {l : List (Option G)}
    {T : Twist I F}

open Pullbacks PadicInt Twist.FixedChart

namespace FixedWord
open BUFM.Jet

variable {p a : ℕ} [Fact p.Prime] {X : Matrix V V (ZMod (p^a))}
    {b : G → Matrix V V ℤ}


def normalized (w : G → Twist I F) (q m : ℕ) (x : F) (l : List (Option G)) (i : I)
    {B : Type t} [CommRing B] [Algebra F B] (y : I → B) : Prop :=
  Charts.chart m x i y ∧ ∃ c : Bˣ, applyWord w q (algebraMap F B) y l = c • y

def scheme (w : G → Twist I F) (q m : ℕ) (x : F) (l : List (Option G)) : Prop :=
  ∀ i : I, ∃ Z : Charts.Model I F, Module.Finite F Z.R ∧ Algebra.Etale F Z.R ∧
    Z.represents (normalized w q m x l i)

def affine (T : Twist I F) (m : ℕ) (x : F) (r : ℕ) (i : I) : Charts.Model I F where
  R := RingAt T m x r i
  z j := Ideal.Quotient.mk _ (MvPolynomial.X (some (Fintype.equivFin I j)))

omit [DecidableEq I] in
theorem represents (w : G → Twist I F) (q m : ℕ) (x : F) (l : List (Option G)) (i : I) :
    (affine (monomial w q l) m x (q^lengthOfFrobenius l) i).represents
      (normalized w q m x l i) := by
  intro B _ _
  let T := monomial w q l
  let r := q^lengthOfFrobenius l
  constructor
  · intro f
    let g : RingAt T m x r i →ₐ[F] B := f
    obtain ⟨hi,hf,c,hc,_⟩ := as_point g
    refine ⟨⟨hi,hf⟩,c,?_⟩
    rw [evaluated]
    exact hc
  rintro y ⟨⟨hi,hf⟩,c,hc⟩
  rw [evaluated] at hc
  exact Twist.FixedChart.realize (x:=x) hi hf hc

theorem etale.represents [IsAlgClosed F] (h : etale w q m x l) :
    scheme w q m x l := by
  intro i
  let T := monomial w q l
  let r := q ^ lengthOfFrobenius l
  letI : Algebra.Etale F (RingAt T m x r i) := h i
  exact ⟨affine T m x r i,(etale_of_unramified (F:=F) (RingAt T m x r i)).1,
    h i,FixedWord.represents w q m x l i⟩

theorem etale.finite [IsAlgClosed F] (h : etale w q m x l) (hc : Fintype.card I = m) :
    Finite (locus w q m x l) := by
  let T := monomial w q l
  let r := q ^ lengthOfFrobenius l
  haveI : ∀ i : I, Finite (Point T m x r i) := fun i ↦ by
    letI : Algebra.Etale F (RingAt T m x r i) := h i
    haveI := (etale_of_unramified (F:=F) (RingAt T m x r i)).1
    exact Finite.algHom _ _ _
  haveI : Finite (Twist.FixedChart.Points T m x r) := by unfold Twist.FixedChart.Points; infer_instance
  exact Finite.of_surjective _ (comparePoints hc evaluated).surjective

def smoothPullbacks (p m q : ℕ) [Fact p.Prime] (x : F) (w : G → Twist I F)
    (Y : Matrix V V ℤ_[p]) (b : G → Matrix V V ℤ) : Prop :=
  IsAlgClosed F → Fintype.card I = m → Charts.Atlas I m x →
    ∃ C : FibreClasses (m-2) q (rational p Y) (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (b g)),
      C.Degree ∧ ∀ l : List (Option G), scheme w q m x l → Finite (locus w q m x l) →
        (Nat.card (locus w q m x l) : ℚ_[p]) = C.alternating l

def smoothOrigin (p a m q : ℕ) [Fact p.Prime] (x : F) (w : G → Twist I F)
    (X : Matrix V V (ZMod (p^a))) (b : G → Matrix V V ℤ) : Prop :=
  ∃ Y : Matrix V V ℤ_[p], (toZModPow a).mapMatrix Y = X ∧ smoothPullbacks p m q x w Y b

theorem smoothPullbacks.old {Y : Matrix V V ℤ_[p]} (h : smoothPullbacks p m q x w Y b) :
    lefschetz p m q x w Y b := by
  intro ha hc hn
  obtain ⟨C,hC,t⟩ := h ha hc (Charts.atlas hc hn)
  exact ⟨C,hC,fun l hl ↦ t l hl.represents (hl.finite hc)⟩

theorem smoothOrigin.old (h : smoothOrigin p a m q x w X b) :
    origin p a m q x w X b := by
  obtain ⟨Y,he,hp⟩ := h
  exact ⟨Y,he,hp.old⟩

end FixedWord
end BUFM.PositiveBG.Hypersurface.Geometric
end

end


-- PencilEndomorphisms
section


/-! # Homogeneous powers and endomorphisms of a pencil fibre -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe u v w b t
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 410000
variable {I : Type b} {F : Type t} [Field F] {m q : ℕ} {x : F}
    {B : Type t} [CommRing B]

/-- Homogeneous monomials with the same degree in each coordinate. -/
@[ext]
structure CoordinatePower (I : Type b) (F : Type t) where
  degree : ℕ
  index : I → I
  coeff : I → F

namespace CoordinatePower
variable {A C D : CoordinatePower I F}

def evaluate (A : CoordinatePower I F) (f : F →+* B) (y : I → B) (j : I) : B :=
  f (A.coeff j) * y (A.index j) ^ A.degree

instance : One (CoordinatePower I F) := ⟨⟨1,id,fun _ ↦ 1⟩⟩

instance : Mul (CoordinatePower I F) :=
  ⟨fun A C ↦ ⟨C.degree * A.degree, C.index ∘ A.index,
    fun i ↦ A.coeff i * C.coeff (A.index i) ^ A.degree⟩⟩

theorem one_def : (1 : CoordinatePower I F) = ⟨1,id,fun _ ↦ 1⟩ := rfl
theorem mul_def (A C : CoordinatePower I F) : A * C =
    ⟨C.degree * A.degree, C.index ∘ A.index,
      fun i ↦ A.coeff i * C.coeff (A.index i) ^ A.degree⟩ := rfl

instance : Monoid (CoordinatePower I F) where
  one_mul A := by ext <;> simp [mul_def,one_def]
  mul_one A := by ext <;> simp [mul_def,one_def]
  mul_assoc A C D := by ext <;> simp [mul_def,mul_assoc,pow_mul,mul_pow]

theorem eval_one (f : F →+* B) (y : I → B) :
    (1 : CoordinatePower I F).evaluate f y = y := by
  funext i
  simp [evaluate,one_def]

theorem eval_mul (A C : CoordinatePower I F) (f : F →+* B) (y : I → B) :
    (A * C).evaluate f y = A.evaluate f (C.evaluate f y) := by
  funext i
  simp [evaluate,mul_def,mul_pow,pow_mul,mul_assoc]

theorem homogeneous (A : CoordinatePower I F) (f : F →+* B) (c : B) (y : I → B) :
    A.evaluate f (c • y) = c ^ A.degree • A.evaluate f y := by
  funext i
  simp [evaluate,mul_pow,mul_left_comm,mul_assoc]

variable [Fintype I]

def equation (m : ℕ) (t : B) (y : I → B) : Prop :=
  (∑ i, y i ^ m) = (m:B) * t * ∏ i, y i

/-- Preservation is tested on the entire affine cone over all test rings. -/
def admissible (m : ℕ) (x : F) (A : CoordinatePower I F) : Prop :=
  0 < A.degree ∧ Function.Bijective A.index ∧ (∀ i, A.coeff i ≠ 0) ∧
  ∀ {B : Type t} [CommRing B] (f : F →+* B) (y : I → B),
    equation m (f x) y → equation m (f x) (A.evaluate f y)

theorem admissible.one : admissible (I:=I) m x 1 := by
  refine ⟨Nat.zero_lt_one, Function.bijective_id,fun _ ↦ one_ne_zero,?_⟩
  intro B _ f y h
  rw [eval_one]
  exact h

theorem admissible.mul (ha : admissible m x A) (hc : admissible m x C) :
    admissible m x (A * C) := by
  refine ⟨Nat.mul_pos hc.1 ha.1, hc.2.1.comp ha.2.1,?_,?_⟩
  · intro i
    exact mul_ne_zero (ha.2.2.1 i) (pow_ne_zero _ (hc.2.2.1 _))
  · intro B _ f y h
    rw [eval_mul]
    exact ha.2.2.2 f _ (hc.2.2.2 f _ h)

def maps (I : Type b) [Fintype I] (m : ℕ) (x : F) : Submonoid (CoordinatePower I F) where
  carrier := {T | admissible m x T}
  one_mem' := admissible.one
  mul_mem' := admissible.mul

theorem nonzero (A : maps I m x) {y : I → F} (hy : y ≠ 0) :
    A.val.evaluate (algebraMap F F) y ≠ 0 := by
  intro e
  apply hy
  funext j
  obtain ⟨i,rfl⟩ := A.property.2.1.2 j
  by_contra h
  have t := congrFun e i
  exact mul_ne_zero ((map_ne_zero (algebraMap F F)).mpr (A.property.2.2.1 i))
    (pow_ne_zero A.val.degree h) t

def frob (I : Type b) (F : Type t) [One F] (q : ℕ) : CoordinatePower I F :=
  ⟨q,id,fun _ ↦ 1⟩

def twist (T : Twist I F) : CoordinatePower I F :=
  ⟨1,T.index,fun i ↦ T.post i * T.pre i⟩

omit [Fintype I] in
theorem eval_frob (q : ℕ) (f : F →+* B) (y : I → B) :
    (frob I F q).evaluate f y = fun i ↦ (y i) ^ q := by
  funext i
  simp [frob,evaluate]

omit [Fintype I] in
theorem eval_twist (T : Twist I F) (f : F →+* B) (y : I → B) :
    (twist T).evaluate f y = T.extend 1 f y := by
  funext i
  simp [evaluate,twist,Twist.extend,mul_assoc]

end CoordinatePower
end BUFM.PositiveBG.Hypersurface.Geometric
end

end


-- PencilGenerators
section


/-! # Reduction parameters and the symmetry group preserve the projective pencil -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe u v w b t
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 410000
variable {I : Type b} {F : Type t} [Field F] {m q : ℕ} {x : F}
    {B : Type t} [CommRing B]

namespace CoordinatePower
variable [Fintype I]

theorem equation.map {y : I → B} {t : B} (h : equation m t y) (g : B →+* B)
    (ht : g t = t) : equation m t (fun i ↦ g (y i)) := by
  unfold equation at *
  have e := congrArg g h
  rw [map_sum,map_mul,map_mul,map_natCast,ht,map_prod] at e
  simpa only [map_pow] using e

/-- Frobenius of the field of definition works on every algebra over the
geometric field, including the nonreduced test rings. -/
theorem residuePower {k : Type u} [Field k] [Finite k] (i : k →+* F) (t : k) :
    admissible (I:=I) m (i t) (frob I F (Nat.card k)) := by
  refine ⟨Nat.card_pos,Function.bijective_id,fun _ ↦ one_ne_zero,?_⟩
  intro B _ f y h
  rw [eval_frob]
  cases subsingleton_or_nontrivial B with
  | inl hs => exact Subsingleton.elim _ _
  | inr hn =>
    letI := Fintype.ofFinite k
    obtain ⟨p,hp,n,hprime,he⟩ := FiniteField.card' k
    letI : CharP k p := hp
    letI : Fact p.Prime := ⟨hprime⟩
    letI : CharP B p := charP_of_injective_ringHom (f.comp i).injective p
    rw [Nat.card_eq_fintype_card,he]
    apply h.map (iterateFrobenius B p (n:ℕ))
    change (f (i t)) ^ (p ^ (n:ℕ)) = f (i t)
    rw [← he,← map_pow,← map_pow,FiniteField.pow_card]

theorem residuePower_zero {k : Type u} [Field k] [Finite k] (i : k →+* F) :
    admissible (I:=I) m (0 : F) (frob I F (Nat.card k)) := by
  simpa only [map_zero] using (residuePower (I:=I) (m:=m) i 0)

theorem scale_permute (z : I → rootsOfUnity m F) (σ : Equiv.Perm I)
    (hz : x = 0 ∨ ∏ i, z i = 1) :
    admissible m x (⟨1,σ,fun i ↦ (z i).val.val⟩ : CoordinatePower I F) := by
  refine ⟨Nat.zero_lt_one,σ.bijective,fun i ↦ (z i).val.ne_zero,?_⟩
  intro B _ f y h
  let a : I → B := fun i ↦ f ((z i).val.val)
  have hm (i : I) : a i ^ m = 1 := by
    change f _ ^ m = 1
    rw [← map_pow, (mem_rootsOfUnity' m (z i).val).mp (z i).property, map_one]
  have es : x = 0 ∨ ∏ i, a i = 1 := by
    refine hz.imp_right (fun e ↦ ?_)
    let l : rootsOfUnity m F →* B :=
      f.toMonoidHom.comp ((Units.coeHom F).comp (rootsOfUnity m F).subtype)
    change ∏ i, l (z i) = 1
    rw [← map_prod,e,map_one]
  have changeY :
      evaluate (⟨1,σ,fun i ↦ (z i).val.val⟩ : CoordinatePower I F) f y =
        fun i ↦ a i * y (σ i) := by
    funext i
    simp [evaluate,a]
  rw [changeY]
  unfold equation at h ⊢
  simp only [mul_pow,hm,one_mul,prod_mul_distrib]
  rw [Equiv.sum_comp σ (fun i ↦ y i ^ m),Equiv.prod_comp σ y,h]
  rcases es with e|e <;> simp [e]

theorem plain (z : I → rootsOfUnity m F) (hz : x = 0 ∨ ∏ i, z i = 1) :
    admissible m x (twist (Hypersurface.diagonal z)) := by
  simpa [twist,Hypersurface.diagonal] using scale_permute z (Equiv.refl I) hz

omit [Fintype I] in
theorem mirror (g : Bool × Mirror.diagonals m F) :
    admissible m x (twist (Hypersurface.reversed g)) := by
  let e : Equiv.Perm (Fin m) := ⟨Mirror.perm g.1,Mirror.perm g.1,
    Mirror.perm_twice _,Mirror.perm_twice _⟩
  simpa [twist,Hypersurface.reversed,e] using
    scale_permute (x:=x) g.2.val e (Or.inr g.2.property)

end CoordinatePower
end BUFM.PositiveBG.Hypersurface.Geometric
end

end


-- PencilEqualizers
section


/-! # The fixed scheme and geometric fixed points of a homogeneous endomorphism -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe u v w b t
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 410000
variable {I : Type b} {F : Type t} [Field F] {m q : ℕ} {x : F}
    {B : Type t} [CommRing B]

namespace CoordinatePower
open Pullbacks FixedWord
variable [Fintype I] {G : Type w} {w : G → Twist I F}

/-- The two types of generators are self-maps of this particular fibre. -/
structure Generates (m q : ℕ) (x : F) (w : G → Twist I F) : Prop where
  power : admissible m x (frob I F q)
  sym : ∀ g, admissible m x (twist (w g))

namespace Generates
variable (h : Generates m q x w)

def generator : Option G → maps I m x
  | none => ⟨frob I F q,h.power⟩
  | some g => ⟨twist (w g),h.sym g⟩

def composite : List (Option G) → maps I m x
  | [] => 1
  | b :: s => h.generator b * composite s

theorem degree_generator (b : Option G) :
    (h.generator b).val.degree = if b.isSome then 1 else q := by cases b <;> rfl

theorem degree_composite (s : List (Option G)) :
    (h.composite s).val.degree = q ^ lengthOfFrobenius s := by
  induction s with
  | nil => rw [lengthOfFrobenius,pow_zero]; rfl
  | cons b s ih =>
    change (h.composite s).val.degree * (h.generator b).val.degree = _
    rw [ih,h.degree_generator]
    cases b <;> simp [lengthOfFrobenius,pow_succ]

theorem substitution (f : F →+* B) (y : I → B) (s : List (Option G)) :
    (h.composite s).val.evaluate f y = applyWord w q f y s := by
  induction s with
  | nil => exact eval_one f y
  | cons b s ih =>
    change ((h.generator b).val * (h.composite s).val).evaluate f y = _
    rw [eval_mul,ih]
    cases b with
    | none => exact eval_frob q f _
    | some g => exact eval_twist (w g) f _

end Generates

def equalizer (A : maps I m x) (i : I) {B : Type t} [CommRing B] [Algebra F B]
    (y : I → B) : Prop :=
  Charts.chart m x i y ∧ ∃ c : Bˣ, A.val.evaluate (algebraMap F B) y = c • y

def transverse (A : maps I m x) : Prop :=
  ∀ i : I, ∃ Z : Charts.Model I F, Module.Finite F Z.R ∧ Algebra.Etale F Z.R ∧
    Z.represents (equalizer A i)

def fixedSet (A : maps I m x) :=
  {z : Projectivization F (I → F) // ∃ (y : I → F) (hy : y ≠ 0),
    equation m x y ∧ Projectivization.mk F y hy = z ∧
    Projectivization.mk F (A.val.evaluate (algebraMap F F) y) (nonzero A hy) = z}

namespace Generates
variable (h : Generates m q x w) (s : List (Option G))

theorem transverse_iff :
    transverse (h.composite s) ↔ scheme w q m x s := by
  simp only [transverse,scheme,Charts.Model.represents,equalizer,FixedWord.normalized,h.substitution]

theorem fixed_iff (z : Projectivization F (I → F)) :
    (∃ (y : I → F) (hy : y ≠ 0), equation m x y ∧ Projectivization.mk F y hy = z ∧
      Projectivization.mk F ((h.composite s).val.evaluate (algebraMap F F) y)
        (nonzero (h.composite s) hy) = z) ↔
    (∃ (y : I → F) (hy : y ≠ 0)
      (ht : applyWord w q (algebraMap F F) y s ≠ 0), equation m x y ∧
      Projectivization.mk F y hy = z ∧
      Projectivization.mk F (applyWord w q (algebraMap F F) y s) ht = z) := by
  have he (y : I → F) (hy : y ≠ 0) : applyWord w q (algebraMap F F) y s ≠ 0 := by
    rw [← h.substitution]
    exact nonzero _ hy
  have hm (y : I → F) (hy : y ≠ 0) :
      Projectivization.mk F ((h.composite s).val.evaluate (algebraMap F F) y)
        (nonzero (h.composite s) hy) =
      Projectivization.mk F (applyWord w q (algebraMap F F) y s) (he y hy) := by
    congr 1
    exact h.substitution _ _ _
  constructor
  · rintro ⟨y,hy,e,r,t⟩
    exact ⟨y,hy,he y hy,e,r,(hm y hy).symm.trans t⟩
  · rintro ⟨y,hy,_,e,r,t⟩
    exact ⟨y,hy,e,r,(hm y hy).trans t⟩

def fixedEquiv : fixedSet (h.composite s) ≃ locus w q m x s :=
  Equiv.subtypeEquivRight (h.fixed_iff s)

end Generates

end CoordinatePower
end BUFM.PositiveBG.Hypersurface.Geometric
end

end


-- PencilTraceFormula
section


/-! # From the fixed-point formula for a single endomorphism to arbitrary words -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset BUFM.Dwork.Fermat
open scoped Classical
universe u v w b t
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 410000
variable {I : Type b} {F : Type t} [Field F] {m q : ℕ} {x : F}
    {B : Type t} [CommRing B]

namespace CoordinatePower
open Pullbacks FixedWord
variable [Fintype I] {G : Type w} {w : G → Twist I F}
    {E : Type u} [Field E] {n : ℕ}
    {V : Type v} [Fintype V]
    {R : Matrix V V E} {a : G → Matrix V V E}

/-- Cohomology, with the contravariant action of the actual endomorphisms.
The coefficient of the hyperplane class is the homogeneous degree. -/
structure Cohomology.{uH,uE,uI,uF} {F : Type uF} [Field F]
    (I : Type uI) [Fintype I] (m n : ℕ) (x : F)
    (E : Type uE) [Field E] where
  H : ℕ → Type uH
  [add : ∀ i, AddCommGroup (H i)]
  [mod : ∀ i, Module E (H i)]
  [finite : ∀ i, FiniteDimensional E (H i)]
  back : ∀ i, (maps I m x)ᵐᵒᵖ →* Module.End E (H i)
  weak : ∀ i < n, finrank E (H i) = if Even i then 1 else 0
  duality : ∀ i < n, Nonempty (H (2*n-i) ≃ₗ[E] Module.Dual E (H i))
  one : H 0
  unit : ∀ f, back 0 f one = one
  cup : ∀ j : ℕ, H (2*j) →ₗ[E] H (2*(j+1))
  degree : ∀ j < n, ∀ (f : maps I m x) y,
    back (2*(j+1)) (MulOpposite.op f) (cup j y) =
      (f.val.degree : E) • cup j (back (2*j) (MulOpposite.op f) y)

attribute [instance] Cohomology.add Cohomology.mod Cohomology.finite

namespace Cohomology
variable (C : Cohomology.{v} I m n x E)

def power : ∀ j : ℕ, C.H (2*j)
  | 0 => C.one
  | j+1 => C.cup j (power j)

def Degree : Prop := ∃ vol : C.H (2*n) →ₗ[E] E, vol (C.power n) = ((n+2:ℕ) : E)

def lefschetz : Prop :=
  ∀ f : maps I m x, transverse f →
    (Nat.card (fixedSet f) : E) =
      ∑ i ∈ range (2*n+1), (-1:E)^i * LinearMap.trace E (C.H i) (C.back i (MulOpposite.op f))

/-- Only generator comparisons in the middle degree. -/
structure Mark (q : ℕ) (w : G → Twist I F) (R : Matrix V V E) (a : G → Matrix V V E) where
  beta : (V → E) ≃ₗ[E] C.H n
  frobenius : ∀ (h : admissible m x (frob I F q)) y,
    C.back n (MulOpposite.op (⟨frob I F q,h⟩ : maps I m x)) (beta y) = beta (R *ᵥ y)
  symmetry : ∀ g (h : admissible m x (twist (w g))) y,
    C.back n (MulOpposite.op (⟨twist (w g),h⟩ : maps I m x)) (beta y) = beta (a g *ᵥ y)

variable {C} (Z : C.Mark q w R a) (h : Generates m q x w)

def letters : FibreClasses n q R a where
  H := C.H
  letter i b := C.back i (MulOpposite.op (h.generator b))
  beta := Z.beta
  frobenius := Z.frobenius h.power
  symmetry g := Z.symmetry g (h.sym g)
  weak := C.weak
  duality := C.duality
  one := C.one
  unit _ := C.unit _
  cup := C.cup
  degree := by
    intro j hj b y
    have e := C.degree j hj (h.generator b) y
    rw [h.degree_generator] at e
    cases b <;> simpa using e

theorem power_eq (j : ℕ) : (letters Z h).power j = C.power j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change C.cup j ((letters Z h).power j) = C.cup j (C.power j)
    rw [ih]

theorem pull_eq (i : ℕ) (s : List (Option G)) :
    (letters Z h).pull i s = C.back i (MulOpposite.op (h.composite s)) := by
  induction s with
  | nil =>
    rw [FibreClasses.pull,Generates.composite,MulOpposite.op_one,map_one]
  | cons b s ih =>
    rw [FibreClasses.pull,ih,Generates.composite,MulOpposite.op_mul,map_mul]
    rfl

theorem word_trace (hc : C.lefschetz) (s : List (Option G))
    (hs : scheme w q m x s) :
    (Nat.card (locus w q m x s) : E) = (letters Z h).alternating s := by
  rw [← Nat.card_congr (h.fixedEquiv s),hc _ ((h.transverse_iff s).mpr hs)]
  unfold FibreClasses.alternating
  apply Finset.sum_congr rfl
  intro i _
  rw [pull_eq]
  rfl
end Cohomology

end CoordinatePower

open PadicInt
open CoordinatePower
namespace FixedWord
variable {V : Type v} [Fintype V] [Fintype I]
    {G : Type w} {w : G → Twist I F}
    {p a : ℕ} [Fact p.Prime] {X : Matrix V V (ZMod (p^a))}
    {b : G → Matrix V V ℤ} {Y : Matrix V V ℤ_[p]}

def geometricPullbacks (p m q : ℕ) [Fact p.Prime] (x : F) (w : G → Twist I F)
    (Y : Matrix V V ℤ_[p]) (b : G → Matrix V V ℤ) : Prop :=
  IsAlgClosed F → Fintype.card I = m → Charts.Atlas I m x →
    ∃ C : CoordinatePower.Cohomology.{v} I m (m-2) x ℚ_[p], C.Degree ∧ C.lefschetz ∧
      Nonempty (C.Mark q w (rational p Y) (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (b g)))

def geometricOrigin (p a m q : ℕ) [Fact p.Prime] (x : F) (w : G → Twist I F)
    (X : Matrix V V (ZMod (p^a))) (b : G → Matrix V V ℤ) : Prop :=
  ∃ Y : Matrix V V ℤ_[p], (toZModPow a).mapMatrix Y = X ∧ geometricPullbacks p m q x w Y b

theorem geometricPullbacks.words (Z : geometricPullbacks p m q x w Y b)
    (h : Generates m q x w) : smoothPullbacks p m q x w Y b := by
  intro ha hc hs
  obtain ⟨C,⟨v,hv⟩,hh,⟨f⟩⟩ := Z ha hc hs
  refine ⟨CoordinatePower.Cohomology.letters f h,⟨v,?_⟩,fun s hl _ ↦
    CoordinatePower.Cohomology.word_trace f h hh s hl⟩
  rw [CoordinatePower.Cohomology.power_eq]
  exact hv

theorem geometricOrigin.words (Z : geometricOrigin p a m q x w X b)
    (h : Generates m q x w) : smoothOrigin p a m q x w X b := by
  obtain ⟨Y,hy,hh⟩ := Z
  exact ⟨Y,hy,hh.words h⟩

end FixedWord
end BUFM.PositiveBG.Hypersurface.Geometric
end

end
