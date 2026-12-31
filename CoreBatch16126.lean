import CoreBatch16123
import MorseFibre
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Basic
import CoreBatch00639
import CoreBatch16101
import CoreBatch00668
import ChartIncidence
import CoreBatch16116
import CoreBatch16118
import CoreBatch00683
import CoreBatch00699


-- LocalSupports
section





/-! # The monodromy on disjoint regions and the supported integral sphere classes -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 410000
variable {I E V X : Type u} [Field E] [AddCommGroup V] [Module E V] [TopologicalSpace X]

/-- The chosen geometric monodromy preserves each closed Milnor region
and is the identity off the union of their interiors. -/
structure Regions (I X : Type u) [TopologicalSpace X] where
  U : I → Set X
  turn : X ≃ₜ X
  closed : ∀ i, IsClosed (U i)
  apart : ∀ i j, i ≠ j → ∀ x ∈ U i, x ∉ U j
  stable : ∀ i, Set.MapsTo turn (U i) (U i)
  fixed : ∀ x, (∀ i, x ∉ interior (U i)) → turn x = x

def asContinuous (f : X ≃ₜ X) : C(X,X) := ⟨f,f.continuous⟩

namespace Regions
variable (A : Regions I X)

theorem boundary (i : I) (x : X) (hx : x ∈ frontier (A.U i)) : A.turn x = x := by
  apply A.fixed
  intro j
  by_cases h : i = j
  · exact h ▸ hx.2
  have hi : x ∈ A.U i := by
    rw [←(A.closed i).closure_eq]
    exact hx.1
  exact fun hj ↦ A.apart i j h x hi (interior_subset hj)

def localMap (i : I) : C(X,X) :=
  ⟨fun x ↦ if x ∈ A.U i then A.turn x else x,
    Continuous.if (p:=fun x ↦ x ∈ A.U i) (A.boundary i) A.turn.continuous continuous_id⟩

theorem inside {i : I} {x : X} (hx : x ∈ A.U i) : A.localMap i x = A.turn x :=
  if_pos hx

theorem outside {i : I} {x : X} (hx : x ∉ A.U i) : A.localMap i x = x :=
  if_neg hx

def compose (l : List I) : C(X,X) :=
  l.foldr (fun i h ↦ (A.localMap i).comp h) (ContinuousMap.id X)

@[simp] theorem compose_cons (i : I) (l : List I) (x : X) :
    A.compose (i::l) x = A.localMap i (A.compose l x) := rfl

theorem misses (x : X) (l : List I) (h : ∀ i ∈ l, x ∉ A.U i) : A.compose l x = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [compose_cons,ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))]
    exact A.outside (h _ List.mem_cons_self)

theorem meets {x : X} {i : I} (hx : x ∈ A.U i) (l : List I) (hn : l.Nodup)
    (hi : i ∈ l) : A.compose l x = A.turn x := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hn
    rw [compose_cons]
    by_cases e : i = j
    · subst j
      rw [A.misses x l (fun k hk ↦ A.apart i k (by rintro rfl; exact hj hk) x hx)]
      exact A.inside hx
    rw [ih hl ((List.mem_cons.mp hi).resolve_left e)]
    exact A.outside (A.apart _ _ e _ (A.stable i hx))

theorem global [Fintype I] :
    A.compose Finset.univ.toList = asContinuous A.turn := by
  ext x
  by_cases h : ∃ i, x ∈ A.U i
  · obtain ⟨i,hi⟩ := h
    exact A.meets hi _ (Finset.nodup_toList _) (by simp)
  push_neg at h
  rw [A.misses x _ (fun i _ ↦ h i)]
  exact (A.fixed x fun i hi ↦ h i (interior_subset hi)).symm
end Regions
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 410000
variable {I E V X : Type u} [Field E] [AddCommGroup V] [Module E V] [TopologicalSpace X]

variable {S : Type} [TopologicalSpace S]

/-- Functoriality of the complexified middle homology, and of the class
obtained by applying a continuous map to the oriented sphere S. -/
structure Spheres (S : Type) (X E V : Type u) [TopologicalSpace S]
    [TopologicalSpace X] [Field E] [AddCommGroup V] [Module E V] where
  push : C(X,X) → Module.End E V
  identity : ∀ v, push (ContinuousMap.id X) v = v
  comp : ∀ f g v, push (f.comp g) v = push f (push g v)
  cycle : C(S,X) → V
  natural : ∀ f g, push f (cycle g) = cycle (f.comp g)

namespace Spheres
variable (H : Spheres S X E V)

def supported (U : Set X) : AddSubgroup V :=
  AddSubgroup.closure {v | ∃ f : C(S,X), (∀ s, f s ∈ U) ∧ H.cycle f = v}

theorem forward {U W : Set X} {g : C(X,X)} (hg : Set.MapsTo g U W)
    {v : V} (hv : v ∈ H.supported U) : H.push g v ∈ H.supported W := by
  refine AddSubgroup.closure_induction (k:={v | ∃ f : C(S,X), (∀ s, f s ∈ U) ∧ H.cycle f = v})
    (p:=fun x _ ↦ H.push g x ∈ H.supported W) ?_ ?_ ?_ ?_ hv
  · rintro x ⟨f,hf,rfl⟩
    exact AddSubgroup.subset_closure ⟨g.comp f,fun s ↦ hg (hf s),(H.natural g f).symm⟩
  · change H.push g 0 ∈ H.supported W
    rw [map_zero];exact (H.supported W).zero_mem
  · intro x y _ _ hx hy
    rw [map_add];exact (H.supported W).add_mem hx hy
  intro x _ hx
  rw [map_neg];exact (H.supported W).neg_mem hx

theorem fixed {U : Set X} {g : C(X,X)} (hg : ∀ x ∈ U, g x = x)
    {v : V} (hv : v ∈ H.supported U) : H.push g v = v := by
  refine AddSubgroup.closure_induction (k:={v | ∃ f : C(S,X), (∀ s, f s ∈ U) ∧ H.cycle f = v})
    (p:=fun x _ ↦ H.push g x = x) ?_ (map_zero _) ?_ ?_ hv
  · rintro x ⟨f,hf,rfl⟩
    have he : g.comp f = f := by ext s; exact hg _ (hf s)
    rw [H.natural,he]
  · intro x y _ _ hx hy
    rw [map_add,hx,hy]
  intro x _ hx
  rw [map_neg,hx]

theorem moves {U W : Set X} (g : X ≃ₜ X) (hg : ∀ x, x ∈ U ↔ g x ∈ W) :
    H.push (asContinuous g) '' (H.supported U : Set V) = H.supported W := by
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact H.forward (fun {x} hx ↦ (hg x).mp hx) hw
  intro hv
  refine ⟨H.push (asContinuous g.symm) v,H.forward ?_ hv,?_⟩
  · intro x hx
    exact (hg (g.symm x)).mpr (by rw [g.apply_symm_apply]; exact hx)
  have he : (asContinuous g).comp (asContinuous g.symm) = ContinuousMap.id X := by
    ext x; exact g.apply_symm_apply x
  rw [←H.comp,he,H.identity]

theorem action (A : Regions I X) (l : List I) (v : V) :
    H.push (A.compose l) v = turns (fun i ↦ H.push (A.localMap i)) l v := by
  induction l with
  | nil => exact H.identity v
  | cons i l ih =>
    change H.push ((A.localMap i).comp (A.compose l)) v =
      H.push (A.localMap i) (turns _ l v)
    rw [H.comp,ih]
end Spheres
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 410000
variable {I E V X : Type u} [Field E] [AddCommGroup V] [Module E V] [TopologicalSpace X]

variable {S : Type} [TopologicalSpace S] {B : LinearMap.BilinForm E V} {T : Module.End E V}

/-- Only the homotopy axiom and degree map on a sphere are used here. -/
structure Degrees (H : Spheres S X E V) : Prop where
  homotopy : ∀ (f g : C(S,X)), f.Homotopic g → H.cycle f = H.cycle g
  degree : ∀ h : C(S,S), ∃ n : ℤ, ∀ f : C(S,X), H.cycle (f.comp h) = n • H.cycle f

def incl (U : Set X) : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩

theorem Degrees.generates {H : Spheres S X E V} (D : Degrees H)
    {U : Set X} {σ : C(S,X)} (inside : ∀ x, σ x ∈ U) (r : C(U,S))
    (hr : (incl U).Homotopic (σ.comp r)) :
    Generated (H.supported U) (H.cycle σ) := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro v ⟨f,hf,rfl⟩
    let g : C(S,U) := ⟨fun s ↦ ⟨f s,hf s⟩,f.continuous.subtype_mk hf⟩
    have he : H.cycle f = H.cycle (σ.comp (r.comp g)) :=
      D.homotopy _ _ ((ContinuousMap.Homotopic.refl g).hcomp hr)
    obtain ⟨n,hn⟩ := D.degree (r.comp g)
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, (he.trans (hn _)).symm⟩
  have hs : H.cycle σ ∈ H.supported U := AddSubgroup.subset_closure ⟨σ,inside,rfl⟩
  intro v hv
  obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
  exact (H.supported U).zsmul_mem hs _

/-- A vanishing sphere for one Milnor ball, together with the local
Picard–Lefschetz formula on the whole middle homology. -/
def OneSphere (A : Regions I X) (H : Spheres S X E V) (B : LinearMap.BilinForm E V) : Prop :=
  ∃ (i : I) (σ : C(S,X)) (r : C(A.U i,S)) (ε : E), (ε = 1 ∨ ε = -1) ∧
    (∀ x, σ x ∈ A.U i) ∧ (incl (A.U i)).Homotopic (σ.comp r) ∧
      Single B (H.push (A.localMap i)) ε (H.cycle σ)


/-- A smooth fibre of the degree m pencil has complex dimension m-2. -/
abbrev VanishingSphere (m : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (m-1))) 1)

abbrev MorseRegion (m : ℕ) (r : ℝ) := Morse.Fibre (EuclideanSpace ℝ (Fin (m-1))) r

variable {m : ℕ} {r : ℝ} {U : Set X}

def MorseRegion.chart (φ : MorseRegion m r ≃ₜ U) : C(MorseRegion m r,U) := ⟨φ,φ.continuous⟩

def MorseRegion.back (φ : MorseRegion m r ≃ₜ U) : C(U,MorseRegion m r) :=
  ⟨φ.symm,φ.symm.continuous⟩

def MorseRegion.vanishing (hr : 0 ≤ r) (φ : MorseRegion m r ≃ₜ U) : C(VanishingSphere m,X) :=
  (incl U).comp ((MorseRegion.chart φ).comp (Morse.zeroSection hr))

def MorseRegion.retract (φ : MorseRegion m r ≃ₜ U) : C(U,VanishingSphere m) :=
  Morse.axis.comp (MorseRegion.back φ)

theorem MorseRegion.contract (hr : 0 ≤ r) (φ : MorseRegion m r ≃ₜ U) :
    (incl U).Homotopic ((MorseRegion.vanishing hr φ).comp (MorseRegion.retract φ)) := by
  have h : (ContinuousMap.id (MorseRegion m r)).Homotopic
      ((Morse.zeroSection hr).comp Morse.axis) := ⟨Morse.contraction hr⟩
  have H := ((ContinuousMap.Homotopic.refl (MorseRegion.back φ)).hcomp h).hcomp
    (ContinuousMap.Homotopic.refl ((incl U).comp (MorseRegion.chart φ)))
  have e : ((incl U).comp (MorseRegion.chart φ)).comp
      ((ContinuousMap.id _).comp (MorseRegion.back φ)) = incl U := by
    ext x
    exact congrArg Subtype.val (φ.apply_symm_apply x)
  rw [e] at H
  exact H

/-- The sole local variation input uses the real vanishing cycle in a
quadratic coordinate chart. No retraction or generation assertion is
required of this chart. -/
def OneChart (m : ℕ) (A : Regions I X) (H : Spheres (VanishingSphere m) X E V)
    (B : LinearMap.BilinForm E V) : Prop :=
  ∃ (i : I) (r : ℝ) (hr : 0 < r) (φ : MorseRegion m r ≃ₜ A.U i) (ε : E),
    (ε = 1 ∨ ε = -1) ∧
      Single B (H.push (A.localMap i)) ε (H.cycle (MorseRegion.vanishing hr.le φ))

theorem OneChart.sphere {A : Regions I X} {H : Spheres (VanishingSphere m) X E V}
    (h : OneChart m A H B) : OneSphere A H B := by
  obtain ⟨i,r,hr,φ,ε,he,hv⟩ := h
  exact ⟨i,MorseRegion.vanishing hr.le φ,MorseRegion.retract φ,ε,he,
    fun x ↦ (φ (Morse.zeroSection hr.le x)).property,MorseRegion.contract hr.le φ,hv⟩

structure Model (m : ℕ) (I : Type u)
    (B : LinearMap.BilinForm E V) (T : Module.End E V) where
  Space : Type u
  [top : TopologicalSpace Space]
  A : Regions I Space
  H : Spheres (VanishingSphere m) Space E V
  total : H.push (asContinuous A.turn) = T
  degree : Degrees H
  one : OneChart m A H B

attribute [instance] Model.top
namespace Model
variable (M : Model m I B T)

def discs [Fintype I] : Discs B T I where
  D i := M.H.supported (M.A.U i)
  L i := M.H.push (M.A.localMap i)
  outside i j hij _ hv :=
    M.H.fixed (fun x hx ↦ M.A.outside (M.A.apart j i hij.symm x hx)) hv
  product := by
    refine ⟨Finset.univ.toList,Finset.nodup_toList _,by simp,fun v ↦ ?_⟩
    conv_lhs => rw [←M.total,←M.A.global]
    exact M.H.action M.A _ _
  single := by
    obtain ⟨i,σ,r,ε,he,hs,hr,h⟩ := M.one.sphere
    exact ⟨i,M.H.cycle σ,ε,he,M.degree.generates hs r hr,h⟩

/-- An action on the middle homology arising from an automorphism
of the reference fibre. -/
def sends (P : Module.End E V) (i j : I) : Prop :=
  ∃ f : M.Space ≃ₜ M.Space, M.H.push (asContinuous f) = P ∧
    ∀ x, x ∈ M.A.U i ↔ f x ∈ M.A.U j

def intertwines (P : Module.End E V) (i j : I) : Prop :=
  ∃ f : M.Space ≃ₜ M.Space, M.H.push (asContinuous f) = P ∧
    (∀ x, x ∈ M.A.U i ↔ f x ∈ M.A.U j) ∧ ∀ x, M.A.turn (f x) = f (M.A.turn x)

theorem carries [Fintype I] {P : Module.End E V} {i j : I}
    (h : M.intertwines P i j) : M.discs.carries P i j := by
  obtain ⟨f,rfl,hf,he⟩ := h
  refine ⟨M.H.moves f hf,fun v ↦ ?_⟩
  have hh : (M.A.localMap j).comp (asContinuous f) =
      (asContinuous f).comp (M.A.localMap i) := by
    ext x
    change M.A.localMap j (f x) = f (M.A.localMap i x)
    by_cases hx : x ∈ M.A.U i
    · rw [M.A.inside hx,M.A.inside ((hf x).mp hx),he]
    rw [M.A.outside hx,M.A.outside (mt (hf x).mpr hx)]
  change M.H.push (M.A.localMap j) (M.H.push _ v) =
    M.H.push (asContinuous f) (M.H.push (M.A.localMap i) v)
  rw [←M.H.comp,hh,M.H.comp]

theorem reversal [Fintype I] {P : Module.End E V} {i j : I}
    (h : M.sends P i j) : ∀ x ∈ M.discs.D i, P x ∈ M.discs.D j := by
  obtain ⟨f,rfl,hf⟩ := h
  exact fun _ hx ↦ M.H.forward (fun {x} h ↦ (hf x).mp h) hx
end Model
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

end


-- SeparatedTurns
section


/-! # The single critical value formula and transport through disjoint Milnor regions -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 430000
namespace NodalOrbit
variable {I E V : Type u} [Field E] [AddCommGroup V] [Module E V]
open Fermat Matching Diagonal Control.Adeles.Pieces
variable {O ι : Type u} [CommRing O] [Fintype ι] {m : ℕ} [NeZero m]
  {s : ι → ZMod m} {f : O →+* E} {i₀ : Slots s} {B : LinearMap.BilinForm E V}
  {ρ : symmetry s O →* Module.End E V} {T : Module.End E V}

def Equivariant (f : O →+* E) (ρ : symmetry s O →* Module.End E V)
    (M : Model m (ChartPoints i₀ E) B T) : Prop :=
  ∀ (g : symmetry s O) (x y : ChartPoints i₀ E),
    (∀ j, y.val j * nodeCoordinate f (g.val j) = x.val j * nodeCoordinate f (g.val i₀)) →
      M.intertwines (ρ g) x y

def LocalGeometry (e : E ≃+* ℂ) (f : O →+* E) (i₀ : Slots s) (B : LinearMap.BilinForm E V)
    (ρ : symmetry s O →* Module.End E V) (T : Module.End E V) : Prop :=
  OrdinaryChart i₀ E → Splitting.Separated m i₀ (Splitting.coordinates i₀ e) →
    ∃ M : Model m (ChartPoints i₀ E) B T, Equivariant f ρ M

theorem Equivariant.natural [Fintype (ChartPoints i₀ E)]
    {M : Model m (ChartPoints i₀ E) B T}
    (h : Equivariant f ρ M) : Natural f ρ M.discs :=
  fun g x y he ↦ M.carries (h g x y he)

theorem LocalGeometry.one [IsDomain O] {ζ : O} {e : E ≃+* ℂ}
    (h : LocalGeometry e f i₀ B ρ T) (hζ : IsPrimitiveRoot ζ m)
    (hf : Function.Injective f) (hs : Function.Injective s) : AtOne f i₀ B ρ T := by
  intro ho
  letI : Fintype (ChartPoints i₀ E) := Fintype.ofEquiv _ (chartEquiv hζ hf i₀)
  obtain ⟨M,hM⟩ := h ho (Splitting.chartSeparated hζ hf hs i₀ e)
  exact ⟨M.discs,hM.natural⟩
end NodalOrbit
end BUFM.Dwork.DualPair.Integral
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

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

namespace Operators

def LocalFibre (O : Operators e hz) : Prop :=
  Integral.NodalOrbit.LocalGeometry (s:=labels D e) (E:=Cplx.{u}) (V:=O.W → Cplx.{u})
    std (std.symm.toRingHom.comp O.j) (Sum.inl O.i : Slots (labels D e))
    (Diamond.extendedCup Cplx.{u} O.J.val) O.diagonalBetti O.punctureBetti

omit [NumberField N] [DecidableEq ι] in
theorem LocalFibre.one (h : O.LocalFibre) : O.OneNode :=
  Integral.NodalOrbit.LocalGeometry.one h hz (std.symm.toRingHom.comp O.j).injective
    ((Dwork.exponent_inj D.odd D.size).comp e.injective)
end Operators

inductive OddSeparatedPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (s : ComplexPoints.Compass.AnalyticAt (ComplexPoints.Compass.geometric
      (hz.map_of_injective Q.subfield.injective)) D.m) (Y : OnProjective e N)
    (X : ComplexPoints.Compass.Integral D.m (Y.ops hz).W)
    (hd : X.Rotates (Y.ops hz).B.val)
    (hc : ∀ v, X.turn 0 v = (Y.ops hz).C.val *ᵥ v)
    (hb : (Y.ops hz).AtInfinity X)
    (hp : (Y.ops hz).LocalFibre)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X 2),
        oddCentral (Y.ops hz) Q T ∧
        OddPrecision (Y.ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : FermatRank.ScalarChange.marked (Y.ops hz).j C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X ℓ),
        oddCentral (Y.ops hz) Q T ∧
        OddPrecision (Y.ops hz) Q T ∧
        OddGradedFibre (Y.ops hz) Q T R₀ H₀ h₀ P₀ hC)

theorem OddSeparatedPaths.node (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddSeparatedPaths R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddNodePaths R₀ H₀ h₀ P₀ Q hr hn d hz e := by
  rintro ⟨s,Y,X,hd,hc,hb,hp,t,w⟩
  exact .sheaves s Y X hd hc hb hp.one t w

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromSeparated (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddSeparatedPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromSeparated.node {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromSeparated T H) : OddFromNode T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddSeparatedPaths.node _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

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

open Dwork.DualPair.Integral.NodalOrbit Dwork.Fermat

namespace Circles.Nodal
variable {α O E V : Type u} [Fintype α] [Field O] [Field E] [AddCommGroup V] [Module E V]
  {s : α → ZMod m} {e : Fin m ≃ Slots s} {f : O →+* E}
  {B : LinearMap.BilinForm E V} {ρ : symmetry s O →* Module.End E V}
  {R T : Module.End E V}

def SeparatedLocalTurn (e : Fin m ≃ Slots s) (a : E ≃+* ℂ)
    (f : O →+* E) (B : LinearMap.BilinForm E V)
    (ρ : symmetry s O →* Module.End E V) (R T : Module.End E V) : Prop :=
  let i₀ := e (Mirror.center m)
  OrdinaryChart i₀ E →
    Dwork.DualPair.Integral.NodalOrbit.Splitting.Separated m i₀
      (Dwork.DualPair.Integral.NodalOrbit.Splitting.coordinates i₀ a) →
    ∃ M : Dwork.DualPair.Integral.NodalOrbit.Model
        m (ChartPoints i₀ E) B T,
      Dwork.DualPair.Integral.NodalOrbit.Equivariant f ρ M ∧
        ∀ x y : ChartPoints i₀ E,
        (∀ i, y.val (e i) = x.val (e i.rev)) → M.sends R x y

theorem SeparatedLocalTurn.one {ζ : O} {a : E ≃+* ℂ}
    (h : SeparatedLocalTurn e a f B ρ R T) (hζ : IsPrimitiveRoot ζ m)
    (hs : Function.Injective s) : OneLocalTurn e f B ρ R T := by
  intro ho
  let i₀ := e (Mirror.center m)
  letI : Fintype (ChartPoints i₀ E) := Fintype.ofEquiv _ (chartEquiv hζ f.injective i₀)
  obtain ⟨M,hM,hR⟩ := h ho
    (Dwork.DualPair.Integral.NodalOrbit.Splitting.chartSeparated hζ f.injective hs i₀ a)
  exact ⟨M.discs,hM.natural,fun x y hy ↦ M.reversal (hR x y hy)⟩
end Circles.Nodal

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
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

open Dwork.DualPair.Integral.NodalOrbit Dwork.Fermat

namespace Circles

def SeparatedDisc (X : RealLabels.RankedFermat C) (B : GL C.W ℤ) : Prop :=
  Nodal.SeparatedLocalTurn (Nodal.coordinates m) std (std.symm.toRingHom.comp X.j)
    (Diamond.extendedCup Cplx.{u} C.Q.val)
    ((linear (C.stalk Cplx.{u}).ρ).comp (Nodal.relabel (Nodal.coordinates m)))
    (Diamond.extendedMap Cplx.{u} C.J) ((Int.castRingHom Cplx.{u}).mapMatrix B.val).toLin'

theorem SeparatedDisc.one {X : RealLabels.RankedFermat C} {B : GL C.W ℤ}
    (h : SeparatedDisc X B) (hω : IsPrimitiveRoot ω m) : OneDisc X B :=
  Nodal.SeparatedLocalTurn.one h hω (Nodal.full_injective m)
end Circles

inductive EvenSeparatedPaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (X : ComplexPoints.Compass.Integral m Y.betti.W)
    (s₁ : ComplexPoints.Compass.AnalyticAt Y.L.j m) (b : ZMod m → GL Y.betti.W ℤ)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hv : X.Acts (fun i ↦ (b i).val))
    (hr : ∃ z : rootsOfUnity m (AlgebraicClosure K), Y.L.j z.val.val = ComplexPoints.Compass.unit m ∧
      X.Rotates ((Y.ranked hω).a (Circles.middle z)))
    (hn : Circles.SeparatedDisc (Y.ranked hω) (b 0))
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) X)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j X p),
        T.fermatComparisons (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        EvenPrecision (C:=Y.betti) T hω ∧
        EvenPeriodFibre (C:=Y.betti) T P M hω (Fintype.card ι))

def EvenFromSeparated (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenSeparatedPaths Q.family.inertiaSystem M m K ι ht dim ho he

theorem EvenFromSeparated.node {M : Rational.Models} (e : EvenFromSeparated.{u} M) :
    EvenFromNode.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,X,s₁,b,hω,hv,hrot,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ,.sheaves Y X s₁ b hω hv hrot (hnod.one hω) s t⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.Adelic.AnalyticTheory.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Z.Laws)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules)) (m₁ : Published.CuspidalModel.HeckeIndependence ((Z.classes U).forms.model U.rules))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : Tilt.InertialTensors.injection P ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromSeparated (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (e : RealCohomology.IntegralPencil.EvenFromSeparated.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_separated_turns : Boston.Inertial.{u,u} :=
  torsion_from_local_turns d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.node⟩ c' a₀ r e.node M

theorem away_from_separated_turns : Boston.FiniteImage.{u,u} :=
  away_from_local_turns d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.node⟩ c' a₀ r e.node M

theorem statements_from_separated_turns : Boston.FullResults.{u} :=
  statements_from_local_turns d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.node⟩ c' a₀ r e.node M

theorem witt_from_separated_turns : Deformation.FullWittCorollary.{u} :=
  witt_from_local_turns d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.node⟩ c' a₀ r e.node M
end BUFM.PositiveBG

end


end


-- MarkedOrbit
section



/-! # From one Milnor chart and a marked homology group to the nodal orbit -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical
open BUFM.Singular
universe u
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 410000
variable {m : ℕ} {I X E V : Type u} [TopologicalSpace X]
  [Field E] [AddCommGroup V] [Module E V] {B : LinearMap.BilinForm E V} {T : Module.End E V}
  {d : I → X ≃ₜ X}

def singularClasses (e : Betti E X (m-3) ≃ₗ[E] V) (ω : ℤ ≃+ H (VanishingSphere m) (m-3)) :
    Spheres (VanishingSphere m) X E V where
  push := operator e
  identity := operator_id e
  comp := operator_comp e
  cycle := cycle e ω
  natural := cycle_natural e ω

theorem degrees (e : Betti E X (m-3) ≃ₗ[E] V) (ω : ℤ ≃+ H (VanishingSphere m) (m-3)) :
    Degrees (singularClasses e ω) where
  homotopy f g h := cycle_homotopic e ω h
  degree h := ⟨degree ω h,cycle_degree e ω h⟩

def regions (A : Orbit d) (L : Orbit.Listing I) : Regions I X where
  U := A.set
  turn := A.turn L
  closed i := (d i).isClosedMap _ A.closed
  apart _ _ h _ hx := A.other h.symm hx
  stable i x hx := by rw [A.agrees L i hx];exact A.inside i hx
  fixed x h := A.off L.nodes x (fun i _ ↦ h i)

theorem local_eq (A : Orbit d) (L : Orbit.Listing I) (i : I) :
    (regions A L).localMap i = asContinuous (A.translate i) := by
  apply ContinuousMap.ext
  intro x
  by_cases hx : x ∈ A.set i
  · exact ((regions A L).inside (i:=i) (x:=x) hx).trans (A.agrees _ _ hx)
  exact ((regions A L).outside (i:=i) (x:=x) hx).trans (A.outside i hx).symm

/-- The marked group is integral homology, extended to E. The return map
of the based meridian is compared up to homotopy. One Picard–Lefschetz
calculation at the identity supplies the local sign. -/
structure MarkedOrbit (m : ℕ) (d : I → X ≃ₜ X) (B : LinearMap.BilinForm E V)
    (T : Module.End E V) where
  mark : Betti E X (m-3) ≃ₗ[E] V
  orientation : ℤ ≃+ H (VanishingSphere m) (m-3)
  tube : Orbit d
  order : Orbit.Listing I
  meridian : ∃ τ : C(X,X), operator mark τ = T ∧
    τ.Homotopic (asContinuous (tube.turn order))
  localFormula : ∃ (r : ℝ) (hr : 0 < r) (φ : MorseRegion m r ≃ₜ tube.U) (ε : E),
    (ε = 1 ∨ ε = -1) ∧
      Single B (operator mark (asContinuous tube.localTurn)) ε
        (cycle mark orientation (MorseRegion.vanishing hr.le φ))

namespace MarkedOrbit
variable (C : MarkedOrbit m d B T)

theorem total : operator C.mark (asContinuous (C.tube.turn C.order)) = T := by
  obtain ⟨τ,h,e⟩ := C.meridian
  exact (operator_homotopic C.mark e).symm.trans h

theorem chart (h : ∃ i, ∀ x, d i x = x) :
    OneChart m (regions C.tube C.order) (singularClasses C.mark C.orientation) B := by
  obtain ⟨i,hi⟩ := h
  have ht : (regions C.tube C.order).localMap i = asContinuous C.tube.localTurn := by
    rw [local_eq]
    apply ContinuousMap.ext
    exact C.tube.unit_turn hi
  have he : (regions C.tube C.order).U i = C.tube.U := C.tube.unit_region hi
  unfold OneChart
  refine ⟨i,?_⟩
  rw [ht,he]
  exact C.localFormula

def model (h : ∃ i, ∀ x, d i x = x) : Model m I B T where
  Space := X
  A := regions C.tube C.order
  H := singularClasses C.mark C.orientation
  total := C.total
  degree := degrees _ _
  one := C.chart h

end MarkedOrbit
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

end


-- OneMarking
section







/-! # One integral basis for the analytic return and the nodal chart -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical
open Matrix BUFM.Singular
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 490000
variable {m : ℕ} [NeZero m] {I J W : Type u}
    [Fintype J] [Fintype W] [DecidableEq W]


open BUFM.Singular.Fermat BUFM.Control.Adeles.Pieces

/-- The geometric input at a singular fibre is expressed over the integers.
The path families refer to one equivariant return on the actual fibre. -/
structure LocalComparison (D : PencilCharts.Frame m J W)
    {o : J} {d : I → Root m J} (h : CompleteList o d) (Q : Matrix W W ℤ) where
  orientation : ℤ ≃+ H (VanishingSphere m) (m-3)
  model : SymmetricReturn (move d)
  tour : PencilCharts.Tour (asContinuous model.full)
  sphere : Pair.SphereClass (m-3)
  patch : Pair.NormalChart (EuclideanSpace ℝ (Fin (m-1))) model.U (m-3)
  motion : patch.radial (asContinuous model.full)
  intersection : D.lattice.Thom patch orientation
    (MorseRegion.vanishing patch.pos.le patch.chart) Q

namespace LocalComparison
variable {D : PencilCharts.Frame m J W} {o : J} {d : I → Root m J}
    {h : CompleteList o d} {Q : Matrix W W ℤ} (C : LocalComparison D h Q)

def marked (E : Type u) [Field E] (hi : Function.Injective (fun i ↦ (d i).val)) :
    MarkedOrbit m (move d) (Diamond.extendedCup E Q)
      ((Int.castRingHom E).mapMatrix D.matrix.val).toLin' := by
  haveI : Finite I := finiteInventory (primitive m) d hi
  refine ⟨D.lattice.extended E,C.orientation,C.model.orbit h.origin,enumeration I,?_,?_⟩
  · refine ⟨asContinuous D.returning,D.lattice.matrix_extended D.returning E,?_⟩
    rw [SymmetricReturn.assembled]
    exact D.alongTour C.tour
  let φ := MorseRegion.vanishing C.patch.pos.le C.patch.chart
  let f := asContinuous (C.model.cut h.origin)
  have hf : Pair.Fixed (interior C.model.U)ᶜ f := C.model.supported h.origin
  have hp : C.patch.radial f := Pair.radial_local C.model h.origin C.patch C.motion
  have hv := D.lattice.geometric_variation C.patch C.orientation φ Q C.sphere hf hp
    (MorseRegion.contract C.patch.pos.le C.patch.chart) C.intersection
  obtain ⟨s,hs,hv'⟩ := D.lattice.signed_variation C.orientation φ Q f E hv
  exact ⟨C.patch.radius,C.patch.pos,C.patch.chart,s,hs,hv'⟩

end LocalComparison
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

end


-- GeometricReturn
section



/-! # The marked nodal orbit from a collar over the unpunctured disk -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical
open Matrix BUFM.Singular
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 490000
variable {m : ℕ} [NeZero m] {I J W : Type u}
    [Fintype J] [Fintype W] [DecidableEq W]


open BUFM.Singular.Fermat BUFM.Control.Adeles.Pieces

/-- The input contains no loop, monodromy matrix, variation or return map.
The disk lies in the full parameter plane and its centre is allowed to be singular. -/
structure GeometricComparison (D : PencilCharts.Frame m J W)
    {o : J} {d : I → Root m J} (_h : CompleteList o d) (Q : Matrix W W ℤ) where
  orientation : ℤ ≃+ H (VanishingSphere m) (m-3)
  sphere : Pair.SphereClass (m-3)
  circle : PencilCharts.SmallCircle.{u} m
  A : BUFM.Singular.Pieces (move d)
  P : BUFM.Singular.Charts (EuclideanSpace ℝ (Fin (m-1))) A (m-3)
  collar : PencilCharts.SmallCircle.DiskData circle D.card P
  intersection : D.lattice.Thom P.patch orientation
    (MorseRegion.vanishing P.patch.pos.le P.patch.chart) Q

namespace GeometricComparison
variable {D : PencilCharts.Frame m J W} {o : J} {d : I → Root m J}
    {h : CompleteList o d} {Q : Matrix W W ℤ} (C : GeometricComparison D h Q)

def comparison (C : GeometricComparison D h Q) (hi : Function.Injective (fun i ↦ (d i).val)) :
    LocalComparison D h Q := by
  haveI : Finite I := finiteInventory (primitive m) d hi
  exact {
    orientation := C.orientation
    model := BUFM.Singular.Fermat.assembled h C.A C.P.localTurn C.P.locks
    tour := PencilCharts.SmallCircle.tour C.circle D.card C.P C.collar
    sphere := C.sphere
    patch := C.P.patch
    motion := C.P.local_projection h.origin
    intersection := C.intersection }

def marked (C : GeometricComparison D h Q) (E : Type u) [Field E] (hi : Function.Injective (fun i ↦ (d i).val)) :
    MarkedOrbit m (move d) (Diamond.extendedCup E Q)
      ((Int.castRingHom E).mapMatrix D.matrix.val).toLin' := by
  exact (C.comparison hi).marked E hi

end GeometricComparison
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

end


-- ResiduePaths
section




/-! # The finite covers with reduction, arithmetic counts and their period tests -/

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

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle


inductive OddResiduePaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (s : ComplexPoints.Compass.AnalyticAt (ComplexPoints.Compass.geometric
      (hz.map_of_injective Q.subfield.injective)) D.m) (Y : OnProjective e N)
    (X : ComplexPoints.Compass.Integral D.m (Y.ops hz).W)
    (hd : X.Rotates (Y.ops hz).B.val)
    (hc : ∀ v, X.turn 0 v = (Y.ops hz).C.val *ᵥ v)
    (hb : (Y.ops hz).AtInfinity X)
    (hp : (Y.ops hz).LocalFibre)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X 2) (c : T.Tower),
        oddAtZero (Y.ops hz) Q T ∧
        oddAtPoints (Y.ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : FermatRank.ScalarChange.marked (Y.ops hz).j C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X ℓ) (c : T.Tower),
        oddAtZero (Y.ops hz) Q T ∧
        oddAtPoints (Y.ops hz) Q T ∧
        oddStalkPeriods (Y.ops hz) Q c R₀ H₀ h₀ P₀ hC)


theorem OddResiduePaths.separated (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddResiduePaths R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddSeparatedPaths R₀ H₀ h₀ P₀ Q hr hn d hz e := by
  rintro ⟨s,Y,X,hd,hc,hb,hp,t,w⟩
  refine .sheaves s Y X hd hc hb hp ?_ ?_
  · obtain ⟨T,c,u,v⟩ := t
    exact ⟨T,u.central c,v.precision c⟩
  obtain ⟨C,r,hC,b,g⟩ := w
  refine ⟨C,r,hC,b,?_⟩
  intro ℓ inst h₁ h₂ h₃
  obtain ⟨T,c,u,v,z⟩ := g ℓ h₁ h₂ h₃
  exact ⟨T,u.central c,v.precision c,z.graded⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromResidues (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddResiduePaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromResidues.separated {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromResidues T H) : OddFromSeparated T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddResiduePaths.separated _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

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

open Dwork.DualPair.Integral.NodalOrbit Dwork.Fermat


inductive EvenResiduePaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (X : ComplexPoints.Compass.Integral m Y.betti.W)
    (s₁ : ComplexPoints.Compass.AnalyticAt Y.L.j m) (b : ZMod m → GL Y.betti.W ℤ)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hv : X.Acts (fun i ↦ (b i).val))
    (hr : ∃ z : rootsOfUnity m (AlgebraicClosure K), Y.L.j z.val.val = ComplexPoints.Compass.unit m ∧
      X.Rotates ((Y.ranked hω).a (Circles.middle z)))
    (hn : Circles.SeparatedDisc (Y.ranked hω) (b 0))
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) X)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j X p) (c : T.Tower),
        T.fermatAtZero (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        evenAtPoints (C:=Y.betti) T hω ∧
        evenStalkPeriods (C:=Y.betti) c P M hω (Fintype.card ι))

def EvenFromResidues (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenResiduePaths Q.family.inertiaSystem M m K ι ht dim ho he


theorem EvenFromResidues.separated {M : Rational.Models} (e : EvenFromResidues.{u} M) :
    EvenFromSeparated.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,X,s₁,b,hω,hv,hrot,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  refine ⟨Q,hQ,.sheaves Y X s₁ b hω hv hrot hnod s ?_⟩
  intro p inst hp₁ hp₂
  obtain ⟨T,c,z,u,v,w⟩ := t p hp₁ hp₂
  exact ⟨T,z.comparisons hm ho c,u,v.precision hm ho c,w.periods⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- PencilBall
section




/-! # Monomial translates of one quadratic block in the full pencil -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical
open Matrix BUFM.Singular
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.ComplexPoints.Compass
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 490000
variable {m : ℕ} [NeZero m] {I J W : Type u}
    [Fintype J] [Fintype W] [DecidableEq W]


open BUFM.Singular.Fermat BUFM.Control.Adeles.Pieces

open BUFM.Singular.Pair.Rotation
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open PencilCharts
variable {o : J} {d : I → Root m J} (h : CompleteList o d)
local notation "E₀" => EuclideanSpace ℝ (Fin (m-1))
local notation "X₀" => BUFM.Singular.Fermat.Fibre m J
local notation "Y₀" => Pencil.Variety id m J

/-- The intersection pairing on the marked central fibre, tested on disk
bundles. No path, singular fibre or return map occurs here. -/
def Intersection (D : PencilCharts.Frame m J W) (Q : Matrix W W ℤ) : Prop :=
  ∀ (U : Set X₀), IsClosed U → ∀ (P : Pair.NormalChart E₀ U (m-3)),
    (∀ x : U, x.val ∉ interior U → ‖(P.chart.symm x).val.2‖ = P.radius) →
    ∀ ω : ℤ ≃+ H (VanishingSphere m) (m-3),
      D.lattice.Thom P ω (MorseRegion.vanishing P.pos.le P.chart) Q

def diagonalBlock (h : CompleteList o d) (i : I) : C(Y₀,Y₀) :=
  Pencil.act id (d i) (Equiv.refl _) (h.product i)

def blockPermutation (m : ℕ) [NeZero m] (s : Equiv.Perm J) :
    C(Pencil.Variety id m J,Pencil.Variety id m J) :=
  Pencil.act id ⟨fun _ ↦ 1,fun _ ↦ one_pow _⟩ s (by simp)

/-- A Morse block at the critical point with all coordinates equal and a
trivialization of its translated exterior over an unpunctured disk. -/
structure PencilBall (h : CompleteList o d) where
  circle : SmallCircle.{u} m
  block : MorseBall E₀ (Pencil.parameter id m J) (diskAtOne circle.radius)
  apart : block.apart (diagonalBlock h)
  outside : block.Product (diagonalBlock h)

namespace PencilBall
variable {h} (B : PencilBall h)

def reference (hc : Fintype.card J = m) :
    X₀ ≃ₜ LocalSystem.Over (Pencil.parameter id m J) (diskAtOne B.circle.radius (circlePoint 0)) :=
  (B.circle.reference hc).trans (Pencil.fullFibre (partition.{u} m).opened (B.circle.parameterLoop 0))

theorem natural (hc : Fintype.card J = m) (c : Root m J) (s : Equiv.Perm J)
    (hp : ∏ i, c.val i = 1) (x : X₀) :
    Pencil.act id c s hp (B.reference hc x).val = (B.reference hc (auto c s x)).val :=
  Pencil.whole_natural hc (partition.{u} m).opened (regularValues.{u} m) (partition.{u} m).main.inside
    (zero.{u} m) (Analytic.Radial.slit_star _) (a:=B.circle.parameterLoop 0) B.circle.entry c s hp x

theorem translated (hc : Fintype.card J = m) (i : I) (x : X₀) :
    diagonalBlock h i (B.reference hc x).val = (B.reference hc (move d i x)).val :=
  B.natural hc _ _ (h.product i) x

def preserved (s : Equiv.Perm J) : Prop :=
  ∀ y : LocalSystem.Over (Pencil.parameter id m J) (diskAtOne B.circle.radius (circlePoint 0)),
    y ∈ Set.range B.block.site ↔ blockPermutation m s y.val ∈ Set.range (fun z ↦ (B.block.site z).val)

theorem stable (hc : Fintype.card J = m) {s : Equiv.Perm J} (e : B.preserved s) (x : X₀) :
    x ∈ B.block.region (B.reference hc) ↔ perm m s x ∈ B.block.region (B.reference hc) :=
  B.block.region_invariant (ρ:=B.reference hc) _ (blockPermutation m s)
    (B.natural hc ⟨fun _ ↦ 1,fun _ ↦ one_pow _⟩ s (by simp)) e x

end PencilBall

end BUFM.Dwork.DualPair.Integral.NodalOrbit
end
end


-- MarkedFermat
section



/-! # Markings on the projective reference fibre and their action on the Milnor regions -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 430000
namespace NodalOrbit
variable {I E V : Type u} [Field E] [AddCommGroup V] [Module E V]
open Fermat Matching Diagonal Control.Adeles.Pieces
variable {O ι : Type u} [CommRing O] [Fintype ι] {m : ℕ} [NeZero m]
  {s : ι → ZMod m} {f : O →+* E} {i₀ : Slots s} {B : LinearMap.BilinForm E V}
  {ρ : symmetry s O →* Module.End E V} {T : Module.End E V}


open BUFM.Singular.Fermat

def label (i₀ : Slots s) (a : E ≃+* ℂ) (x : ChartPoints i₀ E) : Root m (Slots s) :=
  ⟨Splitting.coordinates i₀ a x, ((Splitting.chartCatalogue i₀ a).nodes x).power⟩

theorem inventory (i₀ : Slots s) (a : E ≃+* ℂ) : CompleteList i₀ (label i₀ a) where
  anchor i := ((Splitting.chartCatalogue i₀ a).nodes i).anchor
  product i := ((Splitting.chartCatalogue i₀ a).nodes i).prod
  full z hz hp := by
    obtain ⟨i,hi⟩ := (Splitting.chartCatalogue i₀ a).total z.val ⟨hz,z.property,hp⟩
    exact ⟨i,Subtype.ext hi⟩

def coeff (a : E ≃+* ℂ) (f : O →+* E) (g : symmetry s O) : Root m (Slots s) :=
  ⟨fun j ↦ a (nodeCoordinate f (g.val j)), fun j ↦ by rw [←map_pow,coordinate_power,map_one]⟩

abbrev pull (a : E ≃+* ℂ) (f : O →+* E) (g : symmetry s O) :=
  BUFM.Singular.Fermat.inverse (coeff a f g) (Equiv.refl _)

abbrev Marking (i₀ : Slots s) (a : E ≃+* ℂ) (B : LinearMap.BilinForm E V)
    (T : Module.End E V) := MarkedOrbit m (move (label i₀ a)) B T

variable {a : E ≃+* ℂ}

def diagonalLaw (C : Marking i₀ a B T) (f : O →+* E)
    (ρ : symmetry s O →* Module.End E V) : Prop :=
  ∀ g, BUFM.Singular.operator C.mark (asContinuous (diag (pull a f g))) = ρ g

theorem diagonalLaw.natural {C : Marking i₀ a B T} (hdiag : diagonalLaw C f ρ) :
    Equivariant f ρ (C.model (inventory i₀ a).origin) := by
  intro g x y h
  have hl : ∀ j, (label i₀ a y).val j * (coeff a f g).val j =
      (label i₀ a x).val j * (coeff a f g).val i₀ := by
    intro j
    simpa only [map_mul] using congrArg a (h j)
  obtain ⟨b,hb,he⟩ := inverse_label i₀ hl
  refine ⟨diag (pull a f g),hdiag g,?_,?_⟩
  · exact C.tube.image (diag (pull a f g)) (i:=x) (j:=y) (diag_mul hb he)
  exact (inventory i₀ a).commutes (i:=x) (j:=y) hb he C.tube C.order

def AtFermat (e : E ≃+* ℂ) (f : O →+* E) (i₀ : Slots s) (B : LinearMap.BilinForm E V)
    (ρ : symmetry s O →* Module.End E V) (T : Module.End E V) : Prop :=
  OrdinaryChart i₀ E → Splitting.Separated m i₀ (Splitting.coordinates i₀ e) →
    ∃ C : Marking i₀ e B T, diagonalLaw C f ρ

theorem AtFermat.toLocal (h : AtFermat a f i₀ B ρ T) : LocalGeometry a f i₀ B ρ T := by
  intro ho hs
  obtain ⟨C,hC⟩ := h ho hs
  exact ⟨_,hC.natural⟩
end NodalOrbit
end BUFM.Dwork.DualPair.Integral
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

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

namespace Operators

def FermatFibre (O : Operators e hz) : Prop :=
  Integral.NodalOrbit.AtFermat (s:=labels D e) (E:=Cplx.{u}) (V:=O.W → Cplx.{u})
    std (std.symm.toRingHom.comp O.j) (Sum.inl O.i : Slots (labels D e))
    (Diamond.extendedCup Cplx.{u} O.J.val) O.diagonalBetti O.punctureBetti

omit [NumberField N] [DecidableEq ι] in

theorem FermatFibre.toLocal (h : O.FermatFibre) : O.LocalFibre :=
  Integral.NodalOrbit.AtFermat.toLocal h
end Operators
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

open Dwork.DualPair.Integral.NodalOrbit Dwork.Fermat

namespace Circles.Nodal
variable {α O E V : Type u} [Fintype α] [Field O] [Field E] [AddCommGroup V] [Module E V]
  {s : α → ZMod m} {e : Fin m ≃ Slots s} {f : O →+* E}
  {B : LinearMap.BilinForm E V} {ρ : symmetry s O →* Module.End E V}
  {R T : Module.End E V}


open BUFM.Singular.Fermat

def FermatTurn (e : Fin m ≃ Slots s) (a : E ≃+* ℂ)
    (f : O →+* E) (B : LinearMap.BilinForm E V)
    (ρ : symmetry s O →* Module.End E V) (R T : Module.End E V) : Prop :=
  let i₀ := e (Mirror.center m)
  OrdinaryChart i₀ E →
    Dwork.DualPair.Integral.NodalOrbit.Splitting.Separated m i₀
      (Dwork.DualPair.Integral.NodalOrbit.Splitting.coordinates i₀ a) →
    ∃ C : Marking i₀ a B T,
      diagonalLaw C f ρ ∧
      BUFM.Singular.operator C.mark (asContinuous (perm m (reverseSlots e))) = R ∧
      ∀ z, z ∈ C.tube.U ↔ perm m (reverseSlots e) z ∈ C.tube.U

theorem FermatTurn.toSeparated {a : E ≃+* ℂ}
    (h : FermatTurn e a f B ρ R T) : SeparatedLocalTurn e a f B ρ R T := by
  intro ho hs
  let i₀ := e (Mirror.center m)
  obtain ⟨D,hd,hR,hu⟩ := h ho hs
  refine ⟨_,hd.natural,?_⟩
  intro x y hh
  have eq (j : Slots s) :
      (label i₀ a x).val (reverseSlots e j) = (label i₀ a y).val j := by
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [reverse_on]
    exact (congrArg a (hh i)).symm
  exact ⟨perm m (reverseSlots e), hR, D.tube.sends _ (i:=x) (j:=y)
    (perm_diag (reverseSlots e) eq) hu⟩
end Circles.Nodal

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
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

open Dwork.DualPair.Integral.NodalOrbit Dwork.Fermat

namespace Circles

def FermatDisc (X : RealLabels.RankedFermat C) (B : GL C.W ℤ) : Prop :=
  Nodal.FermatTurn (Nodal.coordinates m) std (std.symm.toRingHom.comp X.j)
    (Diamond.extendedCup Cplx.{u} C.Q.val)
    ((linear (C.stalk Cplx.{u}).ρ).comp (Nodal.relabel (Nodal.coordinates m)))
    (Diamond.extendedMap Cplx.{u} C.J) ((Int.castRingHom Cplx.{u}).mapMatrix B.val).toLin'


theorem FermatDisc.toSeparated {X : RealLabels.RankedFermat C} {B : GL C.W ℤ}
    (h : FermatDisc X B) : SeparatedDisc X B :=
  Nodal.FermatTurn.toSeparated h
end Circles
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end
