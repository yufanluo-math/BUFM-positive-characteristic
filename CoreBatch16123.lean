import CoreBatch16117


-- NodalOrbit
section


/-! # Picard–Lefschetz transport on the nodal orbit at one -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 430000
namespace NodalOrbit
variable {I E V : Type u} [Field E] [AddCommGroup V] [Module E V]

/-- The image of the integral vanishing homology at one point.
The image can be zero. -/
def Generated (D : AddSubgroup V) (x : V) : Prop := D = AddSubgroup.zmultiples x

theorem Generated.mem {D : AddSubgroup V} {x : V} (h : Generated D x) : x ∈ D := by
  rw [show D = _ from h]
  exact AddSubgroup.mem_zmultiples _

theorem Generated.image {D F : AddSubgroup V} {x : V} (h : Generated D x)
    {a : Module.End E V} (e : a '' (D : Set V) = F) : Generated F (a x) := by
  apply AddSubgroup.ext
  intro v
  change v ∈ (F : Set V) ↔ _
  rw [←e,show D = _ from h,AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    exact ⟨m,(map_zsmul a m x).symm⟩
  rintro ⟨m,rfl⟩
  exact ⟨m • x,AddSubgroup.mem_zmultiples_iff.mpr ⟨m,rfl⟩,map_zsmul a m x⟩

theorem Generated.sign [CharZero E] {D : AddSubgroup V} {x y : V} (hx : Generated D x)
    (hy : Generated D y) : x = y ∨ x = -y := by
  have h := hx.mem
  have h' := hy.mem
  rw [show D = _ from hy,AddSubgroup.mem_zmultiples_iff] at h
  rw [show D = _ from hx,AddSubgroup.mem_zmultiples_iff] at h'
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := h'
  by_cases hz : y = 0
  · left
    rw [←hm,hz,smul_zero]
  have one : n * m = 1 := by
    have e : (n*m-1) • y = 0 := by rw [sub_smul,MulAction.mul_smul,hm,hn,one_smul,sub_self]
    rw [← Int.cast_smul_eq_zsmul E] at e
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp ((smul_eq_zero.mp e).resolve_right hz))
  have hu : IsUnit m := isUnit_of_mul_eq_one m n (by rw [mul_comm,one])
  rw [←hm]
  rcases Int.isUnit_iff.mp hu with hp|hn'
  · left; rw [hp,one_smul]
  right; rw [hn',neg_smul,one_smul]

variable {B : LinearMap.BilinForm E V} {T : Module.End E V}

def Single (B : LinearMap.BilinForm E V) (L : Module.End E V) (ε : E) (x : V) : Prop :=
  ∀ v, L v = v + (ε * B v x) • x

theorem Single.transport {P L L' : Module.End E V} {ε : E} {x : V}
    (h : Single B L ε x) (hs : Function.Surjective P)
    (hb : ∀ v w, B (P v) (P w) = B v w)
    (e : ∀ v, L' (P v) = P (L v)) : Single B L' ε (P x) := by
  intro v
  obtain ⟨u,rfl⟩ := hs v
  rw [e,h,map_add,map_smul,hb]

theorem Single.disjoint {L : Module.End E V} {ε : E} {x y : V}
    (h : Single B L ε x) (hs : ε = 1 ∨ ε = -1)
    (e : L y = y) : B y x = 0 := by
  have hh : ε ≠ 0 := by rcases hs with h'|h' <;> simp [h']
  by_cases hz : x = 0
  · rw [hz,map_zero]
  rw [h,add_eq_left,smul_eq_zero] at e
  exact (mul_eq_zero.mp (e.resolve_right hz)).resolve_left hh

def turns (L : I → Module.End E V) (l : List I) (v : V) : V :=
  l.foldr (fun i x ↦ L i x) v

/-- Decompose the turn into local maps supported in disjoint balls.
Only one of these maps is specified by a Picard–Lefschetz formula. -/
structure Discs (B : LinearMap.BilinForm E V) (T : Module.End E V) (I : Type u) where
  D : I → AddSubgroup V
  L : I → Module.End E V
  outside : ∀ i j, i ≠ j → ∀ x ∈ D j, L i x = x
  product : ∃ l : List I, l.Nodup ∧ (∀ i, i ∈ l) ∧ ∀ v, T v = turns L l v
  single : ∃ (i : I) (x : V) (ε : E), (ε = 1 ∨ ε = -1) ∧
    Generated (D i) x ∧ Single B (L i) ε x

def Discs.carries (A : Discs B T I) (P : Module.End E V) (i j : I) : Prop :=
  P '' (A.D i : Set V) = A.D j ∧ ∀ v, A.L j (P v) = P (A.L i v)

variable {B : LinearMap.BilinForm E V} {T : Module.End E V}

namespace Discs
variable (A : Discs B T I)

theorem expand {ε : E} {d : I → V} (hd : ∀ i, Generated (A.D i) (d i))
    (hl : ∀ i, Single B (A.L i) ε (d i)) (v : V) (l : List I) (hu : l.Nodup) :
    turns A.L l v = v + ∑ i ∈ l.toFinset, (ε * B v (d i)) • d i := by
  induction l with
  | nil => simp [turns]
  | cons i l ih =>
    obtain ⟨hi,hne⟩ := List.nodup_cons.mp hu
    have hi' : i ∉ l.toFinset := fun h ↦ hi (List.mem_toFinset.mp h)
    change A.L i (turns A.L l v) = _
    rw [ih hne,map_add,hl i v,List.toFinset_cons,Finset.sum_insert hi',add_assoc]
    rw [add_right_inj,add_right_inj,map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have e : i ≠ j := by rintro rfl; exact hi' hj
    rw [map_smul,A.outside i j e _ (hd j).mem]

def transitive : Prop :=
  ∀ i j, ∃ P : Module.End E V, A.carries P i j ∧ Function.Surjective P ∧
    ∀ v w, B (P v) (P w) = B v w

theorem common (h : A.transitive) :
    ∃ (ε : E) (d : I → V), (ε = 1 ∨ ε = -1) ∧
      (∀ i, Generated (A.D i) (d i)) ∧
      (∀ i, Single B (A.L i) ε (d i)) := by
  obtain ⟨i,x,ε,he,hx,hs⟩ := A.single
  choose P hp hf hb using h i
  exact ⟨ε,fun j ↦ P j x, he, fun j ↦ hx.image (hp j).1,
    fun j ↦ hs.transport (hf j) (hb j) (hp j).2⟩

theorem assemble [Fintype I] [CharZero E] (h : A.transitive) :
    ∃ (d : I → V) (ε : E), (ε = 1 ∨ ε = -1) ∧
      (∀ i j, i ≠ j → B (d i) (d j) = 0) ∧
      (∀ P : Module.End E V, ∀ i j, P '' (A.D i : Set V) = A.D j →
        P (d i) = d j ∨ P (d i) = - d j) ∧
      ∀ v, T v = v + ∑ i, (ε * B v (d i)) • d i := by
  obtain ⟨ε,d,he,hd,hl⟩ := A.common h
  refine ⟨d,ε,he,?_,?_,?_⟩
  · exact fun i j hij ↦ (hl j).disjoint he (A.outside j i hij.symm _ (hd i).mem)
  · exact fun P i j hp ↦ ((hd i).image hp).sign (E:=E) (hd j)
  obtain ⟨l,hl',ht,hm⟩ := A.product
  have htop : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i ↦ List.mem_toFinset.mpr (ht i)
  intro v
  rw [hm,A.expand hd hl v l hl',htop]
end Discs
end NodalOrbit
end BUFM.Dwork.DualPair.Integral
end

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

def Natural (f : O →+* E) (ρ : symmetry s O →* Module.End E V)
    (A : Discs B T (ChartPoints i₀ E)) : Prop :=
  ∀ (g : symmetry s O) (x y : ChartPoints i₀ E),
    (∀ j, y.val j * nodeCoordinate f (g.val j) = x.val j * nodeCoordinate f (g.val i₀)) →
      A.carries (ρ g) x y

def AtOne (f : O →+* E) (i₀ : Slots s) (B : LinearMap.BilinForm E V)
    (ρ : symmetry s O →* Module.End E V) (T : Module.End E V) : Prop :=
  OrdinaryChart i₀ E → ∃ A : Discs B T (ChartPoints i₀ E), Natural f ρ A

theorem Natural.reach [IsDomain O] [CharZero E] {ζ : O}
    {A : Discs B T (ChartPoints i₀ E)} (h : Natural f ρ A) (hζ : IsPrimitiveRoot ζ m)
    (hf : Function.Injective f) (hs : Function.Injective s) :
    ∀ x y, ∃ g, A.carries (ρ g) x y := by
  let e := chartEquiv hζ hf i₀
  intro x y
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  obtain ⟨g,hg⟩ := pullNode_onto hs i₀ (v/u)
  have hu : pullNode hs i₀ g * u = v := by rw [hg,div_mul_cancel]
  refine ⟨g,h g _ _ ?_⟩
  rw [←hu]
  exact pullNode_coordinates hs f g u

theorem Natural.transitive [IsDomain O] [CharZero E] {ζ : O}
    {A : Discs B T (ChartPoints i₀ E)} (h : Natural f ρ A) (hζ : IsPrimitiveRoot ζ m)
    (hf : Function.Injective f) (hs : Function.Injective s)
    (hb : ∀ g x y, B (ρ g x) (ρ g y) = B x y) : A.transitive := by
  intro x y
  obtain ⟨g,hg⟩ := h.reach hζ hf hs x y
  refine ⟨ρ g,hg,fun v ↦ ⟨ρ g⁻¹ v,?_⟩,hb g⟩
  rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one]
  rfl

theorem AtOne.variation [IsDomain O] [CharZero E] {ζ : O}
    (h : AtOne f i₀ B ρ T) (hζ : IsPrimitiveRoot ζ m)
    (hf : Function.Injective f) (hs : Function.Injective s)
    (hb : ∀ g x y, B (ρ g x) (ρ g y) = B x y) : GeometricVariation f i₀ B ρ T := by
  intro h₁ inst
  obtain ⟨A,ha⟩ := h h₁
  obtain ⟨d,ε,he,ho,hd,ht⟩ := A.assemble (ha.transitive hζ hf hs hb)
  exact ⟨d,ε,he,ho,fun g x y hy ↦ hd _ x y (ha g x y hy).1,ht⟩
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

def OneNode (O : Operators e hz) : Prop :=
  AtOne (s:=labels D e) (E:=Cplx.{u}) (V:=O.W → Cplx.{u})
    (std.symm.toRingHom.comp O.j) (Sum.inl O.i : Slots (labels D e))
    (Diamond.extendedCup Cplx.{u} O.J.val) O.diagonalBetti O.punctureBetti

omit [NumberField N] [DecidableEq ι] in
theorem OneNode.variation (h : O.OneNode) : O.LocalVariation := by
  refine AtOne.variation h hz (std.symm.toRingHom.comp O.j).injective
    ((Dwork.exponent_inj D.odd D.size).comp e.injective) ?_
  exact fun g x y ↦
    (Diamond.extended_pairing_iff (J:=O.J.val) (A:=O.a g.val) Cplx.{u}).mpr (O.cup g.val) x y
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

def OneLocalTurn (e : Fin m ≃ Slots s) (f : O →+* E) (B : LinearMap.BilinForm E V)
    (ρ : symmetry s O →* Module.End E V) (R T : Module.End E V) : Prop :=
  OrdinaryChart (e (Mirror.center m)) E →
    ∃ A : Discs B T (ChartPoints (e (Mirror.center m)) E),
      Natural f ρ A ∧ ∀ x y : ChartPoints (e (Mirror.center m)) E,
        (∀ i, y.val (e i) = x.val (e i.rev)) → ∀ v ∈ A.D x, R v ∈ A.D y

theorem OneLocalTurn.variation [CharZero E] {ζ : O}
    (h : OneLocalTurn e f B ρ R T) (hζ : IsPrimitiveRoot ζ m) (hs : Function.Injective s)
    (hb : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hr : ∀ v, R (R v) = v) :
    WithReversal e f B ρ R T := by
  intro ho inst
  obtain ⟨A,ha,hR⟩ := h ho
  obtain ⟨d,ε,he,hd,hn,hv⟩ := A.assemble (ha.transitive hζ f.injective hs hb)
  refine ⟨d,ε,he,hd,fun g x y hy ↦ hn _ x y (ha g x y hy).1,?_,hv⟩
  intro x y hxy
  apply hn R x y
  ext v
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact hR x y hxy t ht
  intro hy
  have hyx (i) : x.val (e i) = y.val (e (Fin.rev i)) := by rw [hxy,Fin.rev_rev]
  exact ⟨R v,hR y x hyx _ hy,hr v⟩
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

def OneDisc (X : RealLabels.RankedFermat C) (B : GL C.W ℤ) : Prop :=
  Nodal.OneLocalTurn (Nodal.coordinates m) (std.symm.toRingHom.comp X.j)
    (Diamond.extendedCup Cplx.{u} C.Q.val)
    ((linear (C.stalk Cplx.{u}).ρ).comp (Nodal.relabel (Nodal.coordinates m)))
    (Diamond.extendedMap Cplx.{u} C.J) ((Int.castRingHom Cplx.{u}).mapMatrix B.val).toLin'

theorem OneDisc.all [CharZero K] {X : RealLabels.RankedFermat C} {B : GL C.W ℤ}
    (h : OneDisc X B) (hω : IsPrimitiveRoot ω m) : NodalAtOne X B := by
  refine Nodal.OneLocalTurn.variation h hω (Nodal.full_injective m) ?_ ?_
  · intro g x y
    let a := Nodal.relabel (Nodal.coordinates m) g
    exact (Diamond.extended_pairing_iff (J:=C.Q.val) (A:=C.a a) Cplx.{u}).mpr (C.cup a) x y
  intro v
  let r : Matrix C.W C.W ℤ →+* Matrix C.W C.W Cplx.{u} := (Int.castRingHom Cplx.{u}).mapMatrix
  change (r C.J) *ᵥ ((r C.J) *ᵥ v) = v
  rw [Matrix.mulVec_mulVec,←map_mul,C.inv,map_one,Matrix.one_mulVec]
end Circles

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end


end


-- LocalTurns
section


/-! # Local monodromies of the two pencils from a single point of the singular fibre -/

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

inductive OddNodePaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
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
    (hp : (Y.ops hz).OneNode)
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

theorem OddNodePaths.graded (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddNodePaths R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddGradedPaths R₀ H₀ h₀ P₀ Q hr hn d hz e := by
  rintro ⟨s,Y,X,hd,hc,hb,hp,t,w⟩
  exact .sheaves s Y X hd hc hb hp.variation t w

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromNode (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddNodePaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromNode.graded {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromNode T H) : OddFromGraded T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddNodePaths.graded _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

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

inductive EvenNodePaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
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
    (hn : Circles.OneDisc (Y.ranked hω) (b 0))
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) X)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (T : Levels Y.L.j X p),
        T.fermatComparisons (RingHom.id _) (Y.entire hω).a Y.L.Q.val ∧
        Y.overBase T ∧
        EvenPrecision (C:=Y.betti) T hω ∧
        EvenPeriodFibre (C:=Y.betti) T P M hω (Fintype.card ι))

def EvenFromNode (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenNodePaths Q.family.inertiaSystem M m K ι ht dim ho he

theorem EvenFromNode.precision {M : Rational.Models} (e : EvenFromNode.{u} M) :
    EvenFromPrecision.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,X,s₁,b,hω,hv,hrot,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ,.sheaves Y X s₁ b hω hv hrot (hnod.all hω) s t⟩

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
      CharacterPair.OddFromNode (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags (Z.classes U).forms.realizations).core ((Z.classes U).forms.model U.rules))
    (e : RealCohomology.IntegralPencil.EvenFromNode.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_local_turns : Boston.Inertial.{u,u} :=
  torsion_from_adelic_spaces d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.graded⟩ c' a₀ r e.precision M

theorem away_from_local_turns : Boston.FiniteImage.{u,u} :=
  away_from_adelic_spaces d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.graded⟩ c' a₀ r e.precision M

theorem statements_from_local_turns : Boston.FullResults.{u} :=
  statements_from_adelic_spaces d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.graded⟩ c' a₀ r e.precision M

theorem witt_from_local_turns : Deformation.FullWittCorollary.{u} :=
  witt_from_adelic_spaces d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.graded⟩ c' a₀ r e.precision M
end BUFM.PositiveBG

end


end


-- MorsePencil
section


/-! # A common perturbation of the projective Dwork pencil with separate critical values -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical Topology
open Filter
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 580000
namespace Splitting
variable {I J : Type u} [Fintype I] [Fintype J] {m : ℕ} {o : I}

def linear (a x : I → ℂ) : ℂ := ∑ i, a i * x i

theorem perturbation (S : Finset (I → ℂ)) (hS : ∀ x ∈ S, x ≠ 0) :
    ∃ a : I → ℂ, ∀ x ∈ S, linear a x ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨a,ha⟩ := ih (fun y hy ↦ hS y (Finset.mem_insert_of_mem hy))
    by_cases hc : linear a x ≠ 0
    · exact ⟨a,fun y hy ↦ (Finset.mem_insert.mp hy).elim (fun e ↦ e.symm ▸ hc) (ha y)⟩
    push_neg at hc
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hS x (Finset.mem_insert_self _ _) (funext h)
    let r (z : ℂ) (i : I) := a i + if i = j then z else 0
    have formula (z : ℂ) (y : I → ℂ) : linear (r z) y = linear a y + z * y j := by
      simp [linear,r,add_mul,Finset.sum_add_distrib,ite_mul]
    have early : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), ∀ y ∈ S, linear (r z) y ≠ 0 := by
      refine (S.eventually_all).mpr ?_
      intro y hy
      have hh : Continuous (fun z : ℂ ↦ linear a y + z * y j) := by fun_prop
      have he := hh.continuousAt (x:=0) |>.eventually_ne (show linear a y + 0 * y j ≠ 0 by simpa using ha y hy)
      simpa only [formula] using he.filter_mono (nhdsWithin_le_nhds (s:={(0 : ℂ)}ᶜ))
    obtain ⟨z,hz,h⟩ := (eventually_mem_nhdsWithin.and early).exists
    refine ⟨r z,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|h'
    · rw [formula,hc,zero_add]
      exact mul_ne_zero hz hj
    exact h y h'

theorem separating {d : J → I → ℂ} (hd : Function.Injective d) :
    ∃ a : I → ℂ, Function.Injective (fun j ↦ linear a (d j)) := by
  let s := (Finset.univ : Finset J).offDiag.image fun p ↦ d p.1 - d p.2
  have h : ∀ x ∈ s, x ≠ 0 := by
    intro x hx
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hx
    exact sub_ne_zero.mpr (hd.ne (Finset.mem_offDiag.mp hij).2.2)
  obtain ⟨a,ha⟩ := perturbation s h
  refine ⟨a,?_⟩
  intro i j e
  by_contra ne
  have h' := ha (d i - d j) (Finset.mem_image.mpr ⟨(i,j),by simp [ne],rfl⟩)
  apply h'
  simpa only [linear,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib] using sub_eq_zero.mpr e

abbrev Variables (I : Type u) := ℂ × (I → ℂ)

def origin (I : Type u) : Variables I := (0,1)

/-- The parameter is the o-coordinate. At a node d the remaining
coordinates of the point in the affine chart are dᵢ yᵢ. -/
def point (o : I) (d y : I → ℂ) (i : I) := if i = o then 1 else d i * y i

def deformation (o : I) (a d y : I → ℂ) : ℂ := linear a (point o d y)

/-- A transverse parameter and all critical equations on the torus. -/
def equations (m : ℕ) (o : I) (a d : I → ℂ) (w : Variables I) : Variables I :=
  (w.1, fun i ↦
    if i = o then
      (∑ j, w.2 j ^ m) + 1 - w.2 o ^ m - m * (∏ j, w.2 j) + w.1 * deformation o a d w.2
    else
      m * w.2 i ^ m - m * (∏ j, w.2 j) + w.1 * (a i * d i * w.2 i))

theorem deformation_one (a : I → ℂ) {d : I → ℂ} (hd : d o = 1) :
    deformation o a d 1 = linear a d := by
  have he : point o d 1 = d := by
    funext i
    by_cases h : i = o
    · simp [point,h,hd]
    simp [point,h]
  rw [deformation,he]

theorem equations_origin (hc : Fintype.card I = m) (o : I) (a d : I → ℂ) :
    equations m o a d (origin I) = 0 := by
  refine Prod.ext rfl ?_
  funext i
  by_cases h : i = o <;> simp [equations,origin,h,hc]

theorem smooth_deformation (o : I) (a d : I → ℂ) :
    ContDiff ℂ 1 (deformation o a d) := by
  unfold deformation linear
  apply ContDiff.sum
  intro i _
  by_cases h : i = o
  · simp only [point,h,if_true]; exact contDiff_const
  simp only [point,if_neg h]
  exact contDiff_const.mul (contDiff_const.mul (contDiff_apply ℂ ℂ _))

theorem smooth (m : ℕ) (o : I) (a d : I → ℂ) :
    ContDiff ℂ 1 (equations m o a d) := by
  have hx (j : I) : ContDiff ℂ 1 (fun w : Variables I ↦ w.2 j) :=
    (contDiff_apply ℂ ℂ j).comp contDiff_snd
  have hp : ContDiff ℂ 1 (fun w : Variables I ↦ ∏ j, w.2 j) := by
    apply contDiff_prod
    intro i _
    exact hx i
  unfold equations
  refine contDiff_fst.prodMk (contDiff_pi.mpr ?_)
  intro i
  have hh : ContDiff ℂ 1 (fun w : Variables I ↦ deformation o a d w.2) :=
    (smooth_deformation o a d).comp contDiff_snd
  by_cases h : i = o
  · simp only [if_pos h]
    have hsum : ContDiff ℂ 1 (fun w : Variables I ↦ ∑ j, w.2 j ^ m) :=
      ContDiff.sum fun j _ ↦ (hx j).pow m
    exact (((hsum.add contDiff_const).sub ((hx o).pow m)).sub
      (contDiff_const.mul hp)).add (contDiff_fst.mul hh)
  simp only [if_neg h]
  exact ((contDiff_const.mul ((hx i).pow m)).sub (contDiff_const.mul hp)).add
    (contDiff_fst.mul (contDiff_const.mul (hx i)))

def ray (v : Variables I) (z : ℂ) : Variables I :=
  (z*v.1, fun i ↦ 1 + z*v.2 i)

omit [Fintype I] in
theorem first_axis (v : Variables I) :
    HasDerivAt (fun z ↦ (ray v z).1) v.1 0 := by
  simpa only [ray,one_mul] using (hasDerivAt_id' (0 : ℂ)).mul_const v.1

omit [Fintype I] in
theorem next_axis (v : Variables I) (i : I) :
    HasDerivAt (fun z ↦ (ray v z).2 i) (v.2 i) 0 := by
  simpa only [ray,one_mul] using
    ((hasDerivAt_id' (0 : ℂ)).mul_const (v.2 i)).const_add 1

theorem along_product (v : Variables I) :
    HasDerivAt (fun z ↦ ∏ i, (ray v z).2 i) (∑ i, v.2 i) 0 := by
  simpa [ray] using HasDerivAt.finset_prod (u:=Finset.univ)
    (f:=fun i z ↦ (ray v z).2 i) (f':=v.2) (fun i _ ↦ next_axis v i)

theorem along_sum (v : Variables I) (m : ℕ) :
    HasDerivAt (fun z ↦ ∑ i, (ray v z).2 i ^ m) (m * ∑ i, v.2 i) 0 := by
  rw [Finset.mul_sum]
  apply HasDerivAt.sum
  intro i _
  simpa [ray] using (next_axis v i).pow m

theorem transverse (v : Variables I) {f : ℂ → ℂ} (h : DifferentiableAt ℂ f 0) :
    HasDerivAt (fun z ↦ (ray v z).1 * f z) (v.1 * f 0) 0 := by
  simpa only [ray,zero_mul,add_zero] using (first_axis v).mul h.hasDerivAt

def firstOrder (m : ℕ) (o : I) (a d : I → ℂ) (v : Variables I) : Variables I :=
  (v.1, fun i ↦ if i = o then
      -(m : ℂ) * (v.2 o) + v.1 * linear a d
    else (m : ℂ)^2 * (v.2 i) - m * (∑ j, v.2 j) + v.1 * (a i * d i))

omit [Fintype I] in
theorem ray_zero (v : Variables I) : ray v 0 = origin I := by
  simp [ray,origin,Pi.one_def]

theorem derivative_ray (v : Variables I) : HasDerivAt (ray v) v 0 :=
  (first_axis v).prodMk (hasDerivAt_pi.mpr (next_axis v))

theorem derivative_equations (m : ℕ) (o : I) (a d : I → ℂ) (hd : d o = 1)
    (v : Variables I) : HasDerivAt (equations m o a d ∘ ray v) (firstOrder m o a d v) 0 := by
  refine (first_axis v).prodMk (hasDerivAt_pi.mpr ?_)
  intro i
  have hm := (along_product v).const_mul (m : ℂ)
  by_cases h : i = o
  · simp only [Function.comp_apply, equations, firstOrder, if_pos h]
    have hi : DifferentiableAt ℂ (fun z ↦ deformation o a d (ray v z).2) 0 :=
      ((smooth_deformation o a d).differentiable le_rfl _).comp _
        (derivative_ray v).differentiableAt.snd
    have he := ((((along_sum v m).add_const 1).sub ((next_axis v o).pow m)).sub hm).add (transverse v hi)
    rw [ray_zero,show (origin I).2 = 1 from rfl,Pi.one_apply,one_pow,mul_one,
      deformation_one a hd,show (m:ℂ)*(∑ i, v.2 i) - m*v.2 o - m*(∑ i, v.2 i) =
        -(m:ℂ) * v.2 o by ring] at he
    exact he
  simp only [Function.comp_apply, equations, firstOrder, if_neg h]
  have hi : DifferentiableAt ℂ (fun z ↦ a i * d i * (ray v z).2 i) 0 :=
    (next_axis v i).differentiableAt.const_mul _
  have he := ((((next_axis v i).pow m).const_mul (m : ℂ)).sub hm).add (transverse v hi)
  rw [ray_zero,show (origin I).2 = 1 from rfl,Pi.one_apply,one_pow,mul_one,mul_one,
    ←mul_assoc,←sq] at he
  exact he

theorem differential (m : ℕ) (o : I) (a d : I → ℂ) (hd : d o = 1) (v : Variables I) :
    fderiv ℂ (equations m o a d) (origin I) v = firstOrder m o a d v := by
  have h := ((smooth m o a d).differentiable le_rfl (ray v 0)).hasFDerivAt.comp_hasDerivAt 0
    (derivative_ray v)
  rw [ray_zero] at h
  exact h.unique (derivative_equations m o a d hd v)

theorem regular [NeZero m] (hc : Fintype.card I = m) (o : I)
    (a d : I → ℂ) (hd : d o = 1) :
    ∃ e : Variables I ≃L[ℂ] Variables I,
      HasStrictFDerivAt (equations m o a d) (e : Variables I →L[ℂ] Variables I) (origin I) ∧
        ∀ v, e v = firstOrder m o a d v := by
  let D := fderiv ℂ (equations m o a d) (origin I)
  have null (v : Variables I) (hv : D v = 0) : v = 0 := by
    unfold D at hv
    rw [differential m o a d hd] at hv
    have hp : v.1 = 0 := congrArg Prod.fst hv
    have ho : v.2 o = 0 := by
      have h := congrFun (congrArg Prod.snd hv) o
      have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      simpa only [firstOrder,if_true,hp,zero_mul,add_zero,mul_eq_zero,neg_eq_zero,
        hm,false_or,Prod.snd_zero,Pi.zero_apply] using h
    refine Prod.ext hp ?_
    let e : ℂ ≃+* ULift.{u} ℂ := ULift.ringEquiv.symm
    letI : CharZero (ULift.{u} ℂ) := ⟨fun i j h ↦ Nat.cast_injective (R:=ℂ)
      (e.injective (by simpa only [map_natCast] using h))⟩
    have hh : (fun i ↦ e (v.2 i)) = 0 := by
      apply Diagonal.logHessian_nonsingular hc (i₀:=o)
      constructor
      · exact (congrArg e ho).trans (map_zero e)
      intro i hi
      have h := congrFun (congrArg Prod.snd hv) i
      simp only [firstOrder,if_neg hi,hp,zero_mul,add_zero,Prod.snd_zero,Pi.zero_apply] at h
      simpa only [map_sub,map_mul,map_pow,map_sum,map_natCast,map_zero] using congrArg e h
    funext i
    exact e.injective ((congrFun hh i).trans (map_zero e).symm)
  have hInj : Function.Injective D.toLinearMap := by
    intro x y h
    exact sub_eq_zero.mp (null _ ((map_sub D _ _).trans (sub_eq_zero.mpr h)))
  let e := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩).toContinuousLinearEquiv
  exact ⟨e,(smooth m o a d).contDiffAt.hasStrictFDerivAt le_rfl,differential m o a d hd⟩

structure Branch (m : ℕ) (o : I) (a d : I → ℂ) where
  w : ℂ → Variables I
  init : w 0 = origin I
  diff : DifferentiableAt ℂ w 0
  critical : ∀ᶠ u in 𝓝 (0 : ℂ), equations m o a d (w u) = (u,0)
  unique : ∀ᶠ y in 𝓝 (origin I), (equations m o a d y).2 = 0 → w y.1 = y
  velocity : HasDerivAt (fun u ↦ (w u).2 o) (linear a d / m) 0

theorem solve [NeZero m] (hc : Fintype.card I = m) (o : I)
    (a d : I → ℂ) (hd : d o = 1) : Nonempty (Branch m o a d) := by
  let F := equations m o a d
  have h0 : F (origin I) = 0 := equations_origin hc o a d
  obtain ⟨e,hh,he⟩ := regular hc o a d hd
  let g := hh.localInverse F e (origin I)
  let l : ℂ →L[ℂ] Variables I := ContinuousLinearMap.inl ℂ ℂ (I → ℂ)
  have e0 : l 0 = F (origin I) := (map_zero _).trans h0.symm
  have hg : HasStrictFDerivAt g (e.symm : Variables I →L[ℂ] Variables I) (l 0) := by
    rw [e0]
    exact hh.to_localInverse
  have hcomp : HasDerivAt (g ∘ l) (e.symm (1,0)) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt 0 l.hasDerivAt
  refine ⟨⟨g ∘ l,?_,hcomp.differentiableAt,?_,?_,?_⟩⟩
  · rw [Function.comp_apply,e0]
    exact hh.localInverse_apply_image
  · have hT : Tendsto l (𝓝 0) (𝓝 (F (origin I))) := by
      rw [←e0]
      exact l.continuous.continuousAt
    exact hT.eventually hh.eventually_right_inverse
  · filter_upwards [hh.eventually_left_inverse] with y hy
    intro h
    have ey : l y.1 = F y := Prod.ext rfl h.symm
    rw [Function.comp_apply,ey]
    exact hy
  let ev : Variables I →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : I ↦ ℂ) o).comp
      (ContinuousLinearMap.snd ℂ ℂ (I → ℂ))
  let v := e.symm (1,0)
  have hv : firstOrder m o a d v = (1,0) := (he v).symm.trans (e.apply_symm_apply _)
  have hv1 : v.1 = 1 := congrArg Prod.fst hv
  have hv2 := congrFun (congrArg Prod.snd hv) o
  simp only [firstOrder,if_true,hv1,one_mul,Pi.zero_apply,neg_mul,neg_add_eq_zero] at hv2
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have v0 : linear a d / (m:ℂ) = ev v := by
    apply (div_eq_iff hm).mpr
    change linear a d = v.2 o * m
    rw [mul_comm]
    exact hv2.symm
  rw [v0]
  exact ev.hasFDerivAt.comp_hasDerivAt 0 hcomp

theorem distinct_derivatives {f g : ℂ → ℂ} {a b : ℂ} (e : f 0 = g 0)
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) (hne : a ≠ b) :
    ∀ᶠ u : ℂ in 𝓝[≠] (0 : ℂ), f u ≠ g u := by
  have h := (hasDerivAt_iff_tendsto_slope.mp (hf.sub hg)).eventually_ne
    (sub_ne_zero.mpr hne)
  filter_upwards [h] with u hu
  intro eq
  apply hu
  simp [slope_def_field,eq,e]

theorem simultaneous [NeZero m] (hc : Fintype.card I = m) (o : I)
    {d : J → I → ℂ} (hd : Function.Injective d) (ho : ∀ j, d j o = 1) :
    ∃ (a : I → ℂ) (b : ∀ j, Branch m o a (d j)),
      Function.Injective (fun j ↦ linear a (d j)) ∧
      ∀ᶠ u : ℂ in 𝓝[≠] (0 : ℂ), Function.Injective (fun j ↦ ((b j).w u).2 o) := by
  obtain ⟨a,h⟩ := separating hd
  let b j := (solve hc o a (d j) (ho j)).some
  refine ⟨a,b,h,?_⟩
  change ∀ᶠ u : ℂ in 𝓝[≠] (0 : ℂ), ∀ i j, ((b i).w u).2 o = ((b j).w u).2 o → i = j
  refine Filter.eventually_all.mpr (fun i ↦ Filter.eventually_all.mpr (fun j ↦ ?_))
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall (fun _ _ ↦ hij)
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have he : linear a (d i) / m ≠ linear a (d j) / m := by
    rw [Ne,div_left_inj' hm]
    exact h.ne hij
  have h0 : ((b i).w 0).2 o = ((b j).w 0).2 o := by rw [(b i).init,(b j).init]
  exact (distinct_derivatives h0 (b i).velocity (b j).velocity he).mono (fun _ hh eq ↦ (hh eq).elim)
end Splitting
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical Topology
open Filter
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 580000
namespace Splitting
variable {I J : Type u} [Fintype I] [Fintype J] {m : ℕ} {o : I}

structure Node (m : ℕ) (o : I) (d : I → ℂ) : Prop where
  anchor : d o = 1
  power : ∀ i, d i ^ m = 1
  prod : ∏ i, d i = 1

variable {a d x : I → ℂ}

theorem Node.nz (h : Node m o d) (i : I) : d i ≠ 0 := by
  intro hi
  have hp := Finset.prod_eq_zero (s:=Finset.univ) (f:=d) (Finset.mem_univ i) hi
  exact one_ne_zero (h.prod.symm.trans hp)

theorem Node.at_one (h : Node m o d) : point o d 1 = d := by
  funext i
  by_cases e : i = o <;> simp [point,e,h.anchor]

theorem Node.prod_point (h : Node m o d) (y : I → ℂ) :
    y o * ∏ i, point o d y i = ∏ i, y i := by
  have h₀ := Finset.mem_univ o
  have hd : ∏ i ∈ Finset.univ.erase o, d i = 1 := by
    simpa only [h.anchor, one_mul] using
      (Finset.mul_prod_erase _ d h₀).trans h.prod
  rw [← Finset.mul_prod_erase _ (point o d y) h₀, ← Finset.mul_prod_erase _ y h₀,
    show point o d y o = 1 by simp [point],one_mul]
  have hp : ∏ i ∈ Finset.univ.erase o, point o d y i =
      ∏ i ∈ Finset.univ.erase o, d i * y i := by
    exact Finset.prod_congr rfl fun i hi ↦ if_neg (Finset.mem_erase.mp hi).1
  rw [hp,Finset.prod_mul_distrib,hd,one_mul]

theorem Node.sum_point (h : Node m o d) (y : I → ℂ) :
    ∑ i, (point o d y i)^m = (∑ i, y i^m) + 1 - y o^m := by
  have h₀ := Finset.mem_univ o
  rw [← Finset.add_sum_erase _ (fun i ↦ (point o d y i)^m) h₀,
    ← Finset.add_sum_erase _ (fun i ↦ y i^m) h₀,
    show point o d y o = 1 by simp [point],one_pow]
  have hp : ∑ i ∈ Finset.univ.erase o, (point o d y i)^m =
      ∑ i ∈ Finset.univ.erase o, y i^m := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [point,if_neg (Finset.mem_erase.mp hi).1,mul_pow,h.power,one_mul]
  rw [hp]
  ring

abbrev Base := ℂ × ℂ

/-- Equation of the perturbed hypersurface and the non-anchor logarithmic
partials. Their common zeros contain all projective singularities. -/
def System (m : ℕ) (o : I) (a : I → ℂ) (p : Base) (x : I → ℂ) : Prop :=
  (∑ i, x i ^ m) - m * (p.2 * ∏ i, x i) + p.1 * x o ^ (m-1) * linear a x = 0 ∧
  ∀ i, i ≠ o → (m:ℂ) * x i ^ m - m * (p.2 * ∏ j, x j) +
    p.1 * x o ^ (m-1) * (a i * x i) = 0

theorem Node.chart (h : Node m o d) (a : I → ℂ) (w : Variables I) :
    (equations m o a d w).2 = 0 ↔ System m o a (w.1,w.2 o) (point o d w.2) := by
  have ho : point o d w.2 o = 1 := by simp [point]
  simp only [System,h.sum_point,ho,one_pow,mul_one,h.prod_point]
  constructor
  · intro hh
    constructor
    · simpa only [equations,if_true,Pi.zero_apply,deformation] using congrFun hh o
    intro i hi
    rw [point,if_neg hi,mul_pow,h.power,one_mul,←mul_assoc (a i)]
    simpa only [equations,if_neg hi,Pi.zero_apply] using congrFun hh i
  rintro ⟨hs,hp⟩
  funext i
  by_cases hi : i = o
  · simpa only [equations,if_pos hi,Pi.zero_apply,deformation] using hs
  have he := hp i hi
  rw [point,if_neg hi,mul_pow,h.power,one_mul,←mul_assoc (a i)] at he
  simpa only [equations,if_neg hi,Pi.zero_apply] using he
end Splitting
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical Topology
open Filter
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 580000
namespace Splitting
variable {I J : Type u} [Fintype I] [Fintype J] {m : ℕ} {o : I}

variable {a d x : I → ℂ} {p : Base}

theorem System.smul [NeZero m] (hc : Fintype.card I = m) (h : System m o a p x) (c : ℂ) :
    System m o a p (c • x) := by
  have hL : linear a (c • x) = c * linear a x := by
    simp only [linear,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  have hdeg : c^(m-1) * c = c^m := by
    rw [←pow_succ, Nat.sub_add_cancel (NeZero.pos m)]
  simp only [System,hL,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,hc]
  constructor
  · calc
      _ = c^m * ((∑ i, x i ^ m) - m * (p.2 * ∏ i, x i)) +
          (c^(m-1)*c) * (p.1 * x o ^ (m-1) * linear a x) := by ring
      _ = _ := by rw [hdeg,←mul_add,h.1,mul_zero]
  intro i hi
  calc
    _ = c^m * ((m:ℂ) * x i ^ m - m * (p.2 * ∏ j, x j)) +
        (c^(m-1)*c) * (p.1 * x o ^ (m-1) * (a i * x i)) := by ring
    _ = _ := by rw [hdeg,←mul_add,h.2 i hi,mul_zero]

theorem System.powers [NeZero m] (hc : Fintype.card I = m)
    (h : System m o a (0,1) x) (i : I) : x i ^ m = ∏ j, x j := by
  have h₁ (j : I) (hj : j ≠ o) : x j^m = ∏ k, x k := by
    have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    apply mul_left_cancel₀ hm
    simpa only [zero_mul,one_mul,add_zero,sub_eq_zero] using h.2 j hj
  by_cases hi : i = o
  · subst i
    let f j := x j ^ m - ∏ k, x k
    have hh : ∑ j, f j = 0 := by
      simp only [f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul]
      simpa only [zero_mul,one_mul,add_zero] using h.1
    rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ o)
      (fun j _ hj ↦ sub_eq_zero.mpr (h₁ j hj))] at hh
    exact sub_eq_zero.mp hh
  exact h₁ i hi

theorem System.nz [NeZero m] (hc : Fintype.card I = m)
    (h : System m o a (0,1) x) (hx : x ≠ 0) (i : I) : x i ≠ 0 := by
  intro hz
  have hp := Finset.prod_eq_zero (s:=Finset.univ) (f:=x) (Finset.mem_univ i) hz
  apply hx
  funext j
  by_contra hn
  exact pow_ne_zero m (show x j ≠ 0 from hn) ((h.powers hc j).trans hp)

theorem System.normal [NeZero m] (hc : Fintype.card I = m)
    (h : System m o a (0,1) x) (hx : x ≠ 0) :
    Node m o ((x o)⁻¹ • x) := by
  have h' := h.smul hc (x o)⁻¹
  have h₀ : ((x o)⁻¹ • x) o = 1 := inv_mul_cancel₀ (h.nz hc hx _)
  have hp := (h'.powers hc o).symm.trans ((congrArg (· ^ m) h₀).trans (one_pow _))
  exact ⟨h₀,fun i ↦ (h'.powers hc i).trans hp,hp⟩
end Splitting
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical Topology
open Filter
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 580000
namespace Splitting
variable {I J : Type u} [Fintype I] [Fintype J] {m : ℕ} {o : I}

variable {a d x : I → ℂ}

def recover (o : I) (d : I → ℂ) (q : Base × (I → ℂ)) : Variables I :=
  (q.1.1, fun i ↦ if i = o then q.1.2 else (q.2 o)⁻¹ * q.2 i / d i)

omit [Fintype I] in
@[simp] theorem recover_value (o : I) (d : I → ℂ) (q : Base × (I → ℂ)) :
    (recover o d q).2 o = q.1.2 := if_pos rfl

theorem Node.recover_point (h : Node m o d) (q : Base × (I → ℂ)) (ho : q.2 o ≠ 0) :
    point o d (recover o d q).2 = (q.2 o)⁻¹ • q.2 := by
  funext i
  by_cases hi : i = o
  · simp [point,hi,ho]
  simp only [point,if_neg hi,recover,Pi.smul_apply,smul_eq_mul]
  exact mul_div_cancel₀ _ (h.nz i)

theorem Node.recover_at (h : Node m o d) (hd : (x o)⁻¹ • x = d) :
    recover o d ((0,1),x) = origin I := by
  refine Prod.ext rfl (funext fun i ↦ ?_)
  by_cases hi : i = o
  · simp [recover,hi,origin]
  have hi' : (x o)⁻¹ * x i = d i := congrFun hd i
  simp [recover,hi,hi',h.nz,origin]

omit [Fintype I] in
theorem recover_continuous {q : Base × (I → ℂ)} (d : I → ℂ) (ho : q.2 o ≠ 0) :
    ContinuousAt (recover o d) q := by
  refine (continuousAt_fst.fst).prodMk_nhds (continuousAt_pi.mpr fun i ↦ ?_)
  by_cases hi : i = o
  · simp only [if_pos hi]; exact continuousAt_fst.snd
  simp only [if_neg hi]
  have hx (j : I) : ContinuousAt (fun q : Base × (I → ℂ) ↦ q.2 j) q :=
    ((continuous_apply j).comp continuous_snd).continuousAt
  exact (((hx o).inv₀ ho).mul (hx i)).div_const _

theorem system_closed (m : ℕ) (o : I) (a : I → ℂ) :
    IsClosed {q : Base × (I → ℂ) | System m o a q.1 q.2} := by
  simp only [System,linear,Set.setOf_and,Set.setOf_forall]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const
end Splitting
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical Topology
open Filter
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 580000
namespace Splitting
variable {I J : Type u} [Fintype I] [Fintype J] {m : ℕ} {o : I}

structure Catalogue (m : ℕ) (o : I) (d : J → I → ℂ) : Prop where
  injective : Function.Injective d
  nodes : ∀ j, Node m o (d j)
  total : ∀ x : I → ℂ, Node m o x → ∃ j, x = d j

variable {a : I → ℂ} {d : J → I → ℂ}

/-- Every vector satisfying the equations is represented on some branch. -/
def Covers (b : ∀ j, Branch m o a (d j)) (p : Base) (x : I → ℂ) : Prop :=
  System m o a p x → ∃ j, ((b j).w p.1).2 o = p.2 ∧
    x = x o • point o (d j) ((b j).w p.1).2 ∧ x o ≠ 0

omit [Fintype J] in
theorem Catalogue.locally [NeZero m] (hc : Fintype.card I = m) (C : Catalogue m o d)
    (b : ∀ j, Branch m o a (d j)) (x : I → ℂ) (hx : x ≠ 0) :
    ∀ᶠ q : Base × (I → ℂ) in 𝓝 ((0,1),x), Covers b q.1 q.2 := by
  by_cases hh : System m o a (0,1) x
  · obtain ⟨j,hj⟩ := C.total _ (hh.normal hc hx)
    have h := C.nodes j
    have hn := hh.nz hc hx o
    have ht : Tendsto (recover o (d j)) (𝓝 ((0,1),x)) (𝓝 (origin I)) := by
      rw [←h.recover_at hj]
      exact recover_continuous (d j) hn
    have he : Continuous (fun q : Base × (I → ℂ) ↦ q.2 o) :=
      (continuous_apply o).comp continuous_snd
    filter_upwards [ht.eventually (b j).unique,he.continuousAt.eventually_ne
      (x:=((0,1),x)) hn] with q hq hq₀
    intro hs
    have hw : (b j).w q.1.1 = recover o (d j) q := by
      apply hq
      rw [h.chart,h.recover_point q hq₀,recover_value]
      exact hs.smul hc _
    refine ⟨j,?_,?_,hq₀⟩
    · rw [hw,recover_value]
    rw [hw,h.recover_point q hq₀,smul_inv_smul₀ hq₀]
  have hne : ∀ᶠ q : Base × (I → ℂ) in 𝓝 ((0,1),x), ¬ System m o a q.1 q.2 :=
    (system_closed m o a).isOpen_compl.mem_nhds hh
  exact hne.mono (fun _ h h' ↦ (h h').elim)
end Splitting
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical Topology
open Filter
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 580000
namespace Splitting
variable {I J : Type u} [Fintype I] [Fintype J] {m : ℕ} {o : I}

variable {a : I → ℂ} {d : J → I → ℂ}

omit [Fintype J] in
theorem Catalogue.exhaustive [NeZero m] (hc : Fintype.card I = m) (C : Catalogue m o d)
    (b : ∀ j, Branch m o a (d j)) :
    ∀ᶠ p in 𝓝 ((0,1) : Base), ∀ x : I → ℂ, x ≠ 0 → Covers b p x := by
  let S := Metric.sphere (0 : I → ℂ) 1
  let U := {q : Base × (I → ℂ) | Covers b q.1 q.2}
  have hU : {(0,1)} ×ˢ S ⊆ interior U := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    change p = (0,1) at hp
    subst p
    have hx' : x ≠ 0 := by
      intro h
      simp [h,S] at hx
    exact mem_interior_iff_mem_nhds.mpr (C.locally hc b x hx')
  obtain ⟨u,v,hu,_,h₀,h₁,h₂⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior hU
  filter_upwards [hu.mem_nhds (h₀ (Set.mem_singleton _))] with p hp
  intro x hx hs
  let c := (‖x‖ : ℂ)⁻¹
  have hc' : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
  have hx' : c • x ∈ S := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul]
    simp [c,norm_ne_zero_iff.mpr hx]
  have h : Covers b p (c • x) := interior_subset (h₂ (show (p,c • x) ∈ u ×ˢ v from ⟨hp,h₁ hx'⟩))
  obtain ⟨j,hj,he,hn⟩ := h (hs.smul hc _)
  refine ⟨j,hj,?_,?_⟩
  · apply smul_right_injective (I → ℂ) hc'
    simpa only [smul_smul,Pi.smul_apply,smul_eq_mul] using he
  intro h0
  exact hn (by simp [h0])
end Splitting
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical Topology
open Filter
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 580000
namespace Splitting
variable {I J : Type u} [Fintype I] [Fintype J] {m : ℕ} {o : I}

variable {a x : I → ℂ} {p : Base}

/-- In the chart xₒ=1 the equations are the vanishing of the homogeneous
polynomial and all non-anchor partials. We keep the homogeneous powers. -/
def Critical (m : ℕ) (o : I) (a : I → ℂ) (p : Base) (x : I → ℂ) : Prop :=
  (∑ i, x i ^ m) - m * (p.2 * ∏ i, x i) + p.1 * x o ^ (m-1) * linear a x = 0 ∧
  ∀ i, i ≠ o → (m:ℂ) * x i ^ (m-1) -
    m * (p.2 * ∏ j ∈ Finset.univ.erase i, x j) + p.1 * x o ^ (m-1) * a i = 0

theorem logarithmic [NeZero m] (o : I) (a : I → ℂ) (p : Base) (x : I → ℂ) (i : I) :
    ((m:ℂ) * x i ^ (m-1) - m * (p.2 * ∏ j ∈ Finset.univ.erase i, x j) +
      p.1 * x o ^ (m-1) * a i) * x i =
    (m:ℂ) * x i ^ m - m * (p.2 * ∏ j, x j) + p.1 * x o ^ (m-1) * (a i * x i) := by
  rw [add_mul,sub_mul,mul_assoc,← pow_succ,Nat.sub_add_cancel (NeZero.pos m),
    mul_assoc,mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ _),mul_assoc]

theorem Critical.system [NeZero m] (h : Critical m o a p x) : System m o a p x :=
  ⟨h.1,fun i hi ↦ by rw [←logarithmic,h.2 i hi,zero_mul]⟩

theorem System.critical [NeZero m] (h : System m o a p x) (hx : ∀ i, x i ≠ 0) :
    Critical m o a p x :=
  ⟨h.1,fun i hi ↦ (mul_eq_zero.mp ((logarithmic o a p x i).trans (h.2 i hi))).resolve_right (hx i)⟩

/-- Kernel of the logarithmic Hessian in the affine chart. -/
def Kernel (m : ℕ) (o : I) (a : I → ℂ) (p : Base) (x v : I → ℂ) : Prop :=
  v o = 0 ∧ ∀ i, i ≠ o →
    ((m:ℂ)^2 * x i ^ m + p.1 * x o ^ (m-1) * (a i * x i)) * v i -
      m * (p.2 * ∏ j, x j) * (∑ j, v j) = 0

theorem Kernel.smul {v : I → ℂ} (h : Kernel m o a p x v) (c : ℂ) :
    Kernel m o a p x (c • v) := by
  refine ⟨by simp [h.1],fun i hi ↦ ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum,mul_left_comm _ c,←mul_sub,
    h.2 i hi,mul_zero]

theorem kernel_closed (m : ℕ) (o : I) (a : I → ℂ) :
    IsClosed {q : (Base × (I → ℂ)) × (I → ℂ) | Kernel m o a q.1.1 q.1.2 q.2} := by
  simp only [Kernel,Set.setOf_and,Set.setOf_forall]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const
end Splitting
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical Topology
open Filter
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 580000
namespace Splitting
variable {I J : Type u} [Fintype I] [Fintype J] {m : ℕ} {o : I}

variable {a d x : I → ℂ} {p : Base}

/-- Smooth total space, critical point, and nondegenerate Hessian. -/
def Ordinary (m : ℕ) (o : I) (a : I → ℂ) (p : Base) (x : I → ℂ) : Prop :=
  x o = 1 ∧ (∀ i, x i ≠ 0) ∧ Critical m o a p x ∧
    -(m:ℂ) * (∏ i, x i) ≠ 0 ∧ ∀ v, Kernel m o a p x v → v = 0

theorem Node.trivial_kernel [NeZero m] (hc : Fintype.card I = m) (h : Node m o d)
    (v : I → ℂ) (hv : Kernel m o a (0,1) d v) : v = 0 := by
  let e : ℂ ≃+* ULift.{u} ℂ := ULift.ringEquiv.symm
  letI : CharZero (ULift.{u} ℂ) := ⟨fun i j h ↦ Nat.cast_injective (R:=ℂ)
    (e.injective (by simpa only [map_natCast] using h))⟩
  have hh : (fun i ↦ e (v i)) = 0 := by
    apply Diagonal.logHessian_nonsingular hc (i₀:=o)
    refine ⟨(congrArg e hv.1).trans (map_zero e),fun i hi ↦ ?_⟩
    simpa only [h.power,h.prod,one_mul,mul_one,zero_mul,add_zero,map_sub,map_mul,map_pow,
      map_sum,map_natCast,map_zero] using congrArg e (hv.2 i hi)
  funext i
  exact e.injective ((congrFun hh i).trans (map_zero e).symm)

theorem Node.stable [NeZero m] (hc : Fintype.card I = m) (h : Node m o d) (a : I → ℂ) :
    ∀ᶠ q : Base × (I → ℂ) in 𝓝 ((0,1),d), ∀ v, Kernel m o a q.1 q.2 v → v = 0 := by
  let S := Metric.sphere (0 : I → ℂ) 1
  let U := {q : (Base × (I → ℂ)) × (I → ℂ) | Kernel m o a q.1.1 q.1.2 q.2}ᶜ
  have hU : {((0,1),d)} ×ˢ S ⊆ U := by
    rintro ⟨p,v⟩ ⟨hp,hv⟩ hk
    change p = ((0,1),d) at hp
    subst p
    have hz := h.trivial_kernel hc v (show Kernel m o a (0,1) d v from hk)
    simp [hz,S] at hv
  obtain ⟨u,v,hu,_,h₀,h₁,h₂⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (kernel_closed m o a).isOpen_compl hU
  filter_upwards [hu.mem_nhds (h₀ (Set.mem_singleton _))] with q hq
  intro w hw
  by_contra hn
  let c := (‖w‖ : ℂ)⁻¹
  have hw' : c • w ∈ S := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul]
    simp [c,norm_ne_zero_iff.mpr hn]
  exact h₂ (show (q,c • w) ∈ u ×ˢ v from ⟨hq,h₁ hw'⟩) (hw.smul c)
end Splitting
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical Topology
open Filter
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 580000
namespace Splitting
variable {I J : Type u} [Fintype I] [Fintype J] {m : ℕ} {o : I}

namespace Branch
variable {a d : I → ℂ} (b : Branch m o a d)
def value (u : ℂ) := (b.w u).2 o
def vector (u : ℂ) := point o d (b.w u).2

theorem value_zero : b.value 0 = 1 := by simp [value,b.init,origin]
theorem vector_zero (h : Node m o d) : b.vector 0 = d := by
  rw [vector,b.init]
  exact h.at_one

theorem tendsto_value : Tendsto b.value (𝓝 0) (𝓝 1) := by
  rw [←b.value_zero]
  exact b.velocity.continuousAt

theorem tendsto_vector (h : Node m o d) : Tendsto b.vector (𝓝 0) (𝓝 d) := by
  conv_rhs => rw [←b.vector_zero h]
  change ContinuousAt b.vector 0
  refine continuousAt_pi.mpr fun i ↦ ?_
  by_cases e : i = o
  · simp only [vector,point,if_pos e]
    exact continuousAt_const
  simp only [vector,point,if_neg e]
  exact continuousAt_const.mul ((continuous_apply i).continuousAt.comp b.diff.continuousAt.snd)

theorem ordinary [NeZero m] (hc : Fintype.card I = m) (h : Node m o d) :
    ∀ᶠ u in 𝓝 (0 : ℂ), Ordinary m o a (u,b.value u) (b.vector u) := by
  have hn : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ i, b.vector u i ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦
      (((continuous_apply i).tendsto d).comp (b.tendsto_vector h)).eventually_ne (h.nz i)
  have ht := ((tendsto_id : Tendsto (fun z : ℂ ↦ z) (𝓝 0) (𝓝 0)).prodMk_nhds b.tendsto_value).prodMk_nhds
    (b.tendsto_vector h)
  filter_upwards [hn,b.critical,ht.eventually (h.stable hc a)] with u hu hh hk
  have he : (b.w u).1 = u := congrArg Prod.fst hh
  have hs := (h.chart a (b.w u)).mp (congrArg Prod.snd hh)
  rw [he] at hs
  exact ⟨by simp [vector,point],hu,hs.critical hu,
    mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne m)))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu i),hk⟩
end Branch
end Splitting
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.NodalOrbit
open scoped Classical Topology
open Filter
universe u
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 580000
namespace Splitting
variable {I J : Type u} [Fintype I] [Fintype J] {m : ℕ} {o : I}

variable {a : I → ℂ} {d : J → I → ℂ}

def Separated (m : ℕ) (o : I) (d : J → I → ℂ) : Prop :=
  ∃ (a : I → ℂ) (b : ∀ j, Branch m o a (d j)) (r : ℝ), 0 < r ∧
    Function.Injective (fun j ↦ linear a (d j)) ∧
    ∀ᶠ u in 𝓝 (0 : ℂ),
      (∀ j, (b j).value u ∈ Metric.ball (1 : ℂ) r ∧
        Ordinary m o a (u,(b j).value u) ((b j).vector u)) ∧
      (∀ t ∈ Metric.closedBall (1 : ℂ) r, ∀ x, x ≠ 0 → Critical m o a (u,t) x →
        ∃ j, (b j).value u = t ∧ x = x o • (b j).vector u ∧ x o ≠ 0) ∧
      (u ≠ 0 → Function.Injective (fun j ↦ (b j).value u) ∧
        ∀ j x, x o = 1 → Critical m o a (u,(b j).value u) x → x = (b j).vector u)

theorem Catalogue.separated [NeZero m] (hc : Fintype.card I = m) (C : Catalogue m o d) :
    Separated m o d := by
  obtain ⟨a,b,ha,hb⟩ := simultaneous hc o C.injective (fun j ↦ (C.nodes j).anchor)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (C.exhaustive hc b)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hV
  have hr' : 0 < r / 2 := half_pos hr
  refine ⟨a,b,r/2,hr',ha,?_⟩
  have hbr : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ j, (b j).value u ∈ Metric.ball (1 : ℂ) (r/2) ∧
      Ordinary m o a (u,(b j).value u) ((b j).vector u) := by
    exact Filter.eventually_all.mpr fun j ↦
      ((b j).tendsto_value.eventually (Metric.ball_mem_nhds _ hr')).and
        ((b j).ordinary hc (C.nodes j))
  have hinj : ∀ᶠ u in 𝓝 (0 : ℂ), u ≠ 0 → Function.Injective (fun j ↦ (b j).value u) :=
    eventually_nhdsWithin_iff.mp hb
  filter_upwards [hU,hbr,hinj] with u hu h hu'
  have hx (t : ℂ) (ht : t ∈ Metric.closedBall (1 : ℂ) (r/2)) (x : I → ℂ)
      (hne : x ≠ 0) (hs : Critical m o a (u,t) x) :
      ∃ j, (b j).value u = t ∧ x = x o • (b j).vector u ∧ x o ≠ 0 :=
    hUV (show (u,t) ∈ U ×ˢ V from
      ⟨hu,hsub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp ht)
        (half_lt_self hr)))⟩) x hne hs.system
  refine ⟨h,hx,fun hu₀ ↦ ⟨hu' hu₀,?_⟩⟩
  intro j x ho hs
  have hne : x ≠ 0 := fun he ↦ one_ne_zero (ho.symm.trans (congrFun he o))
  obtain ⟨k,hk,he,_⟩ := hx _ (Metric.ball_subset_closedBall (h j).1) x hne hs
  have hj : k = j := hu' hu₀ hk
  subst k
  simpa only [ho,one_smul] using he
end Splitting
end BUFM.Dwork.DualPair.Integral.NodalOrbit
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module
open scoped Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 430000
namespace NodalOrbit
namespace Splitting
variable {E : Type u} [Field E]
open Fermat Matching Diagonal Control.Adeles.Pieces
variable {O ι : Type u} [CommRing O] [Fintype ι] {m : ℕ} [NeZero m]
  {s : ι → ZMod m} {f : O →+* E} {i₀ : Slots s}

def coordinates (i₀ : Slots s) (e : E ≃+* ℂ) (j : ChartPoints i₀ E) (i : Slots s) : ℂ :=
  e (j.val i)

theorem chartCatalogue (i₀ : Slots s) (e : E ≃+* ℂ) :
    Catalogue m i₀ (coordinates i₀ e) := by
  constructor
  · intro x y h
    exact Subtype.ext (funext fun i ↦ e.injective (congrFun h i))
  · intro x
    have h₁ : ∏ i, x.val i = 1 := by
      rw [←critical_power x.prop.1 i₀,x.prop.2,one_pow]
    exact ⟨by simp [coordinates,x.prop.2],
      fun i ↦ by simp [coordinates,←map_pow,critical_power x.prop.1,h₁],
      by rw [show coordinates i₀ e x = fun i ↦ e (x.val i) from rfl,←map_prod,h₁,map_one]⟩
  intro x hx
  let y i := e.symm (x i)
  have hy : y i₀ = 1 := by simp [y,hx.anchor]
  have hn : y ≠ 0 := fun h ↦ one_ne_zero (hy.symm.trans (congrFun h i₀))
  have hh : critical m y := by
    rw [critical_iff_powers hn]
    intro i
    simp only [y,←map_pow,←map_prod,hx.power,hx.prod]
  exact ⟨⟨y,hh,hy⟩,funext fun i ↦ (e.apply_symm_apply _).symm⟩

theorem chartSeparated [IsDomain O] {ζ : O} (hζ : IsPrimitiveRoot ζ m)
    (hf : Function.Injective f) (hs : Function.Injective s) (i₀ : Slots s)
    (e : E ≃+* ℂ) : Separated m i₀ (coordinates i₀ e) := by
  letI : Fintype (ChartPoints i₀ E) := Fintype.ofEquiv _ (chartEquiv hζ hf i₀)
  exact (chartCatalogue i₀ e).separated (slot_count hs)
end Splitting
end NodalOrbit
end BUFM.Dwork.DualPair.Integral
end


end
