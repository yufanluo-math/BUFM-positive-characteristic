import Lean
import Verify
import CoreBatch10879


-- FermatEigenspaces
section





/-!
# Multiplicities on the Fermat fibre

The character basis is constructed over the field containing the prescribed
root, using only the dimensions and the Hodge degrees of the eigenspaces for
the full diagonal group on the central fibre.
-/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

open Diamond
variable [HasEnoughRootsOfUnity N (Monoid.exponent Δ)]
omit [CharZero N] in
variable (N) in
theorem separatesOver [Fintype (Δ →* Nˣ)] (g : Δ) (hg : g ≠ 1) :
    ∑ a : Δ →* Nˣ, value a g = 0 := by
  let e : (Δ →* Nˣ) →* N := (Units.coeHom N).comp (MonoidHom.eval g)
  have he : e ≠ 1 := by
    obtain ⟨a,ha⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Δ N hg
    exact fun h ↦ ha (Units.ext (DFunLike.congr_fun h a))
  exact sum_hom_units_eq_zero e he

theorem completeOver [Fintype (Δ →* Nˣ)] (ρ : Δ →* Module.End N V) (x : V) :
    ∑ a, projector ρ a x = x := by
  have hh : Fintype.card (Δ →* Nˣ) = Fintype.card Δ :=
    Fintype.card_congr (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Δ N).some.toEquiv
  simp only [projector,LinearMap.smul_apply,apply_average]
  rw [← Finset.smul_sum,sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [sum_eq_single_of_mem 1 (mem_univ _) (fun g _ h ↦ ?_)]
  · simp only [inv_one,map_one,sum_const,card_univ,Module.End.one_apply,nsmul_eq_mul,
      mul_one,hh]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') _
  · rw [separatesOver N _ (inv_ne_one.mpr h),zero_smul]


end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

omit [CharZero N] in
theorem enough {a : Nˣ} (ha : IsPrimitiveRoot a m) (α : Type u) :
    HasEnoughRootsOfUnity N (Monoid.exponent (α → rootsOfUnity m N)) := by
  haveI : HasEnoughRootsOfUnity N m :=
    ⟨⟨_,IsPrimitiveRoot.coe_units_iff.mpr ha⟩,by infer_instance⟩
  apply HasEnoughRootsOfUnity.of_dvd N (n:=m)
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro g
  funext i
  apply Subtype.ext
  exact (mem_rootsOfUnity _ _).mp (g i).property

omit [CharZero N] in
theorem all_labels {a : Nˣ} (ha : IsPrimitiveRoot a m) :
    Function.Bijective (label (m:=m) (α:=α) (RingHom.id N)) := by
  haveI := enough ha α
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (α → rootsOfUnity m N) N).some.toEquiv
  letI := Fintype.ofEquiv _ e.symm
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨label_injective _ ha,?_⟩
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fun,ha.card_rootsOfUnity',ZMod.card]

end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

open Diamond
omit [DecidableEq ι] in
theorem independent {R : Δ →* Module.End N V} {b : ι → Δ →* Nˣ} {x : ι → V}
    (hb : Function.Injective b) (hx : ∀ i, x i ∈ weight R (b i)) (hn : ∀ i, x i ≠ 0) :
    LinearIndependent N x := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have he := congrArg (projector R (b i)) hg
  rw [map_zero,map_sum,Finset.sum_eq_single_of_mem i (mem_univ _) (fun j _ hj ↦ ?_),
      map_smul,Diamond.fixed (hx i)] at he
  · exact (smul_eq_zero.mp he).resolve_right (hn i)
  · rw [map_smul,Diamond.vanishes (hb.ne hj) (hx j),smul_zero]

end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

open Diamond
omit [DecidableEq ι] in
theorem spans [HasEnoughRootsOfUnity N (Monoid.exponent Δ)] [FiniteDimensional N V]
    {R : Δ →* Module.End N V} {b : ι → Δ →* Nˣ} {x : ι → V}
    (h : Multiplicities R b) (hx : ∀ i, x i ∈ weight R (b i)) (hn : ∀ i, x i ≠ 0) :
    ⊤ ≤ Submodule.span N (Set.range x) := by
  letI := Fintype.ofEquiv Δ
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Δ N).some.toEquiv.symm
  intro v _
  rw [← completeOver R v]
  apply Submodule.sum_mem
  intro a _
  have hp := projects R a v
  by_cases ha : a ∈ Set.range b
  · have hdim := (h a).trans (if_pos ha)
    obtain ⟨i,rfl⟩ := ha
    let u : weight R (b i) := ⟨x i,hx i⟩
    have hu : u ≠ 0 := fun he ↦ hn i (congrArg Subtype.val he)
    have he := (finrank_eq_one_iff_of_nonzero u hu).mp hdim
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (show (⟨_,hp⟩ : weight R (b i)) ∈ Submodule.span N {u} by rw [he];trivial)
    rw [← show c • x i = projector R (b i) v from congrArg Subtype.val hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · rw [h.other a ha,Submodule.mem_bot] at hp
    rw [hp]
    exact Submodule.zero_mem _

end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

open Diamond
variable (r : (α → rootsOfUnity m N) →* Module.End N V)

def rankFormula : Prop :=
  ∀ t : α → ZMod m, finrank N (weight r (label (RingHom.id N) t)) =
    if survives t then 1 else 0

abbrev character (N : Type u) [Field N] (t : Characters α m) :=
  label (RingHom.id N) t.val

omit [CharZero N] in
theorem multiplicities {a : Nˣ} (ha : IsPrimitiveRoot a m)
    (h : rankFormula r) : Multiplicities r (character N) := by
  intro χ
  obtain ⟨t,rfl⟩ := (all_labels (α:=α) ha).surjective χ
  have he : label (RingHom.id N) t ∈ Set.range (character N) ↔ survives t := by
    rw [all_survivors]
    constructor
    · rintro ⟨t',ht'⟩
      exact ⟨t',(all_labels ha).injective ht'⟩
    · rintro ⟨t',rfl⟩
      exact ⟨t',rfl⟩
  rw [h t]
  by_cases h₀ : survives t
  · rw [if_pos h₀,if_pos (he.mpr h₀)]
  · rw [if_neg h₀,if_neg (mt he.mp h₀)]

theorem lineBasis [FiniteDimensional N V] {a : Nˣ} (ha : IsPrimitiveRoot a m)
    (h : rankFormula r) :
    ∃ b : Basis (Characters α m) N V, ∀ i, b i ∈ weight r (character N i) := by
  haveI := enough ha α
  have hm := multiplicities r ha h
  obtain ⟨x,hx⟩ := hm.lines
  have hi : Function.Injective (character (α:=α) (m:=m) N) :=
    fun _ _ he ↦ Characters.ext ((all_labels ha).injective he)
  have hd i := (hx i).1
  have hn i := (hx i).2.1
  exact ⟨Basis.mk (independent hi hd hn) (spans hm hd hn),by
    intro i
    rw [Basis.mk_apply]
    exact hd i⟩

end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

open Diamond

/-- Multiplicity and Hodge degree on the Fermat fibre, before choosing
an ordered eigenbasis or restricting the full diagonal group. -/
def onFermat (C : Graded (Line N m) (symmetry s N)) : Prop :=
  letI := (atZero N m).toAlgebra
  let T := N ⊗[Line N m] C.V
  ∃ r : (Slots s → rootsOfUnity m N) →* Module.End N T,
    (∀ z : symmetry s N, r z.val = (C.ρ z).baseChange N) ∧
    rankFormula r ∧
    ∀ t : Characters (Slots s) m, ∀ x ∈ weight r (character N t),
      (C.d (index t)).baseChange N x = x

omit [CharZero N] [DecidableEq ι] in
theorem restricted (z : symmetry s N) (t : Characters (Slots s) m) :
    value (character N t) z.val = (coordinate s N t.val z).val := by
  exact (Diagonal.eval (RingHom.id N) t.val z).symm

omit [CharZero N] [DecidableEq ι] in
theorem degree_formula (C : Graded (Line N m) (symmetry s N)) (k : ℤ) :
    letI := (atZero N m).toAlgebra
    ∀ x, (C.d k).baseChange N x = x → ∀ j,
      (C.d j).baseChange N x = (if k = j then (1:N) else 0) • x := by
  letI := (atZero N m).toAlgebra
  intro x hx j
  by_cases he : k = j
  · subst j
    rw [if_pos rfl,one_smul,hx]
  rw [if_neg he,zero_smul]
  calc
    _ = (C.d j).baseChange N ((C.d k).baseChange N x) := by rw [hx]
    _ = ((C.d j * C.d k).baseChange N) x := by rw [LinearMap.baseChange_mul];rfl
    _ = 0 := by rw [C.disjoint _ _ (Ne.symm he),LinearMap.baseChange_zero];rfl

end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

omit [DecidableEq ι] in
theorem splitAtZero {a : Nˣ} (ha : IsPrimitiveRoot a m)
    (C : Graded (Line N m) (symmetry s N)) (h : onFermat C) :
    Nonempty (C.AtFibre (atZero N m)
      (fun t : Characters (Slots s) m ↦ coordinate s N t.val) index) := by
  letI := (atZero N m).toAlgebra
  obtain ⟨r,hr,hm,hd⟩ := h
  obtain ⟨b,hb⟩ := lineBasis r ha hm
  refine ⟨b,?_,?_⟩
  · intro z i
    rw [← hr]
    exact ((hb i) z.val).trans (congrArg (· • b i) (restricted z i))
  · intro j i
    exact degree_formula C _ _ (hd i _ (hb i)) j

def family (hz : IsPrimitiveRoot ζ m) (C : Graded (Line N m) (symmetry s N))
    (h : onFermat C) : Relative s N := by
  let a := (hz.isUnit (NeZero.pos _)).unit
  have ha : IsPrimitiveRoot a m := IsPrimitiveRoot.coe_units_iff.mp hz
  exact ⟨C,(splitAtZero ha C h).some⟩

end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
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
inductive RankedBundle (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (R : RootLoops (s₀.line L D.m).pr D.m) (O : Operators e hz) (hb : O.boundaryInvariants)
    (hp : O.LocalVariation)
    (hi : oneBasedCircuit Q d (s₀.line L D.m) R)
    (atTwo : ∃ F : OddCovariant (s₀.line L D.m) R O Q 2, F.full.fermatFibre.atFermat ∧
      let X := F.full.covers.levels
      ((hp.turn.comparison X).compared hr hn d).stalk.smoothSections hn (s₀.line L D.m).sections)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.onFermat C) (b : ℕ),
      let D₀ := FermatRank.family hz C hC
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ F : OddCovariant (s₀.line L D.m) R O Q ℓ, F.full.fermatFibre.atFermat ∧
          let T := F.full.covers.levels
          ((hp.turn.comparison T).compared hr hn d).stalk.smoothSections hn (s₀.line L D.m).sections ∧
          ((hp.turn.comparison T).compared hr hn d).stalk.bundlePeriods R₀ H₀ h₀ P₀ hn (s₀.line L D.m).sections D₀)

theorem RankedBundle.restrict (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    RankedBundle R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
      OddBundle R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro ⟨R,O,hb,hp,hi,h₂,C,hC,b,hb'⟩
  exact .sheaves R O hb hp hi h₂ ⟨FermatRank.family hz C hC,b,hb'⟩

end CharacterPair
end BUFM.PositiveBG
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

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
def WithFermatRanks (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) 
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      RankedBundle F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e



theorem WithFermatRanks.specialize {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : WithFermatRanks T H) : WithRelativeBundle T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact RankedBundle.restrict _ _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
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
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : Published.correspondenceAt d.fields) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P hs hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.PeriodComparisons (Tilt.full P hs hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment (Published.withFiniteData d.fields Λ W).core.packets.spectrum ∧
      LocalWD.Polar.ReferenceWithLocalWeights (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.WithFermatRanks (Tilt.full P hs hf (Tilt.Division.recover hx)) hP.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenOverCompletions.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_fermat_eigenspaces : Boston.Inertial.{u,u} :=
  torsion_from_projective_hodge_modules d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

theorem away_from_fermat_eigenspaces : Boston.FiniteImage.{u,u} :=
  away_from_projective_hodge_modules d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

theorem statements_from_fermat_eigenspaces : Boston.FullResults.{u} :=
  statements_from_projective_hodge_modules d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

theorem witt_from_fermat_eigenspaces : Deformation.FullWittCorollary.{u} :=
  witt_from_projective_hodge_modules d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

end BUFM.PositiveBG

end


end


-- ComplexFermatFibre
section





/-!
# Descent from the complex Fermat fibre

The geometric multiplicity and degree tests run only on zero-sum tuples
in the complex fibre. Character projectors commute with extension of
scalars. Scalar diagonals exclude every other tuple.
-/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

open Diamond
open BUFM.Periods.Weil.RationalDescent
namespace ScalarChange
variable [CharZero E] [Algebra N E] (r : Δ →* Module.End N V) (χ : Δ →* Nˣ)

omit [CharZero N] [CharZero E] in
theorem embedding : Function.Injective (fun x : V ↦ (1:E) ⊗ₜ[N] x) := by
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap N E)
    (LinearMap.ker_eq_bot.mpr (algebraMap N E).injective)
  have he : p 1 = 1 := by
    have h := DFunLike.congr_fun hp 1
    change p (algebraMap N E 1) = 1 at h
    rwa [map_one] at h
  have hl : Function.LeftInverse
      (fun t : E ⊗[N] V ↦ TensorProduct.lid N V
        (TensorProduct.map p (LinearMap.id (R:=N) (M:=V)) t))
      (fun x : V ↦ (1:E) ⊗ₜ[N] x) := by
    intro x
    dsimp only
    rw [TensorProduct.map_tmul,he,LinearMap.id_apply,TensorProduct.lid_tmul,one_smul]
  exact hl.injective

omit [CharZero N] [CharZero E] in
theorem extension (S : Submodule N V) :
    finrank E (S.baseChange E) = finrank N S := by
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective S.subtype
    (LinearMap.ker_eq_bot.mpr S.injective_subtype)
  have he : (p.baseChange E).comp (S.subtype.baseChange E) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp,hp,LinearMap.baseChange_id]
  have hr : S.baseChange E = LinearMap.range (S.subtype.baseChange E) := by
    rw [ComparisonMaps.rangeChange,Submodule.range_subtype]
  have hi : Function.LeftInverse (p.baseChange E) (S.subtype.baseChange E) := DFunLike.congr_fun he
  rw [hr,LinearMap.finrank_range_of_inj hi.injective,Module.finrank_baseChange]

end ScalarChange
end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

open Diamond
open BUFM.Periods.Weil.RationalDescent
namespace ScalarChange
variable [CharZero E] [Algebra N E] (r : Δ →* Module.End N V) (χ : Δ →* Nˣ)

def change (E : Type u) [Field E] [Algebra N E] :
    Δ →* Module.End E (E ⊗[N] V) where
  toFun g := (r g).baseChange E
  map_one' := by rw [map_one,LinearMap.baseChange_one]
  map_mul' g h := by rw [map_mul,LinearMap.baseChange_mul]

def compose (E : Type u) [Field E] [Algebra N E] : Δ →* Eˣ :=
  (Units.map (algebraMap N E).toMonoidHom).comp χ

omit [CharZero N] [CharZero E] [Fintype Δ] in
theorem value_compose (g : Δ) :
    value (compose χ E) g = algebraMap N E (value χ g) := rfl

omit [CharZero N] [CharZero E] in
theorem commutes (x : V) (y : E) :
    average (change r E) (compose χ E) (y ⊗ₜ[N] x) = y ⊗ₜ[N] average r χ x := by
  rw [apply_average,apply_average,TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro g _
  change Diamond.value (compose χ E) g⁻¹ • (r g).baseChange E (y ⊗ₜ[N] x) = _
  rw [LinearMap.baseChange_tmul,value_compose,TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul,Algebra.smul_def (Diamond.value χ g⁻¹)]
  rfl

end ScalarChange
end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

open Diamond
open BUFM.Periods.Weil.RationalDescent
namespace ScalarChange
variable [CharZero E] [Algebra N E] (r : Δ →* Module.End N V) (χ : Δ →* Nˣ)

omit [CharZero N] [CharZero E] in
theorem extend_average :
    (average r χ).baseChange E = average (change r E) (compose χ E) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | tmul a x => rw [LinearMap.baseChange_tmul,commutes]
  | add x y h k => rw [map_add,map_add,h,k]

theorem range_average : LinearMap.range (average r χ) = weight r χ := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact Diamond.image r χ v
  · intro x hx
    exact ⟨(Fintype.card Δ : N)⁻¹ • x, by
      rw [map_smul,Diamond.diagonal hx,inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]⟩

theorem baseChange : weight (change r E) (compose χ E) = (weight r χ).baseChange E := by
  rw [← range_average,← extend_average,ComparisonMaps.rangeChange,range_average]

theorem rank :
    finrank E (weight (change r E) (compose χ E)) = finrank N (weight r χ) := by
  rw [baseChange,extension]

end ScalarChange
end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

open Diamond
open BUFM.Periods.Weil.RationalDescent
namespace ScalarChange
variable [CharZero E] [Algebra N E] (r : Δ →* Module.End N V) (χ : Δ →* Nˣ)

theorem descend (f : Module.End N V)
    (h : ∀ x ∈ weight (change r E) (compose χ E), f.baseChange E x = x) :
    ∀ x ∈ weight r χ, f x = x := by
  intro x hx
  apply embedding (E:=E) (N:=N)
  have hm : (1:E) ⊗ₜ[N] x ∈ weight (change r E) (compose χ E) := by
    rw [baseChange]
    exact Submodule.tmul_mem_baseChange_of_mem _ hx
  have hf := h _ hm
  rw [LinearMap.baseChange_tmul] at hf
  exact hf

omit [CharZero N] [CharZero E] [NeZero m] in
theorem compose_label (t : α → ZMod m) :
    compose (label (RingHom.id N) t) E = label (algebraMap N E) t := by
  ext g
  rfl

end ScalarChange
end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

open Diamond
open BUFM.Periods.Weil.RationalDescent
namespace ScalarChange
variable [CharZero E] [Algebra N E] (r : Δ →* Module.End N V) (χ : Δ →* Nˣ)

omit [CharZero N] in
theorem scalar (t : α → ZMod m) (a : rootsOfUnity m N) :
    Diamond.value (label (RingHom.id N) t) (fun _ ↦ a) =
      eigenvalue (RingHom.id N) (∑ i, t i) a := by
  change (∏ i, eigenvalue (RingHom.id N) (t i) a) = _
  suffices ∀ D : Finset α, (∏ i ∈ D, eigenvalue (RingHom.id N) (t i) a) =
      eigenvalue (RingHom.id N) (∑ i ∈ D, t i) a from this _
  intro D
  induction D using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    change 1 = a.val.val ^ (0:ZMod m).val
    rw [ZMod.val_zero,pow_zero]
  | @insert i D hi ih => rw [prod_insert hi,sum_insert hi,eval_add,ih]

omit [CharZero N] in
theorem zero_sum {a : Nˣ} (ha : IsPrimitiveRoot a m)
    (r : (α → rootsOfUnity m N) →* Module.End N V)
    (hr : ∀ z : rootsOfUnity m N, r (fun _ ↦ z) = 1)
    {t : α → ZMod m} {x : V} (hx : x ∈ weight r (label (RingHom.id N) t)) (hn : x ≠ 0) :
    ∑ i, t i = 0 := by
  apply injective_of_differences (separates (RingHom.id N).injective ha)
  ext z
  rw [← scalar]
  have he := hx (fun _ ↦ z)
  rw [hr,Module.End.one_apply] at he
  apply smul_left_injective N hn
  refine he.symm.trans ?_
  change x = z.val.val ^ (0:ZMod m).val • x
  rw [ZMod.val_zero,pow_zero,one_smul]

end ScalarChange
end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

open Diamond
open BUFM.Periods.Weil.RationalDescent
namespace ScalarChange
variable [CharZero E] [Algebra N E] (r : Δ →* Module.End N V) (χ : Δ →* Nˣ)

theorem from_sum_zero {a : Nˣ} (ha : IsPrimitiveRoot a m)
    (r : (α → rootsOfUnity m N) →* Module.End N V)
    (hr : ∀ z : rootsOfUnity m N, r (fun _ ↦ z) = 1)
    (h : ∀ t : α → ZMod m, (∑ i, t i) = 0 →
      finrank E (weight (change r E) (label (algebraMap N E) t)) =
        if ∀ i, t i ≠ 0 then 1 else 0) : rankFormula r := by
  intro t
  by_cases hs : (∑ i, t i) = 0
  · rw [← rank (E:=E), compose_label,h t hs]
    simp only [survives,hs,and_true]
  have he : weight r (label (RingHom.id N) t) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun x hx ↦ by_contra (fun hn ↦ hs (zero_sum ha r hr hx hn))
  rw [he,finrank_bot,if_neg (show ¬survives t from fun ht ↦ hs ht.2)]

end ScalarChange
end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}


open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

open Diamond
open BUFM.Periods.Weil.RationalDescent
namespace ScalarChange
variable [CharZero E] [Algebra N E] (r : Δ →* Module.End N V) (χ : Δ →* Nˣ)

/-- Only zero-sum characters are tested, after extending scalars.
Scalar diagonals act trivially on projective cohomology. -/
def over (E : Type u) [Field E] [Algebra N E] (C : Graded (Line N m) (symmetry s N)) : Prop :=
  letI := (atZero N m).toAlgebra
  let T := N ⊗[Line N m] C.V
  ∃ r : (Slots s → rootsOfUnity m N) →* Module.End N T,
    (∀ z : symmetry s N, r z.val = (C.ρ z).baseChange N) ∧
    (∀ z : rootsOfUnity m N, r (fun _ ↦ z) = 1) ∧
    (∀ t : Slots s → ZMod m, (∑ i, t i) = 0 →
      finrank E (Diamond.weight (change r E) (label (algebraMap N E) t)) =
        if ∀ i, t i ≠ 0 then 1 else 0) ∧
    ∀ t : Characters (Slots s) m, ∀ x ∈ Diamond.weight (change r E) (label (algebraMap N E) t.val),
      ((C.d (index t)).baseChange N).baseChange E x = x

omit [DecidableEq ι] in
theorem over.formula {a : Nˣ} (ha : IsPrimitiveRoot a m)
    (C : Graded (Line N m) (symmetry s N)) (h : over E C) : onFermat C := by
  letI := (atZero N m).toAlgebra
  obtain ⟨r,hr,hs,hm,hd⟩ := h
  refine ⟨r,hr,from_sum_zero ha r hs hm,?_⟩
  intro t
  apply descend (E:=E)
  unfold character
  rw [compose_label]
  exact hd t

def complexFibres (j : N →+* ℂ) (C : Graded (Line N m) (symmetry s N)) : Prop :=
  letI := ((ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).symm.toRingHom.comp j).toAlgebra
  over (ULift.{u} ℂ) C

omit [DecidableEq ι] in
theorem complexFibres.formula (hz : IsPrimitiveRoot ζ m) (j : N →+* ℂ)
    (C : Graded (Line N m) (symmetry s N)) (h : complexFibres j C) : onFermat C := by
  letI := ((ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).symm.toRingHom.comp j).toAlgebra
  let a := (hz.isUnit (NeZero.pos _)).unit
  have ha : IsPrimitiveRoot a m := IsPrimitiveRoot.coe_units_iff.mp hz
  letI : CharZero (ULift.{u} ℂ) := (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).toRingHom.charZero
  exact over.formula (E:=ULift.{u} ℂ) ha C h

end ScalarChange
end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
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
inductive ComplexFermatData (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (R : RootLoops (s₀.line L D.m).pr D.m) (O : Operators e hz) (hb : O.boundaryInvariants)
    (hp : O.LocalVariation)
    (hi : oneBasedCircuit Q d (s₀.line L D.m) R)
    (atTwo : ∃ F : OddCovariant (s₀.line L D.m) R O Q 2, F.full.fermatFibre.atFermat ∧
      let X := F.full.covers.levels
      ((hp.turn.comparison X).compared hr hn d).stalk.smoothSections hn (s₀.line L D.m).sections)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres O.j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz O.j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ F : OddCovariant (s₀.line L D.m) R O Q ℓ, F.full.fermatFibre.atFermat ∧
          let T := F.full.covers.levels
          ((hp.turn.comparison T).compared hr hn d).stalk.smoothSections hn (s₀.line L D.m).sections ∧
          ((hp.turn.comparison T).compared hr hn d).stalk.bundlePeriods R₀ H₀ h₀ P₀ hn (s₀.line L D.m).sections D₀)

theorem ComplexFermatData.restrict (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    ComplexFermatData R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
      RankedBundle R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro ⟨R,O,hb,hp,hi,h₂,C,hC,b,hb'⟩
  exact .sheaves R O hb hp hi h₂ ⟨C,hC.formula hz O.j C,b,hb'⟩

end CharacterPair
end BUFM.PositiveBG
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

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
def WithComplexFermatFibre (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) 
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      ComplexFermatData F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e



theorem WithComplexFermatFibre.specialize {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : WithComplexFermatFibre T H) : WithFermatRanks T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact ComplexFermatData.restrict _ _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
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
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : Published.correspondenceAt d.fields) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P hs hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.PeriodComparisons (Tilt.full P hs hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.SeparateAttachment (Published.withFiniteData d.fields Λ W).core.packets.spectrum ∧
      LocalWD.Polar.ReferenceWithLocalWeights (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.WithComplexFermatFibre (Tilt.full P hs hf (Tilt.Division.recover hx)) hP.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenOverCompletions.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_the_complex_fermat_fibre : Boston.Inertial.{u,u} :=
  torsion_from_fermat_eigenspaces d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

theorem away_from_the_complex_fermat_fibre : Boston.FiniteImage.{u,u} :=
  away_from_fermat_eigenspaces d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

theorem statements_from_the_complex_fermat_fibre : Boston.FullResults.{u} :=
  statements_from_fermat_eigenspaces d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

theorem witt_from_the_complex_fermat_fibre : Deformation.FullWittCorollary.{u} :=
  witt_from_fermat_eigenspaces d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e M

end BUFM.PositiveBG

end


end


-- CommonPolarizations
section





/-! # A common Galois representation for comparisons and polarizations -/

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}


open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil


open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin


open Induction
namespace FinitePairs
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra L N] {Q : FieldView L N} {n : ℕ}
/-- Norm-triviality yields the required twist of all local parameters,
including monodromy. -/
theorem algebraic_of_polarization {π : (W.systems N n).Rep}
    {s : N ≃ₐ[ℚ] N} {h : RealPart L s}
    (hm : (W.systems N _).move s π = (W.systems N _).dual π)
    {C : Infinity.ClassChar L} {ψ : GK L →* ℂˣ}
    (hc : WithSeparateMaps fun R' ↦
      Infinity.FinitePolarization R'.family.weilSystem h n C ψ) :
    WithSeparateMaps fun R' ↦ Infinity.AlgebraicPair W R'.family.weilSystem π := by
  obtain ⟨R',hR',hC⟩ := hc
  refine ⟨R',hR',L,inferInstance,inferInstance,inferInstance,s,h,C,hC.algebraic,?_⟩
  rw [hm]
  intro v
  refine ⟨1, by simp, fun g ↦ ?_⟩
  simp [pull,hC.norm]

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}


open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil


open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin


open Induction
namespace FinitePairs
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra L N] {Q : FieldView L N} {n : ℕ}
/-- The reference comparison determines an attached representation
at the good places. -/
theorem reference_attached (A₀ : ArtinInputs.{u})
    (ht : WithSeparateMaps fun Q' ↦ AtReference Q'.family.weilSystem W π c t) :
    AttachedAt W c π t := by
  obtain ⟨R',_,h⟩ := ht
  have u := (h.all_lifts (A₀.tame K p Fact.out)).coordinates (A₀.tame K p Fact.out)
  have k := (u.all.specialize A₀).chosen A₀
  exact ⟨h.semi,h.continuous,atGood.of_lift R'.family.weilSystem (by ext x; rfl) k⟩

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}


open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil


open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin


open Induction
namespace FinitePairs
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra L N] {Q : FieldView L N} {n : ℕ}
/-- Each eligible multiplier acts on the same representation. Neither a
common real lift nor simultaneous choices of forms are postulated. -/
def HasPolarizations (W : Spectra.{u}) (Q : FieldView L N)
    (π : (W.systems N (Fintype.card ι)).Rep) (c : Coefficient.Comparison V.D)
    (t : GK N →* GL ι (Closure V.D)) : Prop :=
    1 < Fintype.card ι →
    ∀ (s : N ≃ₐ[ℚ] N) (h : RealPart L s),
    (W.systems N _).move s π = (W.systems N _).dual π →
    ∀ (C : Infinity.ClassChar L) (ψ : GK L →* ℂˣ),
      (WithSeparateMaps fun Q' ↦
        Infinity.FinitePolarization Q'.family.weilSystem h (Fintype.card ι) C ψ) →
      let κ := (Coefficient.canonical p V.D).exists.choose
        ∃ (τ : L →+* ℂ) (g : GK L), RealLift τ g ∧
          Nonempty (CMSign.Pairing Q g (multiplier c.j.toRingHom ψ
            (AtCoefficient.Tate.pass (Closure V.D) (AtCoefficient.Tate.cyc L κ)) (Fintype.card ι)) (indexed t))

/-- One semisimple representation realizes the local comparisons,
the labelled dimensions, the period test and the polarizations. -/
structure CommonAttachment (Φ : Rational.PeriodRings) (W : Spectra.{u})
    : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (W.systems N (Fintype.card ι)).Rep),
    RealBase N → π = (W.systems N _).dual π →
    ∀ a : Highest.Weight N (Fintype.card ι), Highest.OfWeight (W.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      ∃ t : GK N →* GL ι (Closure V.D),
        (WithSeparateMaps fun Q' ↦ AtReference Q'.family.weilSystem W π c t) ∧
        Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t
          (Highest.numbers a) ∧
        (a = 0 → WithSeparateMaps fun Q' ↦ OrdinaryComparison W Q'.family π c t)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (W.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ _ : CM Q, (WithSeparateMaps fun Q' ↦ Infinity.AlgebraicPair W Q'.family.weilSystem π) →
       Highest.OfWeight (W.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      ∃ t : GK N →* GL ι (Closure V.D),
        (WithSeparateMaps fun Q' ↦ AtReference Q'.family.weilSystem W π c t) ∧
        Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a) ∧
        (WithSeparateMaps fun Q' ↦ ReferencePeriods Φ Q'.family.weilSystem W π c t) ∧
        HasPolarizations W Q π c t

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}


open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil


open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin


open Induction
namespace FinitePairs
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra L N] {Q : FieldView L N} {n : ℕ}
theorem CommonAttachment.project (D : CommonAttachment Φ W)
    (A₀ : ArtinInputs.{u}) :
    SeparateAttachment W ∧ ReferenceWithLocalWeights Φ W := by
  refine ⟨?_,D.real,?_⟩
  · intro F M i _ _ _ _ _ _ _ Q π a ha hi s h hm C ψ hc p _ V _ c
    obtain ⟨t,ht,_,_,hu⟩ := D.cm (ι:=i) Q π a ⟨h.real,h.imaginary,h.degree⟩
      (algebraic_of_polarization hm hc) ha V c
    exact ⟨t, reference_attached A₀ ht, hu hi s h hm C ψ hc⟩
  · intro F M i _ _ _ _ _ _ _ Q π a hQ hπ ha p _ V _ c
    obtain ⟨t,ht,hd,hp,_⟩ := D.cm (ι:=i) Q π a hQ hπ ha V c
    exact ⟨t,ht,hd,hp⟩

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}


open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil


open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000


open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin


open Induction
namespace FinitePairs
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra L N] {Q : FieldView L N} {n : ℕ}
/-- The common representation condition is equivalent to the two separate
existence assertions. Only the comparison at good places is used to
identify the second representation in the converse direction. -/
theorem common_iff (A₀ : ArtinInputs.{u}) :
    CommonAttachment Φ W ↔ SeparateAttachment W ∧ ReferenceWithLocalWeights Φ W := by
  refine ⟨fun D ↦ D.project A₀, fun H ↦ ⟨H.2.real,?_⟩⟩
  intro F M i _ _ _ _ _ _ _ Q π a hQ hπ ha p _ V _ c
  obtain ⟨t,ht,hd,hp⟩ := H.2.cm (ι:=i) Q π a hQ hπ ha V c
  refine ⟨t,ht,hd,hp,?_⟩
  intro hi s h hm C ψ hc
  obtain ⟨t',ht',τ,g,hg,⟨b⟩⟩ := H.1 (ι:=i) Q π a ha hi s h hm C ψ hc V c
  obtain ⟨R',_,u⟩ := ht
  have v := (u.all_lifts (A₀.tame M p Fact.out)).coordinates (A₀.tame M p Fact.out)
  exact ⟨τ,g,hg,v.pull A₀ ht' b⟩

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 7900000
set_option synthInstance.maxHeartbeats 1600000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
open BaseChange.Satake.Cuspidal Crystalline
namespace Published

/-- Supply the arithmetic theorem used to identify the completed
fields. This is the same derivation as in the comparison of levels. -/
theorem PerPlaceArithmetic.artinFromExtensions (E₁ : PerPlaceArithmetic.{u})
    (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (D : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K) : ArtinInputs.{u} := by
  let P := d.fields.allFields
  have test : P.FiniteNorm := d.fields.test.norm
  have A := E₁.fixed test
  have B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormTheorem P K := fun K _ _ ↦ (D K).fixed test
  let R := A.withCommonTrace.unitTypes.represented.divisible.tameSequence.frobenii.moduli
  let S := R.artin.lifts.quotients.structureLaws.fibres.pairings.support.geometric.fields
  let T := S.inertial.pairing.real.brauer.completion.euler.components.closed
  let H := T.height.rational.shifted.fields
  let N := PlaceRing.DirectArtin.LocalSymbols.assembled
    (LocalWD.Infinity.Global.finite (LocalWD.Infinity.Global.forget B)) H.split
  exact ((H.absolute.compact.classical N).shared N).artin

end Published
end BUFM.PositiveBG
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
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Theorems.{u})
    (Λ : Published.correspondenceAt d.fields) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.fields Λ W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.fields Λ W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.fields Λ W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormSubgroups K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.tensorCriterion)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ (Tilt.full P hs hf (Tilt.Division.recover hx)).filteredExact)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.PeriodComparisons (Tilt.full P hs hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.fields Λ W).core.transferForGivenSymbols)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.fields Λ W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.DiscExtension.{u} ∧
      CharacterPair.WithComplexFermatFibre (Tilt.full P hs hf (Tilt.Division.recover hx)) hP.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.fields Λ W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.fields Λ W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenOverCompletions.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.Prescribed.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr


theorem torsion_from_a_common_attachment : Boston.Inertial.{u,u} :=
  torsion_from_the_complex_fermat_fibre d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.project (E₁.artinFromExtensions d B))
    A S T₀ g c' a₀ r e M

theorem away_from_a_common_attachment : Boston.FiniteImage.{u,u} :=
  away_from_the_complex_fermat_fibre d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.project (E₁.artinFromExtensions d B))
    A S T₀ g c' a₀ r e M

theorem statements_from_a_common_attachment : Boston.FullResults.{u} :=
  statements_from_the_complex_fermat_fibre d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.project (E₁.artinFromExtensions d B))
    A S T₀ g c' a₀ r e M

theorem witt_from_a_common_attachment : Deformation.FullWittCorollary.{u} :=
  witt_from_the_complex_fermat_fibre d Λ W E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.project (E₁.artinFromExtensions d B))
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end
