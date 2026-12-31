import Packed743.B0051
import Packed743.B0046
import CoreBatch00447
import CoreBatch10775


-- Extended755.E036
section


/-! # Commutation of the operators which insert a single block -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
open scoped Classical
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 430000

namespace Constituents
variable {X : Type u} [Zero X] {V : X → Prop}
/-- Binary composition multiplicities in strictly positive rank. -/
structure Binary (V : X → Prop) where
  positive : ¬ V 0
  pair : X → X → Multiset X
  closed : ∀ {a b}, V a → V b → ∀ c ∈ pair a b, V c
  swap : ∀ {a b}, V a → V b → pair a b = pair b a
  assoc : ∀ {a b c}, V a → V b → V c →
    (pair a b).bind (fun d ↦ pair d c) = (pair b c).bind (pair a)

namespace Binary
variable (P : Binary V)

/-- Adjoin the trivial group in degree zero and discard invalid labels. -/
def block (a b : X) : Multiset X :=
  if V a then if b = 0 then {a} else if V b then P.pair a b else 0 else 0

theorem on_positive {a b : X} (ha : V a) (hb : V b) :
    P.block a b = P.pair a b := by
  have h : b ≠ 0 := fun e ↦ P.positive (e ▸ hb)
  simp only [block,if_pos ha,if_neg h,if_pos hb]

theorem start {a : X} (ha : V a) : P.block a 0 = {a} := by
  simp [block,ha]

end Binary
end Constituents
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
open scoped Classical
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 430000

namespace Constituents
variable {X : Type u} [Zero X] {V : X → Prop}
namespace Binary
variable (P : Binary V)

theorem nested {x y z : X} (hx : V x) (hy : V y) (hz : V z) :
    (P.block y z).bind (P.block x) =
      (P.pair x y).bind (fun d ↦ P.pair d z) := by
  rw [P.on_positive hy hz,P.assoc hx hy hz]
  exact Multiset.bind_congr fun c hc ↦ P.on_positive hx (P.closed hy hz c hc)

theorem exchanging (x y z : X) :
    (P.block y z).bind (P.block x) = (P.block x z).bind (P.block y) := by
  by_cases hx : V x
  · by_cases hy : V y
    · by_cases hz : z = 0
      · subst z
        rw [P.start hy,P.start hx,Multiset.singleton_bind,Multiset.singleton_bind,
          P.on_positive hx hy,P.on_positive hy hx,P.swap hx hy]
      · by_cases hv : V z
        · rw [P.nested hx hy hv,P.nested hy hx hv,P.swap hx hy]
        · simp [block,hx,hy,hz,hv]
    · have h : P.block y = fun _ ↦ 0 := by ext t : 1; simp [block,hy]
      simp [h]
  · have h : P.block x = fun _ ↦ 0 := by ext t : 1; simp [block,hx]
    simp [h]

def step (x : X) (s : Multiset X) := s.bind (P.block x)

instance left : LeftCommutative P.step := by
  constructor
  intro x y s
  unfold step
  rw [Multiset.bind_assoc,Multiset.bind_assoc]
  exact Multiset.bind_congr fun z _ ↦ P.exchanging x y z

end Binary
end Constituents
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
end
end


-- Extended755.E037
section


/-! # Induction in stages with each composition multiplicity -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
open scoped Classical
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 430000

namespace Constituents
variable {X : Type u} [Zero X] {V : X → Prop}
namespace Binary
variable (P : Binary V)

def constituents (s : Multiset X) := s.foldr P.step {0}

theorem one {a : X} (ha : V a) : P.constituents {a} = {a} := by
  rw [constituents,Multiset.foldr_singleton,step,Multiset.singleton_bind,P.start ha]

theorem nonempty_blocks {s : Multiset X} (hs : s ≠ 0) (hv : ∀ a ∈ s, V a) :
    ∀ a ∈ P.constituents s, V a := by
  induction s using Multiset.induction_on with
  | empty => exact False.elim (hs rfl)
  | @cons x s ih =>
    have hx := hv x (Multiset.mem_cons_self x s)
    by_cases hn : s = 0
    · subst s
      rw [Multiset.cons_zero,P.one hx]
      simpa using hx
    have h := ih hn fun a ha ↦ hv a (Multiset.mem_cons_of_mem ha)
    intro c hc
    rw [constituents,Multiset.foldr_cons,step] at hc
    obtain ⟨a,ha,hc⟩ := Multiset.mem_bind.mp hc
    have ha' := h a ha
    rw [P.on_positive hx ha'] at hc
    exact P.closed hx ha' c hc

theorem expand (s t : Multiset X) :
    t.foldr P.step s = s.bind (fun c ↦ t.foldr P.step {c}) := by
  induction t using Multiset.induction_on with
  | empty => simpa using (Multiset.bind_singleton s id).symm
  | @cons a t ih =>
    rw [Multiset.foldr_cons,ih,step,Multiset.bind_assoc]
    exact Multiset.bind_congr fun c _ ↦ by rw [Multiset.foldr_cons,step]

end Binary
end Constituents
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
open scoped Classical
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 430000

namespace Constituents
variable {X : Type u} [Zero X] {V : X → Prop}
theorem Binary.stages {I : Type u} {U : Class I → Prop} (P : Binary U) :
    inStages P.constituents U := by
  intro s t hs hv _
  change ∀ a ∈ s, U a at hv
  rw [add_comm s t,Binary.constituents,Multiset.foldr_add]
  change t.foldr P.step (P.constituents s) = _
  rw [P.expand]
  refine Multiset.bind_congr fun c hc ↦ ?_
  have h := P.nonempty_blocks hs hv c hc
  rw [add_comm ({c} : Multiset (Class I)) t,Binary.constituents,Multiset.foldr_add]
  change _ = t.foldr P.step (P.constituents {c})
  rw [P.one h]
end Constituents
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
end
end


-- Extended755.E038
section


/-! # The comparison of orders from transpositions and three-block cycles -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
open scoped Classical
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 430000

namespace Constituents
variable {X : Type u} [Zero X] {V : X → Prop}
/-- Normalized induction in a specified order. Only a single new
block, and permutations of at most three simple blocks, are tested. -/
structure Ordered (V : X → Prop) where
  row : List X → Multiset X
  one : ∀ {a}, V a → row [a] = {a}
  closed : ∀ {a b}, V a → V b → ∀ c ∈ row [a,b], V c
  symmetry : ∀ {a b}, V a → V b → row [a,b] = row [b,a]
  cycle : ∀ {a b c}, V a → V b → V c → row [c,a,b] = row [a,b,c]
  insert : ∀ {a : X} {s : List X}, V a → s ≠ [] → (∀ x ∈ s, V x) →
    row (a :: s) = (row s).bind fun x ↦ row [a,x]

namespace Ordered
variable (H : Ordered V)

def operators (hz : ¬ V 0) : Binary V where
  positive := hz
  pair a b := H.row [a,b]
  closed := H.closed
  swap := H.symmetry
  assoc {a b c} ha hb hc := by
    calc
      _ = (H.row [a,b]).bind (fun d ↦ H.row [c,d]) :=
        Multiset.bind_congr fun d hd ↦ H.symmetry (H.closed ha hb d hd) hc
      _ = H.row [c,a,b] := (H.insert hc (by simp) (by simp [ha,hb])).symm
      _ = H.row [a,b,c] := H.cycle ha hb hc
      _ = _ := H.insert ha (by simp) (by simp [hb,hc])

end Ordered
end Constituents
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
open scoped Classical
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 430000

namespace Constituents
variable {X : Type u} [Zero X] {V : X → Prop}
namespace Ordered
variable (H : Ordered V) (hz : ¬ V 0)

theorem sorted_value {s : List X} (hn : s ≠ []) (hv : ∀ a ∈ s, V a) :
    H.row s = (H.operators hz).constituents s := by
  induction s with
  | nil => exact False.elim (hn rfl)
  | cons a s ih =>
    have ha := hv a (List.mem_cons_self ..)
    by_cases e : s = []
    · subst s
      exact (H.one ha).trans ((H.operators hz).one ha).symm
    have hv' : ∀ b ∈ s, V b := fun b hb ↦ hv b (List.mem_cons_of_mem _ hb)
    rw [H.insert ha e hv',ih e hv']
    change _ = (H.operators hz).constituents (a ::ₘ (s : Multiset X))
    simp only [Binary.constituents,Multiset.foldr_cons,Binary.step]
    apply Multiset.bind_congr
    intro b hb
    have h := (H.operators hz).nonempty_blocks (s:=s) (by simpa using e)
      (by simpa using hv') b hb
    exact ((H.operators hz).on_positive ha h).symm

include hz in
theorem permute {s t : List X} (hn : s ≠ []) (hv : ∀ a ∈ s, V a) (h : s.Perm t) :
    H.row s = H.row t := by
  have ht : t ≠ [] := fun e ↦ hn (by subst t; simpa using h)
  have hV : ∀ b ∈ t, V b := fun b hb ↦ hv b (h.mem_iff.mpr hb)
  rw [H.sorted_value hz hn hv,H.sorted_value hz ht hV,Multiset.coe_eq_coe.mpr h]

end Ordered
end Constituents
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
end
end


-- Extended755.E047
section


/-! # A transformation commuting with two-block induction commutes with every row -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
open scoped Classical
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 430000

namespace Constituents
variable {X : Type u} [Zero X] {V : X → Prop}

/-- An action on simple classes, tested on inductions of two blocks. -/
structure PairMap (H : Ordered V) where
  act : X → X
  valid : ∀ {x}, V x → V (act x)
  on_pairs : ∀ {x y}, V x → V y →
    (H.row [x,y]).map act = H.row [act x,act y]

namespace PairMap
variable {H : Ordered V} (f : PairMap H)

theorem on_rows (hz : ¬ V 0) {s : List X} (hn : s ≠ []) (hv : ∀ a ∈ s, V a) :
    (H.row s).map f.act = H.row (s.map f.act) := by
  induction s with
  | nil => exact False.elim (hn rfl)
  | cons a s ih =>
    have ha := hv a (List.mem_cons_self ..)
    by_cases e : s = []
    · subst s
      simp [H.one ha,H.one (f.valid ha)]
    have hv' : ∀ b ∈ s, V b := fun b hb ↦ hv b (List.mem_cons_of_mem _ hb)
    have hg : ∀ b ∈ s.map f.act, V b := by
      intro b hb
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      exact f.valid (hv' c hc)
    rw [H.insert ha e hv',List.map_cons,H.insert (f.valid ha) (by simpa using e) hg,
      ← ih e hv',Multiset.map_bind,Multiset.bind_map]
    apply Multiset.bind_congr
    intro b hb
    rw [H.sorted_value hz e hv'] at hb
    exact f.on_pairs ha ((H.operators hz).nonempty_blocks (by simpa using e)
      (by simpa using hv') b hb)

end PairMap
end Constituents
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
end
end


-- Extended755.E039
section



/-! # Positive rank and equality of Weil–Deligne labels -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}

theorem genuine_positive (b : Place N) :
    ¬ genuine b 0 := by
  rintro ⟨n,hn,A,_,h⟩
  change code (testOperators false id A) = code (fun _ ↦ (0 : Square 0)) at h
  obtain ⟨e,_⟩ := equal.mp h
  have hh := e.finrank_eq
  simp [VectorAt] at hh
  omega

theorem label_of_parameterCode {m : ℕ} {A B : Parameter (reference b) m}
    (h : parameterCode A = parameterCode B) : A.label = B.label := by
  obtain ⟨e,he⟩ := equal.mp h
  refine Parameter.same_label.mpr ⟨Anti.matrix e,fun g ↦ Units.ext ?_,?_⟩
  · exact matrix_intertwines e (A.r g).val (B.r g).val (he (some g))
  · exact matrix_intertwines e A.N B.N (he none)
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
end


-- Extended755.E041
section




/-! # Reading the factors of the induction of a finite family in one order -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}

open Jacquet.Parabolic

/-- The actual successive quotient modules of one ordered induction. -/
def orderedLayers (M : Models.{u}) (b : Place N)
    (H : Ordered (genuine b)) : Prop :=
  ∀ {ι A : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype A]
      (d : A → ℕ), (∀ i, 0 < d i) → (∑ i, d i) = Fintype.card ι →
    ∀ C : ∀ i, Parameter (reference b) (d i), (∀ i, (C i).FrobeniusSemisimple) →
    letI := (placeTopology b).top
    letI := (placeTopology b).ring
    ∃ l : LinearOrder A,
      letI := l
      ∃ (D : Jacquet.Parabolic.Blocks ι (blockAt d)) (k : ℕ)
        (U : Fin k → Parameter (reference b) (Fintype.card ι))
        (Z : StableSeries (Parabolic.translate (productAction M 0 C D)) k),
        (∀ i, (U i).FrobeniusSemisimple) ∧
        (∀ i, Z.layer i (M.space (ι:=ι) b (U i).label).r) ∧
        H.row ((Finset.univ.sort (· ≤ ·)).map fun i ↦ parameterCode (C i)) =
          Finset.univ.val.map (fun i ↦ parameterCode (U i))
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}

theorem ordered_read {X A : Type u} [Zero X] [Fintype A] [LinearOrder A]
    {V : X → Prop} (H : Ordered V) (hz : ¬ V 0)
    (f : A → X) (hv : ∀ i, V (f i)) (n : ℕ) (d : A → ℕ)
    (hn : 0 < n) (he : (∑ i, d i) = n) :
    H.row ((Finset.univ.sort (· ≤ ·)).map f) =
      (H.operators hz).constituents (Finset.univ.val.map f) := by
  have ha : Nonempty A := by
    rcases isEmpty_or_nonempty A with h|h
    · rw [Fintype.sum_empty] at he
      omega
    · exact h
  have hsort : ((Finset.univ.sort (· ≤ ·)).map f : List X) ≠ [] := by
    intro h
    have e := congrArg List.length h
    simp at e
  rw [H.sorted_value hz hsort (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hv i)]
  change (H.operators hz).constituents ((↑(Finset.univ.sort (· ≤ ·) : List A) : Multiset A).map f) = _
  rw [Finset.sort_eq]
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
end


-- Extended755.E042
section


/-! # The product law and the occurrence of a specified parameter as a subquotient -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}

open Jacquet.Parabolic

theorem subquotient_from_layers {H : Ordered (genuine b)}
    (hl : orderedLayers M₀ b H)
    {ι A : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype A]
    (d : A → ℕ) (hd : ∀ i, 0 < d i) (he : (∑ i, d i) = Fintype.card ι)
    (C : ∀ i, Parameter (reference b) (d i))
    (B : Parameter (reference b) (Fintype.card ι))
    (hc : ∀ i, (C i).FrobeniusSemisimple)
    (h : parameterCode B ∈ (H.operators (genuine_positive b)).constituents
      (Finset.univ.val.map (fun i ↦ parameterCode (C i)))) :
    LocalSubquotient (ι:=ι) M₀ 0 C B := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  obtain ⟨l,D,k,U,Z,_,hs,hz⟩ := hl d hd he C hc
  letI := l
  rw [ordered_read H (genuine_positive b) _ (fun i ↦ ⟨_,hd i,C i,hc i,rfl⟩)
    _ d Fintype.card_pos he] at hz
  rw [hz] at h
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp h
  have e := label_of_parameterCode hi
  have hq := hs i
  rw [e] at hq
  obtain ⟨X,hX,p,hp,hg⟩ := Z.in_representation hq
  exact ⟨l,D,X,hX,p,hp,hg⟩
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}

/-- Langlands and Zelevinsky in a single chosen order for each row.
There is no relation between the different orders in these two fields. -/
structure OrderedClassification (M : Models.{u}) (b : Place N) where
  H : Ordered (genuine b)
  layers : orderedLayers M b H
  quotient : ∀ s : FactorsAt b, s ≠ 0 → Products.discrete (genuine b) s →
    ∃ l : List _, (l : FactorsAt b) = s ∧ s.sum ∈ H.row l
  irreducible : ∀ {n : ℕ}, 0 < n → ∀ D : Parameter (reference b) n, D.FrobeniusSemisimple →
    hasWhittaker (b:=b) (onFin M D) →
    ∃ l : List _, l ≠ [] ∧ Products.discrete (genuine b) (l : FactorsAt b) ∧
      H.row l = {parameterCode D}

def OrderedClassification.composition (O : OrderedClassification M₀ b) :
    CompositionFactors M₀ b where
  J := (O.H.operators (genuine_positive b)).constituents
  singleton _ h := (O.H.operators _).one h
  stages := (O.H.operators _).stages
  langlands s hn hs := by
    obtain ⟨l,rfl,h⟩ := O.quotient s hn hs
    rw [← O.H.sorted_value _ (by simpa using hn) (fun c hc ↦ (hs c hc).1)]
    exact h
  generic hn D hd hw := by
    obtain ⟨l,hl,hs,he⟩ := O.irreducible hn D hd hw
    exact ⟨l,by simpa using hl,hs,
      (O.H.sorted_value _ hl (fun c hc ↦ (hs c hc).1)).symm.trans he⟩
  realize d hd he C B hc _ h := subquotient_from_layers O.layers d hd he C B hc h

theorem from_ordered {M : Models.{u}} (h : ∀ {N : Type u} [Field N] [NumberField N]
    (b : Place N), Nonempty (OrderedClassification M b)) :
    ConstituentsAtEveryPlace M := fun b ↦ (h b).map OrderedClassification.composition
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
end


-- Extended755.E048
section




/-! # From discrete parameters to all generic parameters -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}

abbrev CodeAt (b : Place N) := Simultaneous.Class (Option (group (reference b)))

namespace OrderedClassification
variable (O : OrderedClassification M₀ b)

theorem single_value {s : List (CodeAt b)} {c : CodeAt b}
    (hn : s ≠ []) (hd : Products.discrete (genuine b) (s : FactorsAt b))
    (h : O.H.row s = {c}) : (s : FactorsAt b).sum = c := by
  have hx := O.composition.langlands s (by simpa using hn) hd
  rw [O.H.sorted_value (genuine_positive _) hn (fun a ha ↦ (hd a ha).1)] at h
  change _ ∈ (O.H.operators (genuine_positive b)).constituents s at hx
  rwa [h,Multiset.mem_singleton] at hx

theorem on_generic (f : PairMap O.H) (e : CodeAt b ≃+ CodeAt b)
    (single : ∀ x, genuine b x → indecomposable x → f.act x = e x)
    {n : ℕ} (hn : 0 < n) (A : Parameter (reference b) n)
    (ha : A.FrobeniusSemisimple) (hw : hasWhittaker (b:=b) (onFin M₀ A)) :
    f.act (parameterCode A) = e (parameterCode A) := by
  obtain ⟨s,hn',hd,h⟩ := O.irreducible hn A ha hw
  have hv : ∀ x ∈ s, genuine b x := fun x hx ↦ (hd x hx).1
  have hp : O.H.row (s.map f.act) = {f.act (parameterCode A)} := by
    rw [← f.on_rows (genuine_positive _) hn' hv,h,Multiset.map_singleton]
  have he : (s.map f.act : FactorsAt b) = (s : FactorsAt b).map e := by
    rw [← Multiset.map_coe]
    exact Multiset.map_congr rfl fun x hx ↦ single x (hd x hx).1 (hd x hx).2
  have hh : Products.discrete (genuine b) (s.map f.act : FactorsAt b) := by
    intro y hy
    rw [he] at hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    exact ⟨single x (hd x hx).1 (hd x hx).2 ▸ f.valid (hd x hx).1,
      Scaling.indecomposable_image e x (hd x hx).2⟩
  have hr := O.single_value (by simpa using hn') hh hp
  rw [he,← map_multiset_sum,O.single_value hn' hd h] at hr
  exact hr.symm

end OrderedClassification
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
end
