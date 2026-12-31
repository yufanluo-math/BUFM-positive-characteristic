import CoreBatch10842
import PositiveGrothendieck


-- InducedClassSeries
section



/-! # Composition series and arithmetic of positive Grothendieck classes -/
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


open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Jacquet.Parabolic
open DefiniteCatalogue.Intrinsic.Spherical
variable {χ₀ : Ideles N →* ℂˣ} {A₀ : Type u} [Fintype A₀]
    {d₀ : A₀ → ℕ}


open scoped Classical
open Grothendieck

theorem hasSeries.genuine_factors [LinearOrder A₀] [Nonempty ι]
    {P : Blocks ι (blockAt d₀)}
    {C : ∀ i, Parameter (reference b) (d₀ i)} {s : FactorsAt b}
    (h : hasSeries P M₀ C s) : positive (genuine b) s := by
  obtain ⟨k,U,Z,hU,_,rfl⟩ := h
  intro x hx
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
  exact ⟨_,Fintype.card_pos,U i,hU i,rfl⟩

/-- The Grothendieck class of the normalized induction computed with the
chosen standard parabolic, represented by an actual composition series. -/
def productSeries (M : Models.{u}) (b : Place N)
    (G : Grothendieck (genuine b)) : Prop :=
  ∀ {ι A : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype A]
      (d : A → ℕ), (∀ i, 0 < d i) → (∑ i, d i) = Fintype.card ι →
    ∃ l : LinearOrder A,
      letI := l
      ∃ P : Blocks ι (blockAt d),
        ∀ C : ∀ i, Parameter (reference b) (d i), (∀ i, (C i).FrobeniusSemisimple) →
          ∃ s, hasSeries P M C s ∧ G.total s = ∏ i, G.simple (parameterCode (C i))

variable {G : Grothendieck (genuine b)}

/-- The order of the two summands does not matter for their class.
Positivity is deduced from the composition series in the sum of the ranks. -/
theorem productSeries.two (h : productSeries M₀ b G) : G.two := by
  rintro _ _ ⟨n,hn,X,hX,rfl⟩ ⟨m,hm,Y,hY,rfl⟩
  let d : ULift.{u} Bool → ℕ := fun i ↦ if i.down then n else m
  let C : ∀ i, Parameter (reference b) (d i) :=
    fun i ↦ match i with
    | ⟨true⟩ => X
    | ⟨false⟩ => Y
  have hd : ∀ i, 0 < d i := by
    rintro ⟨_|_⟩
    · exact hm
    · exact hn
  have hC : ∀ i, (C i).FrobeniusSemisimple := by
    rintro ⟨_|_⟩
    · exact hY
    · exact hX
  letI : NeZero (n + m) := ⟨by omega⟩
  let e : Bool ≃ ULift.{u} Bool := Equiv.ulift.symm
  have he : (∑ i, d i) = Fintype.card (ULift.{u} (Fin (n + m))) := by
    rw [← e.sum_comp d, Fintype.sum_bool]
    simp [d,e]
  obtain ⟨l,P,hP⟩ := h (ι:=ULift.{u} (Fin (n + m))) d hd he
  obtain ⟨s,hs,hG⟩ := hP C hC
  refine ⟨s,hs.genuine_factors,hG.trans ?_⟩
  rw [← e.prod_comp (fun i ↦ G.simple (parameterCode (C i))), Fintype.prod_bool]
  rfl

theorem productSeries.layers (h : productSeries M₀ b G) :
    commonParabolic M₀ b (G.ordered h.two) := by
  intro ι A _ _ _ _ d hd he
  obtain ⟨l,P,hP⟩ := h d hd he
  refine ⟨l,P,?_⟩
  intro C hC
  obtain ⟨s,hs,hG⟩ := hP C hC
  letI := l
  have eq : G.product (((Finset.univ.sort (· ≤ ·) : List A) : Multiset A).map
      (fun i ↦ parameterCode (C i))) = G.total s := by
    rw [Finset.sort_eq, hG]
    unfold Grothendieck.product
    rw [Multiset.map_map]
    rfl
  have e := G.expand_eq hs.genuine_factors eq.symm
  change hasSeries P M₀ C (G.expand (((Finset.univ.sort (· ≤ ·) : List A) :
    Multiset A).map (fun i ↦ parameterCode (C i))))
  rw [e]
  exact hs

/-- Published input in the graded ring. A quotient contributes positively,
and an irreducible generic induction represents the given basis element. -/
structure GrothendieckClassification (M : Models.{u}) (b : Place N) where
  classes : Grothendieck (genuine b)
  layers : productSeries M b classes
  quotient : ∀ s : FactorsAt b, s ≠ 0 → Products.discrete (genuine b) s →
    0 < classes.coefficient s.sum (classes.product s)
  generic : ∀ {n : ℕ}, 0 < n → ∀ D : Parameter (reference b) n, D.FrobeniusSemisimple →
    hasWhittaker (b:=b) (onFin M D) →
    ∃ s, s ≠ 0 ∧ Products.discrete (genuine b) s ∧ classes.product s = classes.simple (parameterCode D)

namespace GrothendieckClassification
variable (F : GrothendieckClassification M₀ b)

def parabolic : FixedParabolicClassification M₀ b where
  H := F.classes.ordered (productSeries.two F.layers)
  layers := productSeries.layers F.layers
  quotient := by
    intro s hn hs
    have ht : positive (genuine b) s := fun x hx ↦ (hs x hx).1
    have he := (F.classes.occurs (productSeries.two F.layers) hn ht).mp (F.quotient s hn hs)
    refine ⟨s.toList,Multiset.coe_toList s,?_⟩
    change s.sum ∈ F.classes.expand (s.toList : Multiset _)
    rw [Multiset.coe_toList]
    exact he
  irreducible := by
    intro n hn D hD hw
    obtain ⟨s,hs,hd,he⟩ := F.generic hn D hD hw
    have hx : genuine b (parameterCode D) := ⟨_,hn,D,hD,rfl⟩
    refine ⟨s.toList,?_,?_,?_⟩
    · intro h
      apply hs
      rw [← Multiset.coe_toList s,h]
      rfl
    · rw [Multiset.coe_toList]
      exact hd
    · change F.classes.expand (s.toList : Multiset _) = _
      rw [Multiset.coe_toList]
      exact F.classes.single hx he

end GrothendieckClassification

end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- AutoTransferRodier
section


/-! # One constituent theorem suffices for products of all lengths

Use Rodier's binary assertion for general linear groups in the graded
Grothendieck ring. Labels are full simultaneous operator classes. In
particular, the extra nilpotent endomorphism is part of every sum.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
open scoped Classical
open Constituents
universe u
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 430000
namespace Constituents.Grothendieck

variable {X : Type u} [AddCommMonoid X] {V : X → Prop}
    (G : Grothendieck V)

/-- The constituent of the union of the two Langlands multisets.
Only its occurrence is used, not the multiplicity-one assertion. -/
def rodier : Prop :=
  ∀ a b, V a → V b → 0 < G.coefficient (a + b) (G.simple a * G.simple b)

variable {G}

theorem rodier.pair (R : G.rodier) (h : G.two) {a b : X} (ha : V a) (hb : V b) :
    a + b ∈ G.expand {a,b} := by
  have hp : positive V ({a,b} : Multiset X) := by simp [positive,ha,hb]
  apply (G.occurs h (by simp) hp).mp
  simpa [product] using R a b ha hb

theorem rodier.contains (R : G.rodier) (h : G.two) {s : Multiset X} (hn : s ≠ 0)
    (hs : positive V s) : s.sum ∈ G.expand s := by
  induction s using Multiset.induction_on with
  | empty => exact (hn rfl).elim
  | @cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have hp : positive V s := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    by_cases h₀ : s = 0
    · subst s
      have e : G.expand {a} = {a} := G.single ha (by simp [product])
      simpa using (show a ∈ G.expand {a} by rw [e]; simp)
    have ht := ih h₀ hp
    rw [G.addBlock h ha h₀ hp,Multiset.sum_cons]
    exact Multiset.mem_bind.mpr ⟨s.sum,ht,R.pair h ha (G.expand_positive _ _ ht)⟩

theorem rodier.coefficient_sum (R : G.rodier) (h : G.two) {s : Multiset X} (hn : s ≠ 0)
    (hs : positive V s) : 0 < G.coefficient s.sum (G.product s) :=
  (G.occurs h hn hs).mpr (R.contains h hn hs)

/-- If the class of the induction is a single irreducible, its
entire parameter is the sum. Validity of the target is a consequence. -/
theorem rodier.irreducible (R : G.rodier) (h : G.two) {s : Multiset X} (hn : s ≠ 0)
    (hs : positive V s) {z : X} (he : G.product s = G.simple z) : z = s.sum := by
  have hpos := R.coefficient_sum h hn hs
  rw [he] at hpos
  by_cases hz : V z
  · rw [G.coefficient_simple _ hz] at hpos
    split at hpos
    · exact (by assumption : s.sum = z).symm
    · omega
  · by_cases hsum : V s.sum <;> simp [coefficient,simple,hz,hsum] at hpos

theorem rodier.irreducible_product (R : G.rodier) (h : G.two)
    {A : Type u} [Fintype A] [Nonempty A] (d : A → X)
    (hd : ∀ i, V (d i)) {z : X} (he : (∏ i, G.simple (d i)) = G.simple z) :
    z = ∑ i, d i := by
  let s := Finset.univ.val.map d
  have hn : s ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty A›
    have hi : d i ∈ s := Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
    intro hz
    simp [hz] at hi
  have hs : positive V s := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    exact hd i
  exact R.irreducible h hn hs (by unfold product s; rw [Multiset.map_map]; exact he)

end Constituents.Grothendieck

#print axioms Constituents.Grothendieck.rodier.irreducible_product
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
end

end


-- AutoTransferSpeh
section


/-! # The parameter of a discrete automorphic block

For a generic unitarizable center use its essentially square-integrable
factors with real exponents of spread strictly below one (Lapid–Mao).
The hypotheses on quotients describe induction in stages and local
Langlands on an ordered standard module. They do not mention Speh
representations, discrete automorphic representations, or base change.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
open scoped Classical
open Constituents
universe u
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 430000
namespace StandardModule

variable {I : Type u} {V : Class I → Prop}
    {G : Grothendieck V} {T : ℤ → Class I ≃+ Class I}

def weight (b : ℕ) (j : Fin b) : ℤ := (b : ℤ) - 1 - 2 * j.val

/-- Integer labels in an inducing list denote half-integral norm twists. -/
def row (k : ℤ) (s : List (Class I)) : List (ℤ × Class I) :=
  s.map fun x ↦ (k,x)

def descending (e : Class I → ℝ) (x y : ℤ × Class I) : Prop :=
  e y.2 + y.1 / 2 ≤ e x.2 + x.1 / 2

def string (b : ℕ) (x : Class I) : List (ℤ × Class I) :=
  (List.ofFn (weight b)).map fun k ↦ (k,x)

/-- The local center is a generic induction in decreasing exponent order
with the approximate temperedness bound. -/
def approximatelyTempered (G : Grothendieck V) (e : Class I → ℝ) (x : Class I) : Prop :=
  ∃ s : List (Class I), s ≠ [] ∧ Products.discrete V s ∧ G.product s = G.simple x ∧
    s.Pairwise (fun a b ↦ e b ≤ e a) ∧ ∀ a ∈ s, ∀ b ∈ s, e b - e a < 1

/-- Use the actual irreducible quotients of normalized inductions.
The first law is transitivity after expanding one irreducible product.
The second is the parameter of an ordered standard quotient. -/
structure Quotients (G : Grothendieck V) (T : ℤ → Class I ≃+ Class I) where
  exponent : Class I → ℝ
  quotient : List (ℤ × Class I) → Class I → Prop
  stages : ∀ (p q : List (ℤ × Class I)) (k : ℤ) (s : List (Class I)) (x z : Class I),
    s ≠ [] → Products.discrete V s → V x → G.product s = G.simple x →
    quotient (p ++ (k,x) :: q) z → quotient ((p ++ row k s) ++ q) z
  standard : ∀ (s : List (ℤ × Class I)) (z : Class I),
    s ≠ [] → (∀ a ∈ s, V a.2 ∧ indecomposable a.2) →
    s.Pairwise (descending exponent) → quotient s z →
      z = (s.map fun a ↦ T a.1 a.2).sum

variable {e : Class I → ℝ} {s : List (Class I)} {x z : Class I} {b : ℕ}

theorem rows_ordered (hs : s.Pairwise (fun a b ↦ e b ≤ e a))
    (h : ∀ a ∈ s, ∀ c ∈ s, e c - e a < 1) :
    ((List.ofFn (weight b)).flatMap fun k ↦ row k s).Pairwise (descending e) := by
  rw [List.pairwise_flatMap]
  constructor
  · intro k _
    rw [row,List.pairwise_map]
    exact hs.imp (fun hle ↦ add_le_add hle (le_refl ((k : ℝ) / 2)))
  rw [List.pairwise_ofFn]
  intro i j hij a ha c hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
  have ha := h u hu v hv
  have hij' : (j.val : ℝ) ≥ (i.val : ℝ) + 1 := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  simp only [descending,weight]
  push_cast
  linarith

theorem expand_rows (Q : Quotients G T) (hn : s ≠ []) (hd : Products.discrete V s)
    (hx : V x) (he : G.product s = G.simple x)
    (p : List (ℤ × Class I)) (w : List ℤ)
    (hq : Q.quotient (p ++ w.map fun k ↦ (k,x)) z) :
    Q.quotient (p ++ w.flatMap fun k ↦ row k s) z := by
  induction w generalizing p with
  | nil => exact hq
  | cons k w ih =>
    rw [List.flatMap_cons, ← List.append_assoc]
    exact ih _ (Q.stages p _ k s x z hn hd hx he hq)

theorem rows_sum (T : ℤ → Class I ≃+ Class I) (s : List (Class I)) (w : List ℤ) :
    ((w.flatMap fun k ↦ row k s).map fun a ↦ T a.1 a.2).sum =
      (w.map fun k ↦ T k s.sum).sum := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    rw [row,List.map_map,map_list_sum]
    rfl

/-- The Speh parameter as a sum of twists, including the nilpotent operators.
Neither the full sum nor any coordinate comparison is a quotient hypothesis. -/
theorem Quotients.speh (Q : Quotients G T) (hr : G.rodier) (h₂ : G.two)
    (hb : 0 < b) (hx : V x) (h : approximatelyTempered G Q.exponent x)
    (hq : Q.quotient (string b x) z) :
    z = ∑ j : Fin b, T (weight b j) x := by
  obtain ⟨s,hn,hd,he,ho,ha⟩ := h
  have hx' : x = s.sum := hr.irreducible h₂ (by simpa using hn)
    (fun a h ↦ (hd a h).1) he
  let w := List.ofFn (weight b)
  have hw : w ≠ [] := by simp [w,hb.ne']
  have hne : (w.flatMap fun k ↦ row k s) ≠ [] := by
    obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil w hw
    obtain ⟨a,ha'⟩ := List.exists_mem_of_ne_nil s hn
    have hm : (k,a) ∈ w.flatMap (fun l ↦ row l s) :=
      List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨a,ha',rfl⟩⟩
    intro hz
    rw [hz] at hm
    exact List.not_mem_nil hm
  have hq' := expand_rows (z:=z) Q hn hd hx he [] w (by simpa [w,string] using hq)
  rw [List.nil_append] at hq'
  have hd' : ∀ a ∈ w.flatMap (fun k ↦ row k s), V a.2 ∧ indecomposable a.2 := by
    intro a ha'
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp ha'
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hk
    exact hd v (by simpa using hv)
  rw [Q.standard _ _ hne hd' (rows_ordered ho ha) hq',rows_sum,← hx']
  rw [show w = List.ofFn (weight b) from rfl,List.map_ofFn,Fin.sum_ofFn]
  rfl

#print axioms Quotients.speh
end StandardModule
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.LinearLabels.Simultaneous
end

end
