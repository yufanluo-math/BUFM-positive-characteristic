import CoreBatch18109
import AnalyticMeridians
import CoreBatch16133
import CoreBatch16101


-- JrRecFactorSet
section


/-! Finite Galois factor sets with values in the base field and their inflation to the absolute group. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
namespace FiniteComparison.FiniteExtensions.Independent
open Step LocalSymbols.Comparison
open CompactSupport CompactSupport.Segment IntegralBoundary
open Primes.Catalogue
namespace Carry
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "Ab₀" => TopologicalAbelianization (GK F₀)

local notation "Id₀" => MonoidHom.id (GK F₀)

namespace Fundamental
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} [NeZero n]
    {A : Layer K}

structure Factor (A : Layer K) where
  val : A.Automorphism → A.Automorphism → Kˣ
  cocycle : ∀ g h k, val h k * val g (h*k) = val (g*h) k * val g h

def embed : Kˣ →* (AlgebraicClosure K)ˣ :=
  Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom

omit [CharZero K] in
theorem fixed (g : GK K) (a : Kˣ) :
    algebraic (MonoidHom.id (GK K)) g (Additive.ofMul (embed a)) =
      Additive.ofMul (embed a) :=
  sc_injective ((actOn g).commutes a.val)

def Factor.inflate (c : Factor A) : ZTwo (algebraic (MonoidHom.id (GK K))) := by
  let f := fun a b ↦ Additive.ofMul (embed (c.val a b))
  have he (g h k) : f h k + f g (h*k) = f (g*h) k + f g h := by
    apply Additive.toMul.injective
    change embed _ * embed _ = embed _ * embed _
    rw [←map_mul,←map_mul,c.cocycle]
  refine ⟨fun g h ↦ f (A.res g) (A.res h),?_,?_⟩
  · exact (A.locally.comp_continuous continuous_fst).comp₂
      (A.locally.comp_continuous continuous_snd) f
  intro g h k
  rw [d₂, map_mul A.res, map_mul A.res]
  have hw (a b) : algebraic (MonoidHom.id (GK K)) g (f a b) = f a b :=
    fixed _ _
  rw [hw,sub_eq_zero,sub_add_eq_add_sub,he,add_sub_cancel_left]

def relative (I : NormSymbol.Invariant (MonoidHom.id (GK K))) (c : Factor A) :
    CompactSupport.Circle :=
  I (qTwo _ c.inflate)

def factor (i : A.Automorphism ≃* Multiplicative (ZMod n)) (a : Kˣ) : Factor A where
  val g h := a ^ carry (fun t ↦ (i t).toAdd) g h
  cocycle g h k := by
    rw [←pow_add,←pow_add]
    exact congrArg (a^·) (carry_assoc (χ:=fun t ↦ (i t).toAdd)
      (fun _ _ ↦ by simp only [map_mul,toAdd_mul]) g h k)

theorem inflation_formula (i : A.Automorphism ≃* Multiplicative (ZMod n)) (a : Kˣ) :
    (factor (A:=A) i a).inflate = (fromLayer A i).classAt a := by
  apply Subtype.ext
  funext g h
  apply Additive.toMul.injective
  exact map_pow embed a (carry (fromLayer A i).val g h)

end Fundamental
end Carry
end FiniteComparison.FiniteExtensions.Independent
end BUFM.PositiveBG.PlaceRing.DirectArtin
end




end


-- JrRecFactorTable
section


/-! Matching the unramified fundamental cocycle in the Frobenius basis. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
namespace FiniteComparison.FiniteExtensions.Independent
open Step LocalSymbols.Comparison
open CompactSupport CompactSupport.Segment IntegralBoundary
open Primes.Catalogue
namespace Carry
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "Ab₀" => TopologicalAbelianization (GK F₀)

local notation "Id₀" => MonoidHom.id (GK F₀)

namespace Fundamental
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} [NeZero n]
    {A : Layer K}

def Table (φ : A.Automorphism) (m : ℕ) (a : Kˣ) (c : Factor A) : Prop :=
  ∀ i j : ℕ, i < m → j < m →
    c.val (φ^i) (φ^j) = if i+j < m then 1 else a

variable (i : A.Automorphism ≃* Multiplicative (ZMod n))
    {φ : A.Automorphism} (hφ : (i φ).toAdd = 1)

theorem degree (i : A.Automorphism ≃* Multiplicative (ZMod n)) :
    Module.finrank K A.E = n := by
  rw [←IsGalois.card_aut_eq_finrank, Fintype.card_congr i.toEquiv,
    Fintype.card_multiplicative,ZMod.card]

omit [NeZero n] in
include hφ in
theorem power_index (j : ℕ) : (i (φ^j)).toAdd = j := by
  rw [map_pow,toAdd_pow,hφ,nsmul_one]

include hφ in
theorem representatives (g : A.Automorphism) : ∃ j : ℕ, j < n ∧ φ^j = g := by
  refine ⟨(i g).toAdd.val,ZMod.val_lt _,?_⟩
  exact i.injective (Multiplicative.toAdd.injective
    ((power_index i hφ _).trans (ZMod.natCast_zmod_val _)))

include hφ in
theorem table (a : Kˣ) : Table φ n a (factor (A:=A) i a) := by
  intro j k hj hk
  change a ^ (((i (φ^j)).toAdd.val + (i (φ^k)).toAdd.val)/n) = _
  rw [power_index i hφ, power_index i hφ,ZMod.val_natCast_of_lt hj,ZMod.val_natCast_of_lt hk]
  split
  next h => rw [Nat.div_eq_of_lt h,pow_zero]
  next h => rw [show (j+k)/n = 1 from Nat.div_eq_of_lt_le (by omega) (by omega),pow_one]

theorem factor_eq {c d : Factor A} (h : c.val = d.val) : c = d := by
  cases c
  cases d
  cases h
  rfl

include hφ in
theorem unique {a : Kˣ} {c : Factor A} (hc : Table φ n a c) :
    c = factor (A:=A) i a := by
  have hx : c.val = (factor (A:=A) i a).val := by
    funext g h
    obtain ⟨j,hj,rfl⟩ := representatives i hφ g
    obtain ⟨k,hk,rfl⟩ := representatives i hφ h
    exact (hc _ _ hj hk).trans (table i hφ a j k hj hk).symm
  exact factor_eq hx

include hφ in
theorem generates : Subgroup.zpowers φ = ⊤ := by
  refine top_unique (fun g _ ↦ ?_)
  obtain ⟨m,_,e⟩ := representatives i hφ g
  exact ⟨(m : ℤ),(zpow_natCast _ m).trans e⟩

end Fundamental
end Carry
end FiniteComparison.FiniteExtensions.Independent
end BUFM.PositiveBG.PlaceRing.DirectArtin
end






end


-- JrRecFactorInvariant
section


/-! Only the finite relative fundamental class is needed at an unramified place. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
namespace FiniteComparison.FiniteExtensions.Independent
open Step LocalSymbols.Comparison
open CompactSupport CompactSupport.Segment IntegralBoundary
open Primes.Catalogue
namespace Carry
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "Ab₀" => TopologicalAbelianization (GK F₀)

local notation "Id₀" => MonoidHom.id (GK F₀)


namespace Fundamental

/-- The fundamental class represented by the finite unramified Frobenius table.
The relative invariant is the restriction of the local invariant by inflation. -/
def Standard (I : NormSymbol.Invariant Id₀) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p],
    TameGeometry.PadicIntegers p R →
    ∀ (A : Layer F₀), (∀ g : LocalGroup R, ResiduePower R g 1 → A.res g = 1) →
    ∀ (φ : A.Automorphism), Subgroup.zpowers φ = ⊤ →
      (∃ β : LocalGroup R, ResiduePower R β (Nat.card (ResidueField R)) ∧ A.res β = φ) →
      ∀ {n : ℕ} [NeZero n], Module.finrank F₀ A.E = n →
      ∀ (π : R) (hπ : Irreducible π),
        ∃ c : Factor A, Table φ n (parameterUnit π hπ) c ∧ relative I c = fraction n 1

omit [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R] in
theorem unramified {I : NormSymbol.Invariant Id₀} (H : Standard (R:=R) I) :
    Carry.Unramified (R:=R) I := by
  intro A ha β hβ n _ i hi π hπ
  obtain ⟨p,hp⟩ := CharP.exists (ResidueField R)
  letI := hp
  haveI : Fact p.Prime := ⟨CharP.char_is_prime (ResidueField R) p⟩
  obtain ⟨O⟩ := TameGeometry.padic_integers p R
  obtain ⟨c,hc,he⟩ := H p O A ha (A.res β) (generates i hi) ⟨β,hβ,rfl⟩ (degree i) π hπ
  rw [unique i hi hc,relative,inflation_formula] at he
  exact he

end Fundamental
end Carry
end FiniteComparison.FiniteExtensions.Independent
end BUFM.PositiveBG.PlaceRing.DirectArtin
end



end


-- JrRecFactorSupport
section


/-! The global Brauer sum in terms of the usual finite local fundamental classes. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes TameGeometry Geometry
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open SingleBlock.Components.Algebraic
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 390000

open PlaceRing PlaceRing.DirectArtin CompactSupport.Segment NormSymbol

structure RelativeInvariant {K : Type u} [Field K] [NumberField K] (v : Place K) where
  iso : HTwo (algebraic (AtCompletion.identity v)) ≃+ CompactSupport.Circle
  standard : Carry.Fundamental.Standard (R:=O v) iso.toAddMonoidHom

def RelativeInvariant.absolute {K : Type u} [Field K] [NumberField K] {v : Place K}
    (I : RelativeInvariant v) : Poitou.LocalInvariant v :=
  ⟨I.iso,Carry.Fundamental.unramified I.standard⟩

structure FundamentalDuality.{a} : Prop where
  finite : FiniteLocal.Statements.{a}
  globalEuler : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    Liu.Ordinary.Theorem71 K p
  invariants : ∀ (K : Type a) [Field K] [NumberField K],
    ∃ I : ∀ v : Place K, RelativeInvariant v, Residue.Reciprocity (fun v ↦ (I v).absolute)
  compactDual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    CompactDual.Bar.Scalar.Theorem451 K p

theorem FundamentalDuality.toBrauerDuality (H : FundamentalDuality.{u}) : BrauerDuality.{u} where
  finite := H.finite
  globalEuler := H.globalEuler
  invariants := by
    intro K _ _
    obtain ⟨I,hI⟩ := H.invariants K
    exact ⟨fun v ↦ (I v).absolute,hI⟩
  compactDual := H.compactDual

structure FundamentalSupport.{a} : Prop where
  count : ∀ (K : Type a) [Field K] [NumberField K], IntegralLevels.ClassCount K
  rank : RationalRank
  pairings : FundamentalDuality.{a}
  power : NikolovSegal.{a}
  borel : Affine.Conjugacy.{a}
  semisimple : Steinberg.{a}
  regular : EmbeddingDimension.Localization.{a}
  ega : Fibres.Change.EGA.{a}
  cohomology : Parameters.Punctured.Cohomology.BrodmannRung.{a}
  framed : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Thorne.{a} p
  products : TensorCompletion.LemmaThreeDVR.{a}

theorem FundamentalSupport.toBrauerSupport (H : FundamentalSupport.{u}) : BrauerSupport.{u} where
  count := H.count
  rank := H.rank
  pairings := H.pairings.toBrauerDuality
  power := H.power
  borel := H.borel
  semisimple := H.semisimple
  regular := H.regular
  ega := H.ega
  cohomology := H.cohomology
  framed := H.framed
  products := H.products

theorem FundamentalSupport.toBarSupport (H : FundamentalSupport.{u}) : BarSupport.{u} :=
  H.toBrauerSupport.toBarSupport

theorem FundamentalSupport.toSupport (H : FundamentalSupport.{u}) : Support.{u} := H.toBarSupport.toSupport

theorem FundamentalSupport.arithmetic (h : FundamentalSupport.{u}) (d : FiniteReciprocity.{u}) :
    Published.SupportArithmetic d :=
  h.toSupport.arithmetic d

end BUFM.PositiveBG.Journal
end




end


-- PencilCheckGlue
section


/-! # Reconstructing a map of coverings from the meridians at zero -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic.Cuts
open scoped Classical
open Set Topology
universe u v w v' w'
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace Extend
variable {S : Set ℂ} {I : Type u} (D : Cuts S I)
  {Y : Type v} [TopologicalSpace Y] {Z : Type v'} [TopologicalSpace Z]
  {X : Type w} {W : Type w'} {p : Y → S} {q : Z → S}
  (hp : IsCoveringMap p) (hq : IsCoveringMap q)
  (b : X ≃ Fibre p 0) (c : W ≃ Fibre q 0) (f : X → W)

def patch : Option I → Set ℂ
  | none => D.central
  | some i => D.outer i

theorem area (i : Option I) : Patch S (patch D i) := by
  cases i
  · exact D.main
  · exact D.side _

def chart (i : Option I) : X ≃ Sheet p (patch D i) := by
  cases i with
  | none => exact D.mark hp b
  | some k => exact (D.mark hp b).trans (D.lowerBridge hp k)

theorem covers (y : Y) :
    ∃ (i : Option I) (x : X) (t : patch D i), (chart D hp b i x).f t = y := by
  obtain ⟨i,h⟩ : ∃ i : Option I, (p y).val ∈ patch D i := by
    rcases D.cover (p y).val (p y).prop with h|⟨i,h⟩
    · exact ⟨none,h⟩
    · exact ⟨some i,h⟩
  obtain ⟨s,hs⟩ := (area D i).through hp (x:=y) h
  refine ⟨i,(chart D hp b i).symm s,⟨_,h⟩,?_⟩
  rw [Equiv.apply_symm_apply]
  exact hs

theorem side (i : I) (x : X) :
    Meet (D.mark hp b x) (chart D hp b (some i) x) (D.lower i) ∧
    Meet (D.mark hp b (D.meridian hp b i x)) (chart D hp b (some i) x) (D.upper i) := by
  obtain ⟨s,h₁,h₂⟩ := (D.meridian_iff hp b i x _).mp rfl
  have he : chart D hp b (some i) x = s :=
    (crossing_iff hp D.main (D.side i) (D.below i) (D.lower_subset i) _ _).mpr h₁
  rw [he]
  exact ⟨h₁,h₂⟩

variable (h : ∀ i x, D.meridian hq c i (f x) = f (D.meridian hp b i x))

include h in
theorem mixed (i : I) {x y : X} {t : D.central} {s : D.outer i}
    (he : (D.mark hp b x).f t = (chart D hp b (some i) y).f s) :
    (D.mark hq c (f x)).f t = (chart D hq c (some i) (f y)).f s := by
  have e : t.val = s.val :=
    ((D.mark hp b x).over t).symm.trans ((congrArg (fun z ↦ (p z).val) he).trans
      ((chart D hp b (some i) y).over s))
  have hm : t.val ∈ D.central ∩ D.outer i := ⟨t.prop,e.symm ▸ s.prop⟩
  rw [D.split] at hm
  have es : s = ⟨t.val,show t.val ∈ D.outer i from e.symm ▸ s.prop⟩ := Subtype.ext e.symm
  rw [es] at he ⊢
  rcases hm with hl|hu
  · have el := (side D hp b i y).1.everywhere hp (D.below i).isPreconnected
      (D.lower_subset i) ⟨_,hl⟩
    have : x = y := (D.mark hp b).injective (Sheet.unique hp D.main _ _ (he.trans el.symm))
    subst x
    exact (side D hq c i (f y)).1.everywhere hq (D.below i).isPreconnected
      (D.lower_subset i) ⟨_,hl⟩
  · have eu := (side D hp b i y).2.everywhere hp (D.above i).isPreconnected
      (D.upper_subset i) ⟨_,hu⟩
    have hx : x = D.meridian hp b i y :=
      (D.mark hp b).injective (Sheet.unique hp D.main _ _ (he.trans eu.symm))
    rw [hx,← h]
    exact (side D hq c i (f y)).2.everywhere hq (D.above i).isPreconnected
      (D.upper_subset i) ⟨_,hu⟩

include h in
theorem agree (i j : Option I) (x y : X) (t : patch D i) (s : patch D j)
    (he : (chart D hp b i x).f t = (chart D hp b j y).f s) :
    (chart D hq c i (f x)).f t = (chart D hq c j (f y)).f s := by
  have e : t.val = s.val :=
    ((chart D hp b i x).over t).symm.trans ((congrArg (fun z ↦ (p z).val) he).trans
      ((chart D hp b j y).over s))
  by_cases hij : i = j
  · subst j
    have : x = y := (chart D hp b i).injective (Sheet.unique hp (area D i) _ _ he)
    rw [this,show t = s from Subtype.ext e]
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j => exact mixed D hp hq b c f h j (x:=x) (y:=y) (t:=t) (s:=s) he
  | some i =>
    cases j with
    | none => exact (mixed D hp hq b c f h i (x:=y) (y:=x) (t:=s) (s:=t) he.symm).symm
    | some j => exact (hij (congrArg some (D.unique i j t.val t.prop (e.symm ▸ s.prop)))).elim

include h in
theorem extend :
    ∃ g : Y → Z, Continuous g ∧ (∀ y, q (g y) = p y) ∧
      ∀ x, g (b x).val = (c (f x)).val := by
  choose index label coord e using covers D hp b
  let g (y : Y) := (chart D hq c (index y) (f (label y))).f (coord y)
  have hg (i : Option I) (x : X) (t : patch D i) :
      g ((chart D hp b i x).f t) = (chart D hq c i (f x)).f t :=
    agree D hp hq b c f h _ i _ x _ t (e _)
  refine ⟨g,?_,?_,?_⟩
  · apply continuous_def.mpr
    intro U hU
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨i,x,t,rfl⟩ := covers D hp b y
    let a := chart D hp b i x
    let d := chart D hq c i (f x)
    have he : IsLocalHomeomorph ((Subtype.val ∘ p) ∘ a.f) := by
      rw [show (Subtype.val ∘ p) ∘ a.f = (Subtype.val : patch D i → ℂ) from funext a.over]
      exact (area D i).opened.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have ho : IsOpenMap a.f := (he.of_comp
      (D.opened.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hp.isLocalHomeomorph)
      a.f.continuous).isOpenMap
    change g ((chart D hp b i x).f t) ∈ U at hy
    rw [hg] at hy
    refine ⟨a.f '' (d.f ⁻¹' U),?_,ho _ (hU.preimage d.f.continuous),t,hy,rfl⟩
    rintro _ ⟨z,hz,rfl⟩
    change g ((chart D hp b i x).f z) ∈ U
    rw [hg]
    exact hz
  · intro y
    obtain ⟨i,x,t,rfl⟩ := covers D hp b y
    rw [hg]
    exact Subtype.ext (((chart D hq c i (f x)).over t).trans ((chart D hp b i x).over t).symm)
  · intro x
    rw [← D.at_origin hp b x,← D.at_origin hq c (f x)]
    exact hg none x ⟨0,D.base⟩

end Extend
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic.Cuts
end

end


-- PencilCheckCover
section



/-! # Comparison at a single fibre with equivariance for the marked meridians -/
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
open Meridians.Analytic

abbrev complexProjection (β : AlgebraicClosure L →+* ℂ) (A : CoverOn (chosen L m)) :=
  Point.project (B:=A) (b:=Compass.baseMap β) (Compass.roots m)

def complexZero (β : AlgebraicClosure L →+* ℂ) {A : CoverOn (chosen L m)}
    (x : A.atZero) : Cuts.Fibre (complexProjection β A) 0 := by
  let k := A.coordinate (initial L m) x
  let z : Point (Compass.baseMap β) A := {
    value := β.comp k.val.toRingHom
    over a := by
      change β (k.val (algebraMap L A.A a)) = _
      rw [k.val.commutes]
      rfl }
  refine ⟨z,?_⟩
  change β (k.val (algebraMap (chosen L m).R A.A (parameter (chosen L m)))) = 0
  rw [Meridians.ComplexPoints.parameter,k.prop,map_zero,map_zero]

def modBase (U : Frame m J W) (n : ℕ) :
    ModSheet n (Fibre m J) (m-3) ≃ Cuts.Fibre (U.atlas.modπ n (m-3)) 0 :=
  (U.atlas.modLabel n (m-3) (start m)).trans {
    toFun z := ⟨z.val,congrArg Subtype.val z.prop⟩
    invFun z := ⟨z.val,Subtype.ext z.prop⟩
    left_inv _ := rfl
    right_inv _ := rfl }

def equivariant (β : AlgebraicClosure L →+* ℂ) (U : Frame m J W) (n : ℕ)
    {A : CoverOn (chosen L m)} (j : ModSheet n (Fibre m J) (m-3) ≃ A.atZero) : Prop :=
  ∀ i v, (partition.{u} m).meridian ((Compass.analytic_on (Compass.baseMap β) A).1)
      (Equiv.refl _) i (complexZero β (j v)) =
    complexZero β (j ((partition.{u} m).meridian (U.atlas.modCover n (m-3)) (modBase U n) i v))

structure Level (β : AlgebraicClosure L →+* ℂ)
    (U₁ : Frame m J W) (p : ℕ) [Fact p.Prime] (a : ℕ) where
  V : Type u
  [ring : CommRing V]
  [alg : Algebra (OpenLine.Base (OK L) m p) V]
  [finite : Module.Finite (OpenLine.Base (OK L) m p) V]
  [flat : Module.Flat (OpenLine.Base (OK L) m p) V]
  [etale : Algebra.Etale (OpenLine.Base (OK L) m p) V]
  comparison : ModSheet (p^a) (Fibre m J) (m-3) ≃ (GroundLine.changeBase p (chosen L m) V).atZero
  loops : equivariant β U₁ (p^a) comparison

attribute [instance] Level.ring Level.alg Level.finite Level.flat Level.etale

def Level.cover (T : Level β U₁ p a) : FiniteBettiLevel β U₁ p a where
  V := T.V
  comparison := T.comparison
  analytic := by
    intro hp _
    let A := GroundLine.changeBase p (chosen L m) T.V
    obtain ⟨g,hg,he,hm⟩ := Cuts.Extend.extend (partition.{u} m)
      hp ((Compass.analytic_on (Compass.baseMap β) A).1)
      (modBase U₁ (p^a)) (Equiv.refl _) (fun v ↦ complexZero β (T.comparison v)) T.loops
    refine ⟨g,hg,fun v ↦ congrArg Subtype.val (he v),?_⟩
    intro v b
    exact congrArg (fun z : Point (Compass.baseMap β) A ↦ z.value b) (hm v)

def Levels (β : AlgebraicClosure L →+* ℂ) (U₁ : Frame m J W) (p : ℕ) [Fact p.Prime] :=
  ∀ a : ℕ, 0 < a → Level β U₁ p a

def Levels.cover (T : Levels β U₁ p) : FiniteBettiCovers β U₁ p :=
  fun a ha ↦ (T a ha).cover

end PencilCheck
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end


-- PencilCheckCup
section


/-! # The finite-coefficient cup product in cohomology -/
noncomputable section
namespace BUFM.Singular.Integral.WithValues
open scoped Classical
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u
variable {X : Type u} [TopologicalSpace X] {p q r N : ℕ}

theorem product_left (h : p+1+(q+1)=r+1)
    {a c : closed (ZMod N) X p} (b : closed (ZMod N) X q) (e : cls p a = cls p c) :
    cls r (cup h a b) = cls r (cup h c b) := by
  rw [← sub_eq_zero,← map_sub] at e ⊢
  obtain ⟨l,hl⟩ := (QuotientAddGroup.eq_zero_iff _).mp e
  have hd : l.comp (boundary p) = a.val - c.val := congrArg Subtype.val hl
  let v : p + (q+1) = r := by omega
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨aw v l b.val,Subtype.ext (AddMonoidHom.ext (fun z ↦ ?_))⟩
  change aw v l b.val (boundary r z) = aw h a.val b.val z - aw h c.val b.val z
  rw [leibniz,hd,closed_vanishes,aw_zero_right,AddMonoidHom.zero_apply,smul_zero,add_zero,
    aw_sub_left,AddMonoidHom.sub_apply]

theorem product_right (h : p+1+(q+1)=r+1)
    (a : closed (ZMod N) X p) {b d : closed (ZMod N) X q} (e : cls q b = cls q d) :
    cls r (cup h a b) = cls r (cup h a d) := by
  rw [← sub_eq_zero,← map_sub] at e ⊢
  obtain ⟨l,hl⟩ := (QuotientAddGroup.eq_zero_iff _).mp e
  have hd : l.comp (boundary q) = b.val - d.val := congrArg Subtype.val hl
  let v : p+1+q=r := by omega
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨sign (p+1) • aw v a.val l,Subtype.ext (AddMonoidHom.ext (fun z ↦ ?_))⟩
  change (sign (p+1) • aw v a.val l) (boundary r z) = aw h a.val b.val z - aw h a.val d.val z
  rw [AddMonoidHom.smul_apply,leibniz,hd,closed_vanishes,aw_zero_left,AddMonoidHom.zero_apply,
    zero_add,smul_smul,sign_sq,one_smul,aw_sub_right,AddMonoidHom.sub_apply]

def productClass (h : p+1+(q+1)=r+1) (a : Coh (ZMod N) X p) (b : Coh (ZMod N) X q) :
    Coh (ZMod N) X r :=
  cls r (cup h (representative a) (representative b))

theorem productClass_mk (h : p+1+(q+1)=r+1) (a : closed (ZMod N) X p)
    (b : closed (ZMod N) X q) :
    productClass h (cls p a) (cls q b) = cls r (cup h a b) :=
  (product_left h _ (representative_class _)).trans (product_right h _ (representative_class _))

theorem productClass_eval (h : p+1+(q+1)=r+1) (a : Coh (ZMod N) X p)
    (b : Coh (ZMod N) X q) (z : H X r) :
    kronecker r (productClass h a b) z = cupEval h z a b := rfl

/-- A scalar on a cyclic top group induces the same scalar on evaluation
at every integral cycle, independently of a choice of top generator. -/
theorem productClass_scalar {V : Type*} [AddCommGroup V]
    (cmp : Coh (ZMod N) X r ≃+ V) (τ : V ≃+ ZMod N)
    (h : p+1+(q+1)=r+1) {a c : Coh (ZMod N) X p} {b d : Coh (ZMod N) X q}
    {u : ZMod N} (e : τ (cmp (productClass h c d)) = u * τ (cmp (productClass h a b)))
    (z : H X r) : cupEval h z c d = u * cupEval h z a b := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective u
  have he : productClass h c d = k • productClass h a b := by
    apply cmp.injective
    apply τ.injective
    rw [map_zsmul,map_zsmul,zsmul_eq_mul]
    exact e
  rw [← productClass_eval,← productClass_eval,he,map_zsmul,AddMonoidHom.smul_apply,
    zsmul_eq_mul]

end BUFM.Singular.Integral.WithValues
end

end


-- PencilCheckTrace
section




/-! # Top trace and cup comparison on the fibre at zero -/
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

/-- The comparison is additive in top degree. A choice of trace coordinate
on the étale top stalk has the inverse Tate action in geometric dimension
`d+1`. No normalization on an integral Betti fundamental class occurs. -/
structure TopComparison (T : BettiLevel β V B₀ D₀ p a) where
  E : Type u
  [group : AddCommGroup E]
  compareTop : WithValues.Coh (ZMod (p^a)) Y (Integral.top d) ≃+ E
  trace : E ≃+ ZMod (p^a)
  act : GK L → E → E
  tate : ∀ g t, trace (act g t) =
    toZModPow a (((epsilon L p g)⁻¹)^(d+1)).val * trace t
  etaleCup : (GroundLine.changeBase p (chosen L m) T.V).atZero →
    (GroundLine.changeBase p (chosen L m) T.V).atZero → E
  equivariant : ∀ g x y, act g (etaleCup x y) = etaleCup (move g x) (move g y)
  respectsCup : ∀ x y, compareTop (productClass (degree d) x y) =
    etaleCup (T.comparison x) (T.comparison y)

attribute [instance] TopComparison.group

theorem TopComparison.covariance (T : BettiLevel β V B₀ D₀ p a) (H : TopComparison T)
    (hm : d+1+2=m) : T.pairing := by
  intro g x y
  have ex : (2:ℤ)-m = -((d+1:ℕ) : ℤ) := by omega
  rw [ex,_root_.zpow_neg,_root_.zpow_natCast,← _root_.inv_pow]
  apply productClass_scalar H.compareTop H.trace
  rw [← H.tate,H.respectsCup,H.respectsCup,H.equivariant]
  simp only [BettiLevel.action,Equiv.apply_symm_apply]

def compatible (T : BettiCovers β V B₁ O p) (e : J ≃ α)
    (φ : K →+* AlgebraicClosure L) : Prop :=
  ∀ a ha, (T a ha).atReal (Fermat.conjugation m J) ∧
    Nonempty (TopComparison (T a ha)) ∧
    (T a ha).functorial (labelledRoot φ) (BettiLevel.diagonalMap e (β.comp φ))

omit [Fintype α] in
theorem compatible.natural (T : BettiCovers β V B₁ O p) (e : J ≃ α)
    (φ : K →+* AlgebraicClosure L) (hm : 2 < m) (h : compatible O T e φ) :
    BettiCovers.natural O T e φ := by
  intro a ha
  obtain ⟨h₁,⟨H⟩,h₃⟩ := h a ha
  exact ⟨h₁,H.covariance _ (by omega),h₃⟩

end PencilCheck
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

end
