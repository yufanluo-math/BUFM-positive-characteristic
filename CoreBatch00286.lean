import CoreBatch00280
import CoreBatch00257
import CoreBatch00274
import CoreBatch00278
import CoreBatch00250
import BUFM.ViewBelow
import BUFM.PlaceRestriction
import BUFM.FixedPower
import Mathlib.FieldTheory.Finiteness
import CoreBatch00136
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CoreBatch00118


-- Positive.PanelQuotient
section





/-! # The two quotient maps and the corresponding affine action -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a u₀ : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {QX : Level M₀ X} {QL : Level M₀ L}

structure PanelQuotient (T : CompactPoints M₀) (R₀ : Representatives M₀ I) (QY : Level M₀ Y)
    (Z : MarkedSet p J) (P : Parameters J O p j) (u₀ : ℕ) (deep : ∀ k, p^(3*j+u₀) ∣ P.q k - 1)
    (QX : Level M₀ X) (QL : Level M₀ L)
    (ιw Ω : Type u) [CommGroup Ω] {a : ℕ}
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] where
  places : J → Panel.Place.{u}
  reciprocity : ResidueMaps Z P places
  M : Type u
  [act : MulAction (ProductGroup places ι) M]
  F : Level M Y
  D : Level M X
  B : Level M L
  kernel : Kernel F (Panel.retained reciprocity.chars.δ ι)
  units : ∀ u : iw places ι, ∀ z, F.π (u.val⁻¹ • z) = Panel.retained reciprocity.chars.δ ι u • F.π z
  fine : D.By (iw places ι)
  coarse : B.By (hyperspecial places ι)
  sep : Separated R₀ QY F.π (ProductGroup places ι)
  projection : Panel.Projection T p j u₀ places ι sep.toLocal
  atFine : ∀ z, D.π (sep.toLocal z) = QX.π z
  atCoarse : ∀ z, B.π (sep.toLocal z) = QL.π z
  together : Panel.compatible places ι D B F (Factors ιw Ω p a)

attribute [instance] PanelQuotient.act

namespace PanelQuotient
variable {T : CompactPoints M₀} {Z : MarkedSet p J} {P : Parameters J O p j}
    {deep : ∀ k, p^(3*j+u₀) ∣ P.q k - 1}
    (A : PanelQuotient (a:=a) (ι:=ι) T R₀ QY Z P u₀ deep QX QL ιw Ω)

omit [Fintype J] [DecidableEq J] in
theorem arithmetic : ArithmeticAt p j A.places ι A.M := by
  apply A.projection.arithmetic
  intro k
  rw [Nat.card_eq_fintype_card,A.reciprocity.chars.card]
  exact deep k

theorem covered :
    ∃ C : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y,
      A.D.Compatible A.F C.π :=
  kernel_cover A.fine A.kernel (A.reciprocity.chars.surjective ι) A.units
    (A.arithmetic.kills _) A.together.parallel

def cover := Classical.choose A.covered

def level := Panel.quotient A.fine A.coarse A.together

theorem fine_map : QX.Compatible QY A.cover.π := by
  intro z
  rw [← A.sep.agrees,← A.atFine]
  exact Classical.choose_spec A.covered _

omit [Fintype J] [DecidableEq J] in
theorem coarse_map : QL.Compatible QX A.level.forget := by
  intro z
  rw [← A.atFine,← A.atCoarse]
  exact A.level.compat _

def op : (J → Element ι) → Module.End O (Y → O) :=
  (A.reciprocity.chars.levels ι).atlas.op A.kernel

def auxiliary :
    AuxiliaryQuotient R₀ QY (P.coweights ι) A.op embed A.cover L (Panel.Flags A.places ι) where
  group := ProductGroup A.places ι
  M := A.M
  U := iw A.places ι
  χ := Panel.retained A.reciprocity.chars.δ ι
  m := monomials A.places
  π := A.F.π
  operators := (A.reciprocity.chars.levels ι).atlas.action A.kernel A.units
  coordinates := (A.reciprocity.chars.levels ι).atlas.coordinates A.kernel A.units
  sep := A.sep
  separate := A.together.independent
  hyp := hyperspecial A.places ι
  level := A.level
  maps := funext fun z ↦ (Classical.choose_spec A.covered z).symm
  rel := Positions.Variety.relative
  stable := Positions.Variety.stable
  depth := A.arithmetic.atDepth A.level
  cell σ := ⟨Panel.permutation A.places σ,rfl,iw_cell _ _⟩
end PanelQuotient

end BUFM.Control.Cover

end
end


-- Positive.ConstituentColumn
section




/-! # Constructing classical columns from equivariant projections and local factors -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open Jacquet
variable {T₀ : CompactPoints M₀} {Z₁ : Panel.MarkedSet p J}
    {P₀ : Parameters J O p j} {u₀ : ℕ} {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L}
    {G K E J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {D : GoodLabels I O} {φ : I → G} {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
    {α : I → E → ℕ → K} {At : J → G → G → Prop}
    {P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop}
    {B : ∀ i, J₀ → Module.End K (T i → K)}
    {A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω}
    {i : E} {u : J₀ → K}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 183000

structure ConstituentColumn
    (A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω)
    (D : GoodLabels I O) (φ : I → G)
    (V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)) (α : I → E → ℕ → K)
    (P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop)
    (At : J → G → G → Prop) (i : E) (u : J₀ → K) where
  z : Factors ιw Ω p a →* K
  r : G →* Matrix ι ι K
  weight : ∀ (g : Factors ιw Ω p a) f, V₀ i (shift g f) = z g • V₀ i f
  satake : ∀ i₀, Spherical.Parameter (D.q i₀) (r (φ i₀)) (α i₀ i) (algebraMap O K (D.u i₀).val)
  row : P₁ z r u
  W : Type u
  [add : AddCommGroup W]
  [mod : Module K W]
  R : ProductGroup A₀.places ι →* Module.End K W
  b : (T i → K) →ₗ[K] W
  chart : FixedChart (R.comp (Common.kernelGroup (A₀.reciprocity.chars.levels ι).χ).subtype) b
  component : ProductProjection A₀.F (V₀ i) R b
  localAt : ∀ k g v, At k g v → Nonempty (SplitCompatibility A₀.reciprocity k R r g v)

attribute [instance] ConstituentColumn.add ConstituentColumn.mod

def ConstituentColumn.column (c : ConstituentColumn A₀ D φ V₀ α P₁ At i u)
    {x : T i → K} (hx : x ≠ 0) :
    ClassicalColumn D φ (P₀.coweights ι) A₀.op V₀ α P₁ At i u where
  z := c.z
  r := c.r
  weight := c.weight
  monomial := ProductProjection.monomial A₀.kernel c.chart c.component
  units := ProductProjection.units c.chart c.component A₀.units
  satake := c.satake
  row := c.row
  localAt k g v h := by
    obtain ⟨a⟩ := c.localAt k g v h
    obtain ⟨e⟩ := a.local c.chart hx
    exact ClassicalFactor.local A₀.kernel A₀.units (e.factor c.chart c.component)

def Constituents (A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω)
    (D : GoodLabels I O) (φ : I → G)
    (V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)) (α : I → E → ℕ → K)
    (P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop)
    (At : J → G → G → Prop) (B : ∀ i, J₀ → Module.End K (T i → K)) : Prop :=
  ∀ i, ∀ v ∈ Submodule.span K (Set.range (V₀ i)), v ≠ 0 →
    ∀ u : J₀ → K, (∀ k, B i k v = u k • v) → (∀ k, IntegralUnit O (u k)) →
      Nonempty (ConstituentColumn A₀ D φ V₀ α P₁ At i u)

theorem Constituents.columns (c : Constituents A₀ D φ V₀ α P₁ At B) :
    FamilyOfColumns D φ (P₀.coweights ι) A₀.op V₀ α P₁ At B := by
  intro i v hv hn u he hi
  obtain ⟨h⟩ := c i v hv hn u he hi
  exact ⟨h.column hn⟩

end BUFM.Control.Cover

end
end


-- Positive.OrderedConstituents
section


/-! # Independence of the equality test on the matrix index -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open Jacquet
variable {T₀ : CompactPoints M₀} {Z₁ : Panel.MarkedSet p J}
    {P₀ : Parameters J O p j} {u₀ : ℕ} {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L}
    {G K E J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {D : GoodLabels I O} {φ : I → G} {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
    {α : I → E → ℕ → K} {At : J → G → G → Prop}
    [d : DecidableEq ι]
    {B : ∀ i, J₀ → Module.End K (T i → K)}
    {A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω}
    {i : E} {u : J₀ → K}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 183000

/-- Align the equality test used to write the Galois representation
with the order chosen at this particular auxiliary level. -/
def OrderedConstituents (A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω)
    (D : GoodLabels I O) (φ : I → G)
    (V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)) (α : I → E → ℕ → K)
    (P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop)
    (At : J → G → G → Prop) (B : ∀ i, J₀ → Module.End K (T i → K)) : Prop := by
  have e : d = (@LinearOrder.toDecidableEq ι _) := Subsingleton.elim _ _
  subst d
  exact Constituents A₀ D φ V₀ α P₁ At B

variable {P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop}

theorem OrderedConstituents.columns (c : OrderedConstituents A₀ D φ V₀ α P₁ At B) :
    FamilyOfColumns D φ (P₀.coweights ι) A₀.op V₀ α P₁ At B := by
  have e : d = (@LinearOrder.toDecidableEq ι _) := Subsingleton.elim _ _
  subst d
  exact Constituents.columns c

end BUFM.Control.Cover

end
end


-- Positive.BySummands
section



/-! # Constructing all eigenvector columns from one spectral decomposition -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open Jacquet
variable {T₀ : CompactPoints M₀} {Z₁ : Panel.MarkedSet p J}
    {P₀ : Parameters J O p j} {u₀ : ℕ} {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L}
    {G K E J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {D : GoodLabels I O} {φ : I → G} {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
    {α : I → E → ℕ → K} {At : J → G → G → Prop}
    {P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop}
    {B : ∀ i, J₀ → Module.End K (T i → K)}
    {A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω}
    {i : E} {u : J₀ → K}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 183000

variable [Fintype E] [DecidableEq E] {S : FiniteSpectrum Y E T K}
    {U : J₀ → Translates M₀} {z : E → Factors ιw Ω p a →* K}
    {r : E → G →* Matrix ι ι K}
    {c : OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}

/-- Local data at the auxiliary places, independent of the positive
eigenvalues and of the vector. -/
structure AuxiliarySummand
    (A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω)
    (V : (Y → O) →ₗ[O] (Z → K)) (At : J → G → G → Prop) (ρ : G →* Matrix ι ι K) where
  W : Type u
  [add : AddCommGroup W]
  [mod : Module K W]
  R : ProductGroup A₀.places ι →* Module.End K W
  b : (Z → K) →ₗ[K] W
  chart : FixedChart (R.comp (Common.kernelGroup (A₀.reciprocity.chars.levels ι).χ).subtype) b
  component : ProductProjection A₀.F V R b
  localAt : ∀ k g v, At k g v → Nonempty (SplitCompatibility A₀.reciprocity k R ρ g v)

def BySummands
    (A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω)
    (D : GoodLabels I O) (φ : I → G)
    (S : FiniteSpectrum Y E T K) (α : I → E → ℕ → K)
    (c : OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K))
    (At : J → G → G → Prop) (U : J₀ → Translates M₀) : Prop :=
  ∃ (z : E → Factors ιw Ω p a →* K) (r : E → G →* Matrix ι ι K),
    (∀ i d v, shift d (S.inc i v) = z i d • S.inc i v) ∧
    (∀ i k, Spherical.Parameter (D.q k) (r i (φ k)) (α k i) (algebraMap O K (D.u k).val)) ∧
    (∀ i, c QY U (Set.range (S.inc i)) (r i)) ∧
    ∀ i, Nonempty (AuxiliarySummand A₀ (S.component O i) At (r i))

omit [Fintype J] [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)] in
theorem BySummands.constituents
    (hc : Reads c P₁) (hp : S.Preserves QY U) (hm : ∀ j, Matched (U j) QY QY)
    (a₀ : BySummands A₀ D φ S α c At U) :
    Constituents A₀ D φ (S.component O) α P₁ At (S.endAt QY U) := by
  obtain ⟨z,r,hw,hs,hb,ha⟩ := a₀
  intro i v _ hn u he _
  obtain ⟨A⟩ := ha i
  exact ⟨{ z := z i
           r := r i
           weight := S.weight hw i
           satake := hs i
           row := hc.summand hp hm (hb i) (hw i) hn he
           W := A.W
           add := A.add
           mod := A.mod
           R := A.R
           b := A.b
           chart := A.chart
           component := A.component
           localAt := A.localAt }⟩

end BUFM.Control.Cover

end
end


-- Positive.OrderedBySummands
section



/-! # Aligning the finite index types of the local orders -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open Jacquet
variable {T₀ : CompactPoints M₀} {Z₁ : Panel.MarkedSet p J}
    {P₀ : Parameters J O p j} {u₀ : ℕ} {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L}
    {G K E J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {D : GoodLabels I O} {φ : I → G} {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
    {α : I → E → ℕ → K} {At : J → G → G → Prop}
    [d : DecidableEq ι]
    {B : ∀ i, J₀ → Module.End K (T i → K)}
    {A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω}
    {i : E} {u : J₀ → K}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 183000

variable [Fintype E] [DecidableEq E] {S : FiniteSpectrum Y E T K}
    {U : J₀ → Translates M₀} {z : E → Factors ιw Ω p a →* K}

def OrderedBySummands
    (A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω)
    (D : GoodLabels I O) (φ : I → G)
    (S : FiniteSpectrum Y E T K) (α : I → E → ℕ → K)
    (c : OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K))
    (At : J → G → G → Prop) (U : J₀ → Translates M₀) : Prop := by
  have e : d = (@LinearOrder.toDecidableEq ι _) := Subsingleton.elim _ _
  subst d
  exact BySummands A₀ D φ S α c At U

variable {P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop}
    {c : OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}

omit [Fintype J] [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)] in
theorem OrderedBySummands.constituents
    (hc : Reads c P₁) (hp : S.Preserves QY U) (hm : ∀ j, Matched (U j) QY QY)
    (a₀ : OrderedBySummands A₀ D φ S α c At U) :
    OrderedConstituents A₀ D φ (S.component O) α P₁ At (S.endAt QY U) := by
  have e : d = (@LinearOrder.toDecidableEq ι _) := Subsingleton.elim _ _
  subst d
  exact BySummands.constituents hc hp hm a₀

end BUFM.Control.Cover

end
end


-- Positive.FromSummands
section


/-! # Passing from the local spectral decomposition to the spherical comparison -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open Jacquet
variable {T₀ : CompactPoints M₀} {Z₁ : Panel.MarkedSet p J}
    {P₀ : Parameters J O p j} {u₀ : ℕ} {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L}
    {G K E J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {D : GoodLabels I O} {φ : I → G} {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
    {α : I → E → ℕ → K} {At : J → G → G → Prop}
    [d : DecidableEq ι]
    {B : ∀ i, J₀ → Module.End K (T i → K)}
    {A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω}
    {i : E} {u : J₀ → K}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 183000

variable [Fintype E] [DecidableEq E] {S : FiniteSpectrum Y E T K}
    {U : J₀ → Translates M₀}

def Supplies (D : GoodLabels I O) (φ : I → G)
    (b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K))
    (c : OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)) : Prop :=
  ∀ {Y : Type u} [MulAction (Factors ιw Ω p a) Y] {P : Level M₀ Y}
    {U : J₀ → Translates M₀} {s : Set (Y → K)}
    {r : G →* Matrix ι ι K} {α : I → ℕ → K},
    b α P U s r → c P U s r ∧
      ∀ i, Spherical.Parameter (D.q i) (r (φ i)) (α i) (algebraMap O K (D.u i).val)

def FromSummands
    (A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω)
    (S : FiniteSpectrum Y E T K) (α : I → E → ℕ → K)
    (b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K))
    (At : J → G → G → Prop) (U : J₀ → Translates M₀) : Prop := by
  have h : d = (@LinearOrder.toDecidableEq ι _) := Subsingleton.elim _ _
  subst d
  exact ∃ (z : E → Factors ιw Ω p a →* K) (r : E → G →* Matrix ι ι K),
    (∀ i t v, shift t (S.inc i v) = z i t • S.inc i v) ∧
    (∀ i, b (fun k ↦ α k i) QY U (Set.range (S.inc i)) (r i)) ∧
    ∀ i, Nonempty (AuxiliarySummand A₀ (S.component O i) At (r i))

variable {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {c : OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}

omit [Fintype E] [Fintype J] [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)] in
theorem FromSummands.ordered (p₀ : Supplies D φ b c) (h : FromSummands A₀ S α b At U) :
    OrderedBySummands A₀ D φ S α c At U := by
  have he : d = (@LinearOrder.toDecidableEq ι _) := Subsingleton.elim _ _
  subst d
  obtain ⟨z,r,hw,hs,ha⟩ := h
  exact ⟨z,r,hw,fun i ↦ (p₀ (hs i)).2,fun i ↦ (p₀ (hs i)).1,ha⟩


end BUFM.Control.Cover

end
end


-- Positive.OnAllSummands
section


/-! # Recovering all good Hecke actions from local models of the summands -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open Jacquet
variable {T₀ : CompactPoints M₀} {Z₁ : Panel.MarkedSet p J}
    {P₀ : Parameters J O p j} {u₀ : ℕ} {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L}
    {G K E J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {D : GoodLabels I O} {φ : I → G} {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
    {α : I → E → ℕ → K} {At : J → G → G → Prop}
    [d : DecidableEq ι]
    {B : ∀ i, J₀ → Module.End K (T i → K)}
    {A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω}
    {i : E} {u : J₀ → K}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 183000

variable [Fintype E] [DecidableEq E] {S : FiniteSpectrum Y E T K}
    {U : J₀ → Translates M₀}


variable {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {c : OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}


def ActsAtGood (R : Representatives M₀ I)
    (b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)) : Prop :=
  ∀ {Y : Type u} [MulAction (Factors ιw Ω p a) Y] {P : Level M₀ Y}
    {U : J₀ → Translates M₀} {s : Set (Y → K)}
    {r : G →* Matrix ι ι K} {α : I → ℕ → K},
    b α P U s r → ∀ i j, ∀ x ∈ s, Eigen P (R.good i j) x (α i j)

omit [Fintype E] [Fintype J] [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)] in
theorem FromSummands.good (p₀ : ActsAtGood R₀ b) (h : FromSummands A₀ S α b At U) :
    S.Good QY R₀ α := by
  have he : d = (@LinearOrder.toDecidableEq ι _) := Subsingleton.elim _ _
  subst d
  obtain ⟨z,r,hw,hs,ha⟩ := h
  exact fun k i j v ↦ p₀ (hs i) k j _ ⟨v,rfl⟩

end BUFM.Control.Cover

end
end


-- Positive.ChangeLocal
section


/-! # Changing the local description on each summand -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open Jacquet
variable {T₀ : CompactPoints M₀} {Z₁ : Panel.MarkedSet p J}
    {P₀ : Parameters J O p j} {u₀ : ℕ} {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L}
    {G K E J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {D : GoodLabels I O} {φ : I → G} {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
    {α : I → E → ℕ → K} {At : J → G → G → Prop}
    [d : DecidableEq ι]
    {B : ∀ i, J₀ → Module.End K (T i → K)}
    {A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω}
    {i : E} {u : J₀ → K}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 183000

variable [Fintype E] [DecidableEq E] {S : FiniteSpectrum Y E T K}
    {U : J₀ → Translates M₀}


abbrev Labelled (ι G ιw Ω I M₀ J₀ K : Type u) [Fintype ι] [DecidableEq ι] [Group G] [Field K]
    [CommGroup Ω] (p a : ℕ) :=
  (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)

def ImpliesLocal (b c : Labelled ι G ιw Ω I M₀ J₀ K p a) : Prop :=
  ∀ {Y : Type u} [MulAction (Factors ιw Ω p a) Y] {P : Level M₀ Y}
    {U : J₀ → Translates M₀} {s : Set (Y → K)}
    {r : G →* Matrix ι ι K} {α : I → ℕ → K},
    b α P U s r → c α P U s r

variable {b c : Labelled ι G ιw Ω I M₀ J₀ K p a}

omit [Fintype E] [Fintype J] [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)] in
theorem FromSummands.change (p₀ : ImpliesLocal b c) (h : FromSummands A₀ S α b At U) :
    FromSummands A₀ S α c At U := by
  have he : d = (@LinearOrder.toDecidableEq ι _) := Subsingleton.elim _ _
  subst d
  obtain ⟨z,r,hw,hs,ha⟩ := h
  exact ⟨z,r,hw,fun i ↦ p₀ (hs i),ha⟩

end BUFM.Control.Cover

end
end


-- Positive.RelativeNorm
section





/-! # The cardinality of the upper residue field as a positive power -/
noncomputable section
namespace BUFM.PositiveBG.RelativeFrobenius
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField Primes
variable {K B : Type u} [Field K] [NumberField K] [Field B] [NumberField B] [Algebra K B]
    {v : Place K} {l : RootIdeal K} {a b : GK K} {q : ℕ}
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2200000

theorem power (K : Type u) [Field K] [NumberField K] [Algebra K B] (w : Place B) :
    ∃ d : ℕ, 0 < d ∧ Primes.norm w = Primes.norm (Reduction.below K w)^d := by
  let v := Reduction.below K w
  haveI : v.val.IsMaximal := res_max v
  haveI : w.val.IsMaximal := res_max w
  letI := Ideal.Quotient.field v.val
  letI := Ideal.Quotient.field w.val
  letI : Algebra (residueAt v) (residueAt w) :=
    Ideal.Quotient.algebraQuotientOfLEComap (R := 𝓞 K) (A := 𝓞 B) (p:=v.val) (P:=w.val) le_rfl
  haveI := res_finite w
  haveI : Module.Finite (residueAt v) (residueAt w) := Module.Finite.of_finite
  exact ⟨_,Module.finrank_pos,Module.natCard_eq_pow_finrank (K := residueAt v) (V := residueAt w)⟩

end BUFM.PositiveBG.RelativeFrobenius

end
end


-- Positive.RestrictEigenlines
section



/-! # Determinant on an invariant space supported on the given eigenlines -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset Matrix
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {m : ℕ} {α ι : Type u} [Fintype α] [Fintype ι] {s : ι → ZMod m}
    {B : Type w} [CommGroup B] {Ω : Type v} [Field Ω]
    {X : ZMod m → B →* Ω} {u v : α → ZMod m}

variable [DecidableEq α] [DecidableEq ι] {T : Matrix ι ι Ω} {U : Matrix α ι Ω}

/- Restriction is square because the number of possible labels equals
the rank of the summand. No identification of eigenvectors is needed. -/
omit [DecidableEq α] [Fintype α] in
theorem selected_invertible (r : ι → α) (hi : Function.Injective U.mulVec)
    (h : ∀ i ∉ Set.range r, ∀ j, U i j = 0) :
    IsUnit (U.submatrix r id) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  apply hi
  ext i
  by_cases ha : i ∈ Set.range r
  · obtain ⟨j,rfl⟩ := ha
    exact congrFun he j
  simp only [Matrix.mulVec,dotProduct,h i ha,zero_mul,sum_const_zero]

theorem restricted_det (r : ι → α) (d : α → Ω)
    (hi : Function.Injective U.mulVec) (h : ∀ i ∉ Set.range r, ∀ j, U i j = 0)
    (he : diagonal d * U = U * T) : T.det = ∏ i, d (r i) := by
  let V := U.submatrix r id
  have hm : diagonal (d ∘ r) * V = V * T := by
    ext i j
    have hz := congrArg (fun A ↦ A (r i) j) he
    simp only [diagonal_mul] at hz
    rw [diagonal_mul]
    exact hz
  have hn := (Matrix.isUnit_iff_isUnit_det V).mp (selected_invertible r hi h)
  have hd := congrArg Matrix.det hm.symm
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_comm _ V.det] at hd
  exact mul_left_cancel₀ hn.ne_zero hd

end BUFM.Dwork.Fermat

end
end


-- Positive.EquivariantFactor
section


/-! # Transporting sets of local generators by an equivariant retraction -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

structure Factor (s : G →* Module.End F W) (t : G →* Module.End F Z) where
  π : W →ₗ[F] Z
  ι : Z →ₗ[F] W
  project : ∀ g w, π (s g w) = t g (π w)
  embed : ∀ g z, ι (t g z) = s g (ι z)
  left : ∀ z, π (ι z) = z

def Factor.copies (A : Factor s t) (B : Copies r s) : Copies r t where
  indices := B.indices
  map i := A.π.comp (B.map i)
  intertwine i g v := by rw [comp_apply,B.intertwine,A.project,comp_apply]
  gen := by
    unfold Generated
    apply top_unique
    intro z _
    have hh : A.ι z ∈ Submodule.span F {w | ∃ i v, B.map i v = w} := by rw [B.gen];trivial
    rw [← A.left z]
    generalize A.ι z = x at *
    induction hh using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,v,rfl⟩ := hw
      exact Submodule.subset_span ⟨i,v,rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul];exact Submodule.smul_mem _ _ hx

def Factor.fixed (A : Factor s t) (H : Subgroup G) :
    FixSpace (s.comp H.subtype) →ₗ[F] FixSpace (t.comp H.subtype) :=
  (A.π.comp (FixSpace (s.comp H.subtype)).subtype).codRestrict _
    (fun x g ↦ (A.project g.val x.val).symm.trans (congrArg A.π (x.prop g)))

def Factor.includeFixed (A : Factor s t) (H : Subgroup G) :
    FixSpace (t.comp H.subtype) →ₗ[F] FixSpace (s.comp H.subtype) :=
  (A.ι.comp (FixSpace (t.comp H.subtype)).subtype).codRestrict _
    (fun x g ↦ (A.embed g.val x.val).symm.trans (congrArg A.ι (x.prop g)))

end BUFM.Jacquet

end
end


-- Positive.SplitOnFactor
section



/-! # Local-global compatibility on a direct summand away from the marked primes -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1200000
variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked


open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

variable {F W Z : Type u} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {V : (Y → O) →ₗ[O] (Z → F)}

variable [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    (ha : ∀ u : S.U, ∀ z, Q.π (u.val⁻¹ • z) = S.χ u • Q.π z)
    [Fintype Z] [DecidableEq Z] {T : ℕ → Matrix Z Z F} {U : ι → Matrix Z Z F}

open PrefixMatrices 
variable {G E : Type u} [Group G] {A : E → Type u}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {i : E} {V₀ : ∀ i, (Y → O) →ₗ[O] (A i → F)} {ρ : G →* Matrix ι ι F}
    {φ τ : G}
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000

variable {Z₀ : MarkedSet p J} {H : ResidueMaps Z₀ P L}
    {R : ProductGroup L ι →* Module.End F W}

open Levels
variable {v : Z → F}

variable {W' : Type u} [AddCommGroup W'] [Module F W']
    {R' : ProductGroup L ι →* Module.End F W'}

def Levels.insideFactor (S : Levels P L ι) (k : J) (A : Jacquet.Factor R R') :
    Jacquet.Factor (S.inside k R) (S.inside k R') where
  π := A.fixed (S.others k)
  ι := A.includeFixed (S.others k)
  project g x := Subtype.ext (A.project (enter L ι k g) x.val)
  embed g x := Subtype.ext (A.embed (enter L ι k g) x.val)
  left x := Subtype.ext (A.left x.val)

def SplitCompatibility.factor (T : SplitCompatibility H k R ρ φ τ)
    (A : Jacquet.Factor R R') : SplitCompatibility H k R' ρ φ τ :=
  { T with copies := ((H.chars.levels ι).insideFactor k A).copies T.copies }

end BUFM.Control.Panel

end
end


-- Positive.ProjectIndividualTrace
section



/-! # Projection of a twisted trace on full middle cohomology onto a single eigenline -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset Matrix
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {m : ℕ} {α ι : Type u} [Fintype α] [Fintype ι] {s : ι → ZMod m}
    {B : Type w} [CommGroup B] {Ω : Type v} [Field Ω]
    {X : ZMod m → B →* Ω} {u v : α → ZMod m}

variable [NeZero m] [Nonempty ι]

variable [Fintype B]

theorem tuple_trace (hX : Function.Injective X)
    (M : Matrix (Characters α m) (Characters α m) Ω) (i : Characters α m) :
    ∑ z : α → B, tupleChar X i.val z * (fullDiagonal X z * M).trace =
      Fintype.card (α → B) * M i i := by
  have ht (z : α → B) : (fullDiagonal X z * M).trace =
      ∑ j : Characters α m, (tupleChar X j.val z)⁻¹ * M j j := by
    simp only [Matrix.trace,diag_apply,fullDiagonal,diagonal_mul]
  simp_rw [ht,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ h ↦ ?_),tuple_orthogonal_self]
  rw [tuple_orthogonal hX (fun he ↦ h (Characters.ext he.symm)),zero_mul]

variable [CharZero Ω]

theorem projected_value (hX : Function.Injective X)
    (M : Matrix (Characters α m) (Characters α m) Ω) (i : Characters α m)
    (hz : ∑ z : α → B, tupleChar X i.val z = 0) (d : ℕ) (h : Ω)
    (count : (α → B) → ℕ)
    (ht : ∀ z, (count z : Ω) = h + (-1:Ω)^d * (fullDiagonal X z * M).trace) :
    (-1:Ω)^d * projected (fun e ↦ X e) i.val count = M i i := by
  change (-1:Ω)^d * ((∑ z : α → B, tupleChar X i.val z * (count z : Ω)) /
    Fintype.card (α → B)) = M i i
  have he (z : α → B) : tupleChar X i.val z * (count z : Ω) =
      tupleChar X i.val z * h + (-1:Ω)^d *
      (tupleChar X i.val z * (fullDiagonal X z * M).trace) := by
    rw [ht,mul_add,mul_left_comm (tupleChar X i.val z) _ _]
  simp_rw [he]
  rw [sum_add_distrib,← sum_mul,hz,zero_mul,zero_add,← mul_sum,tuple_trace hX,
    ← mul_div_assoc,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul,
    mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

end BUFM.Dwork.Fermat

end
end


-- Positive.FullFermatTrace
section



/-! # The determinant on the summand from the unprojected fixed-point formula -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset Matrix
universe u v w
set_option maxHeartbeats 300000

open scoped Classical
variable {m : ℕ} {α ι : Type u} [Fintype α] [Fintype ι] {s : ι → ZMod m}
    {B : Type w} [CommGroup B] {Ω : Type v} [Field Ω]
    {X : ZMod m → B →* Ω} {u v : α → ZMod m}

variable [NeZero m] [Nonempty ι]

variable {F E : Type v} [Field F] [Fintype F] [Field E]
    {f : F →+* E} {d : m ∣ Fintype.card F - 1} [CharZero Ω]
    {χ : AddChar (ZMod m) (MulChar F Ω)}
    {Y : ZMod m → (rootsOfUnity m E →* Ω)}
    {T : Matrix ι ι Ω}

/-- Matrix form of the Fermat decomposition, equivariance of the
inclusion, and the full Lefschetz formula. In the chosen diagonal
coordinates the inverse tuple character is the eigenvalue. -/
structure FullTrace (s : ι → ZMod m) (q : ℕ) (Y : ZMod m → (rootsOfUnity m E →* Ω))
    (T : Matrix ι ι Ω) where
  Φ : Matrix (Characters (Slots s) m) (Characters (Slots s) m) Ω
  U : Matrix (Characters (Slots s) m) ι Ω
  faithful : Function.Injective U.mulVec
  commutes : ∀ z, fullDiagonal Y z * Φ = Φ * fullDiagonal Y z
  equivariant : Φ * U = U * T
  summand : ∀ z : Slots s → rootsOfUnity m E, (∏ i, z i) = 1 →
    fullDiagonal Y z * U = (tupleChar Y (exponentAt s) z)⁻¹ • U
  lefschetz : ∀ z : Slots s → rootsOfUnity m E,
    (Nat.card (FixedLine q z) : Ω) = (∑ i ∈ Finset.range (m-1), (q:Ω)^i) +
      (-1:Ω)^(m-2) * (fullDiagonal Y z * Φ).trace

theorem line_on_full [Nonempty α]
    (M : Matrix (Characters α m) (Characters α m) Ω) (i : Characters α m)
    (hc : Function.Injective χ)
    (hX : ∀ b y, y ≠ 0 → Y b (tag f d y) = χ b y) (H : Ω)
    (ht : ∀ z : α → rootsOfUnity m E,
      (Nat.card (FixedLine (Fintype.card F) z) : Ω) =
      H + (-1:Ω)^(m-2)*(fullDiagonal Y z * M).trace) :
    middleTrace (Fintype.card F) Y i.val = M i i := by
  have hz : ∑ z : α → rootsOfUnity m E, tupleChar Y i.val z = 0 :=
    weight_sum (X := fun a ↦ Y a) (u := i.val)
      (fun j ↦ cancellation hc hX (i.prop.1 j))
  exact projected_value (injective_of_differences (differences_of_tag hc hX)) M i hz (m-2) H
    (fun z ↦ Nat.card (FixedLine (Fintype.card F) z)) ht

theorem FullTrace.determinant [DecidableEq ι]
    (M : FullTrace s (Fintype.card F) Y T)
    (hs : Admissible s) (hc : Function.Injective χ)
    (hX : ∀ b y, y ≠ 0 → Y b (tag f d y) = χ b y) :
    T.det = ∏ i, middleTrace (Fintype.card F) Y (fun x ↦ exponentAt s x + s i) := by
  have hx := differences_of_tag hc hX
  have hf := diagonal_only hx M.Φ M.commutes
  have he := restricted_det hs.row (fun i ↦ M.Φ i i) M.faithful
    (component_rows hx hs _ M.summand) (T := T) (by rw [← hf,M.equivariant])
  rw [he]
  refine prod_congr rfl (fun i _ ↦ ?_)
  exact (line_on_full M.Φ (hs.row i) hc hX _ M.lefschetz).symm

end BUFM.Dwork.Fermat

end
end
