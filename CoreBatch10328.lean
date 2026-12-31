import CoreBatch10318
import CoreBatch10315
import CoreBatch00352
import CoreBatch10280
import CoreBatch00735
import CoreBatch10299
import CoreBatch00322
import CoreBatch00315


-- Positive.RightTranslationAtUnits
section




/-! # Right translation by units on the two local parts of the diagonal cover -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Adeles
namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ}
namespace DeepAxes
variable (h : DeepAxes D₁ a r t)

open UpperPoints
variable (ht : ∀ v, 0 < t v)

variable {j b : ℕ} [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {C : Panel.Characters hj.params W}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 5200000

open CompactPoints Common
variable {A Y₀ I₀ G : Type u} [Group G] [MulAction G A]
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A I₀} {K₀ : Subgroup G}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    {q : T₀.Part G} {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape}
variable (B : ThreeParts q c₀ o w₀ K₀ (Panel.iw W ι) U₀ R₀ P₀)
set_option maxHeartbeats 7500000

variable {Y₁ : Type u} {P₁ : Adeles.Level A Y₁} [MulAction (actionGroup X a j) Y₁]
open Rectangle
open scoped Classical

def Compatible (C : Panel.Characters hj.params W) (P₁ : Adeles.Level A Y₁)
    [MulAction (actionGroup X a j) Y₁] : Prop :=
  ∀ u : raisedAt ht c₀ U₀, q.proj u.val = 1 → ∀ z,
    P₁.π (T₀.translate u.val z) = h.action ht B C u • P₁.π z

omit [DecidableEq X.s] in
theorem right_old (hp : h.Compatible ht B C P₁) (y : Panel.iw W ι) (z : A) :
    P₁.π (T₀.rightAt o.incl y.val z) =
      ((1,(C.levels ι).oldMap y) : actionGroup X a j) • P₁.π z := by
  obtain ⟨u,hu,hq,ha⟩ := h.embedded_old ht B C y
  unfold CompactPoints.rightAt
  rw [← hu,hp u hq z,ha]

omit [DecidableEq X.s] in
theorem right_p (hp : h.Compatible ht B C P₁) (hd : Grid.Deeper w₀ (lower X ht))
    (k : X.t) (i : Fin (Fintype.card ι)) (x : inertia (L.w k)) (z : A) :
    P₁.π (T₀.rightAt (c₀.incl.comp (Panel.enter (panels X) ι k))
      (axis (frames X k).e i (fieldUnits r k x)) z) =
      (((D₁ k).localDiamond a i x,1) : actionGroup X a j) • P₁.π z := by
  let v : DiagonalInertia X := Pi.mulSingle (k,i) x
  let y := representative (frames X) ht (convertUnits (orderIndex ι) r v)
  obtain ⟨u,hu,hq,ha⟩ := h.embedded_p ht B C hd y
  have he : h.weight ht y⁻¹ = (D₁ k).localDiamond a i x :=
    (h.on_units ht v).trans (one_slot D₁ a k i x)
  have hy : y.val = _ := single_units (r:=r) ht k i x
  rw [hy] at hu
  have hh := hp u hq z
  rw [hu,ha,he] at hh
  exact hh

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ComparisonAtPrime
section




/-! # Local comparisons at a split place above the coefficient prime -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Adeles
namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ}
namespace DeepAxes
variable (h : DeepAxes D₁ a r t)

open UpperPoints
variable (ht : ∀ v, 0 < t v)

variable {j b : ℕ} [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {C : Panel.Characters hj.params W}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 5200000

open CompactPoints Common
variable {A Y₀ I₀ G : Type u} [Group G] [MulAction G A]
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A I₀} {K₀ : Subgroup G}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    {q : T₀.Part G} {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape}
variable (B : ThreeParts q c₀ o w₀ K₀ (Panel.iw W ι) U₀ R₀ P₀)
set_option maxHeartbeats 7500000

variable {Y₁ : Type u} {P₁ : Adeles.Level A Y₁} [MulAction (actionGroup X a j) Y₁]
open Rectangle
open scoped Classical

open Periods Jacquet
omit [IsTopologicalRing F] [TopologicalSpace F]
variable {E₀ : Submodule F (A → F)} {a₀ : T₀.AutomorphicPart E₀}
    {V₁ : X.t × Fin (Fintype.card ι) → Translates A}
    {ψ₁ : L.oldGroup k →* Matrix ι ι F} {K₁ : Subgroup G}

structure Comparison (r : LocalUnits X) (c₀ : T₀.Part (primary X).GroupAt)
    (D₀ : UnitScalars S₀ θ k) (a₀ : T₀.AutomorphicPart E₀)
    (ψ₁ : L.oldGroup k →* Matrix ι ι F) where
  natural : L.oldGroup k →* Matrix ι ι F
  twisted : ∀ x, ψ₁ x = D₀.shifted F x • natural x
  ν : Slope F (Primes.norm (L.primes k).val)
  integral : ν.AboveRing O
  sq : F
  scale : sq^2 = (Primes.norm (L.primes k).val : F)
  ne : sq ≠ 0
  [top : TopologicalSpace (Panel.localGL (panels X) ι k)]
  [group : IsTopologicalGroup (Panel.localGL (panels X) ι k)]
  [units : TopologicalSpace (panels X k).Fˣ]
  compact : IsCompact ((frames X k).N : Set (Panel.localGL (panels X) ι k))
  continuous : Continuous (localFactor c₀ k).inl
  criterion : (frames X k).PrincipalCriterion (panelVal (L.primes k).val) ne
  geometric : (frames X k).GeometricalLemma (panelVal (L.primes k).val) ne
  comparison : ∀ M : Submodule F E₀, ∀ f : UnitaryForm.SimplePart
      (a₀.atPlace (localFactor c₀ k).inl) M,
    ∀ ψ, (frames X k).PrincipalEmbedding (V:=↥M) (panelVal (L.primes k).val)
      ne f.2.1.subaction ψ →
    SmoothPrincipal.FromWeil ((frames X k).supportOf sq (fieldUnits r k) ψ)
      natural (BUFM.PositiveBG.AtCoefficient.incl (L.w k)) (D₀.cyclotomic F) ν

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OldFromComparison
section




/-! # Recovering all old tame actions from local comparisons -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Adeles
namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ}
namespace DeepAxes
variable (h : DeepAxes D₁ a r t)

open UpperPoints
variable (ht : ∀ v, 0 < t v)

variable {j b : ℕ} [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {C : Panel.Characters hj.params W}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 5200000

open CompactPoints Common
variable {A Y₀ I₀ G : Type u} [Group G] [MulAction G A]
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A I₀} {K₀ : Subgroup G}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    {q : T₀.Part G} {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape}
variable (B : ThreeParts q c₀ o w₀ K₀ (Panel.iw W ι) U₀ R₀ P₀)
set_option maxHeartbeats 7500000

variable {Y₁ : Type u} {P₁ : Adeles.Level A Y₁} [MulAction (actionGroup X a j) Y₁]
open Rectangle
open scoped Classical

open Periods Jacquet
omit [IsTopologicalRing F] [TopologicalSpace F]
variable {E₀ : Submodule F (A → F)} {a₀ : T₀.AutomorphicPart E₀}
    {V₁ : X.t × Fin (Fintype.card ι) → Translates A}
    {ψ₁ : L.oldGroup k →* Matrix ι ι F} {K₁ : Subgroup G}

variable {G₀ : Type u} [Group G₀] {f₁ : G₀ →* Matrix ι ι F} {τ₀ : X.s → G₀}
    {B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W}

omit [Algebra O F] in
theorem old_site (hp : h.Compatible ht B B₁.chars P₁)
    (hl : o.OpenAt (kernelGroup (B₁.chars.levels ι).χ))
    (hs : ∀ k, Panel.InertiaOnSimple B₁ k a₀ o.factorMap f₁ (τ₀ k)) (K₁ : Subgroup G) :
    OldAtSite (Δ:=actionGroup X a j) X hj.character f₁ τ₀ P₁
      (h.finalLevel ht B B₁.chars K₁) a₀ (MonoidHom.inr _ (oldGroup X j)) := by
  refine ⟨j,hj,MulEquiv.refl _,inferInstance,inferInstance,?_,?_⟩
  · rfl
  exact ⟨W,B₁,o.factorMap,h.final_old ht B B₁.chars K₁,hl,
    h.right_old ht B hp,hs⟩

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OrdinaryFromComparison
section


/-! # Supplying the ordinary site on each simple summand -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Adeles
namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ}
namespace DeepAxes
variable (h : DeepAxes D₁ a r t)

open UpperPoints
variable (ht : ∀ v, 0 < t v)

variable {j b : ℕ} [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {C : Panel.Characters hj.params W}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 5200000

open CompactPoints Common
variable {A Y₀ I₀ G : Type u} [Group G] [MulAction G A]
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A I₀} {K₀ : Subgroup G}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    {q : T₀.Part G} {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape}
variable (B : ThreeParts q c₀ o w₀ K₀ (Panel.iw W ι) U₀ R₀ P₀)
set_option maxHeartbeats 7500000

variable {Y₁ : Type u} {P₁ : Adeles.Level A Y₁} [MulAction (actionGroup X a j) Y₁]
open Rectangle
open scoped Classical

open Periods Jacquet
omit [IsTopologicalRing F] [TopologicalSpace F]
variable {E₀ : Submodule F (A → F)} {a₀ : T₀.AutomorphicPart E₀}
    {V₁ : X.t × Fin (Fintype.card ι) → Translates A}
    {ψ₁ : L.oldGroup k →* Matrix ι ι F} {K₁ : Subgroup G}

set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 550000


local instance gridAct : MulAction (UpperPoints.grid (frames X)).GroupAt A :=
  inferInstanceAs (MulAction (primary X).GroupAt A)

local instance productAct : MulAction (∀ k : X.t, Panel.localGL (panels X) ι k) A :=
  inferInstanceAs (MulAction (primary X).GroupAt A)


def site (hd : Grid.Deeper w₀ (lower X ht)) (hp : h.Compatible ht B C P₁)
    (l : T₀.At P₁ (h.finalLevel ht B C K₁))
    (hu : UpperPoints.ColumnLists (frames X) V₁)
    (d₁ : Comparison r c₀ (D₁ k) a₀ ψ₁) :
    OrdinarySite (h.finalLevel ht B C K₁) a₀ (D₁ k) ψ₁ P₁ V₁ (oldGroup X j) a where
  natural := d₁.natural
  twisted := d₁.twisted
  ν := d₁.ν
  integral := d₁.integral
  sq := d₁.sq
  scale := d₁.scale
  ne := d₁.ne
  I := ι
  P := panels X k
  top := d₁.top
  group := d₁.group
  units := d₁.units
  d := panelVal (L.primes k).val
  D := frames X k
  size := PlaceRing.size _
  compact := d₁.compact
  m := localFactor c₀ k
  rectangular := h.rectangular ht B C _ hd k
  continuous := d₁.continuous
  δ := fieldUnits r k
  criterion := d₁.criterion
  geometric := d₁.geometric
  comparison := d₁.comparison
  unipotent := AtFactor.fixed_at (V:=X.t) (M:=Panel.localGL (panels X) ι)
    c₀ k (h.fixed_N ht B hd l)
  columns := hu.local_column (c:=c₀) (h.fixed_N ht B hd l) k
  units_value := order_zero r k
  units_onto := units_range r k
  units_action := h.right_p ht B hp hd k

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.MatchesBeforeQuotient
section




/-! # The local comparisons before taking a finite quotient of points -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {w : Full X.WeightIndex Ω₀ D₀.D p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {a j : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ} (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
    [DecidableEq X.s] {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W}
    {A : Type u} {hv : ContainsP V₀ p} {V₁ : X.t × Fin (Fintype.card ι) → Translates A}
open scoped Classical
set_option maxHeartbeats 10300000
set_option synthInstance.maxHeartbeats 370000

variable {Y₀ G : Type u} [Group G] [MulAction G A]
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)} {K₀ K₁ : Subgroup G}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    {q : T₀.Part G} {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape}
variable (B : ThreeParts q c₀ o w₀ K₀ (Panel.iw W ι) U₀ R₀ P₀)
    {E₀ : Submodule F (A → F)} {a₀ : T₀.AutomorphicPart E₀}

structure Matches (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (B₀ : Primes.Ground L p ρ) (B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W)
    (c₀ : T₀.Part (primary X).GroupAt) (o : T₀.Part (Panel.ProductGroup W ι))
    (R₀ : Representatives A (GoodIndex ρ V₀)) (θ : GK K →* D₀.Dˣ)
    (U : Subgroup T₀.H) (a₀ : T₀.AutomorphicPart E₀)
    (V : Transfer L ρ κ hv z₀) : Prop where
  spherical : ∀ i : GoodIndex ρ V₀, V.Unramified i.z U (R₀.good i) a₀
  primary : ∀ k : X.t, Nonempty (Comparison r c₀ (D₁ k) a₀ ((V.rep θ).comp (cmOld B₀ k)))
  old : ∀ k : X.s, Panel.InertiaOnSimple B₁ k a₀ o.factorMap (V.rep θ) (cmOld B₀ k (X.away k).τ)

attribute [local instance] gridAct productAct
omit [IsTopologicalRing F] in
theorem before (hd : Grid.Deeper w₀ (lower X ht))
    (hu : UpperPoints.ColumnLists (frames X) V₁)
    (hl : o.OpenAt (kernelGroup (B₁.chars.levels ι).χ))
    {V : Transfer L ρ κ hv z₀}
    (hm : Matches D₁ r B₀ B₁ c₀ o R₀ θ (h.finalLevel ht B B₁.chars K₁) a₀ V)
    {Y₁ : Type u} [MulAction (actionGroup X a j) Y₁] (P₁ : Adeles.Level A Y₁)
    (l : T₀.At P₁ (h.finalLevel ht B B₁.chars K₁)) (hp : h.Compatible ht B B₁.chars P₁) :
    TransferOnComponents T₀ a B₀ κ θ z₀ S₀ τ₀ D₁ hj.character hv R₀
      (fun i ↦ V.complex.values z₀ i.z) a₀ P₁ (h.finalLevel ht B B₁.chars K₁)
        V₁ (V.rep θ) := by
  refine ⟨⟨V,rfl,fun i ↦ ⟨hm.spherical i,rfl⟩⟩,?_,h.old_site ht B hp hl hm.old _⟩
  intro k
  obtain ⟨d₁⟩ := hm.primary k
  exact ⟨h.site ht B hd hp l hu d₁⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.TowerFromComparisons
section




/-! # A transfer at a single marked level from its local comparison data -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {w : Full X.WeightIndex Ω₀ D₀.D p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {a j : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ} (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
    [DecidableEq X.s] {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W}
    {A : Type u} {hv : ContainsP V₀ p} {V₁ : X.t × Fin (Fintype.card ι) → Translates A}
open scoped Classical
set_option maxHeartbeats 10300000
set_option synthInstance.maxHeartbeats 370000

attribute [local instance] gridAct productAct


open Cover Iwahori.Alcove
variable {Y₀ J : Type u} [Fintype J] [DecidableEq J] {l : ℕ}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {Z₁ : Panel.MarkedSet p J} {P₁ : Iwahori.Alcove.Parameters J D₀.D p l}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
variable (B : ThreeParts q c₀ o w₀ (Panel.hyperspecial W₁ ι) (Panel.iw W ι) U₀ R₀ P₀)
set_option maxHeartbeats 16500000

variable {F₁ : Panel.ResidueMaps Z₁ P₁ W₁} {At : J → cmGroup ρ → cmGroup ρ → Prop}
    {deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1}

def AtAllPlaces (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (B₀ : Primes.Ground L p ρ) (B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W)
    (c₀ : T₀.Part (primary X).GroupAt) (o : T₀.Part (Panel.ProductGroup W ι))
    (q : T₀.Part (Panel.ProductGroup W₁ ι)) (F₁ : Panel.ResidueMaps Z₁ P₁ W₁)
    (R₀ : Representatives A (GoodIndex ρ V₀)) (θ : GK K →* D₀.Dˣ)
    (κ : ℤ_[p] →+* D₀.D) (hv : ContainsP V₀ p) (z₀ : ℂ ≃+* F)
    (U : Subgroup T₀.H) (At : J → cmGroup ρ → cmGroup ρ → Prop) :=
  ∀ (E : Submodule F (A → F)) (f : T₀.AutomorphicPart E),
    FixSpace (F:=F) (V:=↥E) (f.whole.comp U.subtype) ≠ ⊥ →
    ∃ V : Transfer L ρ κ hv z₀, Matches D₁ r B₀ B₁ c₀ o R₀ θ U f V ∧
      ∀ k g v, At k g v → Panel.OnSimple F₁ k f
        (q.incl.comp (Panel.enter W₁ ι k)) (V.rep θ) g v

omit [IsTopologicalRing F] in
theorem tower (deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1)
    (hr : h.Range B₁.chars v₀) (hf : ∀ g ∈ T₀.Γ, c₀.proj g v₀ = 1 → g = 1)
    (hd : Grid.Deeper w₀ (lower X ht))
    (hp : c₀.OpenAt (allFactors (lower X ht).K))
    (htop : c₀.OpenAt (allFactors (h.level ht).K))
    (haway : o.OpenAt (kernelGroup (B₁.chars.levels ι).oldMap))
    (hl : o.OpenAt (kernelGroup (B₁.chars.levels ι).χ))
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hi : q.OpenAt (Panel.iw W₁ ι))
    (hk : q.OpenAt (kernelGroup (Panel.retained F₁.chars.δ ι)))
    (hu : UpperPoints.ColumnLists (frames X) V₁)
    (hs : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hc : AtAllPlaces D₁ r B₀ B₁ c₀ o q F₁ R₀ θ κ hv z₀
      (h.finalLevel ht B B₁.chars (kernelGroup (Panel.retained F₁.chars.δ ι))) At) :
    ProductTower T₀ (primary X) p l a X.WeightIndex (oldGroup X j) Z₁ P₁ b₀ deep R₀ P₀
      (TransferOnComponents T₀ a B₀ κ θ z₀ S₀ τ₀ D₁ hj.character hv R₀) At := by
  let b := h.build ht B B₁.chars F₁ deep hr hf hd hp htop haway hq hi hk
  refine .subgroups b hu.global hs ?_
  change b.AtSubgroup V₁
    (TransferOnComponents T₀ a B₀ κ θ z₀ S₀ τ₀ D₁ hj.character hv R₀) At
  intro E f hn
  obtain ⟨V,hm,hw⟩ := hc E f hn
  refine ⟨fun i ↦ V.complex.values z₀ i.z,V.rep θ,?_,hw⟩
  intro Y₁ _ Q l hg
  exact h.before ht B hd hu hl hm Q l hg

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OneProductTower
section



/-! # From one integral split product to the varying compact open subgroups -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {w : Full X.WeightIndex Ω₀ D₀.D p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {a j : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ} (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
    [DecidableEq X.s] {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W}
    {A : Type u} {hv : ContainsP V₀ p} {V₁ : X.t × Fin (Fintype.card ι) → Translates A}
open scoped Classical
set_option maxHeartbeats 10300000
set_option synthInstance.maxHeartbeats 370000

attribute [local instance] gridAct productAct


open Cover Iwahori.Alcove
variable {Y₀ J : Type u} [Fintype J] [DecidableEq J] {l : ℕ}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {Z₁ : Panel.MarkedSet p J} {P₁ : Iwahori.Alcove.Parameters J D₀.D p l}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
variable (B : ThreeParts q c₀ o w₀ (Panel.hyperspecial W₁ ι) (Panel.iw W ι) U₀ R₀ P₀)
set_option maxHeartbeats 16500000

variable {F₁ : Panel.ResidueMaps Z₁ P₁ W₁} {At : J → cmGroup ρ → cmGroup ρ → Prop}
    {deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1}

open PositiveBG.OrdinaryGroup
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}

def OverPrimary (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (B₀ : Primes.Ground L p ρ) (B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W)
    (c₀ : T₀.Part (primary X).GroupAt) (o : T₀.Part (Panel.ProductGroup W ι))
    (q : T₀.Part (Panel.ProductGroup W₁ ι)) (F₁ : Panel.ResidueMaps Z₁ P₁ W₁)
    (R₀ : Representatives A (GoodIndex ρ V₀)) (θ : GK K →* D₀.Dˣ)
    (κ : ℤ_[p] →+* D₀.D) (hv : ContainsP V₀ p) (z₀ : ℂ ≃+* F)
    (U₀ : Subgroup T₀.H) (w₀ : (primary X).Shape) (At : J → cmGroup ρ → cmGroup ρ → Prop) :=
  ∀ H ≤ allFactors w₀.K, c₀.OpenAt H →
    AtAllPlaces D₁ r B₀ B₁ c₀ o q F₁ R₀ θ κ hv z₀
      (ThreeParts.cut q c₀ o U₀ H (kernelGroup (B₁.chars.levels ι).oldMap)
        (kernelGroup (Panel.retained F₁.chars.δ ι))) At

def NearPrimary (c₀ : T₀.Part (primary X).GroupAt) :=
  EntryTopology (L:=panels X) (ι:=ι) c₀

include B in
omit [IsTopologicalRing F] in
theorem from_product (deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1)
    (hr : h.Range B₁.chars v₀) (hf : ∀ g ∈ T₀.Γ, c₀.proj g v₀ = 1 → g = 1)
    (hd : Grid.Deeper w₀ (lower X ht))
    (hp : NearPrimary c₀) (ho : EntryTopology o) (he : EntryTopology q)
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hs : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hc : OverPrimary D₁ r B₀ B₁ c₀ o q F₁ R₀ θ κ hv z₀ U₀ w₀ At) :
    ProductTower T₀ (primary X) p l a X.WeightIndex (oldGroup X j) Z₁ P₁ b₀ deep R₀ P₀
      (TransferOnComponents T₀ a B₀ κ θ z₀ S₀ τ₀ D₁ hj.character hv R₀) At := by
  obtain ⟨V₁,hu⟩ := UpperPoints.columns_exist (frames X) (c:=c₀) (W:=w₀) B.ordinary B.base
  have H := EntryTopology.principal (L:=panels X) (ι:=ι) hp
  have hl : c₀.OpenAt (allFactors (h.level ht).K) := H.open_fine (h.entries (orderIndex ι))
  refine h.tower (F₁:=F₁) (B₁:=B₁) ht B deep hr hf hd (H.open_full t) hl (ho.principal.open_old B₁.chars)
    (ho.principal.open_kernel B₁.chars) hq he.principal.open_iw (he.principal.open_kernel F₁.chars) hu hs ?_
  rw [h.final_eq]
  exact hc _ ((h.insideP ht).trans hd.inclusion) hl

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.CofinalTower
section


/-! # Cofinal refinement after choosing the auxiliary places -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {w : Full X.WeightIndex Ω₀ D₀.D p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {a j : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ} (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
    [DecidableEq X.s] {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W}
    {A : Type u} {hv : ContainsP V₀ p} {V₁ : X.t × Fin (Fintype.card ι) → Translates A}
open scoped Classical
set_option maxHeartbeats 10300000
set_option synthInstance.maxHeartbeats 370000

attribute [local instance] gridAct productAct


open Cover Iwahori.Alcove
variable {Y₀ J : Type u} [Fintype J] [DecidableEq J] {l : ℕ}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {Z₁ : Panel.MarkedSet p J} {P₁ : Iwahori.Alcove.Parameters J D₀.D p l}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
variable (B : ThreeParts q c₀ o w₀ (Panel.hyperspecial W₁ ι) (Panel.iw W ι) U₀ R₀ P₀)
set_option maxHeartbeats 16500000

variable {F₁ : Panel.ResidueMaps Z₁ P₁ W₁} {At : J → cmGroup ρ → cmGroup ρ → Prop}
    {deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1}

open PositiveBG.OrdinaryGroup
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}

inductive AtAuxiliary (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (B₀ : Primes.Ground L p ρ) (B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W)
    (c₀ : T₀.Part (primary X).GroupAt) (o : T₀.Part (Panel.ProductGroup W ι))
    (Z₁ : Panel.MarkedSet p J) (P₁ : Iwahori.Alcove.Parameters J D₀.D p l)
    (R₀ : Representatives A (GoodIndex ρ V₀)) (θ : GK K →* D₀.Dˣ)
    (κ : ℤ_[p] →+* D₀.D) (hv : ContainsP V₀ p) (z₀ : ℂ ≃+* F)
    (U₀ : Subgroup T₀.H) (w₀ : (primary X).Shape) (P₀ : Adeles.Level A Y₀)
    (At : J → cmGroup ρ → cmGroup ρ → Prop) : Prop
  | factors {W₁ : J → Panel.Place.{u}} [MulAction (Panel.ProductGroup W₁ ι) A]
      (q : T₀.Part (Panel.ProductGroup W₁ ι))
      (F₁ : Panel.ResidueMaps Z₁ P₁ W₁)
      (B : ThreeParts q c₀ o w₀ (Panel.hyperspecial W₁ ι) (Panel.iw W ι) U₀ R₀ P₀)
      (he : EntryTopology q) (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
      (hc : OverPrimary D₁ r B₀ B₁ c₀ o q F₁ R₀ θ κ hv z₀ U₀ w₀ At)

structure PrimaryBase (X : FullSpace L p b₀ ι D₀.D) {W : X.s → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    (c₀ : T₀.Part (primary X).GroupAt) (o : T₀.Part (Panel.ProductGroup W ι))
    (v₀ : X.t) : Prop where
  over : ∀ v : X.t, Primes.below (L.primes v).val = p
  bound : ∃ d, (∀ v : X.t, Sites.degree (L.primes v).val ≤ d) ∧
    sizeBound p d (Fintype.card ι) ≤ b₀
  faithful : ∀ g ∈ T₀.Γ, c₀.proj g v₀ = 1 → g = 1
  primary : NearPrimary c₀
  away : EntryTopology o

omit [IsTopologicalRing F] in
theorem cofinal (a : ℕ) (deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1)
    (hb : PrimaryBase X c₀ o v₀)
    (hs : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hA : AtAuxiliary D₁ r B₀ B₁ c₀ o Z₁ P₁ R₀ θ κ hv z₀ U₀ (lower X hs₁) P₀ At) :
    ProductTower T₀ (primary X) p l a X.WeightIndex (oldGroup X j) Z₁ P₁ b₀ deep R₀ P₀
      (TransferOnComponents T₀ a B₀ κ θ z₀ S₀ τ₀ D₁ hj.character hv R₀) At := by
  cases hA with
  | factors q F₁ u he hq hc =>
    obtain ⟨t,ht,hle,h,hr⟩ := select D₁ a r B₁.chars v₀ s₁ hb.over hb.bound
    exact h.from_product ht u deep hr hb.faithful (deeper (frames X) hs₁ ht hle)
      hb.primary hb.away he hq hs hc

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection

end
end
