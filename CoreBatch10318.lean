import CoreBatch10311
import CoreBatch00301
import CoreBatch00352
import CoreBatch00287
import CoreBatch10006
import CoreBatch10269
import CoreBatch10273
import CoreBatch10279
import CoreBatch00737
import CoreBatch10259
import CoreBatch00227
import CoreBatch00201


-- Positive.EmbeddedCharacters
section


/-! # The diagonal character on the two embedded factors -/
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

omit [DecidableEq X.s]

theorem evaluated (C : Panel.Characters hj.params W) (u : raisedAt ht c₀ U₀)
    (x : allFactors (lower X ht).K) (y : Panel.iw W ι)
    (hx : c₀.proj u.val = x.val) (hy : o.proj u.val = y.val) :
    h.action ht B C u = (h.weight ht x,((C.levels ι).oldMap y)⁻¹) := by
  let hc : ∀ g ∈ raisedAt ht c₀ U₀, c₀.proj g ∈ allFactors (lower X ht).K :=
    fun _ h ↦ h.2
  have he : pullP ht c₀.proj hc u = x := Subtype.ext hx
  have hf : pullOld o.proj (B.old_values (H:=allFactors (lower X ht).K)) u = y := Subtype.ext hy
  change (h.weight ht (pullP ht c₀.proj hc u),
    ((C.levels ι).oldMap (pullOld o.proj (B.old_values (H:=allFactors (lower X ht).K)) u))⁻¹)
      = _
  rw [he,hf]

theorem embedded_old (C : Panel.Characters hj.params W) (y : Panel.iw W ι) :
    ∃ u : raisedAt ht c₀ U₀, u.val = (o.incl y.val)⁻¹ ∧ q.proj u.val = 1 ∧
      h.action ht B C u = (1,(C.levels ι).oldMap y) := by
  have hy : (o.incl y.val)⁻¹ ∈ U₀ := U₀.inv_mem (B.old.enter _ y.prop)
  have he : c₀.proj (o.incl y.val)⁻¹ = 1 := by rw [map_inv,B.cf _,inv_one]
  let u : raisedAt ht c₀ U₀ := ⟨_,hy,show c₀.proj (o.incl y.val)⁻¹ ∈ allFactors (lower X ht).K from he.symm ▸ (allFactors (lower X ht).K).one_mem⟩
  have ho : o.proj u.val = (y⁻¹).val := (map_inv o.proj _).trans (congrArg Inv.inv (o.left _))
  refine ⟨u,rfl,?_,?_⟩
  · exact (map_inv q.proj _).trans ((congrArg Inv.inv (B.ef _)).trans inv_one)
  rw [h.evaluated ht B C u 1 y⁻¹ he ho,map_one,map_inv,inv_inv]

theorem embedded_p (C : Panel.Characters hj.params W) (hd : Grid.Deeper w₀ (lower X ht))
    (x : allFactors (lower X ht).K) :
    ∃ u : raisedAt ht c₀ U₀, u.val = (c₀.incl x.val)⁻¹ ∧ q.proj u.val = 1 ∧
      h.action ht B C u = (h.weight ht x⁻¹,1) := by
  have hx : (c₀.incl x.val)⁻¹ ∈ U₀ := U₀.inv_mem (B.ordinary.enter _ (hd.inclusion x.prop))
  have he : c₀.proj (c₀.incl x.val)⁻¹ = (x⁻¹).val := by rw [map_inv,c₀.left];rfl
  let u : raisedAt ht c₀ U₀ := ⟨_,hx,show c₀.proj (c₀.incl x.val)⁻¹ ∈ allFactors (lower X ht).K from he.symm ▸ (x⁻¹).prop⟩
  have ho : o.proj u.val = 1 := (map_inv o.proj _).trans ((congrArg Inv.inv (B.fc _)).trans inv_one)
  refine ⟨u,rfl,?_,?_⟩
  · exact (map_inv q.proj _).trans ((congrArg Inv.inv (B.ec _)).trans inv_one)
  rw [h.evaluated ht B C u x⁻¹ 1 he ho,map_one,inv_one]

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.FinalLocalFactors
section



/-! # The ordinary and old local factors on the auxiliary cover -/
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

abbrev finalLevel (C : Panel.Characters hj.params W) (K₁ : Subgroup G) :=
  q.refineAt (kernelGroup (h.action ht B C)) K₁

omit [DecidableEq X.s]
theorem final_eq (C : Panel.Characters hj.params W) (K₁ : Subgroup G) :
    h.finalLevel ht B C K₁ =
    ThreeParts.cut q c₀ o U₀ (allFactors (h.level ht).K) (kernelGroup (C.levels ι).oldMap) K₁ := by
  rw [finalLevel,h.action_kernel]

theorem final_primary (C : Panel.Characters hj.params W) (K₁ : Subgroup G)
    (hd : Grid.Deeper w₀ (lower X ht)) :
    c₀.factorMap.Isolates (h.finalLevel ht B C K₁) (allFactors (h.level ht).K) := by
  rw [h.final_eq]
  exact B.primary_cut ((h.insideP ht).trans hd.inclusion)

theorem final_old (C : Panel.Characters hj.params W) (K₁ : Subgroup G) :
    o.factorMap.Isolates (h.finalLevel ht B C K₁) (kernelGroup (C.levels ι).oldMap) := by
  rw [h.final_eq]
  apply B.old_cut
  rintro _ ⟨y,_,rfl⟩
  exact y.prop

theorem final_auxiliary (C : Panel.Characters hj.params W) {K₁ : Subgroup G} (hk : K₁ ≤ K₀) :
    q.factorMap.Isolates (h.finalLevel ht B C K₁) K₁ := by
  rw [h.final_eq]
  exact B.auxiliary_cut hk

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.LocalOrdinaryRestriction
section




/-! # The local ordinary group on the space at the retained level -/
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

variable {Y₁ : Type u} {P₁ : Adeles.Level A Y₁}
open Rectangle
open scoped Classical

omit [DecidableEq X.s]
theorem fixed_N (hd : Grid.Deeper w₀ (lower X ht)) {K₁ : Subgroup G}
    (l : T₀.At P₁ (h.finalLevel ht B C K₁)) :
    P₁.Fixed (allFactors (primary X).N) := by
  have hp := c₀.fixed (h.final_primary ht B C K₁ hd) l
  intro a u
  exact hp a ⟨_,(h.level ht).step.2.left u.prop⟩

abbrev localFactor (c₀ : T₀.Part (primary X).GroupAt) (k : X.t) :=
  c₀.factorMap.comp (Panel.single (panels X) ι k)

omit [DecidableEq X.WeightIndex] in
theorem factor_of_product (w : (primary X).Shape) (k : X.t) :
    (Panel.single (panels X) ι k).Rectangular (allFactors w.K) := by
  intro u hu
  exact AtFactor.enter (V:=X.t) (M:=Panel.localGL (panels X) ι) (N:=w.K) (Control.component ⟨u,hu⟩ k)

theorem rectangular (C : Panel.Characters hj.params W) (K₁ : Subgroup G)
    (hd : Grid.Deeper w₀ (lower X ht)) (k : X.t) :
    (localFactor c₀ k).Rectangular (h.finalLevel ht B C K₁) :=
  (box_of_isolates (h.final_primary ht B C K₁ hd)).rectangular _ (factor_of_product _ k)

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ContinuousSingleColumn
section



/-! # A single local matrix factor acts continuously on the restricted product -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

open Matrix PositiveBG PositiveBG.PlaceRing
variable {ι V : Type u} [Fintype ι] [LinearOrder ι] [Finite V] [DecidableEq V]
    {P} {a : V ↪ I} {R : V → Panel.Place.{u}}
namespace Family
variable (f : P.Family ι a R)

theorem coordinate (v : V) :
    letI := (f.unit v).t.top
    Continuous (f.sel.inl.comp (Panel.enter R ι v)) := by
  letI := f.factorTop
  have he : Continuous (Panel.enter R ι v) := continuous_mulSingle v
  exact f.cont.comp he

theorem coordinate_eq (v : V) (t : PanelTopology (R v)) (h : (f.unit v).t = t) :
    letI := t.top
    Continuous (f.sel.inl.comp (Panel.enter R ι v)) := by
  subst t
  exact f.coordinate v

end Family

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.AuxiliaryLevelConstruction
section


/-! # Constructing the compact open subgroups for a marked auxiliary level -/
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
open Cover Iwahori.Alcove
variable {A Y₀ I₀ J : Type u} [Fintype J] [DecidableEq J] {l : ℕ}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A I₀}
    {Z₁ : Panel.MarkedSet p J} {P₁ : Iwahori.Alcove.Parameters J O p l}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
variable (B : ThreeParts q c₀ o w₀ (Panel.hyperspecial W₁ ι) (Panel.iw W ι) U₀ R₀ P₀)
set_option maxHeartbeats 8200000

def build (C : Panel.Characters hj.params W) (F₁ : Panel.ResidueMaps Z₁ P₁ W₁)
    (deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1)
    (hr : h.Range C v₀) (hf : ∀ g ∈ T₀.Γ, c₀.proj g v₀ = 1 → g = 1)
    (hd : Grid.Deeper w₀ (lower X ht))
    (hp : c₀.OpenAt (allFactors (lower X ht).K))
    (htop : c₀.OpenAt (allFactors (h.level ht).K))
    (haway : o.OpenAt (kernelGroup (C.levels ι).oldMap))
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hi : q.OpenAt (Panel.iw W₁ ι))
    (hk : q.OpenAt (kernelGroup (Panel.retained F₁.chars.δ ι))) :
    AuxiliarySubgroups (a:=a) (ι:=ι) T₀ (primary X) R₀ P₀ Z₁ P₁ b₀ deep
      X.WeightIndex (oldGroup X j) where
  places := W₁
  reciprocity := F₁
  act := inferInstance
  q := q
  c := c₀
  U := raisedAt ht c₀ U₀
  V := (h.extends_auxiliary ht B C).choose
  W₁ := h.level ht
  W₂ := lower X ht
  χ := h.action ht B C
  variablesAtP := h.diagonal_test ht B hr hf
  raises := B.raised hd hp
  ordinary := h.resulting_level ht B C hd htop haway
  splits := (h.extends_auxiliary ht B C).choose_spec
  separates := hq
  supported := h.supported_lifts ht B C hd
  openX := hi
  openY := hk

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.FibreAtChoice
section



/-! # The integral cohomology and its companion after a character is chosen -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

inductive FibreAtChoice (A₀ : Spectra.{u}) (Y : D.LaunchAny P J c 1 O) (Q' : FieldView H K)
    (σ' : GK K →* GK K) (f : ResidueField U.D.D →+* ResidueField k)
    (t : GK K → GL (Rows (D.JAny × Fin n) O) (ResidueField k))
    (q₀ : GL (Rows (D.JAny × Fin n) O) (ResidueField k))
    (C : FermatChoice e₀ ζ ξ) : Prop
  | fibre {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {κ : ℤ_[p] →+* R.D} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ : GK K →* R.Dˣ}
    [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}
    [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}
    (hW : ∀ g, GeneralLinearGroup.map (residue R.D) (r₀ g) =
      GeneralLinearGroup.map i (t g))
    (hJ : GeneralLinearGroup.map (residue R.D) q = GeneralLinearGroup.map i q₀)
    (hJ' : q.valᵀ = q.val) (h : Equation σ' r₀ q ν)
    (mp : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      FermatCompanion C e r₀ μ T)
    (hT : letI := matrixOrder (Rows (D.JAny × Fin n) O)
      A₀.polarized.attached Q' (e.comp ((inc R).comp κ)) T)

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.DyadicByCompanion
section




/-! # The dyadic trace fibre from compatible projected cohomology -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

include E₀ in
omit [NumberField M] in
theorem by_companion (a' : Realization Y I' Q' W')
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hw' : ∀ g, W'.emb g = W₀.emb (w.emb g))
    (hi : ∀ y, I'.emb y = I.emb (z.emb y))
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hs : ∀ y, Q'.emb (σ' y) * x' = x' * Q'.emb y)
    (hd : ∀ y, pr (d y) = w.emb y)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    (m : Lift D₀ (Y.want ((a.source hx he).pull pr) f) (d.comp Q'.emb) (d x'))
    (W : FieldView F K)
    (hz : IsPrimitiveRoot ζ D'.m) (hh : IsPrimitiveRoot ξ D'.m)
    (hgeom : ∀ C : FermatChoice e₀ ζ ξ, FibreAtChoice A₀ Y Q' σ' f
      (fun g ↦ D₀.mat (d (Q'.emb g))) (D₀.mat (d x')) C) :
    DyadicTraceFibre A₀ Y := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨C⟩ := choose_fermat e₀ a'.real a'.nonreal a'.degree hz hh
  cases hgeom C with
  | @fibre R _ κ i r₀ q ν μ _ B₀ _ e _ _ _ _ T hW hJ hJ' h mp hT =>
    obtain ⟨X,hX,ht,hu,hε,hgood,hsemi,⟨Z⟩⟩ := mp.identify E₀ κ a'.real a'.nonreal a'.degree
    have hin : Function.Injective (labels D' e₀) := (Dwork.exponent_inj D'.odd D'.size).comp e₀.injective
    have hc : Fintype.card (Rows (D.JAny × Fin n) O) = 2*(D'.r+2)+1 := by
      rw [rank_eq e₀]; unfold Dwork.Numbers.n; omega
    obtain ⟨S,g,j,hg,hl,hext,⟨l,⟨roots⟩⟩,large⟩ :=
      tame_enlargement (E₀.fields.extensions p Fact.out) e (Rows (D.JAny × Fin n) O)
    haveI : CharZero S.D := charZero_of_injective_ringHom hg
    haveI : CharP (ResidueField S.D) 2 :=
      charP_of_injective_ringHom (ResidueField.map g).injective 2
    let i' := (ResidueField.map g).comp i
    let b : CoefficientsAt Y S := ⟨i'.comp f,large,g.comp κ,l,roots⟩
    have ht' := move_label hX hext ht
    have hu' := move_label hX hext hu
    have hε' := move_label hX hext hε
    rw [determinant_over] at ht'
    rw [cyclic_over] at hε'
    have ht0 := hgood.extend hext
    rw [twist_over] at ht0
    have hq' : (GeneralLinearGroup.map g q).valᵀ = (GeneralLinearGroup.map g q).val :=
      congrArg g.mapMatrix hJ'
    refine .point (b := b) (i := i') (e := j) a a' hx he hx' hw' hi hq hs hd m rfl
      (fun y ↦ reduced_over g (hW y)) (reduced_over g hJ) hq' (h.extend g)
      (sum_labels e₀) hin D'.odd hc ht' hu' hε' W (integral_over g mp.integral)
      (by omega) ht0 hsemi Z ?_
    have he' : j.comp ((inc S).comp b.κ) = e.comp ((inc R).comp κ) :=
      RingHom.ext fun x ↦ hext (κ x)
    rw [he']
    exact hT

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.DyadicAtSection
section




/-! # The comparison after a disjoint CM extension over the chosen point -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}

/-- Companion input for the actual integral fibres, with no matching
assumption on either of the two residual systems. -/
def CohomologyAt (A₀ : Spectra.{u}) (Y : D.LaunchAny P J c 1 O) (Q' : FieldView H K)
    (x' : GK H) (f : ResidueField U.D.D →+* ResidueField k)
    (t : GK K → GL (Rows (D.JAny × Fin n) O) (ResidueField k))
    (q₀ : GL (Rows (D.JAny × Fin n) O) (ResidueField k))
    (e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r) (ζ : K) : Prop :=
  ∃ (Ω : Type u) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (ξ : Ω),
    IsPrimitiveRoot ξ D'.m ∧ ∀ σ' : GK K →* GK K, (∀ y, Q'.emb (σ' y) * x' = x' * Q'.emb y) →
      ∀ C : FermatChoice e₀ ζ ξ, FibreAtChoice A₀ Y Q' σ' f t q₀ C

include E₀ in
omit [NumberField M] in
theorem at_section [IsScalarTower F H K] (hp : p = 2)
    (hh : RealBase H) (h₂ : Module.finrank H K = 2)
    (hi : (I.tower z).subfield.fieldRange ⊓ Y.prior.avoid = ⊥)
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hd : ∀ y, pr (d y) = w.emb y)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    (m : Lift D₀ (Y.want ((a.source hx he).pull pr) f) (d.comp Q'.emb) (d x'))
    (hz : IsPrimitiveRoot ζ₀ D'.m)
    (g : CohomologyAt A₀ Y Q' x' f (fun y ↦ D₀.mat (d (Q'.emb y))) (D₀.mat (d x')) e₀
      (algebraMap N K ζ₀)) : DyadicTraceFibre A₀ Y := by
  have hw : ∀ y, (W₀.tower w).emb y = W₀.emb (w.emb y) :=
    fun y ↦ (W₀.tower_emb w y).symm
  have hu : ∀ y, (I.tower z).emb y = I.emb (z.emb y) := fun y ↦ (I.tower_emb z y).symm
  have a' := a.dyadic_square hp hh a.nonreal.over h₂ hi hu hw hq
  obtain ⟨Ω,_,_,_,ξ,hξ,hg⟩ := g
  obtain ⟨σ',hσ⟩ := Q'.induced_action h₂ x'
  exact a.by_companion A₀ E₀ a' hx he hx' hw hu hq hσ hd m ((W₀.tower w).tower Q')
    (hz.map_of_injective (algebraMap N K).injective) hξ (hg σ' hσ)

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CMCompanionExtension
section





/-! # A potential automorphy extension with no residual matching hypothesis -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000
variable [Algebra F K] [CharZero R.D] {B₀ : Type u} [Field B₀] {e : FractionRing R.D →+* B₀}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})

open OrderedFlag SingleBlock
variable [CharZero B₀] [IsAlgClosed B₀] [TopologicalSpace B₀] [T2Space B₀]
    {T : GK K →* GL (Rows (D.JAny × Fin n) O) B₀}

variable {Ω : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {D' : Dwork.Numbers}
    {e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r}
    {ζ : K} {ξ : Ω}

variable [IsScalarTower F L H] [IsScalarTower M N K]
    {ζ₀ : N}

/-- Over the field of specialization one still has to produce the
automorphy extension and identify the compatible system on that
extension. This formulation does not prescribe an isomorphism with
the original residual target. -/
inductive CMCompanions (A₀ : Spectra.{u}) (Y : D.LaunchAny P J c 1 O)
    (Q' : FieldView H K) (x' : GK H) (f : ResidueField U.D.D →+* ResidueField k)
    (t : GK H → GL (Rows (D.JAny × Fin n) O) (ResidueField k))
    (e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r) (ζ : K)
    (C : AlgebraicField K) : Prop
  | extend {A B : Type u} [Field A] [NumberField A] [Field B] [NumberField B]
      [Algebra H A] [Algebra A B] [Algebra K B]
      (V₂ : FieldView H A) (Z₂ : FieldView K B) (Q₂ : FieldView A B)
      (hr : RealBase A) (hd : Module.finrank A B = 2)
      (hq : ∀ y, Q'.emb (Z₂.emb y) = V₂.emb (Q₂.emb y))
      (hz : Z₂.subfield.fieldRange ⊓ C = ⊥)
      (g : ∀ (y : GK A) (φ : A →+* ℂ), RealLift φ y → V₂.emb y = x' →
        CohomologyAt A₀ Y Q₂ y f (fun u ↦ t (Q'.emb (Z₂.emb u))) (t x') e₀ (algebraMap K B ζ))

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end
