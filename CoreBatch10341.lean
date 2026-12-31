import CoreBatch10328
import CoreBatch10329
import CoreBatch10006
import CoreBatch10280
import CoreBatch00744
import CoreBatch00726
import CoreBatch10048
import CoreBatch10021


-- Positive.ProductsAtEveryMarking
section



/-! # The product towers for a single choice of the fixed ramification set -/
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


variable {Y₀ : Type u}
    {A₀ : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite} {hs : ContainsP S p}
    {N : Marking L p ρ C hS A₀} [DecidableEq N.J]
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (FixedPlace N)}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {v₀ : X.t} {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}
set_option maxHeartbeats 16500000

def AllAuxiliaries (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (B₀ : Primes.Ground L p ρ) (B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W)
    (c₀ : T₀.Part (primary X).GroupAt) (o : T₀.Part (Panel.ProductGroup W ι))
    (R₀ : Representatives A (FixedPlace N)) (θ : GK K →* D₀.Dˣ)
    (κ : ℤ_[p] →+* D₀.D) (hs : ContainsP S p) (z₀ : ℂ ≃+* F)
    (U₀ : Subgroup T₀.H) (w₀ : (primary X).Shape) (P₀ : Adeles.Level A Y₀) :=
  ∀ l : ℕ, 0 < l → ∀ m, ∀ hd : AtDepth N m l b₀,
    let h : S ⊆ expand S (N.run.y m) := Set.subset_union_left
    AtAuxiliary D₁ r B₀ B₁ c₀ o (inertiaMarks N m) (markedWeights (factorAt N θ) hd)
      (R₀.reindex (toFixed N h)) θ κ (expand_p hs h) z₀ U₀ w₀ P₀ (markSites N m)

omit [IsTopologicalRing F] in
theorem AllAuxiliaries.products (hb : PrimaryBase X c₀ o v₀)
    (hl : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hc : AllAuxiliaries D₁ r B₀ B₁ c₀ o R₀ θ κ hs z₀ U₀ (lower X hs₁) P₀) :
    ProductTransfers T₀ (primary X) R₀ P₀ κ θ z₀ hs B₀ S₀ τ₀ D₁ hj.character b₀ :=
  fun l a ha _ m hd ↦ cofinal (P₁:=markedWeights (factorAt N θ) hd)
    (R₀:=R₀.reindex (toFixed N (show S ⊆ expand S (N.run.y m) from Set.subset_union_left)))
    a hd hb hl (hc l ha m hd)

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.AdelicRealization
section




/-! # A single adelic realization before varying the marking depth -/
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


variable {Y₀ : Type u}
    {A₀ : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite} {hs : ContainsP S p}
    {N : Marking L p ρ C hS A₀} [DecidableEq N.J]
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (FixedPlace N)}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {v₀ : X.t} {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}
set_option maxHeartbeats 16500000

open DescentPrime Reduction
variable {K' : Type u} [Field K'] [Algebra K K'] {J : FieldView K K'}
    {D' : Definite J (Fintype.card ι)} {M₀ : SplitComponents ι D'}

inductive Realization (B₀ : Primes.Ground L p ρ) (N : Marking L p ρ C hS A₀)
    [DecidableEq N.J] (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) (hs : ContainsP S p)
    (z₀ : ℂ ≃+* F) (M₀ : SplitComponents ι D') (v₀ : X.t) : Prop
  | space {A Y₀ : Type u} (T₀ : CompactPoints A) [NonarchimedeanGroup T₀.H]
      [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
      [TopologicalSpace (primary X).GroupAt] [IsTopologicalGroup (primary X).GroupAt]
      {s₁ : X.t → ℕ} (hs₁ : ∀ v, 0 < s₁ v)
      (c₀ : T₀.Part (primary X).GroupAt) (o : T₀.Part (Panel.ProductGroup W ι))
      (R₀ : Representatives A (FixedPlace N)) (P₀ : Adeles.Level A Y₀)
      (U₀ : Subgroup T₀.H)
      (hl : T₀.At P₀ U₀)
      (hp : c₀.factorMap.Isolates U₀ (allFactors (lower X hs₁).K))
      (he : ∀ i j, SphericalBox c₀ U₀ (R₀.good i j))
      (hsph : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
      (hi : Continuous c₀.incl)
      (hf : ∀ g ∈ T₀.Γ, c₀.proj g v₀ = 1 → g = 1)
      (hn : NearPrimary c₀) (ho : OrdinaryGroup.EntryTopology o)
      (hm : M₀.LocalComponents S p c₀ U₀ (U₀ ⊓ c₀.proj.ker) z₀ R₀)
      (hb : BaseModels L T₀ R₀ U₀ κ hs z₀)
      (ha : AllAuxiliaries D₁ r B₀ B₁ c₀ o R₀ θ κ hs z₀ U₀ (lower X hs₁) P₀)

omit [IsTopologicalRing F] in
theorem Realization.forms [Nonempty ι]
    (hr : Realization B₀ N D₁ r B₁ κ θ hs z₀ M₀ v₀)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hb : ∃ d, (∀ v : X.t, Sites.degree (L.primes v).val ≤ d) ∧
      sizeBound p d (Fintype.card ι) ≤ b₀) :
    LocalDefiniteLevels N B₀ S₀ τ₀ D₁ κ θ M₀ z₀ hs := by
  cases hr with
  | space T₀ hs₁ c₀ o R₀ P₀ U₀ hl hx he hsph hi hf hn ho hm hbase ha =>
    haveI : Fintype (primary X).V := inferInstanceAs (Fintype X.t)
    haveI : Nonempty (primary X).ι := inferInstanceAs (Nonempty ι)
    have hpr : PrimaryBase X c₀ o v₀ := ⟨hp,hb,hf,hn,ho⟩
    have hbox := box_of_isolates hx
    exact .forms R₀ P₀ hj.character (old_prime X j) T₀ (primary X) hsph
      (W₀:=lower X hs₁) (c₀:=c₀) ⟨hl,⟨_,hbox⟩,he⟩ hbox hi hm hbase
      (ha.products hpr hsph)

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.AdelicRoster
section






/-! # The split local coordinates used at source, old and spherical places -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

structure Roster (L : Catalogue S T) (ι : Type u) [LinearOrder ι] [Fintype ι]
    (J : FieldView K K') where
  B : Bundle (Place K)
  D : B.Uniform
  chosen : ∀ t, B.Chart ι (L.primes t).val (panel (L.primes t).val)
  iw : ∀ t, (chosen t).Preserves (OrdinaryGroup.full (panel (L.primes t).val) ι 1)
  away : ∀ (z : Frobenius K), z.v ∉ S → Completions.SplitAt J z.v → B.Chart ι z.v (panel z.v)
  largest : ∀ z h g, (away z h g).Preserves ((panel z.v).hyp ι)

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

abbrev A := D.D.points
abbrev model := D.D.model
abbrev source : D.B.Family ι (above X) (UnitScalars.panels X) :=
  ⟨fun v ↦ D.chosen v⟩

abbrev previous : D.B.Family ι (old X) (oldFamily X) := ⟨fun v ↦ D.chosen v⟩

abbrev act : MulAction (primary X).GroupAt D.A := (D.source X).action D.D
abbrev actOld : MulAction (Panel.ProductGroup (oldFamily X) ι) D.A := (D.previous X).action D.D
abbrev c : @Part _ D.model (primary X).GroupAt _ (D.act X) := (D.source X).part D.D
abbrev o : @Part _ D.model (Panel.ProductGroup (oldFamily X) ι) _ (D.actOld X) :=
  (D.previous X).part D.D

abbrev t : TopologicalSpace (primary X).GroupAt := (D.source X).top

omit [Fintype T] in
theorem tg : letI := D.t X; IsTopologicalGroup (primary X).GroupAt := (D.source X).tg

def oneDepth (X : FullSpace L p b₀ ι O) (_ : X.t) := 1

omit [NumberField K] [Fintype T] in
theorem pos (v : X.t) : 0 < oneDepth X v := Nat.one_pos

abbrev initial := lower X (pos X)

end Roster

end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OriginalBlocks
section


/-! # Properties of the two blocks at the original support -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

attribute [local instance] act actOld

theorem origin : (D.c X).factorMap.Isolates D.B.base (allFactors (initial X).K) :=
  (D.source X).level (fun v ↦ OrdinaryGroup.full (UnitScalars.panels X v) ι 1) (fun v ↦ D.iw v)

theorem original_old :
    (D.o X).factorMap.Isolates D.B.base (Panel.iw (oldFamily X) ι) :=
  (D.previous X).full_iw (fun v ↦ D.iw v)

theorem separate : (D.c X).Apart (D.o X) :=
  (D.source X).apart D.D (D.previous X) (apart (X:=X))

theorem reverse : (D.o X).Apart (D.c X) :=
  (D.previous X).apart D.D (D.source X) (fun v w ↦ (apart w v).symm)

theorem primary_cont : letI := D.t X; Continuous (D.c X).incl := (D.source X).cont

theorem primary_applied : Continuous (D.c X).factorMap.applied := (D.source X).applied

theorem faithful (v : X.t) : ∀ g ∈ D.model.Γ, (D.c X).proj g v = 1 → g = 1 :=
  (D.source X).faithful D.D v

theorem near : letI : MulAction (Panel.ProductGroup (UnitScalars.panels X) ι) D.A := D.act X; OrdinaryGroup.EntryTopology (L:=UnitScalars.panels X) (ι:=ι) (D.c X) :=
  (D.source X).near D.D

theorem near_old : OrdinaryGroup.EntryTopology (D.o X) :=
  (D.previous X).near D.D

theorem exists_list : ∃ h : Translates D.A, Lists (allFactors (primary X).N) (primary X).s h :=
  letI : MulAction (UpperPoints.grid (frames X)).GroupAt D.A := D.act X
  UpperPoints.positive_exists (frames X) (c:=D.c X) (W:=initial X) (D.origin X) D.D.at_base

end Roster

end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OutsidePrimarySupport
section



/-! # All places of other residue characteristics on the same restricted product -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

attribute [local instance] act actOld

def awayIndex (K : Type u) [Field K] (p : ℕ) : offPrime K p ↪ Place K :=
  ⟨Subtype.val,Subtype.val_injective⟩

def ExactSupport (X : FullSpace L p b₀ ι O) :=
  (∀ v, Primes.below (above X v) = p) ∧ (∀ v, Primes.below (old X v) ≠ p)

omit [Fintype T] [NumberField K] in
theorem covered (hs : ContainsP S p) (hx : ExactSupport X) (v : Place K) :
    v ∈ Set.range (above X) ∨ v ∈ Set.range (awayIndex K p) := by
  by_cases h : Primes.below v = p
  · have hm : v ∈ S := hs _ (by by_contra ht; exact (Primes.below_ne.mpr ht) h)
    obtain ⟨i,hi⟩ := L.primes.surjective ⟨v,hm⟩
    have he : (L.primes i).val = v := congrArg Subtype.val hi
    rcases X.cover i with hi|hi
    · exact Or.inl ⟨⟨i,hi⟩,he⟩
    exact (hx.2 ⟨i,hi⟩ ((congrArg Primes.below he).trans h)).elim
  exact Or.inr ⟨⟨v,h⟩,rfl⟩

def awayProduct (hs : ContainsP S p) (hx : ExactSupport X) :
    ProductAway (T:=D.model) (D.B.base ⊓ (D.c X).proj.ker) (offPrime K p) :=
  D.D.away (above X) (D.source X).r (awayIndex K p)
    (fun i ⟨v,h⟩ ↦ i.prop ((congrArg Primes.below h.symm).trans (hx.1 v))) (covered X hs hx)

end Roster

end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.GoodCoordinates
section



/-! # All the split spherical operators and the single regular positive operator -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

attribute [local instance] act actOld

variable (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)

theorem exact_support {h : ℕ} (a : PositiveBG.LocalParameters L p b₀ h ι O)
    (E : Arithmetic.{u}) : ExactSupport (a.space E) :=
  ⟨fun i ↦ by
     by_contra ht
     exact Primes.below_ne.mp ht (is_over_prime (U:=L) (p:=p) i),
    fun i ↦ Primes.below_ne.mpr (is_over_old (U:=L) (p:=p) i)⟩

abbrev spherical (z : FixedPlace N) :=
  (D.away z.z z.hv (sp z)).standard (D.largest _ _ _)

def reps : Representatives D.A (FixedPlace N) :=
  ⟨(D.exists_list X).choose, fun z ↦ (D.spherical sp z).reps D.D⟩

theorem step : Lists (allFactors (primary X).N) (primary X).s (D.reps X sp).positive :=
  (D.exists_list X).choose_spec

theorem primary_away {v : Place K} (hv : v ∉ S) : Bundle.avoids (D.c X) v :=
  (D.source X).avoid D.D fun ⟨i,h⟩ ↦ hv (h ▸ (L.primes i).property)

theorem old_away {v : Place K} (hv : v ∉ S) : Bundle.avoids (D.o X) v :=
  (D.previous X).avoid D.D fun ⟨i,h⟩ ↦ hv (h ▸ (L.primes i).property)

theorem regular (z : FixedPlace N) (i : ℕ) :
    SphericalBox (D.c X) D.B.base ((D.reps X sp).good z i) :=
  (D.spherical sp z).regular (D.primary_away X z.hv) i

def site (z : FixedPlace N) : Isobaric.Chamber.SphericalSite D.model ι (Primes.norm z.z.v)
    ((D.reps X sp).good z) := (D.spherical sp z).site D.D (panelVal _) (size _)

theorem standard (z : FixedPlace N) :
    (D.site X sp z).standard D.B.base ∧ (D.c X).Apart (D.site X sp z).factor ∧
    Continuous (D.site X sp z).factor.factorMap.applied :=
  ⟨(D.spherical sp z).isolates D.D,(D.spherical sp z).off (D.primary_away X z.hv),
    D.B.atOne_applied _⟩

end Roster

end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.MarkedCoordinates
section


/-! # The auxiliary factors with any reciprocity-normalized choice of uniformizers -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

attribute [local instance] act actOld

variable (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)

variable {m : ℕ} (u : ∀ k : N.J, (panel (marked N m k)).Oˣ)

abbrev markedFamily (k : N.J) := withUnit (panel (marked N m k)) (u k)

abbrev fresh : D.B.Family ι (marked N m) (markedFamily u) :=
  ⟨fun k ↦ scaleChart (D.away _ (marked_outside m k) (sp (markedFixed N m k))) (u k)⟩

abbrev actNew : MulAction (Panel.ProductGroup (markedFamily u) ι) D.A := (D.fresh sp u).action D.D

abbrev q : @Part _ D.model (Panel.ProductGroup (markedFamily u) ι) _ (D.actNew sp u) :=
  (D.fresh sp u).part D.D

theorem new_level : letI := D.actNew sp u
    (D.q sp u).factorMap.Isolates D.B.base (Panel.hyperspecial (markedFamily u) ι) :=
  (D.fresh sp u).maximal (fun k ↦ D.largest (N.run.y m k) (marked_outside m k)
    (sp (markedFixed N m k)))

theorem near_new : letI := D.actNew sp u
    OrdinaryGroup.EntryTopology (D.q sp u) := (D.fresh sp u).near D.D

theorem faithful_new : letI := D.actNew sp u
    Nonempty N.J → ∀ g ∈ D.model.Γ, (D.q sp u).proj g = 1 → g = 1 :=
  (D.fresh sp u).faithful_all D.D

def promoted (m : ℕ) := toFixed N (show S ⊆ expand S (N.run.y m) from Set.subset_union_left)

theorem outside (z : GoodIndex ρ (expand S (N.run.y m))) (j : ℕ) :
    letI := D.actNew sp u
    OutsideThree (D.q sp u) (D.c X) (D.o X) D.B.base
      (((D.reps X sp).reindex (promoted (N:=N) m)).good z j) := by
  letI := D.actNew sp u
  let a := promoted (N:=N) m z
  exact (D.spherical sp a).outside ((D.fresh sp u).avoid D.D fun h ↦ z.outside (Or.inr h))
    (D.primary_away X a.hv) (D.old_away X a.hv) j

end Roster

end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.AllThreeBlocks
section


/-! # The product-level assertion for every auxiliary marking -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

attribute [local instance] act actOld

variable (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)

variable {m : ℕ} (u : ∀ k : N.J, (panel (marked N m k)).Oˣ)

theorem above_ne_marked (m : ℕ) (v : X.t) (k : N.J) : above X v ≠ marked N m k :=
  fun h ↦ marked_outside m k (h ▸ (L.primes v).prop)

theorem old_ne_marked (m : ℕ) (v : X.s) (k : N.J) : old X v ≠ marked N m k :=
  fun h ↦ marked_outside m k (h ▸ (L.primes v).prop)

theorem three :
    letI := D.actNew sp u
    ThreeParts (D.q sp u) (D.c X) (D.o X) (initial X)
      (Panel.hyperspecial (markedFamily u) ι) (Panel.iw (oldFamily X) ι) D.B.base
      ((D.reps X sp).reindex (promoted (N:=N) m)) D.D.primaryLevel := by
  letI := D.actNew sp u
  exact ⟨D.D.at_base,D.origin X,D.original_old X,D.new_level sp u,
    (D.fresh sp u).apart D.D (D.source X) (fun k v ↦ (above_ne_marked X m v k).symm),
    (D.fresh sp u).apart D.D (D.previous X) (fun k v ↦ (old_ne_marked X m v k).symm),
    (D.source X).apart D.D (D.fresh sp u) (above_ne_marked X m),
    (D.previous X).apart D.D (D.fresh sp u) (old_ne_marked X m),
    D.reverse X,D.separate X,D.outside X sp u⟩

def auxMaps (R₁ : ReciprocitySystem.{u}) {l : ℕ} {V : Type u} [CommRing V]
    (y : FixedPlace N → Vˣ) (hd : AtDepth N m l b₀) :
    Panel.ResidueMaps (inertiaMarks N m) (markedWeights y hd) (markedFamily u) :=
  letI : NumberField (inertiaMarks N m).K := inferInstanceAs (NumberField K)
  scaleMaps (R₁.finiteMaps (inertiaMarks N m) (markedWeights y hd) (fun _ ↦ rfl)) u

end Roster

end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SphericalAfterCut
section


/-! # The original spherical site persists after changing the level at three sets of primes -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

attribute [local instance] act actOld

variable (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)

variable {m : ℕ} (u : ∀ k : N.J, (panel (marked N m k)).Oˣ)

variable (H : Subgroup (primary X).GroupAt) (Y : Subgroup (Panel.ProductGroup (oldFamily X) ι))
    (Z₀ : Subgroup (Panel.ProductGroup (markedFamily u) ι))

def level : Subgroup D.model.H :=
  letI := D.actNew sp u
  ThreeParts.cut (D.q sp u) (D.c X) (D.o X) D.B.base H Y Z₀

theorem site_at_level (z : FixedPlace N) (hz : z.z.v ∉ Set.range (marked N m)) :
    (D.site X sp z).standard (D.level X sp u H Y Z₀) := by
  letI := D.actNew sp u
  have hf : (D.o X).Apart (D.site X sp z).factor :=
    (D.spherical sp z).off (D.old_away X z.hv)
  have he : (D.q sp u).Apart (D.site X sp z).factor :=
    (D.spherical sp z).off ((D.fresh sp u).avoid D.D hz)
  obtain ⟨ht,hc,_⟩ := D.standard X sp z
  exact ((((box_of_isolates (e:=(D.site X sp z).factor) ht).refineAway hc H).refineAway hf Y
    ).refineAway he Z₀).isolates

theorem site_at_good (z : GoodIndex ρ (expand S (N.run.y m))) :
    (D.site X sp (promoted (N:=N) m z)).standard (D.level X sp u H Y Z₀) :=
  D.site_at_level X sp u H Y Z₀ _ (fun h ↦ z.outside (Or.inr h))

end Roster

end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DefiniteRoster
section



/-! # The three sets of local coordinates on the same definite unitary quotient -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open Adeles

namespace Family
variable (D : Family E C A c ι)

open Primes.Marking.Ambient.Projection.LocalIndices

def chosen (t : T) : D.bundle.Chart ι (C.primes t).val (panel (C.primes t).val) :=
  let a := (D (C.primes t).val).atS (C.primes t).prop
  ⟨placeTopology _,a.e,a.fwd,a.bwd⟩

def good (z : Frobenius K) (hv : z.v ∉ S) (hs : SplitAt J z.v) :
    D.bundle.Chart ι z.v (panel z.v) :=
  let a := (D z.v).away hv hs z.frob.1
  ⟨placeTopology _,a.e,a.fwd,a.bwd⟩

def roster (hn : c ≠ 1) (h : D.classNumber) : Roster C ι J where
  B := D.bundle
  D := D.quotient hn (D.to_base h)
  chosen := D.chosen
  iw t := ((D (C.primes t).val).atS (C.primes t).prop).preserve
  away := D.good
  largest z hv hs := ((D z.v).away hv hs z.frob.1).preserve

theorem compatible_original (t : T) (g : subgroup c.toRingEquiv ι) :
    (D.chosen t).e (D.bundle.ev _ (D.diagonal g)) =
      GeneralLinearGroup.map (Split.evaluate E (A.split _ (C.primes t).prop) (C.above t)) g.val := by
  have he : Split.evaluate E (A.split _ (C.primes t).prop)
      (above C (C.primes t).val (C.primes t).prop) =
      Split.evaluate E (A.split _ (C.primes t).prop) (C.above t) := by
    congr 1
    exact agrees C t
  rw [← he]
  exact ((D (C.primes t).val).atS (C.primes t).prop).compatible g

theorem compatible_away (z : Frobenius K) (hv : z.v ∉ S) (hs : SplitAt J z.v)
    (g : subgroup c.toRingEquiv ι) :
    (D.good z hv hs).e (D.bundle.ev _ (D.diagonal g)) =
      GeneralLinearGroup.map (Split.evaluate E hs z.frob.1) g.val :=
  ((D z.v).away hv hs z.frob.1).compatible g

end Family

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.CanonicalDefiniteQuotient
section


/-! # The definite quotient for a fixed standard form, conditional only on finite class number -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open Primes.Marking.Ambient.Projection.LocalIndices

def involution (A : Admissible J S ℓ) : L ≃ₐ[K] L :=
  (Nonsplit.conjugation_exists A.degree).choose

omit [IsGalois K L] in
theorem nontrivial (A : Admissible J S ℓ) : involution A ≠ 1 :=
  (Nonsplit.conjugation_exists A.degree).choose_spec

def canonical (E : Arithmetic.{u}) (C : Catalogue S T) (A : Admissible J S ℓ)
    (ι : Type u) [Fintype ι] [LinearOrder ι] : Family E C A (involution A) ι :=
  factors (involution A) C E A ι (nontrivial A)

/-- Borel's class number theorem, specialized to the standard definite unitary group
over the indicated CM extension. Only the family defined above enters this premise. -/
def BorelTheorem (E : Arithmetic.{u}) : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] {J : FieldView K L} {S : Set (Place K)}
    {T : Type u} [Fintype T] {ℓ : ℕ} (C : Catalogue S T) (A : Admissible J S ℓ)
    (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι], (canonical E C A ι).classNumber

omit [IsGalois K L] in
theorem galois (A : Admissible J S ℓ) : IsGalois K L := by
  letI : Algebra.IsQuadraticExtension K L := ⟨A.degree⟩
  infer_instance

def standard (h : BorelTheorem E) (C : Catalogue S T) [Fintype T] (A : Admissible J S ℓ)
    (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] : Roster C ι J :=
  letI := galois A
  (canonical E C A ι).roster (nontrivial A) (h C A ι)

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.ChartOverSupport
section



/-! # The distinguished split coordinate at a place of the prescribed set -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

abbrev IntegralChart (v : S) :=
  {C : D.B.Chart ι v.val (panel v.val) // C.Preserves (OrdinaryGroup.full (panel v.val) ι 1)}

def chartAt (v : Place K) (hv : v ∈ S) : D.IntegralChart ⟨v,hv⟩ :=
  Equiv.piCongrLeft D.IntegralChart L.primes (fun t ↦ ⟨D.chosen t,D.iw t⟩) ⟨v,hv⟩

omit [Fintype T] in
theorem chartAt_eq (t : T) :
    (D.chartAt (L.primes t).val (L.primes t).prop).val = D.chosen t := by
  unfold chartAt
  rw [Equiv.piCongrLeft_apply_apply]

end Roster

end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end
