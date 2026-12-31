import CoreBatch00732
import BUFM.Stabilization
import CoreBatch00734
import CoreBatch00200
import CoreBatch00726
import CoreBatch00733
import CoreBatch00204


-- Positive.CMAdic
section



/-! # Continuity of a polarized lift seen on an open subgroup -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking Primes.Catalogue Primes.Catalogue.FullSpace Ordinary
variable {ι F O R T Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z] 
    [Field F] [Field R] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {p b : ℕ} [Fact p.Prime]

open Patch Flags
variable {r : cmGroup ρ →* GL ι O} {B : GL ι O}
    {s : GK F →* Point (Pairing.entire d) χ}

theorem locally_from_open {A D : Type*} [Group A] [Group D] [TopologicalSpace A]
    [IsTopologicalGroup A] {J : Subgroup A} (hj : IsOpen (J : Set A))
    (w : A →* D) (hw : IsLocallyConstant (fun x : J ↦ w x.val)) :
    IsLocallyConstant w := by
  apply Marked.lc_of_open
  apply w.ker.isOpen_of_mem_nhds (g := 1)
  have h := hj.isOpenMap_subtype_val _ (hw.isOpen_fiber 1)
  apply Filter.mem_of_superset (h.mem_nhds (show (1 : A) ∈ _ from ⟨1,map_one w,rfl⟩))
  rintro g ⟨x,hx,rfl⟩
  exact hx

theorem CMExtension.adic (a : CMExtension U ρ r B s) (h : Primes.Ground U p ρ)
    (hr : Ordinary.adic r) : AdicPoints s := by
  haveI := top_group (K := F)
  have ho : IsOpen (cmGroup ρ : Set (GK F)) :=
    (h.lc.comp (d.δ ∘ Point.tag)).isOpen_fiber 1
  intro n
  apply locally_from_open ho
  have hl := (h.lc.comp_continuous (continuous_subtype_val (p := fun x ↦ x ∈ cmGroup ρ)))
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hl x,
    (IsLocallyConstant.iff_eventually_eq _).mp (hr n) x] with y hy hg
  apply Point.ext
  · change (s y.val).tag = (s x.val).tag
    rw [a.tags,a.tags]
    exact congrArg Point.tag hy
  change GeneralLinearGroup.map (πn (maximalIdeal O) n) (s y.val).mat =
    GeneralLinearGroup.map _ (s x.val).mat
  rw [a.pos,a.pos]
  exact hg

end BUFM.PositiveBG

end
end


-- Positive.CMReduction
section


/-! # Descent of the actual residual matrix and polarization identities -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking Primes.Catalogue Primes.Catalogue.FullSpace Ordinary
variable {ι F O R T Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z] 
    [Field F] [Field R] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {p b : ℕ} [Fact p.Prime]

open Patch Flags
variable {r : cmGroup ρ →* GL ι O} {B : GL ι O}
    {s : GK F →* Point (Pairing.entire d) χ}

structure CMReduction (U : Catalogue S T) (ρ : GK F →* Point d ν)
    (f : R →+* ResidueField O) (r : cmGroup ρ →* GL ι O) (B : GL ι O) : Prop where
  mat : ∀ x : cmGroup ρ, (residue O).mapMatrix (r x).val = f.mapMatrix (ρ x.val).mat.val
  form : (residue O).mapMatrix B.val = f.mapMatrix (ρ (arch U)).mat.val

theorem CMExtension.reduces (a : CMExtension U ρ r B s) (b : CMReduction U ρ f r B)
    (h : Primes.Ground U p ρ) (g : GK F) :
    (residue O).mapMatrix (s g).mat.val = f.mapMatrix (ρ g).mat.val := by
  have hc : (d.δ.comp (tag ρ)) (arch U) = -1 := h.real _
  rcases parity_cases hc g with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · rw [a.pos,b.mat]
  have he : (Pairing.entire d).δ (s y.val).tag = 1 := by rw [a.tags]; exact y.property
  rw [map_mul,map_mul,Point.positive (s _) _ he,Point.positive (ρ _) _ y.property,
    a.pos,a.neg,Units.val_mul,Units.val_mul,map_mul,map_mul,b.mat,b.form]

def CMUnramified (S : Set (Place F)) (r : cmGroup ρ →* GL ι O) : Prop :=
  ∀ v ∉ S, ∀ l, Above l v → ∀ g : cmGroup ρ, InertiaAt l g.val → r g = 1

omit [IsLocalRing O] in
theorem CMExtension.unramified (a : CMExtension U ρ r B s) (h : Primes.Ground U p ρ)
    (hr : CMUnramified S r) : ∀ v ∉ S, Primes.Unramified s v := by
  intro v hv l hl x hx
  have hu := h.unramified v hv l hl x hx
  have ht : tag ρ x = 1 := by change (ρ x).tag = 1; rw [hu,Point.tag_one]
  let g : cmGroup ρ := ⟨x,show d.δ (tag ρ x) = 1 by rw [ht,map_one]⟩
  exact Point.ext ((a.tags x).trans ht) ((a.pos g).trans (hr v hv l hl g hx))

end BUFM.PositiveBG

end
end


-- Positive.CMExactLift
section


/-! # The global exact lift from a compatible symmetric lattice over the CM field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking Primes.Catalogue Primes.Catalogue.FullSpace Ordinary
variable {ι F O R T Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z] 
    [Field F] [Field R] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {p b : ℕ} [Fact p.Prime]

open Patch Flags
variable {r : cmGroup ρ →* GL ι O} {B : GL ι O}
    {s : GK F →* Point (Pairing.entire d) χ}

structure IntegralCM (U : Catalogue S T) (ρ : GK F →* Point d ν)
    (χ : Z →* Oˣ) (f : R →+* ResidueField O) (r : cmGroup ρ →* GL ι O) (B : GL ι O) :
    Prop where
  polarization : CMCompatible U ρ χ r B
  reduction : CMReduction U ρ f r B
  adic : Ordinary.adic r
  unram : CMUnramified S r

theorem IntegralCM.extend (a : IntegralCM U ρ χ f r B) (h : Primes.Ground U p ρ) :
    ∃ s : GK F →* Point (Pairing.entire d) χ,
      ∃ _ : ExactLift ρ S s f, CMExtension U ρ r B s := by
  obtain ⟨s,hs⟩ := a.polarization.extend (h.real _)
  exact ⟨s,⟨hs.adic h a.adic,hs.unramified h a.unram,hs.tags,fun g i j ↦
    congrArg (fun M ↦ M i j) (hs.reduces a.reduction h g)⟩,hs⟩

def positivePlaces (h : Primes.Ground U p ρ) (i : T) : U.oldGroup i →* cmGroup ρ :=
  (decomp (U.w i)).subtype.codRestrict (cmGroup ρ) (fun x ↦
    show d.δ (ρ x.val).tag = 1 by rw [h.old i,Point.tag_one,map_one])

def atPositive (h : Primes.Ground U p ρ) (r : cmGroup ρ →* GL ι O) : Reps U ι O :=
  fun i ↦ r.comp (positivePlaces h i)

theorem CMExtension.at_places (a : CMExtension U ρ r B s) (h : Primes.Ground U p ρ)
    (L : ExactLift ρ S s f) : initialLocal h L = atPositive h r := by
  funext i
  exact MonoidHom.ext fun x ↦ a.pos (positivePlaces h i x)

end BUFM.PositiveBG

end
end


-- Positive.CMFlags
section



/-! # Verifying the local flags on the positive subgroup only -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking Primes.Catalogue Primes.Catalogue.FullSpace Ordinary
variable {ι F O R T Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z] 
    [Field F] [Field R] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {p b : ℕ} [Fact p.Prime]

open Patch Flags
variable {r : cmGroup ρ →* GL ι O} {B : GL ι O}
    {s : GK F →* Point (Pairing.entire d) χ}

variable (H : Primes.Ground U p ρ) {X : FullSpace U p b ι O} {Z₀ : X.Frames O}

structure CMFlags (H : Primes.Ground U p ρ) (X : FullSpace U p b ι O)
    (r : cmGroup ρ →* GL ι O) (Z₀ : X.Frames O) : Prop where
  atP : ∀ i : X.t, Nonempty (InitialInertia (X.ord i) (X.idx i)
    (transport (Z₀ i)⁻¹ (atPositive H r i)))
  order : ∀ i : X.t, ∃ a, (X.ord i).q ∣ p^a

theorem CMFlags.transfer (h : CMFlags H X r Z₀) (a : CMExtension U ρ r B s)
    (L : ExactLift ρ S s f) : InitialFlags X (initialLocal H L) Z₀ := by
  rw [a.at_places H L]
  exact ⟨h.atP,h.order⟩

end BUFM.PositiveBG

end
end


-- Positive.InitialField
section



/-! # A pre-base-change realization for the specified polarized lift -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking Primes.Catalogue Primes.Catalogue.FullSpace Ordinary
variable {ι F O R T Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z] 
    [Field F] [Field R] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {p b : ℕ} [Fact p.Prime]
    (G : Primes.Ground U p ρ) (L : ExactLift ρ S t f)

def matrixOrder (J : Type u) [Fintype J] [dec : DecidableEq J] : LinearOrder J :=
  let ord := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  { ord with
    toDecidableEq := dec
    compare := fun a b ↦ @compareOfLessAndEq J a b ord.toLT (ord.toDecidableLT a b) dec
    compare_eq_compareOfLessAndEq := by intros; rfl }

variable [NumberField F] [IsDomain O] [IsDiscreteValuationRing O]
    [Fintype (Cells (fun _ _ : ι ↦ True))] {e₁ : Symmetry (fun _ _ : ι ↦ True) Z}
    {s₁ : GK F →* Point e₁ χ}

/-- A field giving the auxiliary Steinberg parameter and its relation
to the final positive subgroup. The arithmetic choices include disjointness
and a congruence level. Density and a determinant are consequences. -/
def InitialField (U : Catalogue S T) (p : ℕ) [Fact p.Prime] (ρ : GK F →* Point d ν)
    (s₁ : GK F →* Point e₁ χ) (r : Reps U ι O) : Prop :=
  letI := matrixOrder ι
  ∃ (K M : Type u) (_ : Field K) (_ : Field M) (_ : NumberField K) (_ : NumberField M)
    (_ : Algebra F K) (_ : Algebra M K) (V : FieldView F K) (Y : FieldView M K)
    (s : GK M →* GL ι O) (C : Reservation p s),
    SteinbergModel p s ∧ Restriction V Y ρ C U s₁ r

variable [Nonempty ι] {r : Reps U ι O}

theorem InitialField.apply (h : InitialField U p ρ s₁ r) (E : Arithmetic.{u})
    (H : Primes.Ground U p ρ) (hL : ExactLift ρ S s₁ f) :
    MinorBound p U s₁ r ∧ Dense {x : (paired p (tag ρ)).ker |
      Discriminant.value (s₁ x.val).mat.val ≠ 0} := by
  letI := matrixOrder ι
  obtain ⟨K,M,_,_,_,_,_,_,V,Y,s,C,a,l⟩ := h
  exact l.transfer a E H hL

end BUFM.PositiveBG

end
end


-- Positive.InitialControl
section



/-! # The stable cyclotomic and matrix bounds at the initial point -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking Primes.Catalogue Primes.Catalogue.FullSpace Ordinary
variable {ι F O R T Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z] 
    [Field F] [Field R] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {p b : ℕ} [Fact p.Prime]
    (G : Primes.Ground U p ρ) (L : ExactLift ρ S t f)
variable [NumberField F] [IsDomain O] [IsDiscreteValuationRing O]
    [Fintype (Cells (fun _ _ : ι ↦ True))] {e₁ : Symmetry (fun _ _ : ι ↦ True) Z}
    {s₁ : GK F →* Point e₁ χ}


def InitialControl (U : Catalogue S T) (p b : ℕ) [Fact p.Prime] (ρ : GK F →* Point d ν)
    (s₁ : GK F →* Point e₁ χ) (r : Reps U ι O) : Prop :=
  letI := matrixOrder ι
  ∃ (K M : Type u) (_ : Field K) (_ : Field M) (_ : NumberField K) (_ : NumberField M)
    (_ : Algebra F K) (_ : Algebra M K) (V : FieldView F K) (Y : FieldView M K)
    (s : GK M →* GL ι O) (C : Reservation p s),
    SteinbergModel p s ∧ CharacterBounds M p b ∧ Restriction V Y ρ C U s₁ r

variable {r : Reps U ι O}
omit [IsLocalRing O] in
theorem InitialControl.unpack (h : InitialControl U p b ρ s₁ r) :
    InitialField U p ρ s₁ r ∧ CyclotomicWitness ρ p b ∧
      (p ≠ 2 → ∃ g, cyclotomic F p g = -1 ∧ d.δ (tag ρ g) = 1) := by
  letI := matrixOrder ι
  obtain ⟨K,M,k,m,k',m',v,y,V,Y,s,C,a,hc,l⟩ := h
  exact ⟨⟨K,M,k,m,k',m',v,y,V,Y,s,C,a,l⟩,l.characters hc⟩

end BUFM.PositiveBG

end
end


-- Positive.InitialSystem
section


/-! # Construction of the initial point from the global and local parameters -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Catalogue Primes.Catalogue.FullSpace
open Primes.Marking Reduction.PairedModel GeneralBUFM.Node
variable {ι ω T K Z : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] 
    [Group Z] {P : ι → ι → Prop}
    [Fintype (Cells (parts (O := ω) P))]
    {p b : ℕ} [Fact p.Prime] {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    {d : Symmetry (parts (O := ω) P) Z} {ν : Z →* (ResidueField D)ˣ}
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O]
    {X : FullSpace U p b (Rows ι ω) O}

open SectionTen Flags Ordinary
variable [Fintype T] [IsLocalRing O] {χ : Z →* Oˣ}
    {f : ResidueField D →+* ResidueField O} 


variable [Subsingleton ω] [Nonempty ι] [Finite (ResidueField O)]

open Topology
variable [NumberField K] [Finite Z] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O]
    [Fintype (Cells (fun _ _ : Rows ι ω ↦ True))]
    {A : Set ℕ} {C : ClassicalPrimes K p} {hS : S.Finite} {π : O}

variable [CharP (ResidueField O) p]
    {t : GK K →* Point (Pairing.entire d) χ}
    (E : Arithmetic.{u}) (H : Primes.Ground U p ρ)

structure InitialSystem (H : Primes.Ground U p ρ) (X : FullSpace U p b (Rows ι ω) O)
    (χ : Z →* Oˣ) (f : ResidueField D →+* ResidueField O) where
  S₀ : X.Directions
  t : GK K →* Point (Pairing.entire d) χ
  lift : ExactLift ρ S t f
  field : InitialField U p ρ t (initialLocal H lift)
  B : X.Frames O
  flags : InitialFlags X (initialLocal H lift) B

variable (I : InitialSystem H X χ f)

def InitialSystem.seed (E : Arithmetic.{u}) (I : InitialSystem H X χ f) :
    OrdinarySeed ρ X χ f where
  S₀ := I.S₀
  s := I.t
  r := initialLocal H I.lift
  B := I.B
  regular := (I.field.apply E H I.lift).2
  lift := I.lift
  places := fun _ _ ↦ rfl
  minor := (I.field.apply E H I.lift).1
  special := (I.flags.regular H I.lift I.S₀).1
  weights := (I.flags.regular H I.lift I.S₀).2

end BUFM.PositiveBG

end
end


-- Positive.PositiveField
section



/-! # Identification of the positive subgroup with an absolute CM Galois group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking Primes.Catalogue Primes.Catalogue.FullSpace Ordinary
variable {ι F O R T Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z] 
    [Field F] [Field R] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {p b : ℕ} [Fact p.Prime]

open Patch Flags
variable {r : cmGroup ρ →* GL ι O} {B : GL ι O}
    {s : GK F →* Point (Pairing.entire d) χ}

variable {K M : Type u} [Field K] [Field M] [NumberField F] [NumberField K] [NumberField M]
    [Algebra F K] [Algebra M K] {V : FieldView F K} {Y : FieldView M K}
    {W : GK M →* GL ι O}

def PositiveField (V : FieldView F K) (ρ : GK F →* Point d ν) :=
  ∀ g, d.δ (tag ρ g) = 1 ↔ g ∈ V.emb.range

namespace PositiveField
variable (h : PositiveField V ρ)

def atCM (h : PositiveField V ρ) : GK K ≃* cmGroup ρ :=
  let q := V.emb.codRestrict (cmGroup ρ) (fun x ↦ (h _).mpr ⟨x,rfl⟩)
  MulEquiv.ofBijective q
    ⟨fun _ _ he ↦ V.injective (congrArg Subtype.val he),by
      rintro ⟨z,hz⟩
      obtain ⟨y,hy⟩ := (h z).mp hz
      exact ⟨y,Subtype.ext hy⟩⟩

omit [NumberField F] [NumberField K] in
theorem value (x : GK K) : (h.atCM x).val = V.emb x := rfl

omit [NumberField F] [NumberField K] in
theorem inverse (x : cmGroup ρ) : V.emb (h.atCM.symm x) = x.val :=
  congrArg Subtype.val (h.atCM.apply_symm_apply x)

theorem continuous : Continuous h.atCM.symm := by
  apply V.open_embedding.isEmbedding.continuous_iff.mpr
  rw [show V.emb ∘ h.atCM.symm = Subtype.val from funext h.inverse]
  exact continuous_subtype_val

def restrict (h : PositiveField V ρ) (Y : FieldView M K) (W : GK M →* GL ι O) :
    cmGroup ρ →* GL ι O := (W.comp Y.emb).comp h.atCM.symm.toMonoidHom

omit [NumberField F] [NumberField K] [NumberField M] [IsLocalRing O] [IsNoetherianRing O] in
theorem restrict_apply (x : GK K) : h.restrict Y W (h.atCM x) = W (Y.emb x) := by
  change W (Y.emb (h.atCM.symm (h.atCM x))) = _
  rw [MulEquiv.symm_apply_apply]

omit [NumberField M] [IsNoetherianRing O] in
theorem restrict_cont (hw : Ordinary.adic W) : Ordinary.adic (h.restrict Y W) :=
  fun n ↦ (hw n).comp_continuous (Y.continuous.comp h.continuous)

end PositiveField
end BUFM.PositiveBG

end
end


-- Positive.FieldLevel
section






/-! # Data at the final field before any flag or prime selection -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Catalogue Primes.Catalogue.FullSpace
open Primes.Marking Reduction.PairedModel GeneralBUFM.Node
variable {ι ω T K Z : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] 
    [Group Z] {P : ι → ι → Prop}
    [Fintype (Cells (parts (O := ω) P))]
    {p b : ℕ} [Fact p.Prime] {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    {d : Symmetry (parts (O := ω) P) Z} {ν : Z →* (ResidueField D)ˣ}
    {ρ : GK K →* Point d ν}
open SectionTen Flags Ordinary
variable [Fintype T] [NumberField K] [Finite Z] 
    [Fintype (Cells (fun _ _ : Rows ι ω ↦ True))]

variable [Finite (ResidueField D)]
    {H : Primes.Ground U p ρ}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000

structure FieldLevel (H : Primes.Ground U p ρ) where
  O : Curves.Valuation.{u} p
  [zero : CharZero O.D]
  f : ResidueField D →+* ResidueField O.D
  large : 2 * Fintype.card (Rows ι ω) + 1 < Nat.card (ResidueField O.D)
  b : ℕ
  X : FullSpace U p b (Rows ι ω) O.D
  positions : Positioned X
  degrees : DegreeArrangement X
  S₀ : X.Directions
  t : GK K →* Point (Pairing.entire d) (tameCharacter f ν)
  lift : ExactLift ρ S t f
  before : InitialControl U p b ρ t (initialLocal H lift)
  B : X.Frames O.D
  flags : InitialFlags X (initialLocal H lift) B

attribute [instance] FieldLevel.zero

namespace FieldLevel
variable (a : FieldLevel H)

def system : InitialSystem H a.X (tameCharacter a.f ν) a.f :=
  ⟨a.S₀,a.t,a.lift,a.before.unpack.1,a.B,a.flags⟩

omit [Finite Z] in
theorem ready (L : ResidualLattice U p ρ) :
    ReadySpace ρ a.X (tameCharacter a.f ν) a.f := by
  obtain ⟨_,hb,ho⟩ := a.before.unpack
  refine ⟨a.positions,hb,ho,fun h z ↦ ?_,tameCharacter.trivial _ _ H.odd,
    tameCharacter.scalar _ _,a.large,a.degrees.degrees,a.degrees.repeated⟩
  obtain ⟨w⟩ := L.middle.mpr h
  exact tameCharacter.trivial _ _ (L.sides.char (mid w) rfl z)

end FieldLevel
end BUFM.PositiveBG

end
end


-- Positive.CMReservation
section


/-! # Restriction from the auxiliary Steinberg field to the selected CM field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Marking Primes.Catalogue Primes.Catalogue.FullSpace Ordinary
variable {ι F O R T Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z] 
    [Field F] [Field R] [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {P Q : ι → ι → Prop} {d : Symmetry P Z} {e : Symmetry Q Z}
    {S : Set (Place F)} {U : Catalogue S T}
    {ν : Z →* Rˣ} {ρ : GK F →* Point d ν}
    {χ : Z →* Oˣ} {t : GK F →* Point e χ} {f : R →+* ResidueField O}
    {p b : ℕ} [Fact p.Prime]

open Patch Flags
variable {r : cmGroup ρ →* GL ι O} {B : GL ι O}
    {s : GK F →* Point (Pairing.entire d) χ}

variable {K M : Type u} [Field K] [Field M] [NumberField F] [NumberField K] [NumberField M]
    [Algebra F K] [Algebra M K] {V : FieldView F K} {Y : FieldView M K}
    {W : GK M →* GL ι O}

variable (h : PositiveField V ρ) [IsDomain O] [IsDiscreteValuationRing O]
    [Fintype (Cells (fun _ _ : ι ↦ True))]
    (H : Primes.Ground U p ρ) {X : FullSpace U p b ι O}

def ReservedOver (W : GK M →* GL ι O) (Y : FieldView M K)
    (h : PositiveField V ρ) (H : Primes.Ground U p ρ) (b : ℕ) :=
  letI := matrixOrder ι
  SteinbergModel p W ∧ CharacterBounds M p b ∧
    ∃ C : Reservation p W, Y.subfield.fieldRange ⊓ C.avoid = ⊥ ∧
      ∀ (i : T) (x : U.oldGroup i) j k,
        ((atPositive H (h.restrict Y W) i x).val - 1) j k ∈ maximalIdeal O ^ C.n

omit [NumberField M] [IsNoetherianRing O] in
theorem ReservedOver.adic (hw : ReservedOver W Y h H b) : Ordinary.adic (h.restrict Y W) := by
  apply h.restrict_cont
  letI := matrixOrder ι
  intro n
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (hw.1.reductions n) x] with y hy
  exact Units.ext hy

omit [NumberField F] in
theorem ReservedOver.initial (hw : ReservedOver W Y h H b)
    (a : CMExtension U ρ (h.restrict Y W) B s) (L : ExactLift ρ S s f) :
    InitialControl U p b ρ s (initialLocal H L) := by
  letI := matrixOrder ι
  rw [a.at_places H L]
  obtain ⟨w,hc,C,hd,ht⟩ := hw
  refine ⟨K,M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,V,Y,W,C,w,hc,hd,h,fun y ↦ ?_,ht⟩
  exact (a.pos (h.atCM y)).trans (h.restrict_apply y)

end BUFM.PositiveBG

end
end


-- Positive.FieldUnits
section


/-! # Unit-valued weights and the unmarked deformation datum -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Catalogue Primes.Catalogue.FullSpace
open Primes.Marking Reduction.PairedModel GeneralBUFM.Node
variable {ι ω T K Z : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] 
    [Group Z] {P : ι → ι → Prop}
    [Fintype (Cells (parts (O := ω) P))]
    {p b : ℕ} [Fact p.Prime] {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    {d : Symmetry (parts (O := ω) P) Z} {ν : Z →* (ResidueField D)ˣ}
    {ρ : GK K →* Point d ν}
open SectionTen Flags Ordinary
variable [Fintype T] [NumberField K] [Finite Z] 
    [Fintype (Cells (fun _ _ : Rows ι ω ↦ True))]

variable [Finite (ResidueField D)]
    {H : Primes.Ground U p ρ}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000

namespace FieldLevel
variable (a : FieldLevel H)

def wt (i : a.X.WeightIndex) := prescribed a.S₀ (initialLocal H a.lift) a.B i

omit [IsNoetherianRing D] [Fintype (Cells (parts (O := ω) P))]
  [Finite Z] [NumberField K] in
theorem wt_unit (i : a.X.WeightIndex) : IsUnit (a.wt i) := by
  have h := (a.flags.regular H a.lift a.S₀).1.small a.S₀ i
  change a.wt i - 1 ∈ maximalIdeal a.O.D at h
  rw [← residue_eq_zero_iff,map_sub,map_one,sub_eq_zero] at h
  exact (residue_ne_zero_iff_isUnit _).mp (h.trans_ne one_ne_zero)

def θ (i : a.X.WeightIndex) : a.O.Dˣ := (a.wt_unit i).unit

omit [Fact p.Prime] [NumberField K] in
theorem finite (U : Catalogue S T) : S.Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv T U.primes)

variable [Nonempty ι]

def data (E : Arithmetic.{u}) (L : ResidualLattice U p ρ) (h : ContainsP S p) :
    OrdinaryData U p ρ where
  ring := a.O
  exponent := a.b
  X := a.X
  χ := tameCharacter a.f ν
  f := a.f
  ready := a.ready L
  finite := finite U
  contains := h
  initial := a.system.seed H E

end FieldLevel
end BUFM.PositiveBG

end
end


-- Positive.CMChoice
section




/-! # The arithmetic choice expressed in terms of CM representations -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Polar Primes.Catalogue Primes.Catalogue.FullSpace
open Primes.Marking Reduction.PairedModel GeneralBUFM.Node
variable {ι ω T K Z : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] 
    [Group Z] {P : ι → ι → Prop}
    [Fintype (Cells (parts (O := ω) P))]
    {p b : ℕ} [Fact p.Prime] {D : Type u} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    {d : Symmetry (parts (O := ω) P) Z} {ν : Z →* (ResidueField D)ˣ}
    {ρ : GK K →* Point d ν}
open SectionTen Flags Ordinary
variable [Fintype T] [NumberField K] [Finite Z] 
    [Fintype (Cells (fun _ _ : Rows ι ω ↦ True))]

variable [Finite (ResidueField D)]
    {H : Primes.Ground U p ρ}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000

variable {E M : Type u} [Field E] [NumberField E] [Algebra K E] {V : FieldView K E}
    [Field M] [NumberField M] [Algebra M E] {Y : FieldView M E} {h : PositiveField V ρ}

/-- M is the field where the auxiliary Steinberg parameter was obtained.
E is the final CM field. The compatibility is required on E and for the
actual integral reduction. -/
structure CMChoice (H : Primes.Ground U p ρ) (h : PositiveField V ρ)
    (Y : FieldView M E) where
  O : Curves.Valuation.{u} p
  [zero : CharZero O.D]
  f : ResidueField D →+* ResidueField O.D
  large : 2 * Fintype.card (Rows ι ω) + 1 < Nat.card (ResidueField O.D)
  b : ℕ
  X : FullSpace U p b (Rows ι ω) O.D
  positions : Positioned X
  degrees : DegreeArrangement X
  S₀ : X.Directions
  W : GK M →* GL (Rows ι ω) O.D
  J : GL (Rows ι ω) O.D
  before : ReservedOver W Y h H b
  pairing : CMCompatible U ρ (tameCharacter f ν) (h.restrict Y W) J
  exact : CMReduction U ρ f (h.restrict Y W) J
  good : CMUnramified S (h.restrict Y W)
  B : X.Frames O.D
  flags : CMFlags H X (h.restrict Y W) B

attribute [instance] CMChoice.zero

namespace CMChoice
variable (a : CMChoice H h Y)
abbrev onCM := h.restrict Y a.W

omit [NumberField M] [Finite Z] [IsNoetherianRing D] [Fintype (Cells (parts (O := ω) P))] in
theorem lattice : IntegralCM U ρ (tameCharacter a.f ν) a.f a.onCM a.J :=
  ⟨a.pairing,a.exact,a.before.adic h H,a.good⟩

end CMChoice
end BUFM.PositiveBG

end
end


-- Positive.LaunchPositive
section



/-! # The CM sign on the original lattice -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}
    {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] {V' : FieldView A K}
    (B : CMStep D.j (D.conjugate c) W V' X)

omit [NumberField M] [NumberField K] [Algebra M K] in
theorem positive_field : PositiveField V' (result Y B) := by
  intro g
  have hs := Whole.sign_of Y.dual Y.factor B.source g
  change (Whole.fineShape Y.dual η O).δ (Whole.reduced Y.dual Y.factor B.source g).tag = 1 ↔ _
  rw [hs]
  change (B.sign g).val = 1 ↔ _
  rw [← FieldView.quadratic_kernel (V' := V') B.degree,MonoidHom.mem_ker]
  exact ⟨fun e ↦ Units.ext e,fun e ↦ congrArg Units.val e⟩

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.OrdinaryAtSites
section



/-! # Integral adapted bases at all primes dividing the coefficient characteristic -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Ordinary TameGeometry
variable {ι R T K : Type u} [Field K] {S : Set (Place K)} {U : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b h q : ℕ} [Fact p.Prime] {ζ : R}

open OrderedFlag PairedModel
open scoped Classical
variable {ω : Type u} [Fintype ω] [DecidableEq ω] [NumberField K]
    {V : Curves.Valuation.{u} p} (a : LocalParameters U p b h (Rows ι ω) V.D)
    (E : Arithmetic.{u}) (r : Reps U (Rows ι ω) V.D)

def LocalParameters.ordinary :=
  ∀ i : overPrime U p, OrdinaryLines (a.prime i).A (r i) (a.idx i)

theorem LocalParameters.bases (w : a.ordinary r) :
    ∃ B : (a.space E).Frames V.D,
      (∀ i : (a.space E).t, Nonempty (InitialInertia ((a.space E).ord i) ((a.space E).idx i)
        (transport (B i)⁻¹ (r i)))) ∧
      ∀ i : (a.space E).t, ∃ c, ((a.space E).ord i).q ∣ p^c := by
  choose B hb using fun i ↦ (w i).initial (E.fields.iwasawa p Fact.out)
  exact ⟨B,hb,fun i ↦ (a.prime i).tor⟩

end BUFM.PositiveBG

end
end


-- Positive.GeometricFrame
section



/-! # Keeping the actual inertial characters when choosing an integral adapted frame -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {κ : ℤ_[p] →+* D.D} {r : decomp w →* GL ι D.D} {o : Index ι}

/-- The shifts are retained on the arithmetic inertia group.
The auxiliary coordinates used to prove regularity do not determine
the order by themselves. -/
structure Frame (A : AtP p (decomp w)) (κ : ℤ_[p] →+* D.D)
    (r : decomp w →* GL ι D.D) (o : Index ι) where
  S : GL ι D.D
  initial : Nonempty (InitialInertia A o (transport S⁻¹ r))
  c : inertia w → D.Dˣ
  shift : Shift κ w c
  read : ∀ z j, (transport S⁻¹ r (incl w z)).val j j =
    (c z * inverseWeight κ w z ^ (o j).val).val

theorem Ordered.frame (hr : Ordered κ r o) (R : FieldView L K)
    (hf : SinglePrime.FullInertia L p) (hk : Function.Injective κ)
    (hv : (p : OK K) ∈ v.val) (hw : Above w v)
    (a : Abelian w p) (m : Presentation v w p)
    (h : ∀ x ∈ decomp w, toZModPow 2 (cyclotomic K p x) = 1)
    (H : IwasawaGL.{u} p) :
    Nonempty (Frame m.model κ r o) := by
  obtain ⟨u,hu,hn⟩ := a.weight κ h
  obtain ⟨z,hz⟩ := unbounded R hf hk hv hw
  let e : Coordinates m.model D.D :=
    ⟨_,_,_,incl w,m.maps,a.art,u,z,by rw [hu]; exact hz⟩
  have he (x : inertia w) : e.weight x = inverseWeight κ w x := hu x
  obtain ⟨B,c,hc,hB,hg⟩ := hr
  have ht : Correction e c := by
    rcases hc with ⟨k,hk⟩|⟨hp,ht,k,hk⟩
    · exact .power k (fun x ↦ (hk x).trans (by rw [he]))
    exact .half k hp hn ht (fun x ↦ (hk x).trans (by rw [he]))
  obtain ⟨ξ,hξ⟩ := ht.factor
  obtain ⟨S,hS,hd⟩ := integral (V := D) H hB
  have h₀ (t : inertia w) (j : ι) : (transport S⁻¹ r (incl w t)).val j j =
      (c t * inverseWeight κ w t ^ (o j).val).val := by
    apply IsFractionRing.injective D.D (FractionRing D.D)
    exact (hd _ _).trans (hg t j)
  refine ⟨S,⟨⟨e.I,e.D,e.E,e.σ,e.into,e.maps,ξ,e.ε,e.infinite,hS,?_⟩⟩,c,hc,h₀⟩
  intro t j
  rw [hξ]
  exact (h₀ t j).trans (by rw [← he];rfl)

end AtCoefficient

end BUFM.PositiveBG

end
end


-- Positive.ActualUnitLifts
section


/-! # Choosing the unit lifts inside arithmetic inertia -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Ordinary OrderedFlag PrincipalWeight PadicInt
namespace AtCoefficient
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra L K] {R : FieldView L K} {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K} {D : Curves.Valuation.{u} p}
    {ι : Type u} [Fintype ι] [DecidableEq ι]

variable {κ : ℤ_[p] →+* D.D} {r : decomp w →* GL ι D.D} {o : Index ι}

variable {A : AtP p (decomp w)}

omit [NumberField K] [Fact p.Prime] in
theorem agree_on_pro_p {B : Type u} [CommGroup B] [Finite B] (f : decomp w →* B)
    (hf : IsLocallyConstant f) (hp : ∀ x, ∃ n : ℕ, f x ^ p^n = 1)
    {s t : decomp w} (he : A.pr s = A.pr t) : f s = f t := by
  have hr : IsPGroup p f.range := by
    intro z
    obtain ⟨x,rfl⟩ := f.rangeRestrict_surjective z
    obtain ⟨n,hn⟩ := hp x
    exact ⟨n,Subtype.ext hn⟩
  have h : IsLocallyConstant f.rangeRestrict := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    obtain ⟨U,hu,hx,hl⟩ := (IsLocallyConstant.iff_exists_open _).mp hf x
    exact ⟨U,hu,hx,fun y hy ↦ Subtype.ext (hl y hy)⟩
  have ht : s*t⁻¹ ∈ A.pr.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  have hh := MonoidHom.mem_ker.mp (A.pro.ker hr _ h ht)
  have h₁ : f (s*t⁻¹) = 1 := congrArg Subtype.val hh
  rwa [map_mul,map_inv,mul_inv_eq_one] at h₁

omit [NumberField K] [Fact p.Prime] in
theorem actual_units (d : A.UnitGroup)
    (h : ∀ y ∈ A.I, ∃ z : inertia w, A.pr (incl w z) = y) :
    ∃ (d' : A.UnitGroup) (u : Fin A.D → inertia w), ∀ k, incl w (u k) = d'.atUnit k := by
  choose v hv using fun y ↦ h _ (d.inert y)
  let S : A.UnitGroup := {
    E := d.E
    lift := fun x ↦ incl w (v x)
    inert := fun x ↦ by rw [AtP.inInertia,hv]; exact d.inert x
    root := d.root
    order := d.order
    basis := d.basis
    generate := d.generate
    artin := by
      intro F _ _ f hf hp
      obtain ⟨b,hb,he,hs⟩ := d.artin f hf hp
      exact ⟨b,hb,fun y ↦ (he y).trans (agree_on_pro_p f hf hp (hv y).symm),hs⟩ }
  exact ⟨S,fun k ↦ v (d.basis k),fun _ ↦ rfl⟩

end AtCoefficient

end BUFM.PositiveBG

end
end
