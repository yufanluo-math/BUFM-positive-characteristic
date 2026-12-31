import CoreBatch00726
import CoreBatch00268
import CoreBatch00284
import BUFM.UniformizerCongruence
import CoreBatch00250
import CoreBatch00303
import CoreBatch00293
import CoreBatch00231
import CoreBatch00330
import BUFM.InitialSigns
import CoreBatch00285
import BUFM.ViewCyclotomy


-- Positive.OldDepth
section



/-! # The diagonal depth furnished by the change of field -/
noncomputable section
namespace BUFM.Primes.Catalogue.FullSpace
open Matrix Diagonal Control Control.Panel Iwahori.Alcove PositiveBG
universe u v w
set_option maxHeartbeats 1200000

variable {K O T ι : Type u} [Field K] [CommRing O] [Fintype ι] [d : DecidableEq ι]
    {S : Set (Place K)} {L : Catalogue S T} {p b j : ℕ} [Fact p.Prime]
    {X : FullSpace L p b ι O}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

structure OldDepth (X : FullSpace L p b ι O) (j : ℕ) : Prop where
  positive : 0 < j
  bound : 2*j ≤ b
  common : ∀ k, (X.V k).h = j

theorem prepared_old [Fintype T] [NumberField K] (a : LocalParameters L p b j ι O)
    (E : Arithmetic.{u}) (hb : 2*j ≤ b) : OldDepth (a.space E) j :=
  ⟨a.roots.pos,hb,fun _ ↦ rfl⟩

namespace OldDepth
variable (h : OldDepth X j)
include h

theorem sufficiently_deep (k : X.s) :
    p^(3*j) ∣ Primes.norm (L.primes k).val - 1 := by
  obtain ⟨m,hm⟩ := X.deep k
  rw [hm,h.common,Nat.add_sub_cancel_left]
  exact (pow_dvd_pow p (by have := h.bound; omega : 3*j ≤ b+j)).trans (dvd_mul_right _ _)

def params (h : OldDepth X j) : Parameters X.s O p j where
  q k := Primes.norm (L.primes k).val
  pos k := by obtain ⟨m,hm⟩ := X.deep k;omega
  deep := h.sufficiently_deep
  twist _ := 1

def sites (X : FullSpace L p b ι O) : MarkedSet p X.s where
  K := K
  z k := ⟨_,_,(X.away k).φ,(X.away k).lift⟩
  b k := (X.away k).pair
  tame k := ⟨(X.away k).branch⟩

theorem powers (x : X.s × ι) : (X.V x.1).α x.2 ^ (p^j) = 1 := by
  rw [← h.common x.1]
  exact (X.V x.1).data.roots x.2

def character (h : OldDepth X j) : GroupOf (X.s × ι) (p^j) →* Oˣ :=
  (Diagonal.character _ h.powers).toHomUnits

theorem at_diagonal [DecidableEq X.s] (k : X.s) (i : ι) :
    (h.character (generator (p^j) (k,i))).val = (X.V k).α i :=
  Diagonal.at_generator _ h.powers (k,i)

end OldDepth

end BUFM.Primes.Catalogue.FullSpace

end
end


-- Positive.OldContribution
section




/-! # One old-level contribution at all the prescribed places -/
noncomputable section
namespace BUFM.Primes.Catalogue.FullSpace
open Matrix Diagonal Control Control.Panel Iwahori.Alcove PositiveBG
universe u v w
set_option maxHeartbeats 1200000

variable {K O T ι : Type u} [Field K] [CommRing O] [Fintype ι] [d : DecidableEq ι]
    {S : Set (Place K)} {L : Catalogue S T} {p b j : ℕ} [Fact p.Prime]
    {X : FullSpace L p b ι O}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

open Patch.Coefficients
variable {F G Ω : Type u} [Field F] [Group G] [CommGroup Ω]
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 190000

/-- The old-level action on a single nonzero vector of the common product.
The Galois representation and the vector are held fixed throughout. -/
def OldContribution (h : OldDepth X j) (ρ : G →* Matrix ι ι F) (τ : X.s → G)
    (z : GroupOf (X.s × ι) (p^j) →* F) [DecidableEq X.s] (o : LinearOrder ι) : Prop := by
  have he : d = o.toDecidableEq := Subsingleton.elim _ _
  subst d
  exact ∃ (L₀ : X.s → Panel.Place.{u})
      (A : ResidueMaps (OldDepth.sites X) h.params L₀)
      (W : Type u) (_ : AddCommGroup W) (_ : Module F W)
      (R : ProductGroup L₀ ι →* Module.End F W) (w : W),
      w ≠ 0 ∧ OldEigen (A.chars.levels ι) R w z ∧
      ∀ k : X.s, Nonempty (OldFactor A k R ρ (τ k))

variable {ρ : G →* Matrix ι ι F} {τ : X.s → G} {z : Ω →* F}
    {η : Ω →* Oˣ} {h : OldDepth X j}

theorem OldContribution.read [DecidableEq X.s] {o : LinearOrder ι}
    {ψ : GroupOf (X.s × ι) (p^j) →* F}
    (hc : OldContribution h ρ τ ψ o) (k : X.s) :
    OldRealization ρ (τ k) (fun i ↦ ψ (generator (p^j) (k,i))) := by
  have he : d = o.toDecidableEq := Subsingleton.elim _ _
  subst d
  unfold OldContribution at hc
  obtain ⟨L₀,A,W,_,_,R,w,hw,hz,hf⟩ := hc
  exact (hf k).some.local h.positive hz hw

def OldSpectrum (X : FullSpace L p b ι O) (η : Ω →* Oˣ) (ρ : G →* Matrix ι ι F)
    (τ : X.s → G) (z : Ω →* F) : Prop :=
  ∃ (j : ℕ) (h : OldDepth X j) (e : GroupOf (X.s × ι) (p^j) ≃* Ω)
    (_ : DecidableEq X.s) (o : LinearOrder ι), η.comp e.toMonoidHom = h.character ∧
    OldContribution h ρ τ (z.comp e.toMonoidHom) o

theorem OldSpectrum.at_place (c : OldSpectrum X η ρ τ z) (k : X.s) :
    ∃ δ : ι → Ω, (∀ i, (η (δ i)).val = (X.V k).α i) ∧
      OldRealization ρ (τ k) (fun i ↦ z (δ i)) := by
  obtain ⟨j,h,e,_,o,he,hc⟩ := c
  refine ⟨fun i ↦ e (generator (p^j) (k,i)),fun i ↦ ?_,hc.read k⟩
  change ((η.comp e.toMonoidHom) _).val = _
  rw [he,h.at_diagonal]

end BUFM.Primes.Catalogue.FullSpace

end
end


-- Positive.OldPart
section



/-! # The old action on a summand of the space of finite-level functions -/
noncomputable section
namespace BUFM.Primes.Catalogue.FullSpace
open Matrix Diagonal Control Control.Panel Iwahori.Alcove PositiveBG
universe u v w
set_option maxHeartbeats 1200000

variable {K O T ι : Type u} [Field K] [CommRing O] [Fintype ι] [d : DecidableEq ι]
    {S : Set (Place K)} {L : Catalogue S T} {p b j : ℕ} [Fact p.Prime]
    {X : FullSpace L p b ι O}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

open Patch.Coefficients
variable {F G Ω : Type u} [Field F] [Group G] [CommGroup Ω]
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 190000


open Adeles
variable {Δ M Y : Type u} [CommGroup Δ] [MulAction Δ Y]

def OldPart (h : OldDepth X j) (ρ : G →* Matrix ι ι F) (τ : X.s → G)
    (P : Level M Y) (s : Set (Y → F)) (f₀ : Ω →* Δ) (e : GroupOf (X.s × ι) (p^j) ≃* Ω)
    [DecidableEq X.s] (o : LinearOrder ι) : Prop := by
  have he : d = o.toDecidableEq := Subsingleton.elim _ _
  subst d
  exact ∃ (L₀ : X.s → Panel.Place.{u})
      (A : ResidueMaps (OldDepth.sites X) h.params L₀)
      (W : Type u) (_ : AddCommGroup W) (_ : Module F W)
      (R : ProductGroup L₀ ι →* Module.End F W) (a : ProductGroup L₀ ι → M → M)
      (B : ActionModel a R),
      (∀ g : (A.chars.levels ι).U, ∀ m, P.π (a g.val m) =
        f₀ (e ((A.chars.levels ι).oldMap g)) • P.π m) ∧
      (∀ y ∈ s, ∃ w, B.Over P w y) ∧
      ∀ k : X.s, Nonempty (OldFactor A k R ρ (τ k))

variable {ρ : G →* Matrix ι ι F} {τ : X.s → G} {η : Ω →* Oˣ} {h : OldDepth X j}
    {P : Level M Y}
    {f₀ : Ω →* Δ} {z : Δ →* F} {s : Set (Y → F)} {y : Y → F}
    {e : GroupOf (X.s × ι) (p^j) ≃* Ω}

theorem OldPart.contribution [DecidableEq X.s] {o : LinearOrder ι}
    (ha : OldPart h ρ τ P s f₀ e o) (hy : y ∈ s) (hn : y ≠ 0)
    (hz : ∀ d, shift d y = z d • y) :
    OldContribution h ρ τ ((z.comp f₀).comp e.toMonoidHom) o := by
  have he : d = o.toDecidableEq := Subsingleton.elim _ _
  subst d
  unfold OldPart at ha
  unfold OldContribution
  obtain ⟨L₀,A,W,_,_,R,a,B,hd,hs,hf⟩ := ha
  obtain ⟨w,hw⟩ := hs y hy
  exact ⟨L₀,A,W,inferInstance,inferInstance,R,w,hw.nonzero hn,
    fun g ↦ hw.diamond (z:=z) _ _ (hd g) hz,hf⟩

def OldSpace (X : FullSpace L p b ι O) (η : Ω →* Oˣ) (ρ : G →* Matrix ι ι F)
    (τ : X.s → G) (P : Level M Y) (s : Set (Y → F)) (f₀ : Ω →* Δ) : Prop :=
  ∃ (j : ℕ) (h : OldDepth X j) (e : GroupOf (X.s × ι) (p^j) ≃* Ω)
    (_ : DecidableEq X.s) (o : LinearOrder ι), η.comp e.toMonoidHom = h.character ∧
    OldPart h ρ τ P s f₀ e o

theorem OldSpace.spectrum (a : OldSpace X η ρ τ P s f₀) (hy : y ∈ s) (hn : y ≠ 0)
    (hz : ∀ d, shift d y = z d • y) : OldSpectrum X η ρ τ (z.comp f₀) := by
  obtain ⟨j,h,e,_,o,he,ha⟩ := a
  exact ⟨j,h,e,inferInstance,o,he,ha.contribution hy hn hz⟩

end BUFM.Primes.Catalogue.FullSpace

end
end


-- Positive.IndividualOldType
section




/-! # The fixed tame types on an individual automorphic representation -/
noncomputable section
namespace BUFM.Primes.Catalogue.FullSpace
open Matrix Diagonal Control Control.Panel Iwahori.Alcove PositiveBG
universe u v w
set_option maxHeartbeats 1200000

variable {K O T ι : Type u} [Field K] [CommRing O] [Fintype ι] [d : DecidableEq ι]
    {S : Set (Place K)} {L : Catalogue S T} {p b j : ℕ} [Fact p.Prime]
    {X : FullSpace L p b ι O}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

open Patch.Coefficients
variable {F G Ω : Type u} [Field F] [Group G] [CommGroup Ω]
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 190000


open Adeles
variable {Δ M Y : Type u} [CommGroup Δ] [MulAction Δ Y]


open Jacquet Control.Common
variable {T₀ : CompactPoints M} {E : Submodule F (M → F)}

def OldOnPart (h : OldDepth X j) (ρ : G →* Matrix ι ι F) (τ : X.s → G)
    (P : Level M Y) (U₀ : Subgroup T₀.H) (a : T₀.AutomorphicPart E)
    (f₀ : Ω →* Δ) (e : GroupOf (X.s × ι) (p^j) ≃* Ω)
    [DecidableEq X.s] (o : LinearOrder ι) : Prop := by
  have he : d = o.toDecidableEq := Subsingleton.elim _ _
  subst d
  exact ∃ (L₀ : X.s → Panel.Place.{u})
      (A : ResidueMaps (OldDepth.sites X) h.params L₀)
      (q : Selector T₀.H (ProductGroup L₀ ι)),
      q.Isolates U₀ (kernelGroup (A.chars.levels ι).oldMap) ∧
      IsOpen (((kernelGroup (A.chars.levels ι).χ).comap q.out) : Set T₀.H) ∧
      (∀ g : (A.chars.levels ι).U, ∀ m, P.π (T₀.rightAt q.inl g.val m) =
        f₀ (e ((A.chars.levels ι).oldMap g)) • P.π m) ∧
      ∀ k : X.s, InertiaOnSimple A k a q ρ (τ k)

def OldAtSite (X : FullSpace L p b ι O) (η : Ω →* Oˣ) (ρ : G →* Matrix ι ι F)
    (τ : X.s → G) (P : Level M Y) (U₀ : Subgroup T₀.H)
    (a : T₀.AutomorphicPart E) (f₀ : Ω →* Δ) : Prop :=
  ∃ (j : ℕ) (h : OldDepth X j) (e : GroupOf (X.s × ι) (p^j) ≃* Ω)
    (_ : DecidableEq X.s) (o : LinearOrder ι), η.comp e.toMonoidHom = h.character ∧
    OldOnPart h ρ τ P U₀ a f₀ e o


variable {U₀ : Subgroup T₀.H}
    {a : T₀.AutomorphicPart E} {ρ : G →* Matrix ι ι F} {τ : X.s → G}
    {η : Ω →* Oˣ} {h : OldDepth X j}
    {P : Level M Y} {f₀ : Ω →* Δ} {e : GroupOf (X.s × ι) (p^j) ≃* Ω}
variable [CharZero F] (j₀ : ℂ ≃+* F)

include j₀ in
theorem OldOnPart.model [DecidableEq X.s] {o : LinearOrder ι}
    (hs : OldOnPart h ρ τ P U₀ a f₀ e o) (hl : T₀.At P U₀)
    (hn : E.comap (pull F P.π) ≠ ⊥) :
    OldPart h ρ τ P (E.comap (pull F P.π)) f₀ e o := by
  have hd : d = o.toDecidableEq := Subsingleton.elim _ _
  subst d
  obtain ⟨L₀,A,q,hk,ho,he,hs⟩ := hs
  refine ⟨L₀,A,↥E,inferInstance,inferInstance,a.atPlace q.inl,T₀.rightAt q.inl,
    a.functionModel q.inl,he,fun y hy ↦ a.over q.inl hy,?_⟩
  exact fun k ↦ (hs k).at_level j₀ hl hn hk ho

include j₀ in
theorem OldAtSite.model (hs : OldAtSite X η ρ τ P U₀ a f₀) (hl : T₀.At P U₀)
    (hn : E.comap (pull F P.π) ≠ ⊥) :
    OldSpace X η ρ τ P (E.comap (pull F P.π)) f₀ := by
  obtain ⟨j,h,e,i,o,he,hp⟩ := hs
  exact ⟨j,h,e,i,o,he,hp.model j₀ hl hn⟩

end BUFM.Primes.Catalogue.FullSpace

end
end


-- Positive.OldOnSubspace
section


/-! # Local models at old places on subspaces -/
noncomputable section
namespace BUFM.Primes.Catalogue.FullSpace
open Matrix Diagonal Control Control.Panel Iwahori.Alcove PositiveBG
universe u v w
set_option maxHeartbeats 1200000

variable {K O T ι : Type u} [Field K] [CommRing O] [Fintype ι] [d : DecidableEq ι]
    {S : Set (Place K)} {L : Catalogue S T} {p b j : ℕ} [Fact p.Prime]
    {X : FullSpace L p b ι O}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

open Patch.Coefficients
variable {F G Ω : Type u} [Field F] [Group G] [CommGroup Ω]
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 190000


open Adeles
variable {Δ M Y : Type u} [CommGroup Δ] [MulAction Δ Y]

variable {ρ : G →* Matrix ι ι F} {τ : X.s → G} {η : Ω →* Oˣ} {h : OldDepth X j}
    {P : Level M Y}
    {f₀ : Ω →* Δ} {z : Δ →* F} {s : Set (Y → F)} {y : Y → F}
    {e : GroupOf (X.s × ι) (p^j) ≃* Ω}

variable {t : Set (Y → F)}

theorem OldPart.restrict [DecidableEq X.s] {o : LinearOrder ι}
    (H : OldPart h ρ τ P s f₀ e o) (ht : t ⊆ s) : OldPart h ρ τ P t f₀ e o := by
  have he : d = o.toDecidableEq := Subsingleton.elim _ _
  subst d
  unfold OldPart at H ⊢
  obtain ⟨L₀,A,W,_,_,R,a,B,hd,hs,hf⟩ := H
  exact ⟨L₀,A,W,inferInstance,inferInstance,R,a,B,hd,fun y hy ↦ hs y (ht hy),hf⟩

theorem OldSpace.restrict (H : OldSpace X η ρ τ P s f₀)
    (ht : t ⊆ s) : OldSpace X η ρ τ P t f₀ := by
  obtain ⟨j,h,e,_,o,he,hf⟩ := H
  exact ⟨j,h,e,inferInstance,o,he,hf.restrict ht⟩

end BUFM.Primes.Catalogue.FullSpace

end
end


-- Positive.DistinguishedPrime
section





/-! # The distinguished finite place and the old depth in the empty case -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Control Reduction
variable {ι R T K : Type u} [Field K] [NumberField K] {S : Set (Place K)} {L : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b l j : ℕ} [Fact p.Prime] {X : FullSpace L p b ι R}
open scoped Classical
namespace LocalParameters
variable (a : LocalParameters L p b l ι R) (E : Arithmetic.{u})

theorem above (v : (a.space E).t) : Primes.below (L.primes v).val = p := by
  by_contra h
  exact below_ne.mp h (is_over_prime v)

theorem distinguished (hs : ContainsP S p) : Nonempty (a.space E).t := by
  obtain ⟨v,hv,_⟩ := FieldView.place_over K p
  obtain ⟨w,hw⟩ := L.primes.surjective ⟨v,hs v hv⟩
  have hp : (p : OK K) ∈ (L.primes w).val.val := hw.symm ▸ hv
  exact ⟨⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩⟩

theorem size_two (p d n : ℕ) [Fact p.Prime] (hd : 0 < d) (hn : 0 < n) :
    2 ≤ sizeBound p d n := by
  have hp := (Fact.out : p.Prime).two_le
  unfold sizeBound
  exact hp.trans ((Nat.le_self_pow (by decide) p).trans
    ((Nat.le_self_pow hd.ne' _).trans ((Nat.le_self_pow hn.ne' _).trans
      (Nat.le_self_pow hn.ne' _))))

theorem common_old [Nonempty ι] (hs : ContainsP S p)
    (hb : ∃ d, (∀ v : (a.space E).t, Sites.degree (L.primes v).val ≤ d) ∧
      sizeBound p d (Fintype.card ι) ≤ b)
    (hh : ∀ k : (a.space E).s, 2 * ((a.space E).V k).h ≤ b) :
    ∃ j : ℕ, OldDepth (a.space E) j := by
  cases isEmpty_or_nonempty (↑(a.space E).s) with
  | inr h =>
    exact ⟨l,prepared_old a E (hh h.some)⟩
  | inl h =>
    obtain ⟨v⟩ := a.distinguished E hs
    obtain ⟨d,hd,hm⟩ := hb
    have hd' := lt_of_lt_of_le (Completions.degree_positive _) (hd v)
    exact ⟨1,Nat.one_pos,by simpa using (size_two p _ _ hd' (Fintype.card_pos (α:=ι))).trans hm,
      fun k ↦ isEmptyElim k⟩

end LocalParameters
end BUFM.PositiveBG

end
end


-- Positive.SplitAuxiliary
section




/-! # A completely split odd auxiliary characteristic away from a finite set -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes NumberField
namespace DescentPrime
open Sites
variable {F K : Type u} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

theorem full_at (E : Arithmetic.{u}) (h : finrank ℚ F = 1)
    (B : Subgroup (GK F)) [B.Normal] (ho : IsOpen (B : Set (GK F)))
    (D : Set ℕ) (hD : D.Finite) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 2 < ℓ ∧ ℓ ∉ D ∧
      ∀ v : Place F, Primes.below v = ℓ → ∀ w, Above w v → decomp w ≤ B := by
  haveI := top_group (K := F)
  haveI := compact_galois (K := F)
  haveI := Subgroup.quotient_finite_of_isOpen B ho
  let q := QuotientGroup.mk' B
  have hq := Marked.lc_quot ho
  obtain ⟨z,_,hd,hr,hz⟩ := Chebotarev.at_element (E.fields.split F) q hq 1 Set.finite_empty (hD.insert 2)
  have h₂ : Primes.below z.v ≠ 2 := fun e ↦ hd (Or.inl e)
  have hp := RationalSet.prime z.v
  obtain ⟨b,⟨T⟩⟩ := E.fields.tame F 2 Nat.prime_two z h₂
  rw [map_one] at hz
  have ht : decomp z.w ≤ B := fun g hg ↦
    (QuotientGroup.eq_one_iff g).mp (T.trivial q hq hr hz ⟨g,hg⟩)
  refine ⟨_,hp,lt_of_le_of_ne hp.two_le h₂.symm,fun e ↦ hd (Or.inr e),?_⟩
  intro v hv w hw g hg
  have he := below_injective h hv
  subst v
  obtain ⟨a,ha⟩ := E.fields.conjugate F z.v _ _ z.frob.1 hw
  have hm : a⁻¹ * g * a ∈ decomp z.w := by
    intro x
    rw [← ha,← ha x,← apply_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,apply_mul]
    exact hg _
  have hu := (inferInstance : B.Normal).conj_mem _ (ht hm) a
  rwa [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at hu

end DescentPrime
end BUFM.PositiveBG

end
end


-- Positive.SplitAway
section


/-! # Every place in the chosen rational fibre splits, over an arbitrary base -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes NumberField
namespace DescentPrime
open Sites
variable {F K : Type u} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

theorem split_away (E : Arithmetic.{u}) (U : Subgroup (GK K)) (hU : IsOpen (U : Set (GK K)))
    (S : Set (Place K)) (hS : S.Finite) (p : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 2 < ℓ ∧ ℓ ≠ p ∧
      ∀ v : Place K, Primes.below v = ℓ → v ∉ S ∧ (∀ w, Above w v → decomp w ≤ U) := by
  let F : IntermediateField ℚ K := ⊥
  haveI := NumberField.of_module_finite ℚ F
  have hF : Module.finrank ℚ F = 1 := IntermediateField.finrank_bot
  let W := FieldView.choose F K
  haveI := compact_galois (K := F)
  haveI := top_group (K := F)
  let V : OpenSubgroup (GK F) := ⟨U.map W.emb,W.open_embedding.isOpenMap _ hU⟩
  letI := Subgroup.quotient_finite_of_isOpen V.toSubgroup V.isOpen
  letI : V.toSubgroup.FiniteIndex := V.finiteIndex_of_finite_quotient
  have ho := Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (V.toSubgroup.normalCore_isClosed V.isClosed)
  obtain ⟨ℓ,hℓ,ht,hd,ha⟩ := full_at E hF _ ho _ ((hS.image Primes.below).insert p)
  refine ⟨ℓ,hℓ,ht,fun e ↦ hd (Or.inl e),?_⟩
  intro v hv
  refine ⟨fun h ↦ hd (Or.inr ⟨v,h,hv⟩),?_⟩
  intro w hw g hg
  have he := (RationalSet.same F v).trans hv
  have hu := ha _ he _ (W.above_below hw) (W.decomp_down hg)
  obtain ⟨x,hx,hg'⟩ := V.toSubgroup.normalCore_le hu
  exact W.injective hg' ▸ hx

end DescentPrime
end BUFM.PositiveBG

end
end


-- Positive.SplitInCM
section




/-! # Splitting at old places and all finite places of the auxiliary characteristic -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes NumberField
namespace DescentPrime
open Sites
variable {F K : Type u} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

open Polar
variable {ι Z T R : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {U : Catalogue S T} {p : ℕ} [Fact p.Prime]

def Splits (ρ : GK K →* Point d ν) (x : Place K) : Prop :=
  ∀ w, Above w x → decomp w ≤ cmGroup ρ

omit [NumberField K] in
theorem all_old (E : TransitivePrimes K) (B : Primes.Ground U p ρ) (x : Place K) (hx : x ∈ S) :
    Splits ρ x := by
  obtain ⟨i,hi⟩ := U.primes.surjective ⟨x,hx⟩
  have hl : Above (U.w i) x := by simpa only [hi] using U.above i
  intro w hw g hg
  obtain ⟨a,ha⟩ := E x _ _ hl hw
  have hm : a⁻¹ * g * a ∈ decomp (U.w i) := by
    intro t
    rw [← ha,← ha t,← apply_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,apply_mul]
    exact hg _
  have he : ρ (a⁻¹*g*a) = 1 := B.old i ⟨_,hm⟩
  have hr : ρ g = 1 := by
    have hu := (inferInstance : ρ.ker.Normal).conj_mem _ (MonoidHom.mem_ker.mpr he) a
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at hu
    exact hu
  change d.δ (ρ g).tag = 1
  rw [hr,Point.tag_one,map_one]

structure Auxiliary (ρ : GK K →* Point d ν) (S : Set (Place K)) (p : ℕ) where
  ℓ : ℕ
  prime : ℓ.Prime
  odd : 2 < ℓ
  distinct : ℓ ≠ p
  above : ∀ v : Place K, Primes.below v = ℓ → v ∉ S ∧ Splits ρ v
  old : ∀ v ∈ S, Splits ρ v
  special : Place K
  inSet : special ∈ S
  overPrime : Primes.below special = p

theorem auxiliary (E : Arithmetic.{u}) (B : Primes.Ground U p ρ)
    (hS : S.Finite) (hp : ContainsP S p) : Nonempty (Auxiliary ρ S p) := by
  obtain ⟨ℓ,hℓ,h₂,hd,ha⟩ := split_away E (cmGroup ρ)
    ((B.lc.comp fun x ↦ d.δ x.tag).isOpen_fiber 1) S hS p
  obtain ⟨y,hy,he⟩ := FieldView.place_over K p
  exact ⟨ℓ,hℓ,h₂,hd,ha,all_old (E.fields.conjugate K) B,y,hp y hy,he⟩

end DescentPrime
end BUFM.PositiveBG

end
end


-- Positive.AuxiliaryLevel
section


/-! # A good compact open subgroup with every prescribed hyperspecial factor -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes NumberField
namespace DescentPrime
open Sites
variable {F K : Type u} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

open Polar
variable {ι Z T R : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {U : Catalogue S T} {p : ℕ} [Fact p.Prime]

variable (a : Auxiliary ρ S p) {G : Place K → Type u} [∀ x, Group (G x)]
    [∀ x, TopologicalSpace (G x)] [∀ x, ContinuousMul (G x)] [∀ x, CompactSpace (G x)]
    {O : Type u} [CommRing O] [IsLocalRing O] [CharP (ResidueField O) p]

/-- Work inside the product of the chosen hyperspecial subgroups. -/
structure Good (a : Auxiliary ρ S p) (V : Subgroup (∀ v, G v)) : Prop where
  compact : IsCompact (V : Set (∀ v, G v))
  opened : IsOpen (V : Set (∀ v, G v))
  spherical : ∀ v ∉ S, V.map (Pi.evalMonoidHom G v) = ⊤
  free : ∀ g ∈ V.map (Pi.evalMonoidHom G a.special), g^a.ℓ = 1 → g = 1

omit [NumberField K] in
theorem Auxiliary.good (e : G a.special ≃* GL ι O)
    (h : IsLocallyConstant ((GeneralLinearGroup.map (residue O)).comp e.toMonoidHom)) :
    ∃ V : Subgroup (∀ v, G v), Good a V := by
  classical
  let f := (GeneralLinearGroup.map (residue O)).comp e.toMonoidHom
  let V := f.ker.comap (Pi.evalMonoidHom G a.special)
  have ho : IsOpen (V : Set (∀ v, G v)) :=
    (h.isOpen_fiber 1).preimage (continuous_apply a.special)
  refine ⟨V,((V.isClosed_of_isOpen ho).isCompact),ho,?_,?_⟩
  · intro v hv
    apply (Subgroup.eq_top_iff' _).mpr
    intro t
    have hn : a.special ≠ v := fun he ↦ hv (he ▸ a.inSet)
    refine ⟨Function.update 1 v t,?_,Function.update_self _ _ _⟩
    change f (Function.update (1 : ∀ v, G v) v t a.special) = 1
    rw [Function.update_of_ne hn,Pi.one_apply,map_one]
  rintro _ ⟨t,ht,rfl⟩ he
  apply e.injective
  rw [map_one]
  exact no_torsion a.prime a.distinct _ ht (by rw [← map_pow,he,map_one])

end DescentPrime
end BUFM.PositiveBG

end
end
