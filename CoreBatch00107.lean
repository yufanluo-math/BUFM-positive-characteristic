import Positive.SliceModel
import BUFM.CyclicSection
import Positive.Additional
import BUFM.InertiaQuotient
import Positive.HitAll
import BUFM.Enlargement
import Positive.DeleteFinite
import Positive.MovingKernels
import BUFM.TwoLegs
import BUFM.CompletedLocus


-- Positive.SliceAway
section


/-! # Free unramified Frobenius matrices in the prescribed pattern -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Sparse.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {A B : Type u} [CommRing A] [CommRing B]
    {d : ℕ}

namespace Slice
variable {D : X.Slice Q}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable [IsNoetherianRing (D.Ring P)] [Finite (ResidueField (D.Ring P))]
    [CharP (ResidueField (D.Ring P)) p]

variable [IsAdicComplete (maximalIdeal (D.Ring P)) (D.Ring P)]

open Tame
theorem unramified_chart (k : X.s) :
    ∃ Y : LocalDatum (L.oldGroup k) Q (D.Ring P), Y.n = 0 ∧ Y.basis = 1 ∧
      Y.rep (X.away k).τ = 1 ∧ Y.rep (X.away k).σ = displaced P k 1 := by
  have hx : displaced P k 1 ∈ congruence ι (D.Ring P) := by
    change GeneralLinearGroup.map (residue _) _ = 1
    rw [displaced,Pattern.Basis.reduction,map_one]
  have hy := (congruence ι (D.Ring P)).one_mem
  obtain ⟨r,⟨hr,hσ,hτ⟩,_⟩ := (X.away k).presented.extend hx hy (by simp)
  have hg := (X.away k).presented.generates hr
  have hs : On Q (r (X.away k).σ).val := by
    rw [hσ]
    exact stays _ _ (Pattern.identity D.order)
  have ht : On Q (r (X.away k).τ).val := by
    rw [hτ]; exact Pattern.identity D.order
  let z : Fin 2 → L.oldGroup k := ![(X.away k).σ,(X.away k).τ]
  let Y : LocalDatum (L.oldGroup k) Q (D.Ring P) :=
    { rep := r
      cont := hr.1
      trivial g := congrArg Units.val (hr.2 g)
      shape := hg.pattern D.order hs ht
      basis := 1
      idx := X.idx k
      n := 0
      test := Fin.elim0
      stable := fun i ↦ Fin.elim0 i
      extra i := (r (z i)).val
      enough := Or.inr ⟨z,hg,fun _ ↦ rfl⟩ }
  exact ⟨Y,rfl,rfl,hτ,hσ⟩

end Slice
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- Positive.SliceFixedOrdinary
section


/-! # Local charts at the ordinary places kept constant -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Sparse.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {A B : Type u} [CommRing A] [CommRing B]
    {d : ℕ}

namespace Slice
variable {D : X.Slice Q}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable [IsNoetherianRing (D.Ring P)] [Finite (ResidueField (D.Ring P))]
    [CharP (ResidueField (D.Ring P)) p]


theorem from_basis {k : X.t} {v : L.oldGroup k →* GL ι (D.Ring P)}
    {W : GL ι (D.Ring P)}
    (h : (X.ord k).InBasis (X.idx k) v W) (hs : ∀ x, On Q (v x).val) :
    ∃ Y : LocalDatum (L.oldGroup k) Q (D.Ring P), Y.rep = v ∧
      Y.basis = W ∧ Y.idx = X.idx k ∧ Y.n = (X.ord k).D + 2 := by
  obtain ⟨w,⟨he,hw⟩,_⟩ := AtP.represent.mp h
  have hh : transport W (transport W⁻¹ w) = w := by
    simpa only [inv_inv] using (back W⁻¹ (t := w))
  have hs' (g) : On Q (transport W (transport W⁻¹ w) g).val := by
    rw [hh]
    obtain ⟨x,rfl⟩ := (X.ord k).pro.onto.surjective g
    rw [← MonoidHom.comp_apply,he]
    exact hs _
  obtain ⟨Y,hy,hY⟩ := ordinary_datum hw (X.ord k).pres.dense
    (X.ord k).pro.onto.surjective (X.ord k).pro.onto.continuous W (X.idx k)
    (fun _ _ hi ↦ hi) hs'
  rw [hh,he] at hy
  exact ⟨Y,hy,hY⟩

theorem fixed_basis [IsLocalRing A] (P : D.Chart A d) [Finite (ResidueField (D.Ring P))]
    {k : X.t} (hk : k ∉ D.mov) (h : (X.ord k).InBasis (X.idx k) (R k) (U k)) :
    (X.ord k).InBasis (X.idx k) ((GeneralLinearGroup.map (D.base P)).comp (R k))
      (frames P U k) := by
  haveI := toward_finite (D.base P)
  rw [frame_fixed _ _ hk,AtP.InBasis,← map_inv,← transport_map]
  refine ⟨h.trivial.push _,fun x i j hh ↦ ?_,fun i ↦ ?_⟩
  · exact (congrArg (D.base P) (h.stable x i j hh)).trans (map_zero _)
  exact (congrArg (D.base P) (h.torsion i)).trans (map_one _)

end Slice
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- Positive.SliceAssembly
section



/-! # Assembly of the prescribed fixed and moving local data -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Sparse.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {A B : Type u} [CommRing A] [CommRing B]
    {d : ℕ}

namespace Slice
variable {D : X.Slice Q}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable [IsNoetherianRing (D.Ring P)] [Finite (ResidueField (D.Ring P))]
    [CharP (ResidueField (D.Ring P)) p]


structure Seed [IsLocalRing A] (D : X.Slice Q) (U : X.Frames A) (R : Reps L ι A) : Prop where
  start : D.supported U
  fixed : ∀ k : X.t, k ∉ D.mov → (X.ord k).InBasis (X.idx k) (R k) (U k) ∧
    ∀ x, On Q (R k x).val

variable [IsLocalRing A]

theorem Seed.ordinary (H : D.Seed U R) (k : X.t) :
    ∃ Y : LocalDatum (L.oldGroup k) Q (D.Ring P),
      (X.ord k).InBasis (X.idx k) Y.rep (frames P U k) ∧
      (Y.basis = frames P U k ∧ Y.idx = X.idx k ∧ Y.n = (X.ord k).D + 2) ∧
      (∀ h : k ∈ D.mov, Y.rep = action P U ⟨k,h⟩) ∧
      (k ∉ D.mov → Y.rep = (GeneralLinearGroup.map (D.base P)).comp (R k)) := by
  by_cases h : k ∈ D.mov
  · obtain ⟨Y,hy,hY⟩ := datum P H.start ⟨k,h⟩
    exact ⟨Y,by rw [hy]; exact in_basis P U ⟨k,h⟩,hY,fun _ ↦ hy,fun he ↦ (he h).elim⟩
  have ha := fixed_basis P h (H.fixed k h).1
  obtain ⟨Y,hy,hY⟩ := from_basis ha (fun x i j hn ↦
    (congrArg (D.base P) ((H.fixed k h).2 x i j hn)).trans (map_zero _))
  exact ⟨Y,by rw [hy]; exact ha,hY,fun he ↦ (h he).elim,fun _ ↦ hy⟩

variable [IsAdicComplete (maximalIdeal (D.Ring P)) (D.Ring P)]

theorem Seed.assemble (H : D.Seed U R) : ∃ Y : Data P, Model P U R Y := by
  classical
  choose M hm using H.ordinary (P := P)
  choose F hf using unramified_chart (P := P)
  let Y : Data P := fun i ↦ if h : i ∈ X.t then M ⟨i,h⟩ else F ⟨i,(X.cover i).resolve_left h⟩
  have he (k : X.t) : Y k = M k := dif_pos k.property
  refine ⟨Y,H.start,fun k ↦ ?_,fun k ↦ ?_,fun k ↦ ?_,fun k h ↦ ?_,fun i ↦ ?_⟩
  · rw [he]; exact (hm k).1
  · rw [he]; exact (hm k).2.1
  · rw [he]; exact (hm k.val).2.2.1 k.property
  · rw [he]; exact (hm k).2.2.2 h
  rw [show Y i = F i from dif_neg (fun h ↦ Finset.disjoint_left.mp X.disjoint h i.property)]
  exact hf i

end Slice
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- Positive.SliceCompare
section


/-! # Equality on the old primes from equality at Frobenius -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Sparse.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {A B : Type u} [CommRing A] [CommRing B]
    {d : ℕ}

namespace Slice
variable {D : X.Slice Q}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable {V : X.Frames B} {a : A →+* B} {t : Reps L ι B} 
    {f : D.Ring P →+* B} {Y : Data P}
namespace Model
variable (M : Model P U R Y)
include M


theorem fixed {k : X.t} (hk : k ∉ D.mov) (hf : f.comp (D.base P) = a) :
    (GeneralLinearGroup.map f).comp (Y k).rep = (GeneralLinearGroup.map a).comp (R k) := by
  rw [M.fixed_p k hk,← hf]
  rfl

variable [IsLocalRing B] [IsNoetherianRing B] [Finite (ResidueField B)] [CharP (ResidueField B) p]

theorem away (k : X.s) {v : L.oldGroup k →* GL ι B} (ht : Tame.TrivialLift v)
    (hu : v (X.away k).τ = 1) (hf : GeneralLinearGroup.map f (displaced P k 1) = v (X.away k).σ) :
    (GeneralLinearGroup.map f).comp (Y k).rep = v := by
  haveI := toward_finite f
  refine (X.away k).presented.unique ((small Y k).push f) ht ?_ ?_
  · rw [MonoidHom.comp_apply,(M.old k).2.2.2,hf]
  rw [MonoidHom.comp_apply,(M.old k).2.2.1,map_one,hu]

variable [Fintype T] [Fintype (Polar.Cells Q)] [IsAdicComplete (maximalIdeal B) B]

theorem realize (h : D.Input U a t V)
    (he : ∀ k : X.t, k ∉ D.mov → (GeneralLinearGroup.map a).comp (R k) = t k) :
    ∃ f : D.Ring P →+* B, f.comp (D.base P) = a ∧ Incidence.change f (frames P U) = V ∧
      ∀ k, (GeneralLinearGroup.map f).comp (Y k).rep = t k := by
  obtain ⟨f,hf,hU,hσ,hr⟩ := h.read P
  refine ⟨f,hf,hU,fun i ↦ ?_⟩
  rcases X.cover i with hi|hi
  · let k : X.t := ⟨i,hi⟩
    by_cases hk : k ∈ D.mov
    · rw [M.variable_p ⟨k,hk⟩]
      exact hr ⟨k,hk⟩
    exact (M.fixed hk hf).trans (he k hk)
  exact M.away ⟨i,hi⟩ (h.special.cont _) (h.special.unram ⟨i,hi⟩) (hσ ⟨i,hi⟩)

end Model
end Slice
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- Positive.SliceConstantMotion
section


/-! # On the final line all the local matrix entries are constant -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Sparse.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {A B : Type u} [CommRing A] [CommRing B]
    {d : ℕ}

namespace Slice
variable {D : X.Slice Q}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}


open Incidence.BasisSpace
variable {V : X.Frames B} {f : D.Ring P →+* B} {g : D.Ring P →+* disk B}
variable {Y : Data P} {R : Reps L ι A}
local notation "base₀" => Incidence.BasisSpace.scalar B
namespace Motion
variable (m : Motion P U V f g)
include m


theorem entries (h : D.supported U) (hv : D.supported V)
    (he : ∀ k : X.t, k ∉ D.mov → V k = GeneralLinearGroup.map f (frames P U k))
    (i : ArrayId X.t ι) :
    Incidence.BasisSpace.entries (Incidence.change g (frames P U)) i =
    Incidence.BasisSpace.linear (Incidence.BasisSpace.entries (Incidence.change f (frames P U)) i)
      (Incidence.BasisSpace.entries V i) := by
  by_cases hi : i.1 ∈ D.mov
  · exact m.moving h hv ⟨i.1,hi⟩ _ _
  simp only [Incidence.BasisSpace.entries,Incidence.change,he _ hi,m.fixed hi,
    Incidence.BasisSpace.linear,sub_self,mul_zero,add_zero]
  rfl

omit m in
theorem trivial_at (M : Model P U R Y) (ht : ∀ k, push P f k = 1)
    (k : D.mov) (x) : ((base₀).comp f).mapMatrix ((Y k.val).rep x).val = 1 := by
  rw [M.variable_p]
  change (base₀).mapMatrix (f.mapMatrix _) = _
  rw [at_identity P U k (ht k),map_one]

variable [IsLocalRing B] [IsNoetherianRing B] [Finite (ResidueField B)] [CharP (ResidueField B) p]
    [IsAdicComplete (maximalIdeal B) B]

set_option maxHeartbeats 650000 in
theorem constant (CA : CommutativeAlgebra.{u}) (M : Model P U R Y)
    (ht : ∀ k, push P f k = 1) (i : T) (x : L.oldGroup i) :
    g.mapMatrix ((Y i).rep x).val = ((base₀).comp f).mapMatrix ((Y i).rep x).val := by
  rcases X.cover i with hi|hi
  · let k : X.t := ⟨i,hi⟩
    by_cases hk : k ∈ D.mov
    · rw [trivial_at M ht ⟨k,hk⟩,M.variable_p ⟨k,hk⟩]
      exact at_identity P U ⟨k,hk⟩ (m.trivial _ ) x
    exact congrArg Units.val (DFunLike.congr_fun ((M.fixed hk m.constants).trans
      (M.fixed hk (f := (base₀).comp f) rfl).symm) x)
  let k : X.s := ⟨i,hi⟩
  haveI := (CA.complete B (ULift.{u} Unit)).1
  haveI := (CA.complete B (ULift.{u} Unit)).2
  haveI := residue_series (τ := ULift.{u} Unit) (Λ := B)
  haveI := res_char (p := p) (Pattern.Basis.origin B)
  haveI := toward_finite ((base₀).comp f)
  have hh := M.away k (f := g) ((Model.small Y i).push ((base₀).comp f))
    (by rw [MonoidHom.comp_apply,(M.old k).2.2.1,map_one])
    (by rw [MonoidHom.comp_apply,(M.old k).2.2.2,m.old])
  exact congrArg Units.val (DFunLike.congr_fun hh x)

end Motion
end Slice
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- Positive.BoundedSection
section


/-! # Controlling the index of the subgroup with a section -/
noncomputable section
namespace BUFM.Relative
open CompactSupport Marked Induction
universe u
variable {G Δ : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [CommGroup Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ]
    {p m b : ℕ} [Fact p.Prime] {q : G →* Δ} {γ c : Δ} {K : Subgroup Δ} {x : G}
variable {A B : Subgroup G}

omit [IsTopologicalGroup G] [IsTopologicalGroup Δ] [CompactSpace Δ] in
theorem measured_section (hq : Continuous q)
    (ha : IsClosed (A : Set G)) (ho : IsOpen (A.map q : Set Δ))
    (hi : Function.Injective (q.comp A.subtype))
    (hb : IsOpen (B : Set G)) (hle : A ≤ B) :
    ∃ E : Retraction q B, E.O.toSubgroup = B ⊓ (A.map q).comap q := by
  let O : OpenSubgroup G := ⟨B ⊓ (A.map q).comap q,hb.inter (ho.preimage hq)⟩
  let f := q.comp A.subtype
  have h (z : O) : ∃ a : A, f a = q z.val := by
    obtain ⟨g,hg,he⟩ := z.property.2
    exact ⟨⟨g,hg⟩,he⟩
  choose s hs using h
  let u : O →* A := {
    toFun := s
    map_one' := hi (by rw [hs,map_one]; exact map_one q)
    map_mul' x y := hi (by rw [hs,map_mul,hs,hs]; exact map_mul q x.val y.val) }
  haveI : CompactSpace A := isCompact_iff_compactSpace.mp ha.isCompact
  have hf : Continuous f := hq.comp continuous_subtype_val
  have hc : Continuous u := by
    apply (hf.isClosedEmbedding hi).isInducing.continuous_iff.mpr
    rw [show f ∘ u = q ∘ O.toSubgroup.subtype from funext hs]
    exact hq.comp continuous_subtype_val
  refine ⟨⟨O,inf_le_left,A.subtype.comp u,continuous_subtype_val.comp hc,hs,?_,?_⟩,rfl⟩
  · intro z he
    change (s z).val = 1
    exact congrArg Subtype.val (show s z = 1 from
      hi ((hs z).trans (he.trans (map_one f).symm)))
  · exact fun z ↦ ⟨hle (s z).property,Subgroup.mem_map_of_mem q (s z).property⟩

theorem index_section [TotallyDisconnectedSpace G] [T2Space G] [B.Normal]
    (hq : Continuous q) (ho : Function.Surjective q)
    (D : CyclicLevels K γ p) (hc : ∀ g ∈ K, g = 1 ∨ g = c) (hc' : c^2 = 1)
    (hb : IsOpen (B : Set G))
    (hp : FiniteTest.Control p (⟨B,hb⟩ : OpenSubgroup G)) :
    ∃ E : Retraction q B, E.O.toSubgroup.index ≤
      B.index * (cyclic (γ^B.index)).index := by
  obtain ⟨y,hy⟩ := ho γ
  haveI := Subgroup.quotient_finite_of_isOpen B hb
  have hm : 0 < B.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
  let x := y^B.index
  have hx : q x = γ^B.index := (map_pow q y _).trans (congrArg (· ^ B.index) hy)
  have hi : Function.Injective (q.comp (cyclic x).subtype) :=
    cyclic_injective D hm hx hq fun _ _ _ a ha ↦ open_p_order hp (B.pow_index_mem y) a ha
  have hh := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr (B.pow_index_mem y))
    (B.isClosed_of_isOpen hb)
  obtain ⟨E,he⟩ := measured_section hq (A := cyclic x) (Subgroup.isClosed_topologicalClosure _)
    (cyclic_open (pair_of_levels D hc) hc' hm hq hx) hi hb hh
  have heq : (cyclic x).map q = cyclic (γ ^ B.index) := by
    have ht (z : Δ) : z ∈ cyclic z :=
      Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers z)
    apply le_antisymm
    · apply Subgroup.map_le_iff_le_comap.mpr
      apply Subgroup.topologicalClosure_minimal
      · exact Subgroup.zpowers_le.mpr (show q x ∈ cyclic (γ^B.index) by rw [hx]; exact ht _)
      exact (Subgroup.isClosed_topologicalClosure _).preimage hq
    apply Subgroup.topologicalClosure_minimal
    · exact Subgroup.zpowers_le.mpr ⟨x,Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x),hx⟩
    exact ((Subgroup.isClosed_topologicalClosure _).isCompact.image hq).isClosed
  refine ⟨E,?_⟩
  rw [he,heq]
  exact Subgroup.index_inf_le.trans (le_of_eq (congrArg (B.index * ·)
    (Subgroup.index_comap_of_surjective _ ho)))

end BUFM.Relative

end
end


-- Positive.SecondBase
section




/-! # The second finite test at an arithmetic level -/
noncomputable section
namespace BUFM.Polar
open CompactSupport Marked Characters FiniteTest Relative
universe u
variable {G Δ J : Type u} [Group G] [CommGroup Δ] [TopologicalSpace G] [IsTopologicalGroup G]
    {p n h : ℕ} {q : G →* Δ} {H : Subgroup G} {φ τ : J → G}


namespace Additional
variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] [CompactSpace D] {β : G →* D}
    {q₀ : D →* Δ} {B : Subgroup D} {d : ℕ}
set_option maxHeartbeats 1200000

variable [T2Space G] [CompactSpace q.ker] [H.Normal]

theorem make (E : Retraction q₀ B) (hc : Control p E.O)
    (hβ : Continuous β) (hs : Function.Surjective β) (hq : ∀ x, q x = q₀ (β x))
    (hB : B.comap β ≤ H)
    (hτ : ∀ j, q (τ j) = 1) (hr : residual p H ≤ q.ker)
    (hk : β.ker ≤ addInertia (residual p H) τ)
    (hz : Nat.card (D ⧸ core p E.O n) ≤ d)
    (hv : ∀ x, q₀ x = 1 → ∃ j, Characters.test p n E.O x = Characters.test p n E.O (β (φ j)))
    (hd : ∀ j, ∃ u, u ^ (h * d.factorial) = q (φ j)) :
    Nonempty (Additional p n h q H φ τ) := by
  haveI := finite_core hc n
  let f := QuotientGroup.mk' (residual p H)
  have hf : f.ker = residual p H := QuotientGroup.ker_mk' _
  refine ⟨⟨D,E.O,β,q₀,E.r,fun x hx ↦ hB (E.le hx),hτ,?_,?_⟩⟩
  · refine ⟨hc,⟨hs,hq,E.lift,E.neutral,E.inside⟩,hβ,E.continuous,?_,fun x ↦
      hv _ ((hq x.val).symm.trans x.property)⟩
    exact conjugate_generators (q₁ := f) (by rw [hf]; exact hr) hf.le (by rw [hf]; exact hk) hτ
  intro j
  obtain ⟨u,hu⟩ := hd j
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (Nat.card_pos (α := D ⧸ core p E.O n)) hz
  refine ⟨u^m,?_⟩
  rw [← pow_mul,← hu,hm]
  congr 1
  ac_rfl

end Additional
end BUFM.Polar

end
end


-- Positive.EnlargedTest
section


/-! # Passing the uniform test through deletion of inertia -/
noncomputable section
namespace BUFM.Polar
open CompactSupport Marked Characters FiniteTest Relative
universe u
variable {G Δ J : Type u} [Group G] [CommGroup Δ] [TopologicalSpace G] [IsTopologicalGroup G]
    {p n h : ℕ} {q : G →* Δ} {H : Subgroup G} {φ τ : J → G}


namespace Additional
variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] [CompactSpace D] {β : G →* D}
    {q₀ : D →* Δ} {B : Subgroup D} {d : ℕ}
set_option maxHeartbeats 1200000

variable {G₁ : Type u} [Group G₁] [TopologicalSpace G₁]
    [T2Space G₁] [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {g : G →* G₁} {f : G₁ →* D} {H₁ : Subgroup G₁}
    [CompactSpace q.ker] [H₁.Normal]

theorem enlarged (E : Retraction q₀ B) (hc : Control p E.O)
    (hg : Topology.IsQuotientMap g) (hf : Topology.IsQuotientMap f)
    (hq : ∀ x, q x = q₀ (f (g x)))
    (hH : H = H₁.comap g) (hH₁ : IsOpen (H₁ : Set G₁))
    (hB : B.comap f ≤ H₁)
    (hk : g.ker ≤ addInertia (residual p (H₁.comap g)) τ)
    (hr : f.ker = residual p H₁) (hτ : ∀ j, g (τ j) = 1)
    (hz : Nat.card (D ⧸ core p E.O n) ≤ d)
    (hv : ∀ x, q₀ x = 1 → ∃ j, Characters.test p n E.O x =
      Characters.test p n E.O (f (g (φ j))))
    (hd : ∀ j, ∃ u, u ^ (h * d.factorial) = q (φ j)) :
    Nonempty (Additional p n h q H φ τ) := by
  subst H
  haveI : CompactSpace (H₁.comap g) :=
    isCompact_iff_compactSpace.mp ((H₁.comap g).isClosed_of_isOpen
      (hH₁.preimage hg.continuous)).isCompact
  refine make (β := f.comp g) E hc (hf.continuous.comp hg.continuous)
    (hf.surjective.comp hg.surjective) hq (fun _ h ↦ hB h) ?_ ?_ ?_ hz hv hd
  · intro j
    rw [hq,hτ,map_one,map_one]
  · intro x hx
    have hm : g x ∈ residual p H₁ :=
      Relative.functor (W' := H₁) hg.continuous le_rfl hx
    rw [← hr] at hm
    rw [MonoidHom.mem_ker,hq,MonoidHom.mem_ker.mp hm,map_one]
  intro x hx
  apply pull_residual hg.continuous hg.surjective hk
  rw [← hr]
  exact hx

end Additional
end BUFM.Polar

end
end


-- Positive.PullSection
section


/-! # Pullback over a fixed finite quotient -/
noncomputable section
namespace BUFM.Relative
open CompactSupport Marked Induction
universe u
variable {G Δ : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [CommGroup Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ]
    {p m b : ℕ} [Fact p.Prime] {q : G →* Δ} {γ c : Δ} {K : Subgroup Δ} {x : G}
variable {A B : Subgroup G}


variable {H : Type u} [Group H] {Y : Subgroup H} {a : G →* H}
    [TotallyDisconnectedSpace G] [T2Space G] [Y.Normal]

theorem over_finite (hq : Continuous q) (ho : Function.Surjective q)
    (D : CyclicLevels K γ p) (hc : ∀ g ∈ K, g = 1 ∨ g = c) (hc' : c^2 = 1)
    (ha : Function.Surjective a) (hB : B = Y.comap a)
    (hb : IsOpen (B : Set G))
    (hp : ∀ O : OpenSubgroup G, O.toSubgroup ≤ B → FiniteTest.Control p O) :
    ∃ E : Retraction q B, FiniteTest.Control p E.O ∧
      E.O.toSubgroup.index ≤ Y.index * (cyclic (γ^Y.index)).index := by
  haveI : B.Normal := hB.symm ▸ (inferInstance : (Y.comap a).Normal)
  obtain ⟨E,he⟩ := index_section hq ho D hc hc' hb (hp ⟨B,hb⟩ le_rfl)
  have hi : B.index = Y.index := hB ▸ Subgroup.index_comap_of_surjective Y ha
  rw [hi] at he
  exact ⟨E,hp _ E.le,he⟩

end BUFM.Relative

end
end


-- Positive.StageBound
section



/-! # Retractions of uniformly bounded index at the first levels -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}


namespace Marking
open FiniteTest Filter
variable (N : Marking L p ρ C hS A)
set_option maxHeartbeats 1650000

def stage (m : ℕ) : Source (expand S (N.run.y m)) p (cut p ρ) :=
  let U := N.run.seq.U m
  let f := N.run.seq.free m
  { G := U.M.D
    π := U.M.r.comp U.D.π
    onto := U.M.onto.comp U.D.restricted.quotient
    E := { G := U.D.G
           π := U.D.π
           restricted := U.D.restricted
           β := U.M.r
           cont := U.M.onto.continuous
           fixed := fun _ ↦ rfl }
    a := N.M.a.comp f.b
    finite := N.M.finite.comp_continuous f.cont
    above := by
      intro x
      change N.M.a (f.b (U.M.r (U.D.π x))) = _
      rw [f.projection,← U.D.fixed]
      exact N.M.above x
    relative := by
      refine U.M.kernel.trans (congrArg (CompactSupport.residual p) ?_)
      ext x
      change N.M.a (U.D.β x) = 1 ↔ N.M.a (f.b (U.M.r x)) = 1
      rw [f.projection] }

abbrev indexBound := N.M.a.ker.index * (cyclic (N.γ ^ N.M.a.ker.index)).index
abbrev stageQ (m : ℕ) := N.V.q.comp (N.run.seq.free m).b

theorem stage_onto (m : ℕ) : Function.Surjective (N.run.seq.free m).b := by
  intro g
  obtain ⟨x,rfl⟩ := N.M.onto.surjective g
  exact ⟨(N.stage m).π x,((N.run.seq.free m).projection _).trans
    ((N.run.seq.U m).D.fixed _).symm⟩


end Marking
end BUFM.Primes

end
end


-- Positive.EnlargeStage
section



/-! # Combining the Frobenius congruence and the uniform bound -/
noncomputable section
namespace BUFM.Polar
open CompactSupport Matrix Pattern Dual Marked Characters Induction Filter Topology ResidualMarks
universe u
variable {ι Z k : Type u} [Group Z] [Fintype ι] [DecidableEq ι] [Field k]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* kˣ}
    {p : ℕ} [Fact p.Prime] {F : FixedBase d p} {J T U : Type u}
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    {L : T → Type u} {m : Words U L J} {X : LocalValues L d ν}
    {H₀ : Subgroup F.Γ} {N : Subgroup U} {v : U →* F.Γ} {e : U} {n loss : ℕ}
    {ρ : F.Γ →* Point d ν} {C : Type u} [Field C]
variable {K : ℕ → Subgroup U} {u : ℕ → U →* F.Γ}
    {root : ∀ i, ℕ → L i} {E : Cells P → Space P k}
    {ξ : Type u} [Finite ξ] {w : ξ → U}

    {v' : U →* F.Γ}
variable {J' G W : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Ω : Places G (T ⊕ (J ⊕ J') ⊕ W)} {s : Markers Ω}
    {M : MarkedLevel F H₀ m X e N v' n loss}
    {b : ℕ} {t : J' → F.wordKernel v}


namespace Enlargement
open FiniteTest Relative
variable (Y : Enlargement M s b t)
variable [CompactSpace U] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CompactSpace M.D] [IsTopologicalGroup M.D] [T2Space M.D]
  {a h r l : ℕ} {B : Subgroup M.D} {β : G →* F.Γ} {q₀ : M.D →* F.Δ}
set_option maxHeartbeats 1350000

include Y in
theorem stage [H₀.Normal] (hH : IsOpen (H₀ : Set F.Γ))
    (hw : Generates w) (he : β = M.β.comp Y.π)
    (hd : M.q₁.ker = residual p M.H)
    (hp : ∀ x, M.q x = q₀ (M.q₁ x)) (hB : B.comap M.q₁ ≤ M.H)
    (E : Retraction q₀ B) (hc : Control p E.O) (ha : E.O.toSubgroup.index ≤ a)
    (hr : r = bound p U a l)
    (hi : (F.wordKernel v).map (QuotientGroup.mk' (level U r)) =
      (F.wordKernel v').map (QuotientGroup.mk' (level U r)))
    (ht : ∀ z : F.wordKernel v, ∃ j, testAt r (F.wordKernel v).subtype z =
      testAt r (F.wordKernel v).subtype (t j))
    (hm : threshold p U a l ≤ b)
    (hx : ∀ j : J', ∃ u, u ^ (h * (threshold p U a l).factorial) =
      F.q (β (s.frob (.inr j)))) :
    Nonempty (Additional p l h (F.q.comp β) (H₀.comap β)
      (fun j : J' ↦ s.frob (.inr j)) (fun j : J' ↦ s.inertia (.inr j))) := by
  have hc' : Continuous β := he ▸ M.cont.comp Y.onto.continuous
  haveI : CompactSpace (F.q.comp β).ker := isCompact_iff_compactSpace.mp
    (isClosed_singleton.preimage (F.continuous.comp hc')).isCompact
  have hu : F.q.comp v' = q₀.comp M.p₀ := by
    ext x
    obtain ⟨z,hz⟩ := M.links.actual.surjective (M.p₀ x)
    exact (congrArg F.q (M.over _ _ hz.symm)).trans ((hp z).trans (congrArg q₀ hz))
  unfold FixedBase.wordKernel at hi
  rw [hu] at hi
  obtain ⟨hz,hv⟩ := deep_cover hw M.links.words.continuous M.links.words.surjective
    E.O hc ha hr hi ht hm (fun j : J' ↦ M.q₁ (Y.π (s.frob (.inr j)))) Y.new_frob
  refine Additional.enlarged E hc Y.onto M.links.actual ?_ ?_ (hH.preimage M.cont) hB
    Y.normal hd Y.new_inertia hz hv hx
  · intro x
    rw [he]
    exact hp _
  rw [he]
  rfl

end Enlargement
end BUFM.Polar

end
end


-- Positive.TestSection
section



/-! # A controlled splitting on the first ramification quotient -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}


namespace Marking
open FiniteTest Filter
variable (N : Marking L p ρ C hS A)
set_option maxHeartbeats 1650000
theorem stage_bound (m : ℕ) :
    ∃ E : Retraction (N.stageQ m) (N.stage m).a.ker,
      Control p E.O ∧ E.O.toSubgroup.index ≤ N.indexBound := by
  have hs : (expand S (N.run.y m)).Finite := hS.union (Set.finite_range _)
  exact over_finite (G := (N.stage m).G) (q := N.stageQ m)
    (Y := N.M.a.ker) (B := (N.stage m).a.ker)
    (N.V.cont.comp (N.run.seq.free m).cont) (N.V.onto.comp (N.stage_onto m))
    N.levels (fun _ h ↦ N.V.cases h) (real_square N.V.joint N.V.ec N.V.real)
    (N.stage_onto m) rfl ((N.stage m).finite.isOpen_fiber 1)
    ((N.stage m).control C.abelian hs)

end Marking
end BUFM.Primes

end
end


-- Positive.NextTest
section




/-! # A test on the marked quotient with the first ramification retained -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}


namespace Marking
open FiniteTest Filter
variable (N : Marking L p ρ C hS A)
set_option maxHeartbeats 1650000

variable {J' : Type u} [Fintype J'] (D : N.Second J') (W : N.G.Run (N.goals D))
    {i n h l : ℕ}

abbrev testLevel (l : ℕ) := bound p N.words.B.U N.indexBound l
abbrev testLimit (l : ℕ) := threshold p N.words.B.U N.indexBound l

abbrev Supplement (n h l : ℕ) :=
  let M := (N.append D W).levelAt n
  Nonempty (Additional p l h M.q M.H (fun j : J' ↦ M.s.frob (.inr j))
    (fun j : J' ↦ M.s.inertia (.inr j)))

def AgreesAt (l i : ℕ) : Prop :=
  let u := QuotientGroup.mk' (level N.words.B.U (N.testLevel l))
  (N.base.wordKernel N.run.v).map u = (N.base.wordKernel (N.run.seq.u i)).map u

def EnoughPowers (n h l : ℕ) : Prop :=
  let M := (N.append D W).levelAt n
  ∀ j : J', ∃ u, u ^ (h * (N.testLimit l).factorial) = M.q (M.s.frob (.inr j))

set_option maxHeartbeats 900000 in
theorem supplement_at
    (Y : Enlargement (N.levelAt i) ((N.append D W).levelAt n).s (n+1) D.t)
    (he : ((N.append D W).levelAt n).β = (N.levelAt i).β.comp Y.π)
    (hi : N.AgreesAt l i) (ht : D.Hits (N.testLevel l))
    (hm : N.testLimit l ≤ n+1) (hp : N.EnoughPowers D W n h l) :
    N.Supplement D W n h l := by
  haveI : TotallyDisconnectedSpace ((N.append D W).levelAt n).G :=
    (W.seq.U n).D.disc
  haveI : CompactSpace (N.levelAt i).D := (N.run.seq.U i).M.compact
  haveI : IsTopologicalGroup (N.levelAt i).D := (N.run.seq.U i).M.tg
  haveI : T2Space (N.levelAt i).D := (N.run.seq.U i).M.sep
  obtain ⟨E,hc,ha⟩ := N.stage_bound i
  refine Y.stage N.before.opened N.words.B.free.dense he
    (N.run.seq.U i).M.kernel ?_ ?_ E hc ha rfl hi ht hm hp
  · intro x
    exact congrArg N.V.q ((N.run.seq.free i).projection x).symm
  · intro g hg
    change N.M.a ((N.run.seq.free i).b ((N.run.seq.U i).M.r g)) = 1 at hg
    rw [(N.run.seq.free i).projection] at hg
    exact hg

end Marking
end BUFM.Primes

end
end


-- Positive.AllSecond
section



/-! # Second tests at all sufficiently deep arithmetic levels -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}


namespace Marking
open FiniteTest Filter
variable (N : Marking L p ρ C hS A)
set_option maxHeartbeats 1650000

variable {J' : Type u} [Fintype J'] (D : N.Second J') (W : N.G.Run (N.goals D))
    {i n h l : ℕ}

theorem eventual_agreement (l : ℕ) : ∀ᶠ i in atTop, N.AgreesAt l i := by
  haveI := Subgroup.quotient_finite_of_isOpen _ (level_open N.words.B.free.dense (N.testLevel l))
  have he := (N.run.tower N.data.points).move.eventually_same_limit N.words.B.free.dense
    (N.words.B.U ⧸ level N.words.B.U (N.testLevel l))
  exact he.mono fun i hi ↦ hi (QuotientGroup.mk' _)

theorem supplements (hW : N.Follows D W) (ht : D.Hits (N.testLevel l)) (hh : 0 < h) :
    ∀ᶠ n in atTop, N.Supplement D W n h l := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp (N.eventual_agreement l)
  let P := W.tower N.data.points
  have hp := P.move.powers P.move.unram (Nat.mul_pos hh (Nat.factorial_pos (N.testLimit l)))
  filter_upwards [hp,eventually_ge_atTop r,eventually_ge_atTop (N.testLimit l)]
    with n hn hn' hb
  obtain ⟨i,hi,Y,he,_⟩ := hW n
  refine N.supplement_at D W Y he (hr i ((hn'.trans (Nat.le_succ n)).trans hi.deep))
    ht (hb.trans (Nat.le_succ n)) ?_
  exact fun j ↦ (P.levels n).deep_marks hn (.inr j)

end Marking
end BUFM.Primes

end
end


-- BUFM.DirectRoute
section



/-! # Moving a spanning point using normality alone -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "Vars" => Position ξ ι T J
local notation "SeriesRing" => MvPowerSeries Vars Λ
local notation "baseMap" => MvPowerSeries.C Vars Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Flags Series Curves
variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    [Fintype T] [Fintype ξ] [Fintype J] [Finite Z] [CompactSpace U]
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField Λ) p]
    [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)]
    {F : FixedBase d p} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {root : ∀ i, ℕ → L i} {H₀ : Subgroup F.Γ}
    {E : Type u} [Field E] [IsAlgClosed E] [CharZero E] {e : U} {loss deg δ : ℕ}
    {z : Z} {ω : Z →* Oˣ} {D₀ n : T → ℕ}
    [Fintype (Cells P)] {X₀ : LocalValues L d ν}
    {ρ : F.Γ →* Point d (induced (residue Λ) ν)}
    (M : Tower F K m X₀ e H₀ v u root E loss)
    (hu : M.UniformReal z deg)
    (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (D : ResidualData F v H₀ m X₀ ρ)
    (hpair : (ρ (v e)).mat.val = perm (d.π (ρ (v e)).tag))
    (B : BlockPlan F X₀ root z)
    {A : Presentation w d ν K m a} (hA : A.AtResidual X₀ (ρ.comp v))
open Geometry
namespace Tower
include M hu CA norm D hpair B hA

open Incidence Path
variable {X : Type u} [TopologicalSpace X] {x : X}
    {W : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Finite (ResidueField W)] [CharP (ResidueField W) p] {π : W}
    [IsAdicComplete (Path.ideal π) W]
    {s : MvPowerSeries (Position ξ ι T J) Λ →+* W}
    {ys : Cells P → U} {a₀ r : ℕ}

set_option maxHeartbeats 1150000 in
theorem direct_route (N : Neighborhood x A.ideal) (hloc : NormalLocal Λ)
    {j : ℕ} (hj : ringKrullDim Λ = j)
    (hy : ∀ i, F.q (v (ys i)) = 1)
    (hp : Irreducible π) (hr : a₀*4 < r)
    (hs : Ideal.map s (maximalIdeal _) ≤ maximalIdeal W)
    (ht : A.ideal ≤ RingHom.ker s) {w₀ : Wˣ}
    (hv : s (A.raw.basisElement ys) = w₀.val * π^a₀)
    {t : Λ →+* W} (b : Two π (r+a₀*4) (s.comp baseMap) t) :
    ∃ f : SeriesRing →+* W, ∃ hf : A.ideal ≤ RingHom.ker f,
      Ideal.map f (maximalIdeal _) ≤ maximalIdeal W ∧
      (∀ y, f (baseMap y) = t y) ∧
      Move (Formal.image N s ht) (Formal.image N f hf) ∧ UniqueAt (Formal.image N f hf) := by
  obtain ⟨Y⟩ := hA.origin D.lc D.tags D.kernel D.cyclo
  obtain ⟨M',_⟩ := hA.tower M hu
  obtain ⟨σ,hd⟩ := Marked.select K A.dense
  have he : (ρ.comp v e).tag = z := (D.tags _).trans (M.arch_tag hu)
  have hb' : BlockPlan F X₀ root (ρ.comp v e).tag := he.symm ▸ B
  let cfg := hA.configuration hpair hb'
  haveI := residue_series (τ := Vars) (Λ := Λ)
  have co := M'.cofinal Y A.dense hd (ys := ys) hy (sharp := true) (fun _ ↦ ⟨cfg⟩)
  have hl (Q : Ideal SeriesRing) [Q.IsPrime] (hq : A.ideal ≤ Q)
      (hn : A.raw.basisElement ys ∉ Q) : NormalLocal (layer A.ideal Q) := by
    obtain ⟨_,_,_,hg⟩ := Presentation.regular M' Y hd (sharp := true) (fun _ ↦ ⟨cfg⟩)
      CA norm hj hq ⟨ys,hy,hn⟩
    exact (hg rfl).2.2.1 hloc
  exact Presentation.two_legs co hd N rfl hp
    (fun Q _ hq hn ↦ (hl Q hq hn).2.1) hr hs ht hv b

end Tower
end BUFM.Polar

end
end
