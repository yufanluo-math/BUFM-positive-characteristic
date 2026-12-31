import CoreBatch00273
import CoreBatch00112
import CoreBatch00272
import CoreBatch00122
import Positive.GenericDual
import CoreBatch00101
import BUFM.SpecialFlags
import CoreBatch00264
import CoreBatch00134
import CoreBatch00116
import Positive.AfterCM
import BUFM.ConjugateChart
import BUFM.FullCyclotomicInertia


-- BUFM.AnchoredBasis
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {ι R O : Type u} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {P : ι → ι → Prop}
set_option maxHeartbeats 850000
namespace PairedModel
open FlagSum
open Ordinary
variable [IsLocalRing R]
variable (A B : FlagSum.Chart P R) {X Y : Matrix ι ι R}


structure Anchored (l : ι → Bool) (P : ι → ι → Prop) (b : Bool) (R : Type u)
    [CommRing R] [IsLocalRing R] where
  U : GL ι R
  idx : Index ι
  parts : On (fun i j ↦ l i = l j) U.val
  order : ∀ i j, l i ≠ b → l j = b → idx j < idx i
  detect : ∃ a, (idx a).val = 0 ∧ ∀ i, l i = b → ∃ j, residue R (U.val j a) ≠ 0 ∧ P i j

namespace Anchored
variable {l : ι → Bool} {b : Bool} (C : Anchored l P b R)
    {k : Type u} [Field k] (f : ResidueField R →+* k)

def chart : Flags.Chart ι k := ⟨GeneralLinearGroup.map (f.comp (residue R)) C.U,C.idx⟩

theorem concat : Flags.Concatenated l b (C.chart f) := by
  refine ⟨fun i j h ↦ ?_,C.order⟩
  change f (residue R (C.U.val i j)) = 0
  rw [C.parts i j h,map_zero,map_zero]

theorem head : Flags.FixedHead l P b (C.chart f) := by
  obtain ⟨a,ha,hu⟩ := C.detect
  refine ⟨a,ha,fun i hi ↦ ?_⟩
  obtain ⟨j,hj,h⟩ := hu i hi
  exact ⟨j,fun e ↦ hj (f.injective (e.trans (map_zero f).symm)),h⟩

end Anchored

def tip (b : Bool) : Rows ι O := if b then left A.first else right B.first

omit [Fintype O] [DecidableEq O] in
theorem initial (b : Bool) : half (tip (O := O) A B b) = b ∧
    layers A B (tip (O := O) A B b) = 0 := by
  cases b
  · exact ⟨rfl,B.bottom _ B.mem⟩
  exact ⟨rfl,A.bottom _ A.mem⟩

theorem same_half :
    On (fun i j ↦ half i = half j) (join O (A.frame true) (B.frame true)).val := by
  rintro (i|a|i) (j|b|j) h <;> first | exact (h rfl).elim | rfl

theorem tip_covers [IsEmpty O] (b : Bool) (i : Rows ι O) (hi : half i = b) :
    ∃ j, residue R ((join O (A.frame true) (B.frame true)).val j (tip A B b)) ≠ 0 ∧
      parts P i j := by
  subst b
  rcases i with i|a|i
  · obtain ⟨j,hj,h⟩ := A.detect i
    exact ⟨left j,hj,h⟩
  · exact isEmptyElim a
  obtain ⟨j,hj,h⟩ := B.detect i
  exact ⟨right j,hj,h⟩

end PairedModel
end BUFM.Reduction

end
end


-- BUFM.TwoHeadChart
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing
universe u
variable {ι R O : Type u} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]
    {P : ι → ι → Prop}
set_option maxHeartbeats 850000
namespace PairedModel
open FlagSum
open Ordinary
variable [IsLocalRing R]
variable (A B : FlagSum.Chart P R) {X Y : Matrix ι ι R}


theorem stationary [IsEmpty O] (b : Bool) :
    ∃ C : Anchored (half (ι := ι) (O := O)) (parts P) b R,
      ∀ X Y : Matrix ι ι R, A.Fits X → B.Fits Y →
        Supports C.idx C.U (blocks O X Y) ∧ ((∀ i, A.rewritten X i i = 1) →
          (∀ i, B.rewritten Y i i = 1) → Inert C.U (blocks O X Y)) := by
  obtain ⟨hs,hd⟩ := initial (O := O) A B b
  obtain ⟨o,hz,ho,h⟩ := ranked half b _ hs _ hd
  refine ⟨⟨join O (A.frame true) (B.frame true),o,same_half A B,ho,
    ⟨_,hz,tip_covers A B b⟩⟩,fun X Y hx hy ↦ ⟨?_,fun hu hv ↦ join_inert A B hx hy hu hv true⟩⟩
  intro i j hn
  change ((join O (A.frame true) (B.frame true)).inv * blocks O X Y *
    (join O (A.frame true) (B.frame true)).val) i j = 0
  rw [join_conj]
  have hh := blocks_fit (A.fit hx true) (B.fit hy true) (fun i ↦ (o i).val)
    (fun i j hij ↦ h (left i) (left j) rfl hij)
    (fun i j hij ↦ h (right i) (right j) rfl hij)
  exact hh _ _ fun e ↦ hn (e.elim (fun he ↦ le_of_eq (congrArg o he))
    (fun he ↦ le_of_lt (show o i < o j from he)))

end PairedModel
end BUFM.Reduction

end
end


-- Positive.LocalBlocks
section



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
variable {w : RootIdeal F} {x : Place F} {g : G}
    (hj : Function.Injective j) (hf : ∀ d, j (e d) = V.emb d) (hN : P.Enclosed N)

open HalfAction FlagSum
variable {H : Subgroup G} [H.Normal] (L : RichDual (P.model T) H τ)
    (hH : H = (epsilon F p).ker.comap j)
variable {c : GK F} (ht : ∀ g, j (τ g) = c * j g * c⁻¹)

variable {k : ℕ} (hs : P.Small T j O τ η k N)


include hj hf hN L hH in
theorem on_coarse (hg : j g ∈ N.toSubgroup) :
    On (HalfAction.coarse (P.model T) H) (P.model T g) := by
  rintro ⟨i,a⟩ ⟨m,b⟩ hn
  rw [model,induced_apply,(P.local_shift T hj hf hN hg m).1]
  apply if_neg
  rintro rfl
  apply hn
  rw [P.orbit_positions T hf L hH]
  exact ⟨1,by simpa [send] using H.one_mem⟩

include hs in
omit [NumberField F] in
theorem paired_at (hg : j g ∈ N.toSubgroup) :
    PairedModel.matrix O (P.model T) τ η g =
      blocks O (P.model T g) (P.model T (τ g)⁻¹)ᵀ := by
  change blocks O _ ((η g).val • _) = _
  rw [hs.scalar _ hg,Units.val_one,one_smul]

include hj hf L hH ht hs in
theorem on_paired (hg : j g ∈ N.toSubgroup) :
    On (parts (HalfAction.coarse (P.model T) H))
      (blocks O (P.model T g) (P.model T (τ g)⁻¹)ᵀ) := by
  apply blocks_on (P.on_coarse T hj hf hs.encloses L hH hg)
  have he : j (τ g)⁻¹ ∈ N.toSubgroup := by
    rw [map_inv,ht]
    exact N.toSubgroup.inv_mem ((inferInstance : N.toSubgroup.Normal).conj_mem _ hg _)
  exact fun i k hn ↦ P.on_coarse T hj hf hs.encloses L hH he k i
    (fun h ↦ hn (L.coarse_eq.symm h))

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.PairedLocalCharts
section



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
variable {w : RootIdeal F} {x : Place F} {g : G}
    (hj : Function.Injective j) (hf : ∀ d, j (e d) = V.emb d) (hN : P.Enclosed N)

open HalfAction FlagSum
variable {H : Subgroup G} [H.Normal] (L : RichDual (P.model T) H τ)
    (hH : H = (epsilon F p).ker.comap j)
variable {c : GK F} (ht : ∀ g, j (τ g) = c * j g * c⁻¹)

variable {k : ℕ} (hs : P.Small T j O τ η k N)
open Ordinary
variable (hI : FullInertia F p) (hc : (epsilon F p).ker ≤ j.range)


def Preserves (j : G →* GK F) (N : OpenNormalSubgroup (GK F)) (w : RootIdeal F)
    (τ : G ≃* G) (η : G →* U.D.Dˣ)
    (o : Index (Rows (J × Fin n) O)) (Y : GL (Rows (J × Fin n) O) U.D.D) :=
  ∀ g ∈ localSlice j N w,
    Supports o Y (PairedModel.matrix O (P.model T) τ η g) ∧
      (g ∈ inertSlice j w → Inert Y (PairedModel.matrix O (P.model T) τ η g))

include hj hf L hH ht hs hc hI

theorem mobile_basis (hw : Above w x) (hx : (p : OK F) ∈ x.val)
    (o : Index (Rows (J × Fin n) O)) :
    ∃ Y : GL (Rows (J × Fin n) O) U.D.D,
      On (parts (HalfAction.coarse (P.model T) H)) Y.val ∧ P.Preserves T j N w τ η o Y := by
  obtain ⟨A,B,ha,hb⟩ := P.matching T hj hf hs.encloses L hH ht hI hc hw hx
  obtain ⟨Y,hy,h⟩ := flexible A B L.coarse_eq o
  refine ⟨Y,hy,fun g hg ↦ ?_⟩
  rw [P.paired_at T hs hg.2]
  have hv := h _ _ (P.on_paired T hj hf L hH ht hs hg.2) (ha g hg).1 (hb g hg).1
  exact ⟨hv.1,fun hi ↦ hv.2 ((ha g hg).2 hi) ((hb g hg).2 hi)⟩

theorem fixed_basis [IsEmpty O] (hw : Above w x) (hx : (p : OK F) ∈ x.val)
    (b : Bool) :
    ∃ C : Anchored (PairedModel.half (O := O)) (parts (HalfAction.coarse (P.model T) H)) b U.D.D,
      P.Preserves T j N w τ η C.idx C.U := by
  obtain ⟨A,B,ha,hb⟩ := P.matching T hj hf hs.encloses L hH ht hI hc hw hx
  obtain ⟨C,h⟩ := PairedModel.stationary (O := O) A B b
  refine ⟨C,fun g hg ↦ ?_⟩
  rw [P.paired_at T hs hg.2]
  have hv := h _ _ (ha g hg).1 (hb g hg).1
  exact ⟨hv.1,fun hi ↦ hv.2 ((ha g hg).2 hi) ((hb g hg).2 hi)⟩

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.LatticePlaces
section





set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction Polar Catalogue Catalogue.FullSpace Ordinary
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)
    (Z : SplitOver j τ W.emb σ c) (D : Small P T j O τ η k N)
variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

variable (hu : LocalChoice W σ N S₀ S) (hk : 1 ≤ k)


structure AtPlaces (r : Reps X (Rows (J × Fin n) O) U.D.D) : Prop where
  cont : ∀ i, Tame.TrivialLift (r i)
  values : ∀ i (g : X.oldGroup i), (r i g) = (Whole.lattice L E Z.source g.val).mat

include D hu hk in
omit [NumberField A] in
theorem at_places (X : Catalogue S T₀) (hl : AdicPoints (Whole.lattice L E Z.source)) :
    ∃ r : Reps X (Rows (J × Fin n) O) U.D.D, P.AtPlaces T L E Z r := by
  have hv := LocalChoice.trivial P T L E Z D hu hk (X := X)
  have ht (i : T₀) (g : X.oldGroup i) : (Whole.lattice L E Z.source g.val).tag = 1 :=
    congrArg Point.tag (hv i g)
  let r : Reps X (Rows (J × Fin n) O) U.D.D := fun i ↦
    { toFun g := (Whole.lattice L E Z.source g.val).mat
      map_one' := by rw [Subgroup.coe_one,map_one]; rfl
      map_mul' g y := by
        rw [Subgroup.coe_mul,map_mul,Point.positive _ _ (by rw [ht,map_one])] }
  refine ⟨r,fun i ↦ ⟨?_,fun g ↦ Units.ext ?_⟩,fun _ _ ↦ rfl⟩
  · exact fun m ↦ ((hl m).comp_continuous continuous_subtype_val).comp Point.mat
  · have hh := DFunLike.congr_fun (Whole.agreement L E Z.source) g.val
    have he := congrArg (fun x ↦ x.mat.val) hh
    change (residue U.D.D).mapMatrix (Whole.lattice L E Z.source g.val).mat.val = 1
    exact he.symm.trans (congrArg (fun x ↦ x.mat.val) (Whole.residual_of_level L E Z.source hk (hv i g)))

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- BUFM.AnchoredFamily
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing Ordinary Tame Polar Primes Catalogue Catalogue.FullSpace
universe u
variable {A : Type u} [Field A] {S : Set (Place A)} {T : Type u} {X : Catalogue S T}
    {p b : ℕ} [Fact p.Prime] {ι R O Λ : Type u} [CommRing R] [CommRing O]
    [Fintype ι] [DecidableEq ι] [CommRing Λ] [IsLocalRing R] [IsLocalRing Λ]
    {Y : FullSpace X p b ι O} {r : Reps X ι R} {Z : Y.Frames R}
set_option maxHeartbeats 850000
open PairedModel Flags
variable {V B : Type u} {d : T → ℕ} [Fintype T] [Fintype V] [Fintype B]
    {P : ι → ι → Prop} {l : ι → Bool} (M : Quartering d V B)
    {k : Type u} [Field k]


variable (C : ∀ i : Y.t, Anchored l P (M.side i) R)
    (j : ResidueField R →+* k)

open scoped Classical in
def anchoredCharts (C : ∀ i : Y.t, Anchored l P (M.side i) R)
    (j : ResidueField R →+* k) (t : T) : Flags.Chart ι k :=
  if h : t ∈ Y.t then (C ⟨t,h⟩).chart j else ⟨1,Fintype.equivFin ι⟩

omit [Fintype T] [Fintype V] [Fintype B] in
theorem anchored_at (i : Y.t) :
    anchoredCharts M C j i = (C i).chart j := by
  rw [anchoredCharts,dif_pos i.property]

omit [Fintype T] [Fintype V] [Fintype B] in
theorem fixed_charts (hm : ∀ v b, M.fixed v b ∈ Y.t) :
    M.Fixed l P (anchoredCharts M C j) := by
  constructor
  · intro v b
    let i : Y.t := ⟨_,hm v b⟩
    have h := (C i).concat j
    rw [← anchored_at] at h
    simpa only [i,(M.fixed_info v b).2] using h
  intro v b
  let i : Y.t := ⟨_,hm v b⟩
  have h := (C i).head j
  rw [← anchored_at] at h
  simpa only [i,(M.fixed_info v b).2] using h

variable (a : ∀ b, HalfOrder l b) (W : Y.Frames R)

def selectFrame (C : ∀ i : Y.t, Anchored l P (M.side i) R)
    (W : Y.Frames R) (i : Y.t) := if M.mobile i then W i else (C i).U

omit [Fintype T] [Fintype V] [Fintype B] in
theorem select_mobile (hw : ∀ i, On P (W i).val) (i : Y.t) (hi : M.mobile i = true) :
    On P (selectFrame M C W i).val := by
  rw [selectFrame,if_pos hi]
  exact hw i

omit [Fintype T] [Fintype V] [Fintype B] in
theorem select_fixed (i : Y.t) (hi : M.mobile i = false) :
    (anchoredCharts M C j i).U =
      GeneralLinearGroup.map (j.comp (residue R)) (selectFrame M C W i) := by
  rw [selectFrame,if_neg (by simp [hi]),anchored_at]
  rfl

omit [Fintype T] [Fintype V] [Fintype B] in
theorem select_aligned
    (hf : ∀ i : Y.t, AlignedFlag (actualInertia X i) (r i) (C i).idx (C i).U)
    (hg : ∀ i : Y.t, AlignedFlag (actualInertia X i) (r i) (a (M.side i)).idx (W i)) (i : Y.t) :
    AlignedFlag (actualInertia X i) (r i)
      (M.charts (anchoredCharts M C j) a P i).idx (selectFrame M C W i) := by
  rw [Quartering.charts,selectFrame,anchored_at]
  split
  · exact hg i
  exact hf i

end BUFM.Reduction

end
end


-- Positive.SplitAligned
section



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction Polar Catalogue Catalogue.FullSpace Ordinary
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)
    (Z : SplitOver j τ W.emb σ c) (D : Small P T j O τ η k N)
variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

variable (hu : LocalChoice W σ N S₀ S) (hk : 1 ≤ k)
variable {r : Reps X (Rows (J × Fin n) O) U.D.D} (hr : P.AtPlaces T L E Z r)
    (hf : ∀ d, j (e d) = V.emb d) (hH : H = (epsilon F p).ker.comap j)
    (hI : FullInertia F p) (hc : (epsilon F p).ker ≤ j.range)


include hu hr in
omit [NumberField A] in
theorem aligned {i : T₀} {o : Index (Rows (J × Fin n) O)}
    {Y : GL (Rows (J × Fin n) O) U.D.D}
    (hy : P.Preserves T j N (W.pullPrime (X.w i)) τ η o Y) :
    AlignedFlag (fun g : X.oldGroup i ↦ InertiaAt (X.w i) g.val) (r i) o Y := by
  have h (g : X.oldGroup i) : Supports o Y (r i g).val ∧
      (InertiaAt (X.w i) g.val → Inert Y (r i g).val) := by
    obtain ⟨hp,hn⟩ := hu.split _ (X.primes i).property _ (X.above i) _ g.property
    have hm : Z.part g.val ∈ localSlice j N (W.pullPrime (X.w i)) := by
      rw [localSlice,Subgroup.mem_comap,Z.pos hp]
      exact ⟨W.decomp_down g.property,hn⟩
    have hh := hy _ hm
    rw [hr.values i g,Whole.lattice_at L E Z.source hp]
    refine ⟨hh.1,fun hi ↦ hh.2 ?_⟩
    rw [inertSlice,Subgroup.mem_comap,Z.pos hp]
    exact W.inert_down hi
  exact ⟨fun x ↦ (h x).1,fun x ↦ (h x).2⟩

include hu hr hf D in
theorem unramifies {i : T₀} (hx : (p : OK A) ∉ (X.primes i).val.val)
    {g : X.oldGroup i} (hg : InertiaAt (X.w i) g.val) : r i g = 1 := by
  obtain ⟨hp,hn⟩ := hu.split _ (X.primes i).property _ (X.above i) _ g.property
  rw [hr.values i g,P.local_away T L E Z D hf hx (X.above i) hg hp hn]
  rfl
end IsolatingPrime
end BUFM.PositiveBG

end
end


-- BUFM.OddFramePlan
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing Ordinary Tame Polar Primes Catalogue Catalogue.FullSpace
universe u
variable {A : Type u} [Field A] {S : Set (Place A)} {T : Type u} {X : Catalogue S T}
    {p b : ℕ} [Fact p.Prime] {ι R O Λ : Type u} [CommRing R] [CommRing O]
    [Fintype ι] [DecidableEq ι] [CommRing Λ] [IsLocalRing R] [IsLocalRing Λ]
    {Y : FullSpace X p b ι O} {r : Reps X ι R} {Z : Y.Frames R}
set_option maxHeartbeats 850000
open PairedModel Flags
variable {V B : Type u} {d : T → ℕ} 
    {P : ι → ι → Prop} {l : ι → Bool} (M : Quartering d V B)
    {k : Type u} [Field k]
variable (a : ∀ b, HalfOrder l b)

def oddOrders (F : T → Flags.Chart ι k) (a : ∀ b, HalfOrder l b) (P : ι → ι → Prop) :=
  fun i ↦ (M.charts F a P i).idx

structure OddPlan (Y : FullSpace X p b ι O) (M : Quartering d V B) (P : ι → ι → Prop)
    (a : ∀ b, HalfOrder l b) (r : Reps X ι R) (j : ResidueField R →+* k) where
  charts : T → Flags.Chart ι k
  frames : Y.Frames R
  correct : M.Fixed l P charts
  mobile : ∀ i : Y.t, M.mobile i = true → On P (frames i).val
  fixed : ∀ i : Y.t, M.mobile i = false →
    (charts i).U = GeneralLinearGroup.map (j.comp (residue R)) (frames i)
  special : (withOrders Y (oddOrders M charts a P)).Special r frames
  weights : ∀ D : Y.Directions, ∀ w : Y.WeightIndex,
    prescribed (X := withOrders Y (oddOrders M charts a P)) D r frames w = 1

namespace OddPlan
variable {M a} [IsLocalRing O] {j : ResidueField R →+* ResidueField O}
    (D : OddPlan Y M P a r j)

abbrev space := withOrders Y (oddOrders M D.charts a P)

theorem indices (i : T) : D.space.idx i = (M.charts D.charts a P i).idx := rfl

theorem extend (f : R →+* Λ) [IsLocalHom f] (l₀ : O →+* Λ) [IsLocalHom l₀]
    (h : ∀ x, ResidueField.map l₀ (j (residue R x)) = residue Λ (f x)) (S₁ : D.space.Directions) :
    D.space.Special (extendReps f r) (Incidence.change f D.frames) ∧
    (∀ w, prescribed S₁ (extendReps f r) (Incidence.change f D.frames) w = 1) ∧
    (∀ i : D.space.t, M.mobile i = true → On P ((Incidence.change f D.frames i).val)) ∧
    (∀ i : D.space.t, M.mobile i = false → ∃ V : GL ι O,
      GeneralLinearGroup.map (residue O) V = (D.charts i).U ∧
      GeneralLinearGroup.map (residue Λ) (Incidence.change f D.frames i) =
        GeneralLinearGroup.map ((residue Λ).comp l₀) V) := by
  have hh := expanded_flags D.special f S₁ (D.weights S₁)
  exact ⟨hh.1,hh.2,fun i hi ↦ expanded_support (Y := Y) (Z := D.frames) f i (D.mobile i hi),
    fun i hi ↦ fixed_reduction j f l₀ h _ (D.fixed i hi)⟩

end OddPlan
end BUFM.Reduction

end
end


-- Positive.SiteChoices
section



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction Polar Catalogue Catalogue.FullSpace Ordinary
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)
    (Z : SplitOver j τ W.emb σ c) (D : Small P T j O τ η k N)
variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

variable (hu : LocalChoice W σ N S₀ S) (hk : 1 ≤ k)
variable {r : Reps X (Rows (J × Fin n) O) U.D.D} (hr : P.AtPlaces T L E Z r)
    (hf : ∀ d, j (e d) = V.emb d) (hH : H = (epsilon F p).ker.comap j)
    (hI : FullInertia F p) (hc : (epsilon F p).ker ≤ j.range)

variable {b : ℕ} {R : Type u} [CommRing R]
    {Y : FullSpace X p b (Rows (J × Fin n) O) R}
    (hY : Positioned Y)

include hu hr hf D hY

theorem special_of_frames {Z₁ : Y.Frames U.D.D}
    (h : ∀ i : Y.t, AlignedFlag (actualInertia X i) (r i) (Y.idx i) (Z₁ i)) :
    Y.Special r Z₁ ∧ ∀ (S₁ : Y.Directions) (w : Y.WeightIndex), prescribed S₁ r Z₁ w = 1 := by
  refine ⟨hY.special hr.cont h (fun i ↦ ?_),hY.weights hr.cont h⟩
  exact P.unramifies T L E Z D hu hr hf (hY.off_p i) (Y.away i).pair.inert

include hH hI hc

theorem mobile_place (i : Y.t) (o : Index (Rows (J × Fin n) O)) :
    ∃ B : GL (Rows (J × Fin n) O) U.D.D, On (parts (HalfAction.coarse (P.model T) H)) B.val ∧
      AlignedFlag (actualInertia X i) (r i) o B := by
  have hw := W.above_below (X.above i)
  have hx := (FieldView.residue_below (F := F) (X.primes i).val p).mpr (hY.on_p i)
  obtain ⟨B,hb,hy⟩ := P.mobile_basis T Z.faithful hf L hH Z.conj D hI hc hw hx o
  exact ⟨B,hb,P.aligned T L E Z hu hr hy⟩

theorem fixed_place [IsEmpty O] (i : Y.t) (a : Bool) :
    ∃ B : Anchored (PairedModel.half (O := O)) (parts (HalfAction.coarse (P.model T) H))
      a U.D.D, AlignedFlag (actualInertia X i) (r i) B.idx B.U := by
  have hw := W.above_below (X.above i)
  have hx := (FieldView.residue_below (F := F) (X.primes i).val p).mpr (hY.on_p i)
  obtain ⟨B,hy⟩ := P.fixed_basis T Z.faithful hf L hH Z.conj D hI hc hw hx a
  exact ⟨B,P.aligned T L E Z hu hr hy⟩

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.IntegralPlans
section




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction Polar Catalogue Catalogue.FullSpace Ordinary
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)
    (Z : SplitOver j τ W.emb σ c) (D : Small P T j O τ η k N)
variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

variable (hu : LocalChoice W σ N S₀ S) (hk : 1 ≤ k)
variable {r : Reps X (Rows (J × Fin n) O) U.D.D} (hr : P.AtPlaces T L E Z r)
    (hf : ∀ d, j (e d) = V.emb d) (hH : H = (epsilon F p).ker.comap j)
    (hI : FullInertia F p) (hc : (epsilon F p).ker ≤ j.range)

variable {b : ℕ} {R : Type u} [CommRing R]
    {Y : FullSpace X p b (Rows (J × Fin n) O) R}
    (hY : Positioned Y)

open Flags

include D hu hr hf hH hI hc hY

theorem mobile_plan :
    Nonempty (MobilePlan Y (parts (HalfAction.coarse (P.model T) H)) r) := by
  choose B hb h using fun i : Y.t ↦ P.mobile_place T L E Z D hu hr hf hH hI hc hY i (Y.idx i)
  have hu' := P.special_of_frames T L E Z D hu hr hf hY (Z₁ := B) h
  exact ⟨⟨B,hb,hu'.1,hu'.2⟩⟩

variable {V' B' : Type u} [IsLocalRing R]

theorem odd_plan [IsEmpty O] (M : Quartering Y.deg V' B')
    (hm : ∀ v b, M.fixed v b ∈ Y.t)
    (ι₀ : ResidueField U.D.D →+* ResidueField R) :
    ∃ a : ∀ b, HalfOrder (PairedModel.half (ι := J × Fin n) (O := O)) b,
      Nonempty (OddPlan Y M (parts (HalfAction.coarse (P.model T) H)) a r ι₀) := by
  have hx (b : Bool) : ∃ i : Rows (J × Fin n) O, PairedModel.half i = b := by
    cases b
    · exact ⟨right L.origin,rfl⟩
    exact ⟨left L.origin,rfl⟩
  let a := fun b ↦ Classical.choice (HalfOrder.choose _ (hx b))
  choose C hC using fun i : Y.t ↦ P.fixed_place T L E Z D hu hr hf hH hI hc hY i (M.side i)
  choose B hB hv using fun i : Y.t ↦ P.mobile_place T L E Z D hu hr hf hH hI hc hY i
    (a (M.side i)).idx
  let o := oddOrders M (anchoredCharts M C ι₀) a (parts (HalfAction.coarse (P.model T) H))
  have he := P.special_of_frames T L E Z D hu hr hf (hY.orders o)
    (Z₁ := selectFrame M C B) (select_aligned M C ι₀ a B hC hv)
  exact ⟨a,⟨⟨anchoredCharts M C ι₀,selectFrame M C B,fixed_charts M C ι₀ hm,
    select_mobile M C B hB,select_fixed M C ι₀ B,he.1,he.2⟩⟩⟩
end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.MeasuredLattice
section





set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance
variable {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] {V' : FieldView A K}
    (B : CMStep j τ W V' X)
    [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))]
    (D : Whole.Lock p j (P.model T) H τ η O)

open Primes.Marking Catalogue Catalogue.FullSpace
variable (hm : Small P T j O τ η D.n N) (hb : BadPlaces N p S₀)
    (hu : LocalChoice W B.sign N S₀ S)

include hm hb hu in
omit [NumberField K] in
theorem lattice_exact (hf : ∀ d, j (e d) = V.emb d) (hl : AdicPoints (Whole.lattice L E B.source)) :
    ExactLift (Whole.reduced L E B.source) S (Whole.lattice L E B.source) (RingHom.id _) := by
  refine ⟨hl,fun v hv ↦ LocalChoice.clear P T L E B.split hm hb hu hf
    (fun hp ↦ hv (hu.contains hb _ hp)),Whole.shared_tag L E B.source,fun x i m ↦ ?_⟩
  exact congrArg (fun z ↦ z.mat.val i m) (DFunLike.congr_fun (Whole.agreement L E B.source) x).symm

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.SpecialMinor
section



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance
variable {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] {V' : FieldView A K}
    (B : CMStep j τ W V' X)
    [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))]
    (D : Whole.Lock p j (P.model T) H τ η O)
open Primes.Marking Catalogue Catalogue.FullSpace
variable (hm : Small P T j O τ η D.n N) (hu : LocalChoice W B.sign N S₀ S)

include hm hu in
omit [NumberField K] in
theorem minor_bound {r : Reps X (Rows (J × Fin n) O) U.D.D}
    (hh : Whole.meets L E B.split D) (hr : P.AtPlaces T L E B.split r) :
    MinorBound p X (Whole.lattice L E B.source) r :=
  Whole.bound_at_places L E B.source (p := p) (n := D.n) (X := X) (r := r)
    D.reserve hh (LocalChoice.trivial P T L E B.split hm hu D.pos (X := X)) hr.values

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- Positive.ModelAfterCM
section




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace IsolatingPrime
variable (P : IsolatingPrime U V) (T : Transversal e J)
open HalfAction
variable {H : Subgroup G} [H.Normal] {k : ℕ}
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {σ : GK A →* ℤˣ} {c : GK A} {x : Place A} {l : RootIdeal A} {g : GK A}
    (L : RichDual (P.model T) H τ) (E : Multiplier H τ η O)

variable {S : Set (Place A)} {T₀ : Type u} {X : Catalogue S T₀}
    {S₀ : Set (Place F)}

open Polar Avoidance
variable {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] {V' : FieldView A K}
    (B : CMStep j τ W V' X)
    [Fintype (Cells (parts (O := O) (coarse (P.model T) H)))]
    (D : Whole.Lock p j (P.model T) H τ η O)
open Primes.Marking Catalogue Catalogue.FullSpace
variable (hm : Small P T j O τ η D.n N) (hb : BadPlaces N p S₀)
    (hu : LocalChoice W B.sign N S₀ S)
variable [TopologicalSpace G] [IsTopologicalGroup G]
    (hj : Topology.IsEmbedding j) (he : IsOpenMap e) (hη : IsLocallyConstant η)
    (hf : ∀ d, j (e d) = V.emb d) (hH : H = (epsilon F p).ker.comap j)


include hm hb hu hj he hη hf in
theorem after_base (hh : Whole.meets L E B.split D) :
    ∃ r : Reps X (Rows (J × Fin n) O) U.D.D, P.AtPlaces T L E B.split r ∧
      InfiniteModel p X (Whole.reduced L E B.source) (Whole.lattice L E B.source) (RingHom.id _) r := by
  have hl := P.continuous_lattice T L E B hj he hη
  obtain ⟨r,hr⟩ := P.at_places T L E B.split hm hu D.pos X hl
  exact ⟨r,hr,P.lattice_exact T L E B D hm hb hu hf hl,
    P.minor_bound T L E B D hm hu hh hr,hr.values,P.infinite_lattice T L E B⟩

include hm hb hu hj he hη hf hH in
theorem kept_model (hd : P.Retains T B D) :
    ∃ r : Reps X (Rows (J × Fin n) O) U.D.D, P.AtPlaces T L E B.split r ∧
      InfiniteModel p X (Whole.reduced L E B.source) (Whole.lattice L E B.source) (RingHom.id _) r :=
  P.after_base T L E B D hm hb hu hj he hη hf (P.admissible_kernel T L E B D hH hd)

end IsolatingPrime
end BUFM.PositiveBG

end
end


-- BUFM.LocalBlocks
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Curve.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace SinglePrime
variable (P : SinglePrime U V) (T : Transversal e J)
variable {w : RootIdeal F} {x : Place F} {g : G}
    (hj : Function.Injective j) (hf : ∀ d, j (e d) = V.emb d) (hN : P.Enclosed N)

open HalfAction FlagSum
variable {H : Subgroup G} [H.Normal] (L : DualHalf (P.model T) H τ)
    (hH : H = (epsilon F p).ker.comap j)
variable {c : GK F} (ht : ∀ g, j (τ g) = c * j g * c⁻¹)

variable {k : ℕ} (hs : P.Small T j O τ η k N)


include hj hf hN L hH in
theorem on_coarse (hg : j g ∈ N.toSubgroup) :
    On (HalfAction.coarse (P.model T) H) (P.model T g) := by
  rintro ⟨i,a⟩ ⟨m,b⟩ hn
  rw [model,induced_apply,(P.local_shift T hj hf hN hg m).1]
  apply if_neg
  rintro rfl
  apply hn
  rw [P.orbit_positions T hf L hH]
  exact ⟨1,by simpa [send] using H.one_mem⟩

include hs in
omit [NumberField F] in
theorem paired_at (hg : j g ∈ N.toSubgroup) :
    PairedModel.matrix O (P.model T) τ η g =
      blocks O (P.model T g) (P.model T (τ g)⁻¹)ᵀ := by
  change blocks O _ ((η g).val • _) = _
  rw [hs.scalar _ hg,Units.val_one,one_smul]

include hj hf L hH ht hs in
theorem on_paired (hg : j g ∈ N.toSubgroup) :
    On (parts (HalfAction.coarse (P.model T) H))
      (blocks O (P.model T g) (P.model T (τ g)⁻¹)ᵀ) := by
  apply blocks_on (P.on_coarse T hj hf hs.encloses L hH hg)
  have he : j (τ g)⁻¹ ∈ N.toSubgroup := by
    rw [map_inv,ht]
    exact N.toSubgroup.inv_mem ((inferInstance : N.toSubgroup.Normal).conj_mem _ hg _)
  exact fun i k hn ↦ P.on_coarse T hj hf hs.encloses L hH he k i
    (fun h ↦ hn (L.coarse_eq.symm h))

end SinglePrime
end BUFM.Reduction

end
end


-- BUFM.PairedLocalCharts
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
universe u v
variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Curve.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {G : Type u} [Group G] {j : G →* GK F} {e : GK U.K →* G}
    {J : Type u} [Fintype J] [DecidableEq J] {O : Type u} [Fintype O] [DecidableEq O]
    {τ : G ≃* G} {η : G →* U.D.Dˣ} {N : OpenNormalSubgroup (GK F)}
set_option maxHeartbeats 900000
namespace SinglePrime
variable (P : SinglePrime U V) (T : Transversal e J)
variable {w : RootIdeal F} {x : Place F} {g : G}
    (hj : Function.Injective j) (hf : ∀ d, j (e d) = V.emb d) (hN : P.Enclosed N)

open HalfAction FlagSum
variable {H : Subgroup G} [H.Normal] (L : DualHalf (P.model T) H τ)
    (hH : H = (epsilon F p).ker.comap j)
variable {c : GK F} (ht : ∀ g, j (τ g) = c * j g * c⁻¹)

variable {k : ℕ} (hs : P.Small T j O τ η k N)
open Ordinary
variable (hI : FullInertia F p) (hc : (epsilon F p).ker ≤ j.range)


def Preserves (j : G →* GK F) (N : OpenNormalSubgroup (GK F)) (w : RootIdeal F)
    (τ : G ≃* G) (η : G →* U.D.Dˣ)
    (o : Index (Rows (J × Fin n) O)) (Y : GL (Rows (J × Fin n) O) U.D.D) :=
  ∀ g ∈ localSlice j N w,
    Supports o Y (PairedModel.matrix O (P.model T) τ η g) ∧
      (g ∈ inertSlice j w → Inert Y (PairedModel.matrix O (P.model T) τ η g))

include hj hf L hH ht hs hc hI

theorem mobile_basis (hw : Above w x) (hx : (p : OK F) ∈ x.val)
    (o : Index (Rows (J × Fin n) O)) :
    ∃ Y : GL (Rows (J × Fin n) O) U.D.D,
      On (parts (HalfAction.coarse (P.model T) H)) Y.val ∧ P.Preserves T j N w τ η o Y := by
  obtain ⟨A,B,ha,hb⟩ := P.matching T hj hf hs.encloses L hH ht hI hc hw hx
  obtain ⟨Y,hy,h⟩ := flexible A B L.coarse_eq o
  refine ⟨Y,hy,fun g hg ↦ ?_⟩
  rw [P.paired_at T hs hg.2]
  have hv := h _ _ (P.on_paired T hj hf L hH ht hs hg.2) (ha g hg).1 (hb g hg).1
  exact ⟨hv.1,fun hi ↦ hv.2 ((ha g hg).2 hi) ((hb g hg).2 hi)⟩

theorem fixed_basis [IsEmpty O] (hw : Above w x) (hx : (p : OK F) ∈ x.val)
    (b : Bool) :
    ∃ C : Anchored (PairedModel.half (O := O)) (parts (HalfAction.coarse (P.model T) H)) b U.D.D,
      P.Preserves T j N w τ η C.idx C.U := by
  obtain ⟨A,B,ha,hb⟩ := P.matching T hj hf hs.encloses L hH ht hI hc hw hx
  obtain ⟨C,h⟩ := PairedModel.stationary (O := O) A B b
  refine ⟨C,fun g hg ↦ ?_⟩
  rw [P.paired_at T hs hg.2]
  have hv := h _ _ (ha g hg).1 (hb g hg).1
  exact ⟨hv.1,fun hi ↦ hv.2 ((ha g hg).2 hi) ((hb g hg).2 hi)⟩

end SinglePrime
end BUFM.Reduction

end
end
