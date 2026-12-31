import CoreBatch00113
import CoreBatch00255
import BUFM.HeckeSubquotient
import CoreBatch00108
import CoreBatch00112
import CoreBatch00227
import CoreBatch00248
import CoreBatch00236
import CoreBatch00118


-- Positive.InducedFixedChart
section



/-! # Induced coordinates at the retained compact open subgroup -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Jacquet.Series PrefixMatrices
variable [Fintype J] [Fact p.Prime] {F : Type u} [Field F]
    [TopologicalSpace (localGL L ι k)] [IsTopologicalGroup (localGL L ι k)]
    {D : Frame (L k) ι n} {w ξ : F} {z x d : ι → F}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 145000

namespace InductionDatum
variable [CharZero F] (M : InductionDatum S k D w ξ)
    {Y : Type u} [Fintype Y] [DecidableEq Y]
    (C : Coordinates M.η ((L k).hyp ι) (S.localLevel k) Y) (hz : ∀ i, z i ≠ 0)

omit [Fact p.Prime] [Fintype J] [DecidableEq J] [DecidableEq Y] [Fintype Y] in
theorem chart : FixedChart ((M.rep hz).comp (S.localLevel k).subtype) (M.embed C hz) := by
  refine ⟨M.orders.inj M.gamma_ne hz C (S.local_le k) M.openLevel,le_antisymm ?_ ?_⟩
  · rintro _ ⟨v,rfl⟩ a
    exact M.orders.fixed_at M.gamma_ne hz C (S.local_le k) M.openLevel v _ a.prop
  · intro y hy
    refine ⟨(fun i ↦ y.val (C.x i).val),?_⟩
    exact (M.orders.read_at M.gamma_ne hz C (S.local_le k) M.openLevel _ y
      (fun g hg ↦ hy ⟨g,hg⟩) (fun _ ↦ rfl)).symm

omit [Fact p.Prime] [Fintype J] [DecidableEq J] in
theorem level_smooth : Smooth ((M.rep hz).comp (S.localLevel k).subtype) :=
  compact_smooth _ (M.compact.of_isClosed_subset
    ((S.localLevel k).isClosed_of_isOpen M.openLevel) (S.local_le k))

variable {Z : Type u} [Fintype Z] [DecidableEq Z] {R V : ι → Matrix Z Z F}
    {B : Matrix Y Z F}

/-- A subrepresentation with equivariant compact-level matrices. -/
def onSub (hj : 0 < j) (h : M.Graded d) (hx : ∀ i, x i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (hb : Compatible B R V (M.variableOp C x) (M.units C))
    (hi : Function.Injective B.mulVec) : Summand R V x d where
  H := localGL L ι k
  I := Y
  Z := Z
  C := M.orders.model C M.gamma
  T := M.plus C
  B := M.minus C
  U := M.units C
  ξ := ξ
  formula := M.orders.compact_formula C M.gamma
  next := M.forward_cosets C
  prev := M.backward_cosets C
  twist := M.nonzero
  nonzero := hx
  units := hd
  units_op := (M.matrices C hx).diagonal
  translations := fun _ hz ↦ M.prefix_units C hz hj
  geometric := fun _ hz ↦ M.geometric C hz hj h
  R := R
  S := V
  P := B
  Q := 1
  link := hb
  quot := ⟨fun i ↦ ⟨by simp [Link],(hb.uniformizer i).2.1,(hb.uniformizer i).2.1⟩,
     fun i ↦ ⟨by simp [Link],(hb.diagonal i).2.1,(hb.diagonal i).2.1⟩⟩
  emb := hi
  onto := fun v ↦ ⟨v,one_mulVec _⟩

end InductionDatum

end BUFM.Control.Panel

end
end


-- Positive.IntertwineMixed
section



/-! # Compatibility of normalized uniformizer and unit operators -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

variable {F W Y : Type u} [Field F] [AddCommGroup W] [Module F W]
    {D : Frame (L k) ι n} {r : localGL L ι k →* Module.End F W}
    [Fintype Y] [DecidableEq Y] {b : (Y → F) →ₗ[F] W}
    {q : ℕ} {T : ℕ → Matrix Y Y F} {U : ι → Matrix Y Y F}
    {w ξ : F} {x d ψ : ι → F}


set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000
namespace PrefixMatrices
variable {Z V : Type u} [Fintype Z] [DecidableEq Z] [AddCommGroup V] [Module F V]
    {r' : localGL L ι k →* Module.End F V} {c : (Z → F) →ₗ[F] V}
    {T' : ℕ → Matrix Z Z F} {U' : ι → Matrix Z Z F} {B : Matrix Z Y F}
    {a : W →ₗ[F] V} (h : PrefixMatrices D r b T U) (h' : PrefixMatrices D r' c T' U')
    (ha : ∀ g v, a (r g v) = r' g (a v)) (hb : ∀ v, c (B *ᵥ v) = a (b v))
    (hf : ∀ v, S.FixedAt k r (b v))

variable [Fintype J] [CharZero F] [Fact p.Prime]
    (hf' : ∀ v, S.FixedAt k r' (c v)) (hj : 0 < j) (hξ : ξ ≠ 0)

abbrev uniformOp (D : Frame (L k) ι n) (q : ℕ) (ξ : F) (T : ℕ → Matrix Y Y F) :=
  translate ξ (forward D.e q T) (backward D.e q T)

include h hf hj hξ

theorem uniform_unit (i : ι) : IsUnit (uniformOp D (P.q k) ξ T i) :=
  unit_translate (U := forward D.e (P.q k) T) (B := backward D.e (P.q k) T)
    (fun a ↦ h.translation hj hf _ (D.e a).isLt)
    (fun a ↦ h.translation hj hf _ (D.e a).isLt.le) hξ i

include h' ha hb hf'

theorem compatible : Compatible B (uniformOp D (P.q k) ξ T) U
    (uniformOp D (P.q k) ξ T') U' := by
  refine ⟨fun i ↦ ⟨?_,h.uniform_unit hf hj hξ _,h'.uniform_unit hf' hj hξ _⟩,
    fun i ↦ ⟨h.units_link h' ha hb i,h.diagonal _,h'.diagonal _⟩⟩
  have hl : (D.e i).val + 1 ≤ n := (D.e i).isLt
  have hi := ((h.adj_link h' ha hb hf hl (P.q k)).inv (h.translation hj hf _ hl)
    (h'.translation hj hf' _ hl)).mul (h.adj_link h' ha hb hf (D.e i).isLt.le (P.q k))
  rw [Link,uniformOp,uniformOp,translate,translate,Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (ξ • ·) hi

end PrefixMatrices

end BUFM.Control.Panel

end
end


-- Positive.FromPrincipal
section



/-! # The local calculation for any multiplicity of a subquotient -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Jacquet.Series PrefixMatrices
variable [Fintype J] [Fact p.Prime] {F : Type u} [Field F]
    [TopologicalSpace (localGL L ι k)] [IsTopologicalGroup (localGL L ι k)]
    {D : Frame (L k) ι n} {w ξ : F} {z x d : ι → F}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 145000

namespace InductionDatum
variable [CharZero F] (M : InductionDatum S k D w ξ)
    {W Z : Type u} [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    [Fintype Z] [DecidableEq Z] {c : (Z → F) →ₗ[F] W}
    {T : ℕ → Matrix Z Z F} {U : ι → Matrix Z Z F}

/-- A subrepresentation of the smooth principal series whose images
generate the given representation. No Hecke matrices enter this datum. -/
structure FromPrincipal (hx : ∀ i, x i ≠ 0) (r : localGL L ι k →* Module.End F W) where
  V : Type u
  [add : AddCommGroup V]
  [mod : Module F V]
  s : localGL L ι k →* Module.End F V
  a : V →ₗ[F] induced (M.χ hx)
  inj : Function.Injective a
  equiv : ∀ g v, a (s g v) = M.rep hx g (a v)
  I : Type u
  f : I → V →ₗ[F] W
  maps : ∀ i g v, f i (s g v) = r g (f i v)
  gen : Generated f

attribute [instance] FromPrincipal.add FromPrincipal.mod

theorem isotypic (hj : 0 < j) (h : M.Graded d) (hx : ∀ i, x i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (A : M.FromPrincipal hx r) (hc : FixedChart (r.comp (S.localLevel k).subtype) c)
    (hm : PrefixMatrices D r c T U) :
    Nonempty (Isotypic (uniformOp D (P.q k) ξ T) U x d) := by
  classical
  obtain ⟨Y,fY,⟨C⟩⟩ := M.coords
  have he : ∀ (g : S.localLevel k) v, A.a (A.s.comp (S.localLevel k).subtype g v) =
      (M.rep hx).comp (S.localLevel k).subtype g (A.a v) := fun g ↦ A.equiv g.val
  have hs := smooth_sub (M.level_smooth hx) A.a A.inj he
  have hk := M.chart C hx
  obtain ⟨X,fX,b,hb⟩ := FixedChart.exists_chart (hk.finite_sub A.inj he)
  obtain ⟨R,V,hr⟩ := chart_prefix hb D
  obtain ⟨B,hB⟩ := hb.restrict_matrix hk he
  have hl := hr.compatible (M.matrices C hx) A.equiv hB (chart_fixed hb) (M.fixed C hx) hj M.nonzero
  have hq : ∀ i (g : S.localLevel k) v, A.f i (A.s.comp (S.localLevel k).subtype g v) =
      r.comp (S.localLevel k).subtype g (A.f i v) := fun i g ↦ A.maps i g.val
  choose Q hQ using fun i ↦ hb.restrict_matrix hc (hq i)
  exact ⟨⟨X,uniformOp D (P.q k) ξ R,V,
    M.onSub C hj h hx hd hl (hb.injective A.inj hB),A.I,Q,
    fun i ↦ hr.compatible hm (A.maps i) (hQ i) (chart_fixed hb) (chart_fixed hc) hj M.nonzero,
    hb.spans hc hs A.gen hq hQ⟩⟩

end InductionDatum

end BUFM.Control.Panel

end
end


-- Positive.NormalizedExchange
section


/-! # The consecutive translations commute on the retained kernel -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

variable {F W Y : Type u} [Field F] [AddCommGroup W] [Module F W]
    {D : Frame (L k) ι n} {r : localGL L ι k →* Module.End F W}
    [Fintype Y] [DecidableEq Y] {b : (Y → F) →ₗ[F] W}
    {q : ℕ} {T : ℕ → Matrix Y Y F} {U : ι → Matrix Y Y F}
    {w ξ : F} {x d ψ : ι → F}

namespace PrefixMatrices
variable [Fintype J] [CharZero F] [Fact p.Prime]
    (h : PrefixMatrices D r b T U)

variable (hj : 0 < j) (hf : ∀ v, S.FixedAt k r (b v))
    (hs : Smooth (r.comp D.N.subtype))
include h hj hf hs

theorem exchange (i : ι) :
    forward D.e (P.q k) T i * backward D.e (P.q k) T i =
    backward D.e (P.q k) T i * forward D.e (P.q k) T i := by
  have ht := h.project (S.card k)
  have hc : Commute (Marked.twist (P.q k) (D.acts r) (Marked.next D.e i))
      (Marked.twist (P.q k) (D.acts r) (Marked.prev D.e i)) :=
    ((D.commutes r (Marked.next D.e i) (Marked.prev D.e i)).smul_left _).smul_right _
  apply Matrix.ext_of_mulVec_single
  intro a
  apply h.survives hj hf hs
  rw [← mulVec_mulVec,← mulVec_mulVec,ht.next,ht.prev,ht.prev,ht.next]
  exact LinearMap.congr_fun hc.eq _

theorem normalized (ξ : F) (i : ι) :
    ξ • backward D.e (P.q k) T i = uniformOp D (P.q k) ξ T i * forward D.e (P.q k) T i := by
  have ht : IsUnit (forward D.e (P.q k) T i) := h.translation hj hf _ (D.e i).isLt
  rw [uniformOp,translate,Matrix.smul_mul,Matrix.mul_assoc,← h.exchange hj hf hs i,
    ← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ht),Matrix.one_mul]

end PrefixMatrices

end BUFM.Control.Panel

end
end


-- Positive.PrincipalExchange
section


/-! # Uniformizer normalization on the subquotient with multiplicities -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Jacquet.Series PrefixMatrices
variable [Fintype J] [Fact p.Prime] {F : Type u} [Field F]
    [TopologicalSpace (localGL L ι k)] [IsTopologicalGroup (localGL L ι k)]
    {D : Frame (L k) ι n} {w ξ : F} {z x d : ι → F}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 145000

namespace InductionDatum
variable [CharZero F] (M : InductionDatum S k D w ξ)
    {W Z : Type u} [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    [Fintype Z] [DecidableEq Z] {c : (Z → F) →ₗ[F] W}
    {T : ℕ → Matrix Z Z F} {U : ι → Matrix Z Z F}

variable {hx : ∀ i, x i ≠ 0}

omit [Fintype J] [Fact p.Prime] [DecidableEq J] in
theorem FromPrincipal.smooth (A : M.FromPrincipal hx r) : Smooth (r.comp D.N.subtype) := by
  have hs : Smooth (A.s.comp D.N.subtype) :=
    smooth_sub (M.smooth hx) A.a A.inj (fun g ↦ A.equiv g.val)
  exact smooth_generated hs A.gen (fun i g ↦ A.maps i g.val)

theorem on_invariants (hj : 0 < j) (h : M.Graded d) (hx : ∀ i, x i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (A : M.FromPrincipal hx r) (hc : FixedChart (r.comp (S.localLevel k).subtype) c) :
    ∃ T U, PrefixMatrices D r c T U ∧
      (∀ i, ξ • backward D.e (P.q k) T i =
        uniformOp D (P.q k) ξ T i * forward D.e (P.q k) T i) ∧
      Nonempty (Isotypic (uniformOp D (P.q k) ξ T) U x d) := by
  obtain ⟨T,U,hm⟩ := chart_prefix hc D
  exact ⟨T,U,hm,hm.normalized hj (chart_fixed hc) (FromPrincipal.smooth M A) ξ,
    M.isotypic hj h hx hd A hc hm⟩

end InductionDatum

end BUFM.Control.Panel

end
end


-- Positive.DiagonalExchange
section


/-! # The normalized translations preserve every simultaneous type -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

variable {F W Y : Type u} [Field F] [AddCommGroup W] [Module F W]
    {D : Frame (L k) ι n} {r : localGL L ι k →* Module.End F W}
    [Fintype Y] [DecidableEq Y] {b : (Y → F) →ₗ[F] W}
    {q : ℕ} {T : ℕ → Matrix Y Y F} {U : ι → Matrix Y Y F}
    {w ξ : F} {x d ψ : ι → F}

namespace PrefixMatrices
variable [Fintype J] [CharZero F] [Fact p.Prime]
    (h : PrefixMatrices D r b T U)

variable (hj : 0 < j) (hf : ∀ v, S.FixedAt k r (b v))
    (hs : Smooth (r.comp D.N.subtype))
include h hj hf hs

theorem diagonal_exchange (ξ : F) (i z : ι) :
    Commute (U z) (uniformOp D (P.q k) ξ T i) := by
  have ht := h.project (S.card k)
  have hc (a : Axis ι n) : Commute (Marked.twist (P.q k) (D.acts r) (.inr z))
      (Marked.twist (P.q k) (D.acts r) a) :=
    ((D.commutes r (.inr z) a).smul_left _).smul_right _
  have he : Link (U z) (forward D.e (P.q k) T i) (forward D.e (P.q k) T i) := by
    apply Matrix.ext_of_mulVec_single
    intro a
    apply h.survives hj hf hs
    rw [← mulVec_mulVec,← mulVec_mulVec,ht.unit,ht.next,ht.next,ht.unit]
    exact LinearMap.congr_fun (hc _).eq _
  have hb : Link (U z) (backward D.e (P.q k) T i) (backward D.e (P.q k) T i) := by
    apply Matrix.ext_of_mulVec_single
    intro a
    apply h.survives hj hf hs
    rw [← mulVec_mulVec,← mulVec_mulVec,ht.unit,ht.prev,ht.prev,ht.unit]
    exact LinearMap.congr_fun (hc _).eq _
  have hu : IsUnit (forward D.e (P.q k) T i) := h.translation hj hf _ (D.e i).isLt
  change U z * _ = _ * U z
  rw [uniformOp,translate,Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg (ξ • ·) ((he.inv hu hu).mul hb)

end PrefixMatrices

end BUFM.Control.Panel

end
end


-- Positive.InducedOldType
section





/-! # The diagonal type inside the principal series at an old place -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Jacquet.Series PrefixMatrices
variable [Fintype J] [Fact p.Prime] {F : Type u} [Field F]
    [TopologicalSpace (localGL L ι k)] [IsTopologicalGroup (localGL L ι k)]
    {D : Frame (L k) ι n} {w ξ : F} {z x d : ι → F}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 145000

namespace InductionDatum
variable [CharZero F] (M : InductionDatum S k D w ξ)
    {Y : Type u} [Fintype Y] [DecidableEq Y]
    (C : Coordinates M.η ((L k).hyp ι) (S.localLevel k) Y) (hz : ∀ i, z i ≠ 0)

variable {a : ι → F} {y : Y → F}

theorem old_summand (hj : 0 < j) (h : M.Graded d) (hx : ∀ i, x i ≠ 0)
    (hd : ∀ i, d i ≠ 0) (hy : y ≠ 0) (he : ∀ i, M.units C i *ᵥ y = a i • y) :
    ∃ (Z : Type u) (_ : Fintype Z) (_ : DecidableEq Z) (_ : Nonempty Z)
      (T : ι → Matrix Z Z F), Nonempty (Isotypic T (fun i ↦ a i • 1) x d) := by
  have hr := M.matrices C hx
  have hu : ∀ i, IsUnit (M.variableOp C x i) :=
    hr.uniform_unit (M.fixed C hx) hj M.nonzero
  have hc : ∀ i z, Commute (M.units C z) (M.variableOp C x i) :=
    hr.diagonal_exchange hj (M.fixed C hx) (M.smooth hx) ξ
  obtain ⟨Z,fZ,dZ,nZ,B,T,hB,hi⟩ := diagonalType.compatible
    (show y ∈ diagonalType (M.units C) a from he) hy hc hr.diagonal hu
  exact ⟨Z,fZ,dZ,nZ,T,⟨(M.onSub C hj h hx hd hB hi).isotypic⟩⟩

theorem from_vector (hj : 0 < j) (h : M.Graded d) (hx : ∀ i, x i ≠ 0)
    (hd : ∀ i, d i ≠ 0) (v : induced (M.χ hx))
    (hv : v ≠ 0) (hf : ∀ g : S.localLevel k, M.rep hx g.val v = v)
    (he : ∀ i, M.rep hx (D.δ i) v = a i • v) :
    ∃ (Z : Type u) (_ : Fintype Z) (_ : DecidableEq Z) (_ : Nonempty Z)
      (T : ι → Matrix Z Z F), Nonempty (Isotypic T (fun i ↦ a i • 1) x d) := by
  classical
  obtain ⟨Y,fY,⟨C⟩⟩ := M.coords
  obtain ⟨y,rfl⟩ := (M.chart C hx).onto (v := v) hf
  have hn : y ≠ 0 := fun hy ↦ hv (by rw [hy,map_zero])
  apply M.old_summand C hj h hx hd hn
  intro i
  apply (M.matrices C hx).injective
  rw [← (M.matrices C hx).units,he,map_smul]

end InductionDatum

end BUFM.Control.Panel

end
end


-- Positive.PrefixIndex
section



/-! # Identifying coweights and the triangular normalization exponent -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

def width (e : ι ≃o Fin n) (a : ι) (t : Bool) :=
  if t then (e a).val + 1 else (e a).val

omit [Fintype ι] in
theorem width_le (e : ι ≃o Fin n) (a : ι) (t : Bool) : width e a t ≤ n := by
  cases t
  · exact (e a).isLt.le
  · exact (e a).isLt

omit [Fintype ι] in
theorem initial_iff (e : ι ≃o Fin n) (a : ι) (t : Bool) (z : ι) :
    Alcove.initial a t z ↔ (e z).val < width e a t := by
  cases t
  · exact e.lt_iff_lt.symm
  · exact e.le_iff_le.symm.trans Nat.lt_succ_iff.symm

theorem width_exp (e : ι ≃o Fin n) (a : ι) (t : Bool) :
    Alcove.exponent a t = triangles (width e a t) := by
  have he : (univ.filter (Alcove.initial a t)).card = width e a t := by
    have eq : univ.filter (Alcove.initial a t) = univ.filter (fun z ↦ (e z).val < width e a t) := by
      ext z
      simp [initial_iff e]
    rw [eq,← Fintype.card_subtype]
    exact (Fintype.card_congr (fineLeft e (width_le e a t))).trans (Fintype.card_fin _)
  simp only [Alcove.exponent,triangles,sum_range_id,he]

omit [Fintype ι] in
theorem chain_at (e : ι ≃o Fin n) (k : J) (a : ι) (t : Bool) :
    Alcove.chain (k,a) t = Pi.mulSingle (f:=fun _ : J ↦ Element ι) k (initialShift e (width e a t)) := by
  funext i
  by_cases hi : i = k
  · subst i
    rw [Pi.mulSingle_eq_same,Alcove.chain,initialShift]
    congr 1
    funext z
    simp [Alcove.rows,initial_iff e]
  rw [Pi.mulSingle_eq_of_ne hi]
  rw [Alcove.chain]
  ext <;> simp [Alcove.rows,translation,hi]

end BUFM.Control.Panel

end
end


-- Positive.PrefixEvaluation
section


/-! # Evaluating global coweight operators with the local upper representatives -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

include hk

theorem via_transversal {X : J → Element ι}
    (B : OrdinaryReps (kernelGroup S.χ) (monomials L X) I) (x : Y → O) (m : M) :
    S.atlas.op hk X x (Q.π m) = ∑ i, x (Q.π ((B.line i)⁻¹ • m)) := by
  obtain ⟨I',f,C,_,_,h⟩ := Classical.choose_spec (S.atlas.exists_op hk X)
  obtain ⟨e,v,hv⟩ := C.below.reindex B
  rw [Atlas.op,h]
  apply Fintype.sum_equiv e
  intro i
  change x (Q.π ((C.below.line i)⁻¹ • m)) = _
  rw [hv,_root_.mul_inv_rev,MulAction.mul_smul,(Common.right hk).1 _ (v i)]

theorem via_prefix (a : ι) (t : Bool) (hl : 0 < width D.e a t)
    (R : OrdinaryReps D.N (D.t (width D.e a t)) I) (x : Y → O) (m : M) :
    S.atlas.op hk (Alcove.chain (k,a) t) x (Q.π m) =
      ∑ i, x (Q.π ((enter L ι k (R.line i))⁻¹ • m)) := by
  obtain ⟨B,hB⟩ := S.repsAt D.small D.large D.shape hl (width_le D.e a t) R
  rw [chain_at D.e,via_transversal hk B]
  simp only [hB]

theorem empty_prefix [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    (ha : ∀ u : S.U, ∀ z, Q.π (u.val⁻¹ • z) = S.χ u • Q.π z)
    (a : ι) (t : Bool) (he : width D.e a t = 0) :
    S.atlas.op hk (Alcove.chain (k,a) t) = 1 := by
  have ht : initialShift D.e 0 = 1 := by
    ext <;> simp [initialShift,Alcove.translation]
  rw [chain_at D.e,he,ht,Pi.mulSingle_one]
  exact (S.atlas.action hk ha).braid.identity

end BUFM.Control.Panel

end
end


-- Positive.FullTorusFiltration
section


/-! # From the geometric lemma on the full torus to the marked quotient -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

variable {V : Type u} [AddCommGroup V] [Module F V] (r : (Matrix ι ι P.F)ˣ →* Module.End F V)

theorem full_norm (t : ι → P.Fˣ) : P.fullTorus ι t ∈ D.H.normalizer :=
  D.large.norm (s := P.fullTorus ι t) ⟨_,fun i ↦ (t i).ne_zero,Place.torus_matrix t⟩

def normalizedJacquet (t : ι → P.Fˣ) : Module.End F (D.quotient r) :=
  (D.halfModulus d hw t)⁻¹ • Torus.action r D.H _ (D.full_norm t)

theorem at_axis (a : Axis ι n) : D.normalizedJacquet d hw r (D.vector a) =
    (D.halfModulus d hw (D.vector a))⁻¹ • D.acts r a := by
  unfold normalizedJacquet acts
  congr 1
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (coinvKer r D.H).mkQ_surjective v
  change Torus.image r D.H (r (P.fullTorus ι (D.vector a)) x) =
    Torus.image r D.H (r (D.entry a) x)
  rw [D.vector_entry]

/-- The normalized torus filtration, as in Bernstein and Zelevinsky,
Ann. Sci. ENS (1977), Geometrical Lemma 2.12 for the two Borels. -/
structure TorusFiltration (χ : ι → P.Fˣ →* F) where
  space : ℕ → Submodule F (D.quotient r)
  length : ℕ
  perm : ℕ → Equiv.Perm ι
  unique : ∀ i j, i < j → j < length → perm i ≠ perm j
  zero : space 0 = ⊥
  top : space length = ⊤
  quotient : ∀ i < length, ∀ t, ∀ v ∈ space (i+1),
    D.normalizedJacquet d hw r t v - diagonalCharacter χ (perm i) t • v ∈ space i

def mark (T : D.TorusFiltration d hw r χ) :
    Marked.Filtration D.e (D.acts r) w (fun i ↦ χ i P.uniformizer)
      (fun i ↦ χ i (P.unitEmbed D.unit)) where
  sub := T.space
  count := T.length
  σ := T.perm
  no_rep := T.unique
  zero := T.zero
  full := T.top
  layers i hi a v hv := by
    have hn := ((Group.isUnit (D.vector a)).map (D.halfModulus d hw)).ne_zero
    have h := (T.space i).smul_mem (D.halfModulus d hw (D.vector a))
      (T.quotient i hi (D.vector a) v hv)
    rw [D.at_axis,LinearMap.smul_apply,smul_sub,smul_inv_smul₀ hn,smul_smul,
      D.normalized_value d hw χ (T.perm i) a] at h
    exact h

end Frame

end BUFM.Control.Panel

end
end


-- Positive.GeometricalLemma
section





/-! # The Borel case of the normalized geometric lemma as a literature input -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

def borelCharacter (χ : ι → P.Fˣ →* F) : P.standardB ι →* F :=
  (D.halfModulus d hw * diagonalCharacter χ 1).comp (P.diagonalMap ι)

def baseCharacter (χ : ι → P.Fˣ →* F) : P.standardB ι →* F :=
  D.borelCharacter d hw (fun i ↦ d.finitePart (χ i))

variable {γ z : ι → F} (hg : ∀ i, γ i ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hi : FactorsThrough (P.standardB ι) (P.hyp ι))

def varied (d : P.Valuation) (χ : ι → P.Fˣ →* F)
    (hg : ∀ i, γ i ≠ 0) (hz : ∀ i, z i ≠ 0) (i : ι) :=
  d.vary (div_ne_zero (hg i) (hz i)) (χ i)

theorem parameter (χ : ι → P.Fˣ →* F) :
    (d.orders hi).character (D.baseCharacter d hw χ) hg hz =
      D.borelCharacter d hw (varied d χ hg hz) := by
  ext b
  change (D.halfModulus d hw (P.diagonalMap ι b) *
      ∏ i, d.finitePart (χ i) (P.diagonalMap ι b i)) *
    (∏ i, (γ i / z i) ^ d.order (P.diagonalMap ι b i)) =
    D.halfModulus d hw (P.diagonalMap ι b) *
      ∏ i, (d.finitePart (χ i) (P.diagonalMap ι b i) *
        (γ i / z i) ^ d.order (P.diagonalMap ι b i))
  rw [prod_mul_distrib,mul_assoc]

theorem specialize (χ : ι → P.Fˣ →* F) (h : ∀ i, χ i P.uniformizer = γ i / z i) :
    (d.orders hi).character (D.baseCharacter d hw χ) hg hz = D.borelCharacter d hw χ := by
  rw [D.parameter]
  have ht : varied d χ hg hz = χ := funext fun i ↦ d.same _ _ (h i)
  rw [ht]

variable [TopologicalSpace P.Fˣ] [TopologicalSpace (Matrix ι ι P.F)ˣ]
    [IsTopologicalGroup (Matrix ι ι P.F)ˣ]

/-- Bernstein and Zelevinsky (1977), 2.12, with both Levi factors the
diagonal torus. This is a premise, not a Lean proof of the geometric lemma. -/
def GeometricalLemma : Prop :=
  ∀ χ : ι → P.Fˣ →* F, (∀ i, IsOpen ((χ i).ker : Set P.Fˣ)) →
    Nonempty (D.TorusFiltration d hw (Series.action (D.borelCharacter d hw χ)) χ)

theorem GeometricalLemma.apply (h : D.GeometricalLemma d hw)
    (χ : ι → P.Fˣ →* F) (hχ : ∀ i, IsOpen ((χ i).ker : Set P.Fˣ))
    (η : P.standardB ι →* F) (he : η = D.borelCharacter d hw χ) :
    Nonempty (Marked.Filtration D.e (D.acts (Series.action η)) w
      (fun i ↦ χ i P.uniformizer) (fun i ↦ χ i (P.unitEmbed D.unit))) := by
  subst η
  obtain ⟨e⟩ := h χ hχ
  exact ⟨D.mark d hw _ e⟩

end Frame

end BUFM.Control.Panel

end
end


-- Positive.BorelModel
section



/-! # Recovering the compact-model hypotheses from the Borel case -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Jacquet.Series PrefixMatrices
variable [Fintype J] [Fact p.Prime] {F : Type u} [Field F]
    [TopologicalSpace (localGL L ι k)] [IsTopologicalGroup (localGL L ι k)]
    {D : Frame (L k) ι n} {w ξ : F} {z x d : ι → F}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 145000

variable [CharZero F] [TopologicalSpace (L k).Fˣ] [IsTopologicalGroup (L k).Fˣ]
    {ψ : ι → (L k).Fˣ →* F}

/-- Topological data at one place and the two standard representation
theory inputs. The choice of square root is the one used in induction. -/
structure BorelModel (S : Levels P L ι) (k : J) [TopologicalSpace (localGL L ι k)]
    [IsTopologicalGroup (localGL L ι k)] [TopologicalSpace (L k).Fˣ]
    (D : Frame (L k) ι n) (w : F) where
  ord : (L k).Valuation
  openUnits : IsOpen {u | ord.order u = 0}
  compact : IsCompact ((L k).hyp ι : Set (localGL L ι k))
  compactN : IsCompact (D.N : Set (localGL L ι k))
  openLevel : IsOpen (S.localLevel k : Set (localGL L ι k))
  iwasawa : FactorsThrough ((L k).standardB ι) ((L k).hyp ι)
  square : w^2 = (P.q k : F)
  ne : w ≠ 0
  geometric : D.GeometricalLemma ord ne

namespace BorelModel
variable (B : BorelModel S k D w) (hξ : ξ ≠ 0)

def model (ψ : ι → (L k).Fˣ →* F) : InductionDatum S k D w ξ where
  B := (L k).standardB ι
  orders := B.ord.orders B.iwasawa
  η := D.baseCharacter B.ord B.ne ψ
  openLevel := B.openLevel
  compact := B.compact
  compactN := B.compactN
  square := B.square
  nonzero := hξ

omit [Fact p.Prime] [Fintype J] [DecidableEq J] in
theorem graded (ho : ∀ i, IsOpen ((ψ i).ker : Set (L k).Fˣ))
    (hd : ∀ i, ψ i ((L k).unitEmbed D.unit) = d i) :
    (B.model hξ ψ).Graded d := by
  intro z hz _
  let A := B.model hξ ψ
  let f := Frame.varied B.ord ψ A.gamma_ne hz
  have hf (i : ι) : IsOpen ((f i).ker : Set (L k).Fˣ) :=
    B.ord.vary_open _ _ B.openUnits (ho i)
  have h₀ : (fun i ↦ f i (L k).uniformizer) = A.psi z :=
    funext fun i ↦ B.ord.vary_value _ _
  have h₁ : (fun i ↦ f i ((L k).unitEmbed D.unit)) = d :=
    funext fun i ↦ (B.ord.vary_unit _ _ _).trans (hd i)
  have H := Frame.GeometricalLemma.apply D B.ord B.ne B.geometric f hf _
    (D.parameter B.ord B.ne A.gamma_ne hz B.iwasawa ψ)
  rw [h₀,h₁] at H
  exact H
end BorelModel

end BUFM.Control.Panel

end
end


-- Positive.LocalNonvanishing
section




/-! # Nonvanishing of the Jacquet module of the underlying local representation -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked
variable {A : Place.{u}}

open Jacquet.Series PrefixMatrices
variable [Fintype J] [Fact p.Prime] {F : Type u} [Field F]
    [TopologicalSpace (localGL L ι k)] [IsTopologicalGroup (localGL L ι k)]
    {D : Frame (L k) ι n} {w ξ : F} {z x d : ι → F}
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 145000

variable [CharZero F] {V W Z : Type u} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype Z] [DecidableEq Z]
    {r : localGL L ι k →* Module.End F V} {s₀ : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {v : Z → F}

omit [TopologicalSpace (localGL L ι k)] [IsTopologicalGroup (localGL L ι k)] in
theorem nonzero_jacquet (D : Frame (L k) ι n) (hj : 0 < j) (A : Copies r s₀)
    (h : Smooth (r.comp D.N.subtype))
    (hb : FixedChart (s₀.comp (S.localLevel k).subtype) b) (hv : v ≠ 0) :
    Nontrivial (D.quotient r) := by
  obtain ⟨T,U,ht⟩ := chart_prefix hb D
  have hinj := ht.survives hj (chart_fixed hb) (A.smooth _ h)
  apply A.survives D.H (w := b v)
  intro he
  apply hv
  apply hinj
  rw [map_zero]
  exact he

namespace InductionDatum
variable (M : InductionDatum S k D w ξ)

omit [Fact p.Prime] [Fintype J] [DecidableEq J] in
theorem of_embedding (hx : ∀ i, x i ≠ 0) (A : Copies r s₀) (η : M.B →* F)
    (he : M.χ hx = η)
    (a : V →ₗ[F] Series.induced η) (ha : Function.Injective a)
    (hf : ∀ g v, a (r g v) = Series.action η g (a v)) :
    Nonempty (M.FromPrincipal hx s₀) := by
  subst η
  exact ⟨⟨V,r,a,ha,hf,A.indices,A.map,A.intertwine,A.gen⟩⟩
end InductionDatum

end BUFM.Control.Panel

end
end


-- Positive.PrincipalCriterion
section


/-! # The principal-series case of the cuspidal support criterion -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

variable {V : Type u} [AddCommGroup V] [Module F V]
    [TopologicalSpace P.Fˣ] [TopologicalSpace (Matrix ι ι P.F)ˣ]
    [IsTopologicalGroup (Matrix ι ι P.F)ˣ] {r : (Matrix ι ι P.F)ˣ →* Module.End F V}

structure IrreducibleSmooth (r : (Matrix ι ι P.F)ˣ →* Module.End F V) : Prop where
  nonzero : Nontrivial V
  smooth : ∀ v, ∃ U : OpenSubgroup (Matrix ι ι P.F)ˣ, ∀ g ∈ U, r g v = v
  simple : ∀ X : Submodule F V, (∀ g, ∀ v ∈ X, r g v ∈ X) → X = ⊥ ∨ X = ⊤

omit [TopologicalSpace P.Fˣ] in
theorem IrreducibleSmooth.on_compact (h : IrreducibleSmooth (P := P) r)
    (N : Subgroup (Matrix ι ι P.F)ˣ) (hn : IsCompact (N : Set (Matrix ι ι P.F)ˣ)) :
    Smooth (r.comp N.subtype) := by
  letI : CompactSpace N := isCompact_iff_compactSpace.mp hn
  apply smooth_of_open
  intro v
  obtain ⟨U,hu⟩ := h.smooth v
  exact ⟨U.comap N.subtype continuous_subtype_val,fun g hg ↦ hu g.val hg⟩

structure PrincipalEmbedding (r : (Matrix ι ι P.F)ˣ →* Module.End F V)
    (χ : ι → P.Fˣ →* F) where
  smooth : ∀ i, IsOpen ((χ i).ker : Set P.Fˣ)
  map : V →ₗ[F] induced (D.borelCharacter d hw χ)
  inj : Function.Injective map
  equiv : ∀ g v, map (r g v) = Series.action (D.borelCharacter d hw χ) g (map v)

/-- Bernstein and Zelevinsky (1977), Proposition 2.3(a), Theorem 2.5
and Corollary 2.13(a), for the upper triangular Borel of GL. -/
def PrincipalCriterion : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module F V]
    (r : (Matrix ι ι P.F)ˣ →* Module.End F V), IrreducibleSmooth (P := P) r →
    Nontrivial (D.quotient r) →
    ∃ χ, Nonempty (D.PrincipalEmbedding d hw r χ)

end Frame

end BUFM.Control.Panel

end
end
