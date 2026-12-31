import CoreBatch00248
import CoreBatch00244
import CoreBatch00241
import CoreBatch00236
import CoreBatch00113
import CoreBatch00108
import BUFM.HeckeIntertwining


-- Positive.MarkedFrame
section




/-! # Concrete torus elements at a split auxiliary place -/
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

structure Frame (A : Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] (n : ℕ) where
  e : ι ≃o Fin n
  N : Subgroup (Matrix ι ι A.F)ˣ
  H : Subgroup (Matrix ι ι A.F)ˣ
  small : TriangularLevel A.O N N
  large : FullUpper H
  clear : ∀ x : A.F, ∃ m : ℕ, A.π^m * x ∈ A.O
  unit : A.Oˣ

namespace Frame
variable (D : Frame A ι n)

def t (l : ℕ) := A.mono (initialShift D.e l)
def δ (a : ι) := A.torus (fun i ↦ if i = a then D.unit else 1)
def entry : Axis ι n → (Matrix ι ι A.F)ˣ :=
  Sum.elim (fun l ↦ D.t l.val) D.δ

theorem zero : D.t 0 = 1 := by
  apply Units.ext
  rw [t,initial_matrix]
  simp

def d (l : ℕ) : DiagonalForm (D.t l) where
  d i := if (D.e i).val < l then A.π else 1
  nonzero i := by split;exact A.nonzero;exact one_ne_zero
  read := initial_matrix _ _ _

theorem shape : Shape D.e A.π D.t := fun l _ _ ↦ ⟨D.d l, fun _ ↦ rfl⟩

def diag (a : Axis ι n) : DiagonalForm (D.entry a) := by
  cases a with
  | inl l => exact D.d _
  | inr i =>
    let y := fun z ↦ if z = i then D.unit else 1
    refine ⟨fun z ↦ (y z).val.val,?_,rfl⟩
    intro z h
    exact (y z).ne_zero (Subtype.ext h)

theorem comm (a b : Axis ι n) : Commute (D.entry a) (D.entry b) := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,(D.diag a).read,(D.diag b).read,
    diagonal_mul_diagonal,diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun _ ↦ mul_comm _ _)

theorem norm (a : Axis ι n) : D.entry a ∈ D.H.normalizer := D.large.norm (D.diag a)

theorem upper : D.N ≤ D.H := fun g h ↦ (D.large _).mpr ((D.small.upper g).mp h).2

variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    (r : (Matrix ι ι A.F)ˣ →* Module.End F W)

abbrev quotient := W ⧸ coinvKer r D.H
def acts (a : Axis ι n) : Module.End F (D.quotient r) :=
  Torus.action r D.H _ (D.norm a)
theorem commutes (a b : Axis ι n) : Commute (D.acts r a) (D.acts r b) :=
  Torus.commute _ _ (D.comm a b)

end Frame

end BUFM.Control.Panel

end
end


-- Positive.MarkedAction
section


/-! # From upper sums to diagonal operators on the actual Jacquet module -/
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
    {D : Frame A ι n} {r : (Matrix ι ι A.F)ˣ →* Module.End F W}
    [Fintype Y] [DecidableEq Y] {b : (Y → F) →ₗ[F] W}
    {q : ℕ} {T : ℕ → Matrix Y Y F} {U : ι → Matrix Y Y F}
    {w ξ : F} {x d ψ : ι → F}

/-- Matrices computed before normalization in a basis of invariant vectors. -/
structure PrefixMatrices (D : Frame A ι n)
    (r : (Matrix ι ι A.F)ˣ →* Module.End F W) (b : (Y → F) →ₗ[F] W)
    (T : ℕ → Matrix Y Y F) (U : ι → Matrix Y Y F) : Prop where
  injective : Function.Injective b
  empty : T 0 = 1
  sums : ∀ l, 0 < l → l ≤ n →
    ∃ (I : Type u) (_ : Fintype I) (R : OrdinaryReps D.N (D.t l) I),
      ∀ v, positiveSum r R (b v) = b (T l *ᵥ v)
  units : ∀ a v, r (D.δ a) (b v) = b (U a *ᵥ v)

namespace PrefixMatrices

def adjusted (q : ℕ) (T : ℕ → Matrix Y Y F) (l : ℕ) := (q : F)^triangles l • T l
def forward (e : ι ≃o Fin n) (q : ℕ) (T : ℕ → Matrix Y Y F) (a : ι) :=
  adjusted q T ((e a).val + 1)
def backward (e : ι ≃o Fin n) (q : ℕ) (T : ℕ → Matrix Y Y F) (a : ι) :=
  adjusted q T (e a).val

variable (h : PrefixMatrices D r b T U)
include h

theorem value (hq : Fintype.card A.K = q) (l : Fin (n+1)) (v : Y → F) :
    Torus.image r D.H (b (T l.val *ᵥ v)) =
      (q : F)^(l.val*(n-l.val)) • D.acts r (.inl l) (Torus.image r D.H (b v)) := by
  change _ = _ • Torus.image r D.H (r (D.t l.val) (b v))
  by_cases he : l.val = 0
  · rw [he,h.empty,one_mulVec,zero_mul,pow_zero,one_smul,D.zero,map_one,Module.End.one_apply]
  have hl := Nat.pos_of_ne_zero he
  have hu := Nat.le_of_lt_succ l.isLt
  obtain ⟨I,i,R,hR⟩ := h.sums _ hl hu
  have hc := (D.shape.contracts_index A.residueDigits D.small A.integral A.nonzero hl hu R).2
  rw [← hR,positive_value R (fun a ↦ Torus.fixed r (D.upper a.prop)),hc,hq,Nat.cast_pow]

theorem project (hq : Fintype.card A.K = q) :
    Jacquet.Projection ((Torus.image r D.H).comp b) (Marked.twist q (D.acts r))
      (Marked.next D.e) (Marked.prev D.e) Sum.inr
      (forward D.e q T) (backward D.e q T) U := by
  have he (l : Fin (n+1)) (v : Y → F) :
      Torus.image r D.H (b (adjusted q T l.val *ᵥ v)) =
        Marked.twist q (D.acts r) (.inl l) (Torus.image r D.H (b v)) := by
    rw [adjusted,smul_mulVec_assoc,map_smul,map_smul,h.value hq,smul_smul]
    rfl
  refine ⟨fun a ↦ he (D.e a).succ,fun a ↦ he (D.e a).castSucc,?_⟩
  intro a v
  change Torus.image r D.H (b (U a *ᵥ v)) = (1 : F) • Torus.image r D.H (r (D.δ a) (b v))
  rw [h.units,one_smul]

end PrefixMatrices


end BUFM.Control.Panel

end
end


-- Positive.GeometricAtKernel
section



/-! # The geometric calculation on a fixed level from its invariant functions -/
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

include h

omit [CharZero F] [Fintype J] [Fact p.Prime] [DecidableEq J] in
theorem diagonal (a : ι) : IsUnit (U a) := by
  apply mulVec_injective_iff_isUnit.mp
  intro v z he
  have hu : Function.Injective (r (D.δ a)) :=
    ((Module.End.isUnit_iff _).mp ((Group.isUnit (D.δ a)).map r)).1
  apply h.injective
  apply hu
  rw [h.units,h.units,he]

theorem translation (hj : 0 < j) (hf : ∀ v, S.FixedAt k r (b v))
    (l : ℕ) (hl : l ≤ n) : IsUnit (adjusted (P.q k) T l) := by
  have hv : IsUnit (T l) := by
    rcases l.eq_zero_or_pos with he|he
    · rw [he,h.empty];exact isUnit_one
    obtain ⟨I,i,R,ha⟩ := h.sums l he hl
    have hi := S.positive_unit hj D.small D.large D.shape he hl h.injective hf R (T l).mulVecLin ha
    exact mulVec_injective_iff_isUnit.mp ((Module.End.isUnit_iff _).mp hi).1
  rw [adjusted,Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr (P.pos k).ne'))).map _).mul hv

theorem survives (hj : 0 < j) (hf : ∀ v, S.FixedAt k r (b v))
    (smooth : Smooth (r.comp D.N.subtype)) :
    Function.Injective ((Torus.image r D.H).comp b) := by
  apply S.jacquet hj D.small D.large D.clear D.shape smooth h.injective hf
  intro l hl hu
  obtain ⟨I,i,R,he⟩ := h.sums l hl hu
  exact ⟨I,i,R,(T l).mulVecLin,he⟩

theorem geometric (hj : 0 < j) (hf : ∀ v, S.FixedAt k r (b v))
    (smooth : Smooth (r.comp D.N.subtype))
    (hw : w^2 = (P.q k : F)) (hξ : ξ ≠ 0) (hx : ∀ i, x i ≠ 0)
    (ha : ∀ i, ξ / x i = w^(n-1) * ψ i)
    (g : Marked.Filtration D.e (D.acts r) w ψ d) :
    Geometric (forward D.e (P.q k) T) (backward D.e (P.q k) T) U ξ x d := by
  have ht : w ≠ 0 := by
    intro he
    rw [he,pow_two,zero_mul] at hw
    exact Nat.cast_ne_zero.mpr (P.pos k).ne' hw.symm
  exact geometric_of_jacquet (h.survives hj hf smooth)
    (g.bruhat (D.commutes r) hw ht hξ hx ha) (h.project (S.card k))

end PrefixMatrices

end BUFM.Control.Panel

end
end


-- Positive.RetainedLocal
section



/-! # Projecting the retained level and its normalizing units to one place -/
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

variable {D : Frame (L k) ι n} [Fintype J] [Fact p.Prime]

namespace Levels

def localLevel (S : Levels P L ι) (k : J) : Subgroup (localGL L ι k) :=
  (kernelGroup S.χ).map (project L ι k)

omit [DecidableEq J] [Fintype J] [Fact p.Prime] in
theorem local_le (S : Levels P L ι) (k : J) : S.localLevel k ≤ (L k).hyp ι := by
  rintro _ ⟨_,⟨a,_,rfl⟩,rfl⟩
  exact Place.include_ordinary (Levels.entries a k)

omit [Fintype J] [Fact p.Prime] in
theorem diagonal_mem (S : Levels P L ι) (D : Frame (L k) ι n) (a : ι) :
    enter L ι k (D.δ a) ∈ S.U := by
  apply (S.membership _).mpr
  intro i
  rw [enter,MonoidHom.mulSingle_apply]
  by_cases hi : i = k
  · subst i
    rw [Pi.mulSingle_eq_same]
    exact Place.torus_ok _ _
  rw [Pi.mulSingle_eq_of_ne hi]
  exact Place.ordinary_one _

omit [DecidableEq J] [Fintype J] [Fact p.Prime] in
def diagUnit (D : Frame (L k) ι n) (a : ι) : (L k).hyp ι :=
  ⟨D.δ a,Place.include_ordinary (Place.torus_ok _ _)⟩

omit [Fintype J] [Fact p.Prime] in
theorem diagonal_normalizes (S : Levels P L ι) (D : Frame (L k) ι n) (a : ι) :
    D.δ a ∈ (S.localLevel k).normalizer := by
  apply Subgroup.le_normalizer_map
  refine ⟨_,?_,project_enter (D.δ a)⟩
  apply Subgroup.le_normalizer_map
  exact ⟨⟨_,S.diagonal_mem D a⟩,by rw [Subgroup.normalizer_eq_top];trivial,rfl⟩

omit [Fintype J] [Fact p.Prime] in
theorem local_upper (S : Levels P L ι) (D : Frame (L k) ι n) : D.N ≤ S.localLevel k :=
  fun a ha ↦ ⟨_,enter_upper S D.small ⟨a,ha⟩,project_enter a⟩

end Levels

end BUFM.Control.Panel

end
end


-- Positive.LevelPermutation
section


/-! # Stability of a sum of upper representatives at the full retained level -/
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

variable {D : Frame (L k) ι n} [Fintype J] [Fact p.Prime]

namespace Levels

omit [DecidableEq J] [Fintype J] [Fact p.Prime] in
theorem permutes {G : Type u} [Group G] {U : Subgroup G} {s : G}
    (R : OrdinaryReps U s I) (u : U) :
    ∃ e : Equiv.Perm I, ∀ i, ∃ v ∈ U, u.val * R.line i = R.line (e i) * v := by
  choose g v hv using fun i ↦ R.cover (u*R.c i)
  have h (i : I) : u.val * R.line i = R.line (g i) * (v i).val := by
    rw [OrdinaryReps.line,← mul_assoc]
    exact hv i
  have hi : Function.Injective g := by
    intro i j he
    apply R.unique i j ((v j)⁻¹*v i)
    change R.line i = R.line j * _
    apply mul_left_cancel (a:=u.val)
    rw [← mul_assoc,h,h,he,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_cancel_left]
  exact ⟨Equiv.ofBijective g ⟨hi,Finite.surjective_of_injective hi⟩,
    fun i ↦ ⟨_,(v i).prop,h i⟩⟩

theorem stable_sum (S : Levels P L ι) (D : Frame (L k) ι n)
    (hl : 0 < l) (hu : l ≤ n) (R : OrdinaryReps D.N (D.t l) I)
    (g : localGL L ι k) (h : g ∈ S.localLevel k) :
    ∃ e : Equiv.Perm I, ∀ i, ∃ v ∈ S.localLevel k, g * R.line i = R.line (e i) * v := by
  obtain ⟨y,hy,rfl⟩ := h
  obtain ⟨C,hC⟩ := S.repsAt D.small D.large D.shape hl hu R
  obtain ⟨e,he⟩ := permutes C ⟨y,hy⟩
  refine ⟨e,fun i ↦ ?_⟩
  obtain ⟨v,hv,eq⟩ := he i
  have ht := congrArg (project L ι k) eq
  simp only [map_mul,hC,project_enter] at ht
  exact ⟨_,⟨v,hv,rfl⟩,ht⟩

end Levels

end BUFM.Control.Panel

end
end


-- Positive.FrameLists
section



/-! # Uniform lists for all initial segments, including the empty segment -/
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

namespace Frame

structure ListAt (D : Frame A ι n) (l : ℕ) where
  I : Type u
  [finite : Fintype I]
  g : I → (Matrix ι ι A.F)ˣ
  zero : l = 0 → Fintype.card I = 1 ∧ ∀ i, g i = 1
  pos : 0 < l → ∃ R : OrdinaryReps D.N (D.t l) I, g = R.line

attribute [instance] ListAt.finite

def lists (D : Frame A ι n) (l : ℕ) : ListAt D l := by
  classical
  by_cases h : l = 0
  · exact ⟨ULift.{u} Unit,fun _ ↦ 1,fun _ ↦ ⟨by simp,fun _ ↦ rfl⟩,
      fun he ↦ False.elim (he.ne' h)⟩
  letI : DecidablePred (· ∈ Rectangle.initial D.e l) :=
    fun i ↦ inferInstanceAs (Decidable ((D.e i).val < l))
  let R := Rectangle.reps D.small (initial_lt D.e l) (D.d l) (fun _ ↦ rfl) A.residueDigits
  exact ⟨Entries (Rectangle.initial D.e l) A.K,R.line,fun hl ↦ False.elim (h hl),fun _ ↦ ⟨R,rfl⟩⟩

end Frame


end BUFM.Control.Panel

end
end


-- Positive.InductionDatum
section


/-! # Inducing data at one place in a fixed arithmetic level -/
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

/-- The inducing character before the unramified variables are inserted
includes the half-modulus. -/
structure InductionDatum (S : Levels P L ι) (k : J)
    [TopologicalSpace (localGL L ι k)] (D : Frame (L k) ι n)
    (w ξ : F) where
  B : Subgroup (localGL L ι k)
  orders : Orders B ((L k).hyp ι) ι
  η : B →* F
  openLevel : IsOpen (S.localLevel k : Set (localGL L ι k))
  compact : IsCompact ((L k).hyp ι : Set (localGL L ι k))
  compactN : IsCompact (D.N : Set (localGL L ι k))
  square : w^2 = (P.q k : F)
  nonzero : ξ ≠ 0

namespace InductionDatum
variable (M : InductionDatum S k D w ξ)

omit [Fact p.Prime] [Fintype J] [DecidableEq J] [IsTopologicalGroup (localGL L ι k)] in
include M in
theorem root_ne [CharZero F] : w ≠ 0 := by
  intro he
  have hh := M.square
  rw [he,pow_two,zero_mul] at hh
  exact Nat.cast_ne_zero.mpr (P.pos k).ne' hh.symm

def gamma (_M : InductionDatum S k D w ξ) (_ : ι) : F := ξ / w^(n-1)

omit [Fact p.Prime] [Fintype J] [DecidableEq J] [IsTopologicalGroup (localGL L ι k)] in
theorem gamma_ne [CharZero F] (i : ι) : M.gamma i ≠ 0 :=
  div_ne_zero M.nonzero (pow_ne_zero _ M.root_ne)

def psi (z : ι → F) (i : ι) : F := M.gamma i / z i

omit [Fact p.Prime] [Fintype J] [DecidableEq J] [IsTopologicalGroup (localGL L ι k)] in
theorem values [CharZero F] (z : ι → F) (i : ι) : ξ / z i = w^(n-1) * M.psi z i := by
  rw [psi,gamma,← mul_div_assoc,mul_div_cancel₀ _ (pow_ne_zero _ M.root_ne)]

omit [Fact p.Prime] [Fintype J] [DecidableEq J] in
theorem coords : ∃ (Y : Type u) (_ : Fintype Y),
    Nonempty (Coordinates M.η ((L k).hyp ι) (S.localLevel k) Y) :=
  coordinates M.η M.orders.split M.compact M.openLevel

end InductionDatum

end BUFM.Control.Panel

end
end


-- Positive.InvariantsAtLevel
section



/-! # Computing the Hecke operators in any basis of level invariants -/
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


set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 140000
variable [Fintype J] [Fact p.Prime]
    (h : FixedChart (r.comp (S.localLevel k).subtype) b)

include h

omit [Fintype J] [Fact p.Prime] [DecidableEq J] [Fintype Y] [DecidableEq Y] in
theorem chart_fixed (v : Y → F) : S.FixedAt k r (b v) :=
  fun a ha ↦ h.fixed v ⟨_,_,kernel_mem a ha,rfl⟩

theorem chart_sum (hl : 0 < l) (hu : l ≤ n) (R : OrdinaryReps D.N (D.t l) I) :
    ∃ A : Matrix Y Y F, ∀ v, positiveSum r R (b v) = b (A *ᵥ v) := by
  suffices ∀ v, positiveSum r R (b v) ∈ FixSpace (r.comp (S.localLevel k).subtype) by
    obtain ⟨M,hm⟩ := h.lift_matrix ((positiveSum r R).comp b) this
    exact ⟨M,fun v ↦ (hm v).symm⟩
  intro v u
  obtain ⟨e,he⟩ := S.stable_sum D hl hu R _ u.prop
  change r u.val (positiveSum r R (b v)) = _
  rw [positiveSum,LinearMap.sum_apply,map_sum]
  apply Fintype.sum_equiv e
  intro i
  obtain ⟨a,ha,eq⟩ := he i
  have hx : r a (b v) = b v := h.fixed v ⟨a,ha⟩
  rw [← Module.End.mul_apply,← map_mul,eq,map_mul,Module.End.mul_apply,hx]

omit [Fintype J] [Fact p.Prime] in
theorem chart_unit (D : Frame (L k) ι n) (a : ι) :
    ∃ A : Matrix Y Y F, ∀ v, r (D.δ a) (b v) = b (A *ᵥ v) := by
  suffices ∀ v, r (D.δ a) (b v) ∈ FixSpace (r.comp (S.localLevel k).subtype) by
    obtain ⟨M,hm⟩ := h.lift_matrix ((r (D.δ a)).comp b) this
    exact ⟨M,fun v ↦ (hm v).symm⟩
  intro v u
  let t := (D.δ a)⁻¹ * u.val * D.δ a
  have ht : t ∈ S.localLevel k := by
    simpa only [inv_inv] using (Subgroup.mem_normalizer_iff.mp
      ((S.localLevel k).normalizer.inv_mem (S.diagonal_normalizes D a)) u.val).mp u.prop
  have eq : u.val * D.δ a = D.δ a * t := by simp [t,mul_assoc]
  have hx : r t (b v) = b v := h.fixed v ⟨t,ht⟩
  change r u.val (r (D.δ a) (b v)) = _
  rw [← Module.End.mul_apply,← map_mul,eq,map_mul,Module.End.mul_apply,hx]

theorem chart_prefix (D : Frame (L k) ι n) :
    ∃ T U, PrefixMatrices D r b T U := by
  classical
  choose U hu using chart_unit h D
  have aux (l : ℕ) (hl : 0 < l ∧ l ≤ n) : ∃ (A : Matrix Y Y F)
      (I : Type u) (_ : Fintype I) (R : OrdinaryReps D.N (D.t l) I),
      ∀ v, positiveSum r R (b v) = b (A *ᵥ v) := by
    obtain ⟨R,_⟩ := (D.lists l).pos hl.1
    obtain ⟨M,hm⟩ := chart_sum h hl.1 hl.2 R
    exact ⟨M,_,inferInstance,R,hm⟩
  let T := fun l ↦ if hl : 0 < l ∧ l ≤ n then (aux l hl).choose else 1
  refine ⟨T,U,h.inj,by simp [T],?_,hu⟩
  intro l hl ht
  rw [show T l = _ from dif_pos (show 0 < l ∧ l ≤ n from ⟨hl,ht⟩)]
  exact (aux l ⟨hl,ht⟩).choose_spec

end BUFM.Control.Panel

end
end


-- Positive.PrincipalMatrices
section


/-! # Uniform matrices computed from the induced functions at all parameters -/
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

abbrev χ (hz : ∀ i, z i ≠ 0) := M.orders.character M.η M.gamma_ne hz
abbrev rep (hz : ∀ i, z i ≠ 0) := Series.action (M.χ hz)

def embed (C : Coordinates M.η ((L k).hyp ι) (S.localLevel k) Y) (hz : ∀ i, z i ≠ 0) :=
  M.orders.embed C (S.local_le k) M.openLevel M.gamma_ne hz

def operators (C : Coordinates M.η ((L k).hyp ι) (S.localLevel k) Y)
    (z : ι → F) (l : ℕ) := M.orders.sumMatrix C M.gamma z (D.lists l).g

def units (C : Coordinates M.η ((L k).hyp ι) (S.localLevel k) Y) (i : ι) :=
  Orders.unitMatrix C (Levels.diagUnit D i)

omit [Fact p.Prime] [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y] in
theorem fixed (v : Y → F) : S.FixedAt k (M.rep hz) (M.embed C hz v) :=
  fun a ha ↦ M.orders.fixed_at M.gamma_ne hz C (S.local_le k) M.openLevel v _
    ⟨_,kernel_mem a ha,rfl⟩

omit [Fact p.Prime] [Fintype J] [DecidableEq J] in
theorem smooth : Smooth ((M.rep hz).comp D.N.subtype) :=
  compact_smooth _ M.compactN

theorem matrices :
    PrefixMatrices D (M.rep hz) (M.embed C hz) (M.operators C z) (M.units C) := by
  refine ⟨M.orders.inj M.gamma_ne hz C (S.local_le k) M.openLevel,?_,?_,?_⟩
  · obtain ⟨hc,he⟩ := (D.lists 0).zero rfl
    exact M.orders.sum_identity C _ he hc _ _
  · intro l hl hu
    obtain ⟨R,hR⟩ := (D.lists l).pos hl
    refine ⟨_,inferInstance,R,fun v ↦ ?_⟩
    rw [operators,hR]
    exact M.orders.sum_action M.gamma_ne hz C (S.local_le k) M.openLevel R.line v
      (S.stable_sum D hl hu R)
  · intro a v
    exact M.orders.unit_action M.gamma_ne hz C (S.local_le k) M.openLevel
      (Levels.diagUnit D a) (S.diagonal_normalizes D a) v


end InductionDatum

end BUFM.Control.Panel

end
end


-- Positive.AtGeometricLemma
section



/-! # The local identity from the normalized filtration on the induced representation -/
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

/-- The geometric lemma for these characters, restricted to the diagonal
matrices actually used. -/
def Graded (M : InductionDatum S k D w ξ) (d : ι → F) : Prop :=
  ∀ z : ι → F, ∀ hz : ∀ i, z i ≠ 0, Function.Injective z →
    Nonempty (Marked.Filtration D.e (D.acts (M.rep hz)) w (M.psi z) d)

abbrev plus (z : ι → F) := forward D.e (P.q k) (M.operators C z)
abbrev minus (z : ι → F) := backward D.e (P.q k) (M.operators C z)
abbrev variableOp (z : ι → F) := translate ξ (M.plus C z) (M.minus C z)

omit [Fintype J] [DecidableEq J] [Fact p.Prime] [CharZero F] [Fintype Y]
    [IsTopologicalGroup (localGL L ι k)] in
theorem forward_cosets (a : ι) :
    (M.orders.model C M.gamma).cosets (fun z ↦ M.plus C z a) :=
  M.orders.sum_cosets C M.gamma (D.lists ((D.e a).val+1)).g _
omit [Fintype J] [DecidableEq J] [Fact p.Prime] [CharZero F] [Fintype Y]
    [IsTopologicalGroup (localGL L ι k)] in
theorem backward_cosets (a : ι) :
    (M.orders.model C M.gamma).cosets (fun z ↦ M.minus C z a) :=
  M.orders.sum_cosets C M.gamma (D.lists (D.e a).val).g _

include hz in
theorem prefix_units (hj : 0 < j) (a : ι) :
    IsUnit (M.plus C z a) ∧ IsUnit (M.minus C z a) :=
  ⟨(M.matrices C hz).translation hj (M.fixed C hz) _ (D.e a).isLt,
    (M.matrices C hz).translation hj (M.fixed C hz) _ (D.e a).isLt.le⟩

include hz in
theorem geometric (hj : 0 < j) (h : M.Graded d) (he : Function.Injective z) :
    Geometric (M.plus C z) (M.minus C z) (M.units C) ξ z d := by
  obtain ⟨g⟩ := h z hz he
  exact (M.matrices C hz).geometric hj (M.fixed C hz) (M.smooth hz)
    M.square M.nonzero hz (M.values z) g

theorem mixed [Infinite F] (hj : 0 < j) (h : M.Graded d)
    (hx : ∀ i, x i ≠ 0) (hd : ∀ i, d i ≠ 0) :
    Mixed (M.variableOp C x) (M.units C) x d := by
  have g : Model (M.plus C) (M.minus C) (M.units C) ξ d :=
    principal (M.orders.compact_formula C M.gamma) (M.forward_cosets C) (M.backward_cosets C)
      M.nonzero hd (M.matrices C hx).diagonal (fun _ hv ↦ M.prefix_units C hv hj)
      (fun _ hv ↦ M.geometric C hv hj h)
  exact g.mixed hx

end InductionDatum

end BUFM.Control.Panel

end
end


-- Positive.DiagonalParameters
section



/-! # Values of torus characters on the two sets of marked elements -/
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

def diagonalCharacter (χ : ι → P.Fˣ →* F) (σ : Equiv.Perm ι) : (ι → P.Fˣ) →* F where
  toFun t := ∏ i, χ (σ i) (t i)
  map_one' := by simp
  map_mul' t u := by simp [prod_mul_distrib]

namespace Frame
variable (D : Frame P ι n)
def cocharacter (l : ℕ) (i : ι) : P.Fˣ :=
  if (D.e i).val < l then P.uniformizer else 1

def markedUnit (a : ι) (i : ι) : P.Fˣ :=
  if i = a then P.unitEmbed D.unit else 1

def vector : Axis ι n → (ι → P.Fˣ) := Sum.elim (fun l ↦ D.cocharacter l.val) D.markedUnit

theorem vector_entry (a : Axis ι n) :
    P.fullTorus ι (D.vector a) = D.entry a := by
  apply Units.ext
  rw [Place.torus_matrix,(D.diag a).read]
  apply congrArg Matrix.diagonal
  funext i
  cases a with
  | inl l =>
    change (D.cocharacter l.val i).val = if (D.e i).val < l.val then P.π else 1
    rw [cocharacter]
    split <;> rfl
  | inr b =>
    change (D.markedUnit b i).val = (if i = b then D.unit else 1).val.val
    rw [markedUnit]
    split <;> rfl

theorem at_unit (χ : ι → P.Fˣ →* F) (σ : Equiv.Perm ι) (a : ι) :
    diagonalCharacter χ σ (D.markedUnit a) = χ (σ a) (P.unitEmbed D.unit) := by
  change (∏ i, χ (σ i) (D.markedUnit a i)) = _
  rw [prod_eq_single_of_mem a (mem_univ _)]
  · rw [markedUnit,if_pos rfl]
  intro i _ hi
  rw [markedUnit,if_neg hi,map_one]

theorem at_prefix (χ : ι → P.Fˣ →* F) (σ : Equiv.Perm ι) (hl : l ≤ n) :
    diagonalCharacter χ σ (D.cocharacter l) =
      ∏ i ∈ range l, Marked.coordinates D.e σ (fun a ↦ χ a P.uniformizer) i := by
  have ht : diagonalCharacter χ σ (D.cocharacter l) =
      ∏ i ∈ univ.filter (fun i ↦ (D.e i).val < l), χ (σ i) P.uniformizer := by
    rw [prod_filter]
    apply prod_congr rfl
    intro i _
    rw [cocharacter]
    split <;> simp
  rw [ht]
  refine prod_bij (fun i _ ↦ (D.e i).val) (fun _ h ↦ mem_range.mpr (mem_filter.mp h).2)
    (fun i _ j _ h ↦ D.e.injective (Fin.ext h)) ?_ ?_
  · intro i hi
    let a : Fin n := ⟨i,(mem_range.mp hi).trans_le hl⟩
    refine ⟨D.e.symm a, mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [D.e.apply_symm_apply]; exact mem_range.mp hi
    exact congrArg Fin.val (D.e.apply_symm_apply a)
  intro i _
  simp [Marked.coordinates,(D.e i).isLt]
end Frame

end BUFM.Control.Panel

end
end


-- Positive.IntertwinePrefixes
section



/-! # Equivariance of positive translations, with independently chosen transversals -/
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

include h h' ha hb

omit [DecidableEq J] in
theorem units_link (i : ι) : Link B (U i) (U' i) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  apply h'.injective
  rw [← mulVec_mulVec,← mulVec_mulVec,hb,← h.units,ha,← h'.units,hb]

include hf

omit [Fintype Z] [DecidableEq Z] h' ha hb in
theorem sum_eq (hl : 0 < l) (hu : l ≤ n) (R : OrdinaryReps D.N (D.t l) I)
    (v : Y → F) : positiveSum r R (b v) = b (T l *ᵥ v) := by
  obtain ⟨A,f,R',he⟩ := h.sums l hl hu
  obtain ⟨e,n',hn'⟩ := R.reindex R'
  rw [← he,positiveSum,positiveSum,LinearMap.sum_apply,LinearMap.sum_apply]
  apply Fintype.sum_equiv e
  intro i
  rw [hn',map_mul,Module.End.mul_apply,Levels.fixed_upper (hf v) D.small]

theorem link (hl : l ≤ n) : Link B (T l) (T' l) := by
  rcases l.eq_zero_or_pos with he|he
  · rw [he,h.empty,h'.empty]
    exact Link.one
  obtain ⟨I,f,R,hR⟩ := h'.sums l he hl
  apply Matrix.ext_of_mulVec_single
  intro i
  apply h'.injective
  rw [← mulVec_mulVec,← mulVec_mulVec,hb,← hR,hb,← h.sum_eq hf he hl R,
    positiveSum,positiveSum,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ ha _ _

theorem adj_link (hl : l ≤ n) (q : ℕ) :
    Link B (adjusted q T l) (adjusted q T' l) := by
  rw [Link,adjusted,adjusted,Matrix.mul_smul,Matrix.smul_mul,
    show B * T l = T' l * B from h.link h' ha hb hf hl]

end PrefixMatrices

end BUFM.Control.Panel

end
end


-- Positive.BorelModulus
section


/-! # Computing the square root of the upper Borel modulus on cocharacters -/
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

def modAxis (a : ι) : P.Fˣ →* F where
  toFun x := w^(-Torus.exponent (D.e a) * d.order x)
  map_one' := by rw [d.toDiscrete.one,mul_zero,zpow_zero]
  map_mul' x y := by rw [d.mul,mul_add,zpow_add₀ hw]

def halfModulus := diagonalCharacter (D.modAxis d hw) 1

theorem half_unit (a : ι) : D.halfModulus d hw (D.markedUnit a) = 1 := by
  rw [halfModulus,at_unit]
  simp only [modAxis,MonoidHom.coe_mk,OneHom.coe_mk,d.zero_units,mul_zero,zpow_zero]

theorem half_prefix (hl : l ≤ n) :
    D.halfModulus d hw (D.cocharacter l) = (w^(l*(n-l)))⁻¹ := by
  rw [halfModulus,D.at_prefix _ _ hl]
  induction l with
  | zero => simp
  | succ l ih =>
    have h₀ : l < n := hl
    rw [prod_range_succ,ih h₀.le,Marked.coordinates,dif_pos h₀,Equiv.Perm.one_apply]
    change _ * w^(-Torus.exponent (D.e (D.e.symm ⟨l,h₀⟩)) * d.order P.uniformizer) = _
    rw [D.e.apply_symm_apply,d.uniformizer,mul_one,← Torus.exponent_diff]
    rw [zpow_neg,zpow_sub₀ hw,zpow_natCast,zpow_natCast,inv_div]
    field_simp

theorem normalized_value (χ : ι → P.Fˣ →* F) (σ : Equiv.Perm ι) (a : Axis ι n) :
    D.halfModulus d hw (D.vector a) * diagonalCharacter χ σ (D.vector a) =
      Marked.component D.e σ w (fun i ↦ χ i P.uniformizer) (fun i ↦ χ i (P.unitEmbed D.unit)) a := by
  cases a with
  | inl j =>
    change D.halfModulus d hw (D.cocharacter j.val) * diagonalCharacter χ σ (D.cocharacter j.val) = _
    rw [D.half_prefix d hw (Nat.le_of_lt_succ j.isLt),D.at_prefix χ σ (Nat.le_of_lt_succ j.isLt)]
    rfl
  | inr i =>
    change D.halfModulus d hw (D.markedUnit i) * diagonalCharacter χ σ (D.markedUnit i) = _
    rw [D.half_unit,D.at_unit,one_mul]
    rfl

end Frame

end BUFM.Control.Panel

end
end
