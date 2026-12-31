import CoreBatch00106
import CoreBatch00108
import BUFM.OrdinaryPlace
import BUFM.SpecialFlags
import BUFM.Cosets
import BUFM.SeedFlags
import BUFM.GroupRingCharacters
import CoreBatch00105
import BUFM.SpanDeterminant
import BUFM.Trace
import BUFM.GoodAtSplit
import BUFM.DeepTranslations
import BUFM.HeckeIntertwining
import BUFM.TopSpace
import BUFM.CombinedProjection
import BUFM.ProjectedSums
import BUFM.PolarGroup


-- BUFM.FlexibleChart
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


def layers (A B : FlagSum.Chart P R) : Rows ι O → ℕ
  | .inl i => A.height i
  | .inr (.inr j) => B.height j
  | .inr (.inl _) => 0

def Supports (o : Index ι) (U : GL ι R) (X : Matrix ι ι R) : Prop :=
  On (fun i j ↦ o i ≤ o j) (U.inv * X * U.val)

def Inert (U : GL ι R) (X : Matrix ι ι R) : Prop :=
  ∀ i, (U.inv * X * U.val) i i = 1

theorem join_fits (ha : A.Fits X) (hb : B.Fits Y) (b : Bool) :
    On (grades (layers A B)) ((join O (A.frame b) (B.frame b)).inv * blocks O X Y *
      (join O (A.frame b) (B.frame b)).val) := by
  rw [join_conj]
  exact blocks_fit (A.fit ha b) (B.fit hb b) _ (fun _ _ h ↦ h) (fun _ _ h ↦ h)

theorem join_inert (ha : A.Fits X) (hb : B.Fits Y)
    (hu : ∀ i, A.rewritten X i i = 1) (hv : ∀ i, B.rewritten Y i i = 1) (b : Bool) :
    Inert (join O (A.frame b) (B.frame b)) (blocks O X Y) := by
  rw [Inert,join_conj]
  exact blocks_diag (fun i ↦ (A.diagonal ha b i).trans (hu i))
    (fun i ↦ (B.diagonal hb b i).trans (hv i))

theorem flexible [IsNoetherianRing R] (hP : Equivalence P) (o : Index (Rows ι O)) :
    ∃ V : GL (Rows ι O) R, On (parts P) V.val ∧
      ∀ X Y : Matrix ι ι R, On (parts P) (blocks O X Y) → A.Fits X → B.Fits Y →
        Supports o V (blocks O X Y) ∧ ((∀ i, A.rewritten X i i = 1) →
          (∀ i, B.rewritten Y i i = 1) → Inert V (blocks O X Y)) := by
  obtain ⟨V,hv,h⟩ := refine_basis (parts_equiv hP) o (layers A B)
    (join O A.B B.B) (blocks_on A.support B.support)
  refine ⟨V,hv,fun X Y hXY hx hy ↦ ?_⟩
  have hh := h _ hXY (join_fits A B hx hy false)
  exact ⟨hh.1,fun hu hw ↦ hh.2 (join_inert A B hx hy hu hw false)⟩

end PairedModel
end BUFM.Reduction

end
end


-- BUFM.FlagDescent
section


set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing Ordinary Tame Polar PairedModel
universe u
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    {ι R : Type u} [CommRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 850000

/-- The two properties of a flag that can be checked on the original
decomposition and inertia groups, before passing to the pro-p quotient. -/
structure AlignedFlag (I : G → Prop) (r : G →* GL ι R) (o : Index ι) (B : GL ι R) : Prop where
  upper : ∀ x, Supports o B (r x).val
  inertia : ∀ x, I x → Inert B (r x).val

/-- The inertia subgroup of the quotient, and the torsion coordinate
of a local Demushkin presentation. -/
structure Identified (A : AtP p G) (I : G → Prop) : Prop where
  lift : ∀ y ∈ A.I, ∃ x, I x ∧ A.pr x = y
  torsion : A.tor ∈ A.I

namespace AlignedFlag
variable {A : AtP p G} {I : G → Prop} {r : G →* GL ι R} {o : Index ι} {B : GL ι R}
    [Finite (ResidueField R)] [IsNoetherianRing R] [CharP (ResidueField R) p]
    (h : AlignedFlag I r o B) (hr : TrivialLift r) (ha : Identified A I)
include h hr ha

theorem on_inertia {x : G} (hx : A.inInertia x) (i : ι) :
    (transport B⁻¹ r x).val i i = 1 := by
  obtain ⟨y,hy,he⟩ := ha.lift (A.pr x) hx
  obtain ⟨v,⟨_,hv⟩,_⟩ := A.pro.factor hr
  have hu : r x = r y := by rw [← hv,MonoidHom.comp_apply,MonoidHom.comp_apply,he]
  change (B.inv * (r x).val * B.val) i i = 1
  rw [hu]
  exact h.inertia y hy i

theorem standard : A.InBasis o r B := by
  refine ⟨⟨hr.1.transport_by _,fun g ↦ Units.ext ?_⟩,fun x ↦ h.upper x,?_⟩
  · exact transported_residue B⁻¹ (fun x ↦ congrArg Units.val (hr.2 x)) g
  exact h.on_inertia hr ha (by rw [AtP.inInertia,A.gen_eq]; exact ha.torsion)

end AlignedFlag
end BUFM.Reduction

end
end


-- BUFM.PositionedSpace
section

set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction
open Matrix Pattern IsLocalRing Ordinary Tame Polar Primes Catalogue Catalogue.FullSpace
universe u
variable {A : Type u} [Field A] {S : Set (Place A)} {T : Type u} {X : Catalogue S T}
    {p b : ℕ} [Fact p.Prime] {ι R O : Type u} [CommRing R] [CommRing O]
    [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 850000

abbrev actualInertia (X : Catalogue S T) (i : T) :=
  fun g : X.oldGroup i ↦ InertiaAt (X.w i) g.val

structure Positioned (Y : FullSpace X p b ι O) : Prop where
  on_p : ∀ i : Y.t, (p : OK A) ∈ (X.primes i).val.val
  off_p : ∀ i : Y.s, (p : OK A) ∉ (X.primes i).val.val
  identified : ∀ i : Y.t, Identified (Y.ord i) (actualInertia X i)

def withOrders (Y : FullSpace X p b ι O) (o : T → Index ι) : FullSpace X p b ι O :=
  { Y with idx := o }

namespace Positioned
variable {Y : FullSpace X p b ι O} (h : Positioned Y)

theorem orders (o : T → Index ι) (h : Positioned Y) : Positioned (withOrders Y o) :=
  ⟨h.on_p,h.off_p,h.identified⟩

variable {r : Reps X ι R} {Z : Y.Frames R}
    [IsLocalRing R] [Finite (ResidueField R)] [IsNoetherianRing R] [CharP (ResidueField R) p]
    (hr : ∀ i, TrivialLift (r i))
    (hf : ∀ i : Y.t, AlignedFlag (actualInertia X i) (r i) (Y.idx i) (Z i))
include h hr hf

theorem special (ha : ∀ i : Y.s, r i (Y.away i).τ = 1) : Y.Special r Z :=
  ⟨hr,fun i ↦ (hf i).standard (hr i) (h.identified i),ha⟩

theorem weights (D : Y.Directions) (w : Y.WeightIndex) : prescribed D r Z w = 1 :=
  (hf w.1).on_inertia (hr w.1) (h.identified w.1)
    ((D w.1).inert ((D w.1).basis w.2.2)) _

end Positioned
end BUFM.Reduction

end
end


-- Positive.OrdinaryReindex
section



/-! # Carrying an ordinary flag through an arbitrary change of order -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Pattern Polar Ordinary Primes Catalogue Catalogue.FullSpace 
variable {ι T K R O : Type u} [Field K] {S : Set (Place K)} {L : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing O]
    {p b : ℕ} [Fact p.Prime] {X : FullSpace L p b ι O}
    {Z : X.Frames R} {r : Reps L ι R} {S₀ : X.Directions}


def reorder (Z : GL ι R) (a : Equiv.Perm ι) : GL ι R :=
  Z * ⟨perm a,perm a.symm,perm_reverse a,perm_reverse a.symm⟩

theorem reorder_entry (Z : GL ι R) (a : Equiv.Perm ι) (M : Matrix ι ι R) (i j : ι) :
    ((reorder Z a).inv * M * (reorder Z a).val) i j = (Z.inv * M * Z.val) (a i) (a j) := by
  change ((perm a.symm : Matrix ι ι R) * Z.inv * M * (Z.val * (perm a : Matrix ι ι R))) i j = _
  rw [← mul_assoc,perm_apply,mul_assoc,mul_assoc,mul_assoc]
  simp [Matrix.mul_apply,Pattern.perm,ite_mul,Equiv.eq_symm_apply]

def relabel (Z : X.Frames R) (o : T → Index ι) : (withOrders X o).Frames R :=
  fun j ↦ reorder (Z j) ((o j).trans (X.idx j).symm)

variable {M : X.Matrices R} {a : X.WeightIndex → R}
theorem relabel_flag (h : FlaggedPoint S₀ M a Z) (o : T → Index ι) :
    FlaggedPoint (X := withOrders X o) S₀ M a (relabel Z o) := by
  constructor
  · intro j g i k hik
    rw [relabel,reorder_entry]
    apply h.stable
    simpa [upper,rankOf,withOrders] using hik
  · intro j i
    rw [relabel,reorder_entry]
    exact h.tor j _
  intro j k i
  rw [relabel,reorder_entry,h.param]
  simp [withOrders]

end BUFM.PositiveBG

end
end


-- Positive.SameOrdinary
section



/-! # Independence of the ordered weights from row labels -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Pattern Polar Ordinary Primes Catalogue Catalogue.FullSpace 
variable {ι T K R O : Type u} [Field K] {S : Set (Place K)} {L : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing O]
    {p b : ℕ} [Fact p.Prime] {X : FullSpace L p b ι O}
    {Z : X.Frames R} {r : Reps L ι R} {S₀ : X.Directions}


variable [IsLocalRing R]

theorem relabel_special (h : X.OrdinaryBasis r Z) (S₀ : X.Directions) (o : T → Index ι) :
    (withOrders X o).OrdinaryBasis r (relabel Z o) ∧
      prescribed (X := withOrders X o) S₀ r (relabel Z o) = prescribed S₀ r Z := by
  have h' := relabel_flag (h.flag S₀) o
  obtain ⟨hu,he⟩ := (flag_iff (fun _ _ ↦ rfl) h.cont).mp h'
  exact ⟨⟨h.cont,hu⟩,he⟩

theorem relabel_distinct (h : X.OrdinaryBasis r Z) (hw : X.distinctWeights (prescribed S₀ r Z))
    (o : T → Index ι) :
    (withOrders X o).distinctWeights (prescribed (X := withOrders X o) S₀ r (relabel Z o)) := by
  rw [(relabel_special h S₀ o).2]
  exact hw

end BUFM.PositiveBG

end
end


-- BUFM.ClassicalWeights
section




/-! # Fixed twists and the group-ring convention at an ordinary constituent -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Periods
open Module Finset Jacquet Matrix Ordinary Pattern
universe u
variable {F ι G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G]
    [TopologicalSpace G] {I : Type u} [Group I] {σ : I →* G} {R : G →* Matrix ι ι F}
    {n p : ℕ} {θ : Fin n → I → F} {ε : I → F} {ξ : G → F}

open Patch.Coefficients
variable {O Ω α : Type u} [CommRing O] [CommGroup Ω] [DecidableEq α]
    {b : ℕ} {κ : α → Oˣ} {w : Full α Ω O p b →+* F}
    {Z : AtP p G} {d : Z.UnitGroup} {j : Fin (Fintype.card ι) → Fin Z.D → α}

/-- The two character formulas distinguish the diagonal unit action from
the fixed coefficient character. All indices here start at zero. -/
structure LocalMatch (d : Z.UnitGroup) (κ : α → Oˣ) (w : Full α Ω O p b →+* F)
    (j : Fin (Fintype.card ι) → Fin Z.D → α) (r : G →* Matrix ι ι F) where
  I : Type u
  [inertia : Group I]
  D : Type u
  [torsion : CommGroup D]
  E : Type u
  [free : CommGroup E]
  σ : I →* G
  A : Reciprocity p σ D E
  u : Fin Z.D → I
  lift : ∀ k, σ (u k) = d.atUnit k
  ε : I → F
  ξ : G → F
  θ : Fin (Fintype.card ι) → I → F
  natural : G →* Matrix ι ι F
  matched : Matched natural σ θ ε
  twisted : ∀ x, r x = ξ x • natural x
  cycl : ∀ t, ε (A.root t) = 1
  fixed : ∀ t, ξ (σ (A.root t)) = 1
  tor : ∀ t i, θ i (A.root t) = 1
  coeff : ∀ i k, w (constants _ _ _ p b (κ (j i k)).val) = ξ (σ (u k))*ε (u k)^i.val
  diamond : ∀ i k, w (of O (Factors α Ω p b)
    (BUFM.Diagonal.generator _ (j i k),1)) = θ i (u k)

attribute [instance] LocalMatch.inertia LocalMatch.torsion LocalMatch.free

theorem LocalMatch.inertial [CharZero F] (D : LocalMatch d κ w j R) (o : Index ι) :
    AtP.Inertial d o R (fun i k ↦ w (Patch.Coefficients.unit κ Ω p b (j i k))) := by
  obtain ⟨P,hs,he⟩ := D.matched.ordered o D.ξ
  refine ⟨P,D.I,D.D,D.E,_,_,_,D.σ,D.A,?_,?_,?_⟩
  · intro g
    change On _ (P.inv * R g * P.val)
    rw [D.twisted]
    exact hs g
  · intro y i
    change (P.inv * R (D.σ (D.A.root y)) * P.val) i i = 1
    rw [D.twisted,he,D.fixed,D.tor,D.cycl,one_pow,one_mul,one_mul]
  intro k i
  change (P.inv * R (d.atUnit k) * P.val) i i = w (Patch.Coefficients.unit κ Ω p b (j (o i) k))
  rw [← D.lift,D.twisted,he,Patch.Coefficients.unit,map_mul,D.diamond]
  have hc := D.coeff (o i) k
  unfold constants at hc
  rw [hc]
  ring

end BUFM.Periods

end
end


-- BUFM.WeilSummands
section



/-! # The local input to the integral action, with the two normalizations matched -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch
open Matrix Jacquet
universe u
variable {G ι J L Λ K : Type u} [Group G] [Field K] [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] [CommRing Λ]
    {X D : ι → Matrix L L K} {U V : ι → Matrix J J Λ}
    {P : Matrix L J K} {w : Λ →+* K} {M : G →* Matrix ι ι K} {f t : G}

/-- One summand of the auxiliary level. The inducing values on the
arithmetic Frobenius and the inertia generator are kept paired. -/
def AuxiliaryAt (w : Λ →+* K) (P : Matrix L J K) (U V : ι → Matrix J J Λ)
    (M : G →* Matrix ι ι K) (f t : G) :=
  ∃ (W : Type u) (_ : Group W) (π : W →* G) (χ : ι → W →* K)
    (φ τ : W) (X D : ι → Matrix L L K),
    π φ = f ∧ π τ = t ∧ Nonempty (Monodromy.Data M π χ) ∧
    (∀ i, Link P (w.mapMatrix (U i)) (X i)) ∧
    (∀ i, Link P (w.mapMatrix (V i)) (D i)) ∧
    Nonempty (Isotypic X D (fun i ↦ χ i φ) (fun i ↦ χ i τ))

/-- At an old place the inducing parameter is compared with the
prescribed diagonal character only after passing to its subspace. -/
def OldAt (M : G →* Matrix ι ι K) (t : G) (a : ι → K) :=
  ∃ (W Y : Type u) (_ : Group W) (_ : Fintype Y) (_ : DecidableEq Y) (_ : Nonempty Y)
    (π : W →* G) (χ : ι → W →* K) (φ τ : W) (X D : ι → Matrix Y Y K),
    π τ = t ∧ Nonempty (Monodromy.Data M π χ) ∧
    (∀ i, D i = a i • (1 : Matrix Y Y K)) ∧
    Nonempty (Isotypic X D (fun i ↦ χ i φ) (fun i ↦ χ i τ))

variable [IsAlgClosed K] [Infinite K]

theorem AuxiliaryAt.piece (h : AuxiliaryAt w P U V M f t) : LocalPiece w P U V M f t := by
  obtain ⟨W,g,π,χ,φ,τ,X,D,hf,ht,⟨Y⟩,hu,hv,⟨A⟩⟩ := h
  exact ⟨X,D,_,_,hu,hv,A.mixed,Y.values hf ht (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

theorem OldAt.local_type {a : ι → K} (h : OldAt M t a) : OldLocal (M t) a := by
  obtain ⟨W,Y,g,i,j,k,π,χ,φ,τ,X,D,ht,⟨H⟩,he,⟨A⟩⟩ := h
  subst t
  exact ⟨Y,i,j,k,X,D,_,_,A.mixed,he,H.polynomial τ⟩

end BUFM.Patch

end
end


-- BUFM.WeilThrough
section


/-! # Local comparisons descend with the representation through any global quotient -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch
open Matrix Jacquet
universe u
variable {G ι J L Λ K : Type u} [Group G] [Field K] [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] [CommRing Λ]
    {X D : ι → Matrix L L K} {U V : ι → Matrix J J Λ}
    {P : Matrix L J K} {w : Λ →+* K} {M : G →* Matrix ι ι K} {f t : G}

variable {H W : Type u} [Group H] [Group W] {π : W →* G} {χ : ι → W →* K}
    {q : G →* H} {r : H →* Matrix ι ι K} (he : ∀ x, r (q x) = M x)

def Monodromy.Data.through (h : Monodromy.Data M π χ) (he : ∀ x, r (q x) = M x) :
    Monodromy.Data r (q.comp π) χ where
  r := h.r
  N := h.N
  nil := h.nil
  twist := h.twist
  comparison g := by rw [MonoidHom.comp_apply,he]; exact h.comparison g
  ss := h.ss
  unip := h.unip
  frame := h.frame
  parameter := h.parameter

include he in
theorem AuxiliaryAt.through (h : AuxiliaryAt w P U V M f t) :
    AuxiliaryAt w P U V r (q f) (q t) := by
  obtain ⟨A,g,π,χ,φ,τ,X,D,rfl,rfl,⟨Y⟩,hu,hv,hp⟩ := h
  exact ⟨A,g,q.comp π,χ,φ,τ,X,D,rfl,rfl,⟨Y.through he⟩,hu,hv,hp⟩

include he in
theorem OldAt.through {a : ι → K} (h : OldAt M t a) : OldAt r (q t) a := by
  obtain ⟨A,Y,g,i,j,k,π,χ,φ,τ,X,D,rfl,⟨Y₁⟩,hd,hp⟩ := h
  exact ⟨A,Y,g,i,j,k,q.comp π,χ,φ,τ,X,D,rfl,⟨Y₁.through he⟩,hd,hp⟩

end BUFM.Patch

end
end


-- Positive.FundamentalFamily
section


/-! # Fundamental translations in the product over all coefficient places -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)]
    {K L N : ∀ i, Subgroup (G i)} {s : ∀ i, G i}

namespace Adeles
variable {J : Type u} {t : J → ∀ i, G i}

open Matrix
variable {F : V → Type u} [∀ i, Field (F i)] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {O : ∀ i, Subring (F i)} {N₀ K₀ : ∀ i, Subgroup (Matrix ι ι (F i))ˣ}
    {s₀ : ∀ i, (Matrix ι ι (F i))ˣ} {t₀ : J → ∀ i, (Matrix ι ι (F i))ˣ}
    {π : ∀ i, F i} {b : V → ℕ} {D : ∀ i, ι → Set (F i)}

theorem PositiveAt.family (h : ∀ i, PositiveAt (N i) (K i) (s i)) :
    PositiveAt (allFactors N) (allFactors K) s := by
  refine ⟨fun n ↦ (Subgroup.mem_pi _).mpr fun i _ ↦ ?_,
    PositiveStep.family (fun i ↦ (h i).2)⟩
  exact (h i).1 (component n i)

theorem Fundamental.family (h : ∀ i, Fundamental (N i) (K i) (s i) (fun j ↦ t j i)) :
    Fundamental (allFactors N) (allFactors K) s t :=
  ⟨PositiveAt.family fun i ↦ (h i).first,
    fun j ↦ PositiveAt.family fun i ↦ (h i).each j,
    fun j k ↦ funext fun i ↦ ((h i).same j k).eq,
    fun j ↦ funext fun i ↦ ((h i).strict j).eq,
    fun j ↦ PositiveAt.family fun i ↦ (h i).difference j⟩

theorem fundamental_at_p (X : ∀ i, OrdinaryShape (O i) (N₀ i) (K₀ i) (π i) (b i) (D i))
    (P : ∀ i, Strict (O i) (π i) (s₀ i)) (hp : ∀ i j, 0 < (P i).r j)
    (T : ∀ a i, Column (π i) (t₀ a i)) :
    Fundamental (allFactors N₀) (allFactors K₀) s₀ t₀ := by
  refine Fundamental.family fun i ↦ ⟨(P i).positiveAt (X i),fun a ↦ ?_,fun a c ↦ ?_,
    fun a ↦ ?_,fun a ↦ (P i).difference (T a i) (hp i) (X i)⟩
  · exact (X i).weak (T a i).form (P i).mem (P i).nz (T a i).read (T a i).decrease
  · exact (T c i).form.pair (T a i).form
  exact (P i).form.pair (T a i).form
end Adeles


end BUFM.Control

end
end


-- BUFM.MatrixUnits
section



/-! # A nonsingular minor on a subgroup provides matrix units in the total span -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Polar
open Matrix Dual Pattern
universe u
variable {G ι R k : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    [CommRing R] [Field k] {P : ι → ι → Prop} [Fintype (Cells P)]

theorem block_units {a : R →+* k} (r : Cells P → Mat ι R) (ρ : G →* Mat ι k)
    (h : ∀ i, On P (r i)) (he : ∀ i, ∃ g, a.mapMatrix (r i) = ρ g)
    (hd : a (basisDet P r) ≠ 0) {i j : ι} (hp : P i j) :
    stdBasisMatrix i j 1 ∈ matrixSpan ρ := by
  let s := fun i ↦ a.mapMatrix (r i)
  have hs : ∀ i, On P (s i) := by
    intro i t l ht
    change a (r i t l) = 0
    rw [h i _ _ ht,map_zero]
  have h₀ : Set.range s ⊆ Set.range ρ := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨g,hg⟩ := he i
    exact ⟨g,hg.symm⟩
  have hz := basis_transfer a r s hs (fun i ↦ ⟨i,rfl⟩) _ (onE (R := k) hp)
  have ha := Submodule.smul_mem _ (a (basisDet P r))⁻¹ hz
  rw [inv_smul_smul₀ hd] at ha
  exact Submodule.span_mono h₀ ha

end BUFM.Polar

end
end


-- BUFM.SplitTransport
section


/-! # Replacing Galois representations without changing the integral action -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch
open Matrix Diagonal RegularAction Truncated IsLocalRing Coefficients
universe u
variable {p : ℕ} [Fact p.Prime] {n j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J]
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

namespace SplitMatrices
variable (B : SplitMatrices p j a O G κ ι K J ιw Ω)
open IntegralModel

variable {H : Type u} [Group H]

def transport (r : B.E → H →* Matrix ι ι K) : SplitMatrices p j a O H κ ι K J ιw Ω :=
  { B with r := r }

variable {B} {r : B.E → H →* Matrix ι ι K} {g : G} {h : H} {q : ℕ}
    {R : Matrix κ κ O}

theorem Comparison.transport (h₀ : B.Comparison g q R) (h₁ : ∀ e, r e h = B.r e g) :
    (B.transport r).Comparison h q R := by
  obtain ⟨u,T,s,hT,ha⟩ := h₀
  refine ⟨u,T,s,⟨hT.eigen,?_⟩,ha⟩
  intro e
  change Spherical.Parameter q (r e h) (s e) (B.w₀ e u.val)
  rw [h₁]
  exact hT.satake e

end SplitMatrices
end BUFM.Patch

end
end


-- BUFM.RatioTransfer
section



/-! # Moving a normalized translation through a projection by clearing its denominator -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Iwahori
open Matrix Jacquet
universe u
variable {W α J I Λ K : Type u} [CommRing Λ] [Field K] [Group W]
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    {p j : ℕ} {L : Length W} {t : W → Matrix J J Λ}
    {P : Matrix I J K} {w : Λ →+* K} {A : Bool → Matrix I I K}
    {X : Matrix I I K} {x : Λ}
    (C : Chain p j L t α) (i : α)
set_option maxHeartbeats 850000

theorem Chain.clear :
    C.X i * C.positive i true = C.twist i * C.positive i false := by
  have h : Commute (C.positive i false) (C.positive i true) := by
    apply C.pos_comm
    apply Commute.symm
    apply C.pos_comm
    change t _ * t _ = t _ * t _
    rw [← C.add _ _ (C.add_len _ _ _ _),← C.add _ _ (C.add_len _ _ _ _),
      (C.commute i true i false).eq]
  rw [Chain.X,mul_assoc,mul_assoc,h.eq,← mul_assoc (↑(C.normalized i true).unit⁻¹ : Matrix J J Λ)]
  have hn : (↑(C.normalized i true).unit⁻¹ : Matrix J J Λ) * C.positive i true = 1 :=
    Units.inv_mul (C.normalized i true).unit
  rw [hn,one_mul]

theorem Chain.positive_link (b : Bool)
    (h : Link P (w.mapMatrix (t (C.c i b))) (A b)) :
    Link P (w.mapMatrix (C.positive i b)) (((C.q i : ℕ) : Matrix I I K)^C.power i b * A b) := by
  rw [positive,Chain.scalar,map_mul,map_pow,map_natCast]
  apply Link.mul _ h
  apply Link.pow
  rw [Link]
  induction C.q i with
  | zero => rw [Nat.cast_zero,Nat.cast_zero,Matrix.mul_zero,Matrix.zero_mul]
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,Matrix.mul_add,Matrix.add_mul,ih,Matrix.one_mul,Matrix.mul_one]

theorem Chain.link
    (ht : C.twist i = Matrix.scalar J x)
    (h : ∀ b, Link P (w.mapMatrix (t (C.c i b))) (A b))
    (hx : w x • (((C.q i : ℕ) : Matrix I I K)^C.power i false * A false) =
      X * (((C.q i : ℕ) : Matrix I I K)^C.power i true * A true)) :
    Link P (w.mapMatrix (C.X i)) X := by
  have hn := C.positive_link i false (h false)
  have hd := C.positive_link i true (h true)
  unfold Link at *
  let E := ((C.normalized i true).map w.mapMatrix).unit
  suffices P * w.mapMatrix (C.X i) * E.val = (X * P) * E.val by
    have hh := congrArg (fun M : Matrix I J K ↦ M * (↑E⁻¹ : Matrix J J K)) this
    simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] using hh
  change P * _ * w.mapMatrix (C.positive i true) = _ * w.mapMatrix (C.positive i true)
  rw [Matrix.mul_assoc,← map_mul,C.clear,map_mul,ht,Matrix.mul_assoc X,hd,
      ← Matrix.mul_assoc X,← hx]
  rw [← Matrix.mul_assoc,scalar_apply,← smul_one_eq_diagonal,RingHom.mapMatrix_apply,
    Matrix.map_smul' _ _ _ (map_mul w),← RingHom.mapMatrix_apply,map_one,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hn,Matrix.smul_mul]

end BUFM.Iwahori

end
end


-- BUFM.TopLinks
section



/-! # The two intertwined operators at a new marking -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}

variable (H : Regular (Q.onFactor k hb) B) (r : Pair Q d b)
    (h : Free (Factors ιw Ω p a) X) (hd : Equivariant (Factors ιw Ω p a) d)
    (q : Position F (WeylGroup J ι)) (e : Idempotent c) (z : Z)
    (B₁ : Basis κ (Full ιw Ω O p a) (factor m hc)) (ρ : E → G →* Matrix ι ι K)
    (o : Operators r C t r₁ w V) (s : Flags r t r₁ q c)

open Jacquet
variable {i : E} {v : J × ι} {A : Bool → Matrix (T i) (T i) K}
    {M : Matrix (T i) (T i) K}

def CoweightValue (C : Coweights p j l (J × ι) O) (v : J × ι)
    (A : Bool → Matrix (T i) (T i) K) (y : Bool) :=
  ((C.q v : ℕ) : Matrix (T i) (T i) K)^C.power v y * A y

theorem translation
    (he : ∀ y x, V i (push b (t (C.c v y)).val x) = A y *ᵥ V i x)
    (hs : algebraMap O K (C.twist v).val • CoweightValue (T := T) (i := i) C v A false =
      M * CoweightValue (T := T) (i := i) C v A true) :
    Link ((top H r h hd q e z B₁ ρ o s).P i)
      ((w i).mapMatrix ((top H r h hd q e z B₁ ρ o s).C.X v)) M := by
  apply Iwahori.Chain.link (A := A) _ _ (x := constants ιw Ω O p a (C.twist v).val) rfl
  · intro y
    exact operator_link (hu := (commuting.mem.mp (t (C.c v y)).property).1) B
      (o.transforms i) (o.scalar i) (he y)
  · rw [show w i (constants ιw Ω O p a (C.twist v).val) = _ from o.scalar i (C.twist v).val]
    exact hs

theorem deck
    (he : ∀ x, V i (push b (diagonalAction r (Diagonal.generator _ v)).val x) = M *ᵥ V i x) :
    Link ((top H r h hd q e z B₁ ρ o s).P i)
      ((w i).mapMatrix ((top H r h hd q e z B₁ ρ o s).δ (Diagonal.generator _ v))) M :=
  operator_link (hu := (commuting.mem.mp (diagonalAction r (Diagonal.generator _ v)).property).1)
    B (o.transforms i) (o.scalar i) he

end Cover
end BUFM.Control

end
end


-- BUFM.TopAuxiliary
section



/-! # From a local component of the classical quotient to the auxiliary comparison -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}

variable (H : Regular (Q.onFactor k hb) B) (r : Pair Q d b)
    (h : Free (Factors ιw Ω p a) X) (hd : Equivariant (Factors ιw Ω p a) d)
    (q : Position F (WeylGroup J ι)) (e : Idempotent c) (z : Z)
    (B₁ : Basis κ (Full ιw Ω O p a) (factor m hc)) (ρ : E → G →* Matrix ι ι K)
    (o : Operators r C t r₁ w V) (s : Flags r t r₁ q c)

open Jacquet
def LocalAction (r : Pair Q d b)
    (C : Coweights p j l (J × ι) O) (t : W → commuting (Factors ιw Ω p a) b)
    (V : ∀ e, LinearMap.range b →ₗ[O] (T e → K))
    (ρ : E → G →* Matrix ι ι K) (i : E) (z₀ : J) (φ τ : G) :=
  ∃ (W' : Type u) (_ : Group W') (π : W' →* G) (χ : ι → W' →* K)
    (f u : W') (M D : ι → Matrix (T i) (T i) K)
    (A : ι → Bool → Matrix (T i) (T i) K),
    π f = φ ∧ π u = τ ∧ Nonempty (Monodromy.Data (ρ i) π χ) ∧
    (∀ v y x, V i (push b (t (C.c (z₀,v) y)).val x) = A v y *ᵥ V i x) ∧
    (∀ v, algebraMap O K (C.twist (z₀,v)).val •
      CoweightValue (T := T) (i := i) C (z₀,v) (A v) false =
        M v * CoweightValue (T := T) (i := i) C (z₀,v) (A v) true) ∧
    (∀ v x, V i (push b (diagonalAction r (Diagonal.generator _ (z₀,v))).val x) =
      D v *ᵥ V i x) ∧
    Nonempty (Isotypic M D (fun v ↦ χ v f) (fun v ↦ χ v u))

theorem auxiliary {i : E} {z₀ : J} {φ τ : G} (hl : LocalAction r C t V ρ i z₀ φ τ) :
    AuxiliaryAt (w i) ((top H r h hd q e z B₁ ρ o s).P i)
      (fun v ↦ (top H r h hd q e z B₁ ρ o s).C.X (z₀,v))
      (fun v ↦ (top H r h hd q e z B₁ ρ o s).δ (Diagonal.generator _ (z₀,v)))
      (ρ i) φ τ := by
  obtain ⟨W',g,π,χ,f,u,M,D,A,hf,hu,hρ,ha,hx,ht,hm⟩ := hl
  exact ⟨W',g,π,χ,f,u,M,D,hf,hu,hρ,
    fun v ↦ translation H r h hd q e z B₁ ρ o s (A := A v) (ha v) (hx v),
    fun v ↦ deck H r h hd q e z B₁ ρ o s (ht v),hm⟩

end Cover
end BUFM.Control

end
end


-- BUFM.RetainedEigen
section



/-! # Extending a projected eigenfunctional to the entire level -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open LinearMap Module IsLocalRing
universe u v
variable {O M N I J : Type u} [CommRing O] [AddCommGroup M] [AddCommGroup N]
    [Module O M] [Module O N] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {b : Basis I O M} {c : Basis J O N}
    {D P X : Module.End O M} {D' P' Y : Module.End O N}
    {x : M} {a : O} {ι : Type v} {T : ι → Module.End O M}
    {S : ι → Module.End O N} {z α : ι → O} {m : Ideal O}

namespace SphericalCut
theorem commute (h : SphericalCut m b T z X) (i j : ι) (x : M) :
    T i (T j x) = T j (T i x) := by
  have he := Localized.commutes h i j x
  simp only [shiftFamily,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    map_sub,map_smul,smul_sub,smul_smul,mul_comm (z i) (z j)] at he
  have hb := congrArg (fun y : M ↦ y + z j • T i x + z i • T j x - (z j * z i) • x) he
  dsimp only at hb
  convert hb using 1 <;> abel

end SphericalCut

namespace Retained
variable (h : Retained m b D T z X)
include h

theorem spherical [IsHausdorff m O] (i : ι) (x : M) : T i (X x) = X (T i x) := by
  obtain ⟨P,_,hP,_⟩ := h.witness
  exact h.natural h (T i) (fun y ↦ (h.commutes i y).symm) (hP.commute i) x

theorem extends_row [IsHausdorff m O] {K : Type u} [Field K] [Algebra O K]
    {V : LinearMap.range X →ₗ[O] K} {i : ι} {t : K}
    (hv : ∀ x, V (push X (T i) x) = t * V x) (x : M) :
    V (X.rangeRestrict (T i x)) = t * V (X.rangeRestrict x) := by
  rw [← hv]
  apply congrArg V
  apply Subtype.ext
  change X (T i x) = X (T i (X x))
  rw [h.spherical,h.idem]

theorem retained_row [IsHausdorff m O] {K : Type u} [Field K] [Algebra O K]
    {V : LinearMap.range X →ₗ[O] K} (hV : ∃ x, V x ≠ 0) :
    ∃ P, SphericalCut m b T z P ∧ ∃ x, V (X.rangeRestrict (P x)) ≠ 0 := by
  obtain ⟨P,E,hP,hE,he,hc⟩ := h.components
  obtain ⟨x,hx⟩ := hV
  refine ⟨P,hP,x.val,?_⟩
  have hf : X.rangeRestrict (P x.val) = x := by
    apply Subtype.ext
    change X (P x.val) = x.val
    have hp (y : M) : X (P y) = X y := by
      rw [he,LinearMap.comp_apply,LinearMap.comp_apply,hc,hP.idem]
    rw [hp,h.idem.fixed]
  rwa [hf]

end Retained
end BUFM.Control

end
end


-- BUFM.TaggedFinite
section



/-! # Finiteness on the subgroup with trivial tag detects finiteness of the full image -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Polar
open Matrix
universe u
variable {G Z ι R L : Type u} [Group G] [Group Z] [Finite Z]
    [Fintype ι] [DecidableEq ι] [CommRing R] [IsNoetherianRing R] {P : ι → ι → Prop} {e : Symmetry P Z}
    {ω : Z →* Rˣ}

theorem tagged_finite (t : G →* Point e ω) {test : Matrix ι ι R → L}
    (hi : Function.Injective test) {B : Set L} (hb : B.Finite)
    (h : ∀ g, (t g).tag = 1 → test (t g).mat.val ∈ B) :
    (Set.range t).Finite := by
  let τ := Point.tags.comp t
  choose s hs using τ.rangeRestrict_surjective
  let f (g : G) := t (g * (s (τ.rangeRestrict g))⁻¹)
  have eq (g) : (f g).tag = 1 := by
    have he : τ (s (τ.rangeRestrict g)) = τ g :=
      congrArg Subtype.val (hs (τ.rangeRestrict g))
    change τ (_ * _⁻¹) = 1
    rw [map_mul,map_inv,he,mul_inv_cancel]
  haveI := hb.to_subtype
  let v (g : G) : τ.range × B :=
    (τ.rangeRestrict g,⟨test (f g).mat.val,h _ (eq g)⟩)
  have hv (x y : G) (hx : v x = v y) : t x = t y := by
    have ht : τ.rangeRestrict x = τ.rangeRestrict y := congrArg Prod.fst hx
    have hf : f x = f y :=
      Point.ext ((eq x).trans (eq y).symm)
        (Units.ext (hi (congrArg (fun z ↦ z.2.val) hx)))
    unfold f at hf
    rw [ht,map_mul,map_mul] at hf
    exact mul_right_cancel hf
  choose g hg using (fun y : Set.range t ↦ y.property)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (v ∘ g)
  intro x y he
  exact Subtype.ext ((hg x).symm.trans ((hv _ _ he).trans (hg y)))

end BUFM.Polar

end
end
