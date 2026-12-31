import CoreBatch00270
import CoreBatch00268
import CoreBatch00118
import BUFM.ContractingReps
import CoreBatch00104
import BUFM.UpperLower
import BUFM.Cosets
import CoreBatch00244
import BUFM.PeriodRealization


-- Positive.SingleLocalComparison
section




/-! # Local-global comparison on a split automorphic constituent -/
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


open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

variable {F W Z : Type u} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {V : (Y → O) →ₗ[O] (Z → F)}

variable [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    (ha : ∀ u : S.U, ∀ z, Q.π (u.val⁻¹ • z) = S.χ u • Q.π z)
    [Fintype Z] [DecidableEq Z] {T : ℕ → Matrix Z Z F} {U : ι → Matrix Z Z F}

open PrefixMatrices 
variable {G E : Type u} [Group G] {A : E → Type u}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {i : E} {V₀ : ∀ i, (Y → O) →ₗ[O] (A i → F)} {ρ : G →* Matrix ι ι F}
    {φ τ : G}
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000

variable {Z₀ : MarkedSet p J} {H : ResidueMaps Z₀ P L}
    {R : ProductGroup L ι →* Module.End F W}

open Levels
variable {v : Z → F}

/-- A smooth irreducible local factor with its local-global comparison.
The comparison is required only for embeddings into a normalized principal
series. It concerns the Weil group, without any Hecke operator identity. -/
structure LocalComparison (H : ResidueMaps Z₀ P L) (k : J)
    (A₁ : localGL L ι k →* Module.End F W) (ρ : G →* Matrix ι ι F) (φ τ : G) where
  [zero : CharZero F]
  [top : TopologicalSpace (localGL L ι k)]
  [group : IsTopologicalGroup (localGL L ι k)]
  [ut : TopologicalSpace (L k).Fˣ]
  [ug : IsTopologicalGroup (L k).Fˣ]
  depth : 0 < j
  n : ℕ
  D : Frame (L k) ι n
  unit : (L k).residueUnits D.unit = H.unit k
  w : F
  B : BorelModel (H.chars.levels ι) k D w
  support : D.PrincipalCriterion B.ord B.ne
  V : Type u
  [add : AddCommGroup V]
  [mod : Module F V]
  s : localGL L ι k →* Module.End F V
  irr : Frame.IrreducibleSmooth (P := L k) s
  copies : Copies s A₁
  Weil : Type u
  [gw : Group Weil]
  π : Weil →* G
  recip : Weil →* (L k).Fˣ
  tw : Weil →* F
  f : Weil
  u : Weil
  frob : π f = φ
  inertia : π u = τ
  uniformizer : recip f = (L k).uniformizer⁻¹
  value : recip u = (L k).unitEmbed D.unit
  unramified : tw u = 1
  twist : tw f = algebraMap O F (P.twist k).val
  comparison : ∀ ψ, D.PrincipalEmbedding B.ord B.ne s ψ →
    Nonempty (Monodromy.Data ρ π (fun i ↦ galoisCharacter B.ord B.ne recip tw n (ψ i)))

attribute [instance] LocalComparison.add LocalComparison.mod LocalComparison.gw

omit [Fintype J] [DecidableEq J] in
theorem LocalComparison.restrict {W' : Type u} [AddCommGroup W'] [Module F W']
    {s : localGL L ι k →* Module.End F W'} (C : LocalComparison H k r ρ φ τ)
    (e : W' →ₗ[F] W) (hi : Function.Injective e)
    (he : ∀ g z, e (s g z) = r g (e z)) :
    Nonempty (LocalComparison H k s ρ φ τ) := by
  letI := C.top
  letI := C.group
  obtain ⟨A⟩ := C.copies.subrepresentation C.irr.simple hi he
  exact ⟨{ C with copies := A }⟩

end BUFM.Control.Panel

end
end


-- Positive.SplitCompatibility
section


/-! # Restricting the split local comparison to the levels at the other places -/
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


open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

variable {F W Z : Type u} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {V : (Y → O) →ₗ[O] (Z → F)}

variable [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    (ha : ∀ u : S.U, ∀ z, Q.π (u.val⁻¹ • z) = S.χ u • Q.π z)
    [Fintype Z] [DecidableEq Z] {T : ℕ → Matrix Z Z F} {U : ι → Matrix Z Z F}

open PrefixMatrices 
variable {G E : Type u} [Group G] {A : E → Type u}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {i : E} {V₀ : ∀ i, (Y → O) →ₗ[O] (A i → F)} {ρ : G →* Matrix ι ι F}
    {φ τ : G}
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000

variable {Z₀ : MarkedSet p J} {H : ResidueMaps Z₀ P L}
    {R : ProductGroup L ι →* Module.End F W}

open Levels
variable {v : Z → F}

abbrev SplitCompatibility (H : ResidueMaps Z₀ P L) (k : J)
    (R : ProductGroup L ι →* Module.End F W) (ρ : G →* Matrix ι ι F) (φ τ : G) :=
  LocalComparison H k ((H.chars.levels ι).inside k R) ρ φ τ

end BUFM.Control.Panel

end
end


-- Positive.SupportToLocal
section


/-! # The mixed comparison from a nonzero automorphic contribution -/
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


open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

variable {F W Z : Type u} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {V : (Y → O) →ₗ[O] (Z → F)}

variable [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    (ha : ∀ u : S.U, ∀ z, Q.π (u.val⁻¹ • z) = S.χ u • Q.π z)
    [Fintype Z] [DecidableEq Z] {T : ℕ → Matrix Z Z F} {U : ι → Matrix Z Z F}

open PrefixMatrices 
variable {G E : Type u} [Group G] {A : E → Type u}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {i : E} {V₀ : ∀ i, (Y → O) →ₗ[O] (A i → F)} {ρ : G →* Matrix ι ι F}
    {φ τ : G}
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000

variable {Z₀ : MarkedSet p J} {H : ResidueMaps Z₀ P L}
    {R : ProductGroup L ι →* Module.End F W}

open Levels
variable {v : Z → F}

theorem SplitCompatibility.local (C : SplitCompatibility H k R ρ φ τ)
    (hb : FixedChart (R.comp (kernelGroup (H.chars.levels ι).χ).subtype) b)
    (hv : v ≠ 0) : Nonempty (LocalConstituent H k R ρ φ τ) := by
  letI := C.zero
  letI := C.top
  letI := C.group
  letI := C.ut
  letI := C.ug
  obtain ⟨ψ,⟨E⟩⟩ := C.B.support C.depth C.support C.copies C.irr (insideChart k hb) hv
  obtain ⟨data⟩ := C.comparison ψ E
  let χ := fun i ↦ galoisCharacter C.B.ord C.B.ne C.recip C.tw C.n (ψ i)
  let ξ := algebraMap O F (P.twist k).val
  have hξ : ξ ≠ 0 := ((P.twist k).isUnit.map (algebraMap O F)).ne_zero
  have he (i : ι) : ψ i (L k).uniformizer = (ξ / C.w^(C.n-1)) / χ i C.f := by
    rw [show ξ = _ from C.twist.symm]
    exact galois_uniformizer _ _ _ _ _ _ _ C.uniformizer
  have hd (i : ι) : ψ i ((L k).unitEmbed C.D.unit) = χ i C.u :=
    galois_unit _ _ _ _ _ _ _ _ C.value C.unramified
  obtain ⟨a⟩ := C.B.principal hξ (x := fun i ↦ χ i C.f)
    (value_nonzero χ C.f) C.copies E he
  exact ⟨{ zero := C.zero
           top := C.top
           group := C.group
           depth := C.depth
           Weil := C.Weil
           π := C.π
           χ := χ
           f := C.f
           u := C.u
           frob := C.frob
           inertia := C.inertia
           comparison := data
           n := C.n
           D := C.D
           unit := C.unit
           w := C.w
           principal := C.B.model hξ ψ
           geometric := C.B.graded hξ E.smooth hd
           inducing := a }⟩

end BUFM.Control.Panel

end
end


-- Positive.OpenSteinbergCell
section


/-! # Right cosets on the open cell for the opposite Borel -/
noncomputable section
namespace BUFM.Control.Steinberg
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G F I J : Type u} [Group G] [Field F] [Fintype I]
    {B N K : Subgroup G} {g s : G} {R : OrdinaryReps N s I}
    {a b : N}
open scoped Classical

def Cell (B N : Subgroup G) (g : G) : Prop := ∃ v : N, g * v.val ∈ B

theorem unique (hd : Disjoint B N) (ha : g * a.val ∈ B) (hb : g * b.val ∈ B) :
    a = b := by
  have hh := B.mul_mem (B.inv_mem ha) hb
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left] at hh
  exact Subtype.ext (inv_mul_eq_one.mp
    (Subgroup.disjoint_def.mp hd hh (N.mul_mem (N.inv_mem a.prop) b.prop)))

theorem one : Cell B N 1 := ⟨1,by simpa using B.one_mem⟩

theorem left (hb : s ∈ B) : Cell B N (s*g) ↔ Cell B N g := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v,?_⟩
    rw [mul_assoc] at hv
    exact (B.mul_mem_cancel_left hb).mp hv
  rintro ⟨v,hv⟩
  exact ⟨v,by rw [mul_assoc];exact B.mul_mem hb hv⟩

omit [Fintype I]
theorem reverse (R : OrdinaryReps N s I) (hs : s ∈ B) (hc : Contracts N s)
    (i : I) (h : Cell B N (g * R.line i)) :
    ∃ a : N, g * a.val ∈ B ∧ ∃ v : N, a.val * s = R.line i * v.val := by
  obtain ⟨v,hv⟩ := h
  let a := R.c i * hc.image v
  have he : a.val * s = R.line i * v.val := by
    rw [Subgroup.coe_mul,mul_assoc,hc.image_mul,OrdinaryReps.line,mul_assoc]
  refine ⟨a,(B.mul_mem_cancel_right hs).mp ?_,v,he⟩
  rw [mul_assoc,he,← mul_assoc]
  exact hv

theorem hit (R : OrdinaryReps N s I) (hs : s ∈ B) (h : Cell B N g) :
    ∃ i, Cell B N (g * R.line i) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨i,v,he⟩ := R.cover a
  refine ⟨i,v,?_⟩
  rw [mul_assoc,OrdinaryReps.line,← he,← mul_assoc]
  exact B.mul_mem ha hs

theorem single (R : OrdinaryReps N s I) (hd : Disjoint B N)
    (hs : s ∈ B) (hc : Contracts N s) {i j : I}
    (hi : Cell B N (g * R.line i)) (hj : Cell B N (g * R.line j)) : i = j := by
  obtain ⟨a,ha,x,hx⟩ := reverse R hs hc i hi
  obtain ⟨b,hb,y,hy⟩ := reverse R hs hc j hj
  have e := unique hd ha hb
  subst b
  apply R.unique i j (y*x⁻¹)
  change R.line i = R.line j * _
  rw [Subgroup.coe_mul,Subgroup.coe_inv,← mul_assoc,← hy,hx,mul_inv_cancel_right]

end BUFM.Control.Steinberg

end
end


-- Positive.SteinbergFunction
section


/-! # A positive eigenfunction in the unnormalized principal series -/
noncomputable section
namespace BUFM.Control.Steinberg
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G F I J : Type u} [Group G] [Field F] [Fintype I]
    {B N K : Subgroup G} {g s : G} {R : OrdinaryReps N s I}
    {a b : N}
open scoped Classical

def flag (B N : Subgroup G) (F : Type u) [Field F] (g : G) : F :=
  if Cell B N g then 1 else 0

theorem invariant {k : G} (hn : N ≤ K) (hi : ∀ k ∈ K, Cell B N k)
    (hk : k ∈ K) : Cell B N (g * k) ↔ Cell B N g := by
  have forward (x : G) {w : G} (hw : w ∈ K) (hx : Cell B N x) : Cell B N (x*w) := by
    obtain ⟨n,hx⟩ := hx
    obtain ⟨v,hv⟩ := hi _ (K.mul_mem (hn (N.inv_mem n.prop)) hw)
    refine ⟨v,?_⟩
    have he := B.mul_mem hx hv
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel_right] at he
    exact he
  exact ⟨fun hh ↦ by simpa using forward (g*k) (K.inv_mem hk) hh,forward g hk⟩

theorem unnormalized (R : OrdinaryReps N s I) (hd : Disjoint B N) (hs : s ∈ B)
    (hc : Contracts N s) (g : G) :
    ∑ i, flag B N F (g * R.line i) = flag B N F g := by
  unfold flag
  by_cases h : Cell B N g
  · obtain ⟨i,hi⟩ := hit R hs h
    rw [if_pos h,sum_eq_single_of_mem i (mem_univ i),if_pos hi]
    intro j _ hj
    exact if_neg fun he ↦ hj (single R hd hs hc he hi)
  rw [if_neg h]
  refine sum_eq_zero fun i _ ↦ if_neg ?_
  intro he
  obtain ⟨u,hu,_⟩ := reverse R hs hc i he
  exact h ⟨u,hu⟩

def translate (ψ : G →* F) (g : G) : Module.End F (G → F) :=
  ψ g • LinearMap.funLeft _ _ (fun a ↦ a*g)

variable {ψ : G →* F}

theorem twisted (R : OrdinaryReps N s I) (hd : Disjoint B N) (hs : s ∈ B)
    (hc : Contracts N s) (hψ : ∀ n ∈ N, ψ n = 1) :
    ∑ i, translate ψ (R.line i) (flag B N F) = ψ s • flag B N F := by
  funext g
  rw [sum_apply,Pi.smul_apply,smul_eq_mul,← unnormalized R hd hs hc g,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  change ψ (R.line i) * flag B N F (g * R.line i) = _
  rw [OrdinaryReps.line,map_mul,hψ _ (R.c i).prop,one_mul]

theorem central (h : g ∈ B) (hz : ∀ x, Commute g x) :
    translate ψ g (flag B N F) = ψ g • flag B N F := by
  funext x
  change ψ g * flag B N F (x*g) = ψ g * flag B N F x
  rw [← (hz x).eq,flag,flag,left h]

end BUFM.Control.Steinberg

end
end


-- Positive.LowerFlag
section





/-! # The lower Borel and the ordinary open cell -/
noncomputable section
namespace BUFM.Control.Steinberg
open Matrix Module Finset Adeles Pattern
universe u v w
set_option maxHeartbeats 1200000

variable {F ι : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {O : Subring F} {N K : Subgroup (Matrix ι ι F)ˣ}
    {s : (Matrix ι ι F)ˣ} {π : F}

def lower (ι F : Type u) [Fintype ι] [LinearOrder ι] [Field F] :
    Subgroup (Matrix ι ι F)ˣ where
  carrier := {g | g.val.BlockTriangular OrderDual.toDual}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := fun {x y} hx hy ↦ Matrix.BlockTriangular.mul hx hy
  inv_mem' := by
    intro g hg
    letI := g.invertible
    change g.inv.BlockTriangular OrderDual.toDual
    rw [← Matrix.inv_eq_left_inv g.inv_val]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

theorem lower_iff {a : (Matrix ι ι F)ˣ} :
    a ∈ lower ι F ↔ ∀ i j, i < j → a.val i j = 0 := by
  constructor
  · intro h i j hij
    exact h hij
  intro h i j he
  exact h _ _ he

theorem diagonal_lower (d : DiagonalForm s) : s ∈ lower ι F := by
  apply lower_iff.mpr
  intro i j hij
  rw [d.read,diagonal_apply_ne _ hij.ne]

theorem disjoint (A : TriangularLevel O N K) : Disjoint (lower ι F) N := by
  apply Subgroup.disjoint_def.mpr
  intro a ha hn
  obtain ⟨_,h,h₁⟩ := (A.upper a).mp hn
  apply Units.ext
  ext i j
  rw [Units.val_one,Matrix.one_apply]
  rcases lt_trichotomy i j with e|e|e
  · rw [if_neg e.ne]; exact lower_iff.mp ha i j e
  · subst j; rw [if_pos rfl,h₁]
  rw [if_neg e.ne']; exact h i j e

theorem level_cell (A : TriangularLevel O N K) (a : K) : Cell (lower ι F) N a.val := by
  obtain ⟨n,b,h,hb⟩ := A.factorization a⁻¹
  have h₀ : a.val * n.val = b.val⁻¹ := by
    change a.val⁻¹ = _ at h
    rw [← _root_.inv_inj,_root_.mul_inv_rev,h,inv_inv,inv_mul_cancel_left]
  exact ⟨n,h₀.symm ▸ (lower ι F).inv_mem (lower_iff.mpr hb)⟩

end BUFM.Control.Steinberg

end
end


-- Positive.AlternatingFlag
section


/-! # The open cell survives passage to the Steinberg quotient -/
noncomputable section
namespace BUFM.Control.Steinberg
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G F I J : Type u} [Group G] [Field F] [Fintype I]
    {B N K : Subgroup G} {g s : G} {R : OrdinaryReps N s I}
    {a b : N}
open scoped Classical

variable {W : Type u} [Group W] [Fintype W] {P : W →* G} {ε : W →* ℤˣ}
    {f : G → F}

/-- This space contains every pullback from a strictly larger standard
parabolic, by invariance under a simple reflection in its Levi. -/
def relations (F : Type u) [Field F] (P : W →* G) (ε : W →* ℤˣ) : Submodule F (G → F) :=
  Submodule.span F {f | ∃ σ : W, ε σ = -1 ∧ ∀ g, f (P σ * g) = f g}

def alternating (F : Type u) [Field F] (P : W →* G) (ε : W →* ℤˣ) : (G → F) →ₗ[F] F where
  toFun f := ∑ w : W, ((ε w).val : F) * f (P w)
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' r f := by
    rw [RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem relation_zero [CharZero F] {σ : W} (he : ε σ = -1)
    (hs : ∀ g, f (P σ * g) = f g) : alternating F P ε f = 0 := by
  let d (w : W) := ((ε w).val : F) * f (P w)
  have hd : ∑ w, d w = ∑ w, -d w := by
    apply Fintype.sum_equiv (Equiv.mulLeft σ)
    intro w
    change d w = -d (σ*w)
    simp [d,map_mul,he,hs]
  rw [sum_neg_distrib] at hd
  have hz : (2 : F) * ∑ w, d w = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hd
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

theorem killed [CharZero F] : relations F P ε ≤ LinearMap.ker (alternating F P ε) := by
  apply Submodule.span_le.mpr
  rintro f ⟨σ,he,hs⟩
  exact LinearMap.mem_ker.mpr (relation_zero he hs)

theorem survives [CharZero F] (h : ∀ w, Cell B N (P w) → w = 1) :
    flag B N F ∉ relations F P ε := by
  intro hr
  have he := LinearMap.mem_ker.mp (killed hr)
  change ∑ w, ((ε w).val : F) * flag B N F (P w) = 0 at he
  rw [sum_eq_single_of_mem 1 (mem_univ _)] at he
  · simp [flag,one] at he
  intro w _ hw
  rw [flag,if_neg (mt (h w) hw),mul_zero]

end BUFM.Control.Steinberg

end
end


-- Positive.CentralDeterminant
section


/-! # The central scalar with prescribed determinant root -/
noncomputable section
namespace BUFM.Control.Steinberg
open Matrix Module Finset Adeles Pattern
universe u v w
set_option maxHeartbeats 1200000

variable {F ι : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {O : Subring F} {N K : Subgroup (Matrix ι ι F)ˣ}
    {s : (Matrix ι ι F)ˣ} {π : F}

def centre (ι : Type u) [Fintype ι] [LinearOrder ι] (x : Fˣ) : (Matrix ι ι F)ˣ :=
  Units.map (Matrix.scalar ι).toMonoidHom x

theorem centre_commutes (x : Fˣ) (y : (Matrix ι ι F)ˣ) : Commute (centre ι x) y :=
  show centre ι x * y = y * centre ι x from Units.ext
    (Matrix.scalar_commute x.val (fun z ↦ mul_comm _ z) y.val).eq

theorem centre_lower (x : Fˣ) : centre ι x ∈ lower ι F := by
  apply lower_iff.mpr
  intro i j hij
  change (Matrix.scalar ι x.val) i j = 0
  rw [Matrix.scalar_apply,diagonal_apply_ne _ hij.ne]

theorem centre_det (x : Fˣ) :
    GeneralLinearGroup.det (centre ι x) = x^(Fintype.card ι) := by
  apply Units.ext
  change Matrix.det (Matrix.scalar ι x.val) = _
  rw [Matrix.scalar_apply,Matrix.det_diagonal,prod_const,card_univ]
  simp

theorem upper_det (A : TriangularLevel O N K) (n : N) :
    GeneralLinearGroup.det n.val = (1 : Fˣ) := by
  obtain ⟨_,hu,hd⟩ := (A.upper n.val).mp n.prop
  have h : n.val.val.BlockTriangular id := fun i j hij ↦ hu _ _ hij
  apply Units.ext
  change Matrix.det n.val.val = (1 : F)
  rw [Matrix.det_of_upperTriangular h]
  exact prod_eq_one fun i _ ↦ hd i

end BUFM.Control.Steinberg

end
end


-- Positive.PermutationCell
section


/-! # The identity is the only permutation in the open cell -/
noncomputable section
namespace BUFM.Control.Steinberg
open Matrix Module Finset Adeles Pattern
universe u v w
set_option maxHeartbeats 1200000

variable {F ι : Type u} [Field F] [Fintype ι] [LinearOrder ι]
    {O : Subring F} {N K : Subgroup (Matrix ι ι F)ˣ}
    {s : (Matrix ι ι F)ˣ} {π : F}

def weyl (ι F : Type u) [Fintype ι] [LinearOrder ι] [Field F] :
    Equiv.Perm ι →* (Matrix ι ι F)ˣ where
  toFun σ := ⟨perm σ,perm σ.symm,perm_reverse σ,perm_reverse σ.symm⟩
  map_one' := by
    apply Units.ext
    ext i j
    change (perm (1 : Equiv.Perm ι) : Matrix ι ι F) i j = (1 : Matrix ι ι F) i j
    simp [perm,Matrix.one_apply]
  map_mul' σ τ := by
    apply Units.ext
    ext i j
    change (perm (σ*τ) : Matrix ι ι F) i j = (perm σ * perm τ : Matrix ι ι F) i j
    rw [perm_apply]
    rfl

theorem moves (σ : Equiv.Perm ι) (h : ∀ i, i ≤ σ i) : σ = 1 := by
  let b := (Fintype.orderIsoFinOfCardEq ι (k := Fintype.card ι) rfl).symm
  let r (i : ι) := (b i).val
  have h₀ := Fintype.sum_equiv σ (fun i ↦ r (σ i)) r (fun _ ↦ rfl)
  ext i
  exact le_antisymm (le_of_not_gt fun hi ↦ by
    have hl : ∑ j, r j < ∑ j, r (σ j) := by
      apply sum_lt_sum (f := r) (g := fun j ↦ r (σ j)) (fun j _ ↦ show b j ≤ b (σ j) from b.monotone (h j))
      exact ⟨i,mem_univ _,show b i < b (σ i) from b.strictMono hi⟩
    exact hl.ne h₀.symm) (h i)

theorem only_identity (A : TriangularLevel O N K) (σ : Equiv.Perm ι)
    (h : Cell (lower ι F) N (weyl ι F σ)) : σ = 1 := by
  obtain ⟨n,hn⟩ := h
  apply moves
  intro i
  by_contra! hi
  have he := lower_iff.mp hn (σ i) i hi
  change (perm σ * n.val.val : Matrix ι ι F) (σ i) i = 0 at he
  rw [Matrix.mul_apply,sum_eq_single i] at he
  · have hi' := ((A.upper n.val).mp n.prop).2.2 i
    simp [perm,hi'] at he
  · intro j _ hj
    simp [perm,Ne.symm hj]
  simp

end BUFM.Control.Steinberg

end
end


-- Positive.GridBorel
section





/-! # The opposite Borel cell at all places above the coefficient prime -/
noncomputable section
namespace BUFM.Control.Adeles.Grid
open Matrix Module Finset Steinberg
universe u v w
set_option maxHeartbeats 1200000

variable {C : Grid.{u}} {W : C.Shape} {F : Type u} [Field F]
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 190000

def Borel (C : Grid.{u}) : Subgroup C.GroupAt :=
  allFactors fun v ↦ lower C.ι (C.F v)

abbrev Weyl (C : Grid.{u}) := C.V → Equiv.Perm C.ι

def reps (C : Grid.{u}) : C.Weyl →* C.GroupAt where
  toFun σ v := weyl C.ι (C.F v) (σ v)
  map_one' := funext fun v ↦ map_one (weyl C.ι (C.F v))
  map_mul' σ τ := funext fun v ↦ map_mul (weyl C.ι (C.F v)) (σ v) (τ v)

def sign (C : Grid.{u}) [Fintype C.V] : C.Weyl →* ℤˣ where
  toFun σ := ∏ v, Equiv.Perm.sign (σ v)
  map_one' := by simp
  map_mul' σ τ := by simp [Finset.prod_mul_distrib]

theorem dominant (C : Grid.{u}) : C.s ∈ C.Borel :=
  (Subgroup.mem_pi _).mpr fun v _ ↦ diagonal_lower (C.regular v).form

namespace Shape
variable (W)
include W

theorem opposite : Disjoint C.Borel (allFactors C.N) := by
  apply Subgroup.disjoint_def.mpr
  intro x hb hn
  funext v
  exact Subgroup.disjoint_def.mp (Steinberg.disjoint (W.atPlace v).triangular)
    ((Subgroup.mem_pi _).mp hb v trivial) ((Subgroup.mem_pi _).mp hn v trivial)

theorem contained (k : C.GroupAt) (hk : k ∈ allFactors W.K) :
    Steinberg.Cell C.Borel (allFactors C.N) k := by
  choose n hn using fun v ↦ level_cell (W.atPlace v).triangular (component ⟨k,hk⟩ v)
  exact ⟨collect n,(Subgroup.mem_pi _).mpr fun v _ ↦ hn v⟩

theorem weyl_test (σ : C.Weyl) (he : Steinberg.Cell C.Borel (allFactors C.N) (C.reps σ)) :
    σ = 1 := by
  obtain ⟨n,hn⟩ := he
  funext v
  exact only_identity (W.atPlace v).triangular (σ v)
    ⟨component n v,(Subgroup.mem_pi _).mp hn v trivial⟩

theorem nonzero_flag [Fintype C.V] [CharZero F] :
    flag C.Borel (allFactors C.N) F ∉ relations F C.reps C.sign :=
  survives W.weyl_test

end Shape

end BUFM.Control.Adeles.Grid

end
end


-- Positive.GridDeterminant
section


/-! # The determinant character and its central power in the product group -/
noncomputable section
namespace BUFM.Control.Adeles.Grid
open Matrix Module Finset Steinberg
universe u v w
set_option maxHeartbeats 1200000

variable {C : Grid.{u}} {W : C.Shape} {F : Type u} [Field F]
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 190000

abbrev UnitsAtAll (C : Grid.{u}) := ∀ v, (C.F v)ˣ

def determinant (C : Grid.{u}) : C.GroupAt →* C.UnitsAtAll where
  toFun g v := GeneralLinearGroup.det (g v)
  map_one' := funext fun _ ↦ map_one GeneralLinearGroup.det
  map_mul' g h := funext fun v ↦ map_mul GeneralLinearGroup.det (g v) (h v)

def scalarPoint (C : Grid.{u}) (g : C.GroupAt) : C.GroupAt :=
  fun v ↦ centre C.ι (C.determinant g v)

theorem scalar_point_mem (g : C.GroupAt) : C.scalarPoint g ∈ C.Borel :=
  (Subgroup.mem_pi _).mpr fun _ _ ↦ centre_lower _

theorem scalar_point_commutes (g h : C.GroupAt) : Commute (C.scalarPoint g) h :=
  show C.scalarPoint g * h = h * C.scalarPoint g from
    funext fun v ↦ (centre_commutes (C.determinant g v) (h v)).eq

theorem determinant_power (g : C.GroupAt) :
    C.determinant (C.scalarPoint g) = C.determinant g ^ (Fintype.card C.ι) := by
  funext v
  rw [Pi.pow_apply]
  exact centre_det _

theorem Shape.on_upper (W : C.Shape) (g : C.GroupAt) (hg : g ∈ allFactors C.N) :
    C.determinant g = 1 := funext fun v ↦
  upper_det (W.atPlace v).triangular (component ⟨g,hg⟩ v)

variable (η : C.UnitsAtAll →* F)

abbrev standard (C : Grid.{u}) (F : Type u) [Field F] :=
  flag C.Borel (allFactors C.N) F

def lineAction (η : C.UnitsAtAll →* F) := translate (η.comp C.determinant)

theorem Shape.positive (W : C.Shape) {I : Type u} [Fintype I]
    (R : OrdinaryReps (allFactors C.N) C.s I) :
    ∑ i, lineAction η (R.line i) (C.standard F) =
      η (C.determinant C.s) • C.standard F := by
  apply twisted R W.opposite C.dominant W.step.1
  intro n hn
  rw [MonoidHom.comp_apply,W.on_upper n hn,map_one]

theorem central_power (g : C.GroupAt) :
    lineAction η (C.scalarPoint g) (C.standard F) =
      η (C.determinant g) ^ Fintype.card C.ι • C.standard F := by
  unfold lineAction standard
  rw [Steinberg.central (scalar_point_mem g) (scalar_point_commutes g),
    MonoidHom.comp_apply,determinant_power,map_pow]

end BUFM.Control.Adeles.Grid

end
end


-- Positive.IntegralDeterminantGrid
section


/-! # Unramified determinant twists are trivial on every ordinary level -/
noncomputable section
namespace BUFM.Control.Adeles.Grid
open Matrix Module Finset Steinberg
universe u v w
set_option maxHeartbeats 1200000

variable {C : Grid.{u}} {W : C.Shape} {F : Type u} [Field F]
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 190000

def UnramifiedTwist (η : C.UnitsAtAll →* F) : Prop :=
  ∀ a, (∀ v, (a v).val ∈ C.O v ∧ (a v).inv ∈ C.O v) → η a = 1

theorem Shape.det_mem (W : C.Shape) (k : C.GroupAt) (hk : k ∈ allFactors W.K)
    (v : C.V) : (C.determinant k v).val ∈ C.O v := by
  have h := (W.atPlace v).triangular.entries _ (component ⟨k,hk⟩ v).prop
  let B : Matrix C.ι C.ι (C.O v) := Matrix.of fun i j ↦ ⟨_,h i j⟩
  have he : (C.O v).subtype (B.det) = (C.determinant k v).val := by
    rw [RingHom.map_det]
    rfl
  rw [← he]
  exact Subtype.prop _

theorem UnramifiedTwist.trivial {η : C.UnitsAtAll →* F} (h : UnramifiedTwist η) (W : C.Shape)
    (k : C.GroupAt) (hk : k ∈ allFactors W.K) : η (C.determinant k) = 1 := by
  refine h _ fun v ↦ ⟨W.det_mem _ hk v,?_⟩
  have he := W.det_mem _ ((allFactors W.K).inv_mem hk) v
  rw [map_inv] at he
  exact he

end BUFM.Control.Adeles.Grid

end
end


-- Positive.PermuteFiltrations
section


/-! # Transporting labelled filtrations to the chosen Jacquet order -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Permutation
variable (σ : Equiv.Perm (Fin n))

abbrev subset (A : Finset (Fin n)) := A.map σ.toEmbedding

abbrev space (F : Type u) [Field F] := LinearEquiv.funCongrLeft F F σ

theorem axes (A : Finset (Fin n)) (F : Type u) [Field F] :
    Submodule.map (space σ F).toLinearMap (coordinate F (subset σ A)) = coordinate F A := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  rw [Submodule.mem_comap,supported_iff,supported_iff]
  constructor
  · intro h i hi
    have hx : x (σ.symm (σ i)) = 0 := h (σ i) (by simp [subset,mem_map_equiv,hi])
    rwa [σ.symm_apply_apply] at hx
  intro h i hi
  exact h (σ.symm i) (fun he ↦ hi (mem_map_equiv.mpr he))

def filtration (B : Filtration F n) : Filtration F n where
  D b := Submodule.map (space σ F).toLinearMap (B.D b)
  mono _ _ hb := Submodule.map_mono (B.mono hb)
  dim b := ((space σ F).finrank_map_eq _).trans (B.dim b)

theorem depth (B : Filtration F n) (A : Finset (Fin n)) (b : ℕ) :
    (filtration σ B).depth A b = B.depth (subset σ A) b := by
  unfold Filtration.depth
  rw [← axes σ A F]
  change finrank F (Submodule.map (space σ F).toLinearMap (coordinate F (subset σ A)) ⊓
    Submodule.map (space σ F).toLinearMap (B.D b) : Submodule F _) = _
  rw [← Submodule.map_inf (space σ F).toLinearMap (space σ F).injective,(space σ F).finrank_map_eq]

theorem hodge_total (B : S → Filtration F n) (A : Finset (Fin n)) :
    total (filtration σ ∘ B) A = total B (subset σ A) := by
  simp only [total,Filtration.hodge,Function.comp_apply,depth]

end Permutation

end BUFM.Periods

end
end


-- Positive.PermuteNewton
section


/-! # Transporting the Newton number, the monodromy test and the filtration jumps -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Permutation
variable (σ : Equiv.Perm (Fin n))

abbrev operator (F : Type u) [Field F] := Matrix.reindexAlgEquiv F F σ.symm

theorem preserves (h : Preserves (operator σ F M) A) : Preserves M (subset σ A) := by
  intro i hi j hj
  have he := h (σ.symm i) (fun ha ↦ hi (mem_map_equiv.mpr ha)) _ (mem_map_equiv.mp hj)
  change M (σ (σ.symm i)) (σ (σ.symm j)) = 0 at he
  rwa [σ.apply_symm_apply,σ.apply_symm_apply] at he

omit [Fintype S] in
theorem jump (h : Split.Jump (filtration σ ∘ B) A C j) :
    Split.Jump B (subset σ A) (subset σ C) j := by
  intro s l
  rw [← depth,← depth]
  exact h s l

variable (he : ∀ i : Fin n, b i.val = a (σ i).val)
include he

theorem diagonal :
    operator σ F (diag n a) = diag n b := by
  ext i j
  change Matrix.diagonal (fun l : Fin n ↦ a l.val) (σ i) (σ j) = _
  by_cases h : i = j
  · subst i
    rw [diag,diagonal_apply_eq,diagonal_apply_eq,he]
  rw [diag,diagonal_apply_ne _ (σ.injective.ne h),diagonal_apply_ne _ h]

theorem newton_total (S : Type u) [Fintype S] (ν : Slope F q) (A : Finset (Fin n)) :
    expected S ν b A = expected S ν a (subset σ A) := by
  rw [expected,expected,newton,newton,subset,Finset.sum_map]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ congrArg ν.val (he i)

theorem eligible (h : Eligible (filtration σ ∘ B) (operator σ F M) ν b A) :
    Eligible B M ν a (subset σ A) := by
  have heq := h.2
  rw [hodge_total,newton_total σ he] at heq
  exact ⟨preserves σ h.1,heq⟩

end Permutation

end BUFM.Periods

end
end


-- Positive.PermuteComparison
section


/-! # Transport of weak admissibility and the exact period realization -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Permutation
variable (σ : Equiv.Perm (Fin n))

variable (he : ∀ i : Fin n, b i.val = a (σ i).val)
include he

def comparison (D : Comparison B M ν a θ R L) :
    Comparison (filtration σ ∘ B) (operator σ F M) ν b (θ ∘ σ) R L where
  weak A hA := by
    rw [hodge_total,newton_total σ he]
    exact D.weak _ (preserves σ hA)
  sub A hA := D.sub _ (eligible σ he hA)
  rank A hA := (D.rank _ (eligible σ he hA)).trans (card_map _)
  mono _ _ _ _ h := D.mono _ _ _ _ (map_subset_map.mpr h)
  stable _ _ := D.stable _ _
  quotient A hA C hC i k hi hE hM hB := by
    have h₀ : σ i ∉ subset σ A := by simp [subset,mem_map_equiv,hi]
    have h₁ : subset σ C = insert (σ i) (subset σ A) := by
      rw [hE,subset,map_insert];rfl
    exact D.quotient _ (eligible σ he hA) _ (eligible σ he hC) _ _ h₀ h₁ hM (jump σ hB)

end Permutation

end BUFM.Periods

end
end


-- Positive.QuotientSection
section


/-! # Coordinates of a one-dimensional subquotient -/
noncomputable section
namespace BUFM.Periods
open Matrix Module Finset Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {F ι S G : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Fintype S]
    [Group G] {n i j q : ℕ} {ν : Slope F q} {a b : ℕ → F}
    {B : S → Filtration F n} {M Φ : Matrix (Fin n) (Fin n) F}
    {A C : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {I : Type u} [Group I] {u : I →* G} {R : G →* Matrix ι ι F}
    {θ : Fin n → I → F} {ε : I → F} {L : Lines G I F}

namespace Weil
variable {U V : Submodule F (ι → F)} {x : ι → F}

omit [DecidableEq ι] [Fintype ι] in
theorem one_more (hU : U ≤ V) (hd : finrank F V = finrank F U + 1) :
    ∃ x ∈ V, x ∉ U := by
  by_contra! h
  have he : U = V := le_antisymm hU (fun _ ↦ h _)
  rw [he] at hd
  omega

omit [DecidableEq ι] in
theorem one_more_span (hU : U ≤ V) (hd : finrank F V = finrank F U + 1)
    (hx : x ∈ V) (hn : x ∉ U) : U ⊔ Submodule.span F {x} = V := by
  have hnot : x ≠ 0 := fun he ↦ hn (he.symm ▸ U.zero_mem)
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span F {x})
  rw [(Submodule.disjoint_span_singleton_of_not_mem hn).eq_bot,
    finrank_span_singleton hnot,finrank_bot,add_zero] at h
  apply Submodule.eq_of_le_of_finrank_le
  · exact sup_le hU ((Submodule.span_singleton_le_iff_mem x V).mpr hx)
  exact (hd.trans h.symm).le

omit [DecidableEq ι] in
theorem modulo (hU : U ≤ V) (hd : finrank F V = finrank F U + 1)
    (hx : x ∈ V) (hn : x ∉ U) (y : ι → F) (hy : y ∈ V) :
    ∃ k : F, y - k • x ∈ U := by
  have ht : y ∈ U ⊔ Submodule.span F {x} := (one_more_span hU hd hx hn).symm ▸ hy
  obtain ⟨z,hz,t,ht₀,rfl⟩ := Submodule.mem_sup.mp ht
  obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp ht₀
  exact ⟨k,by rw [add_sub_cancel_right];exact hz⟩

end Weil

end BUFM.Periods

end
end
