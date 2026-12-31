import CoreBatch10345
import CoreBatch10270
import CoreBatch10342
import CoreBatch10299
import CoreBatch10272
import CoreBatch00285
import CoreBatch10347
import BUFM.InvariantEigenline
import BUFM.SingleInvariant
import CoreBatch10340
import CoreBatch00751
import CoreBatch10329


-- Positive.FixedMatrixEntries
section


/-! # A finite coefficient set fixing a change of Hodge–Tate basis and its inverse -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
namespace Hodge
namespace Transport
variable {K E L Ω ι : Type u} [Field K] [Field E] [Field L] [Field Ω] [CharZero Ω]
    [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {κ : ℤ_[p] →+* E} {β : ℤ_[p] →+* L}
    {i : E →+* Ω} {j : L →+* Ω}
    {r s : GK K →* GL ι E} {D : CompletionData κ}
    {b : ι → ℤ} {τ : AlgebraicClosure K →+* E}
    (q : E ≃+* L) (hq : ∀ x, q (κ x) = β x)
    (hβ : AlgebraicAt β)
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 220000


open scoped Classical

def entries (P : GL ι E) := Finset.univ.image (fun x : ι × ι ↦ P.val x.1 x.2)
def locks (S : Finset E) (P : GL ι E) := S ∪ entries P ∪ entries P⁻¹

variable {P : GL ι E} {S : Finset E} {α : D.C ≃+* D.C}

theorem fixed (h : ∀ z ∈ entries P, α (D.i z) = D.i z) :
    α.toRingHom.mapMatrix (D.i.mapMatrix P.val) = D.i.mapMatrix P.val := by
  ext i j
  exact h (P.val i j) (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)

theorem conjugate_fixed (a : ∀ g, P * r g * P⁻¹ = s g)
    (h : ∀ z ∈ locks S P, α (D.i z) = D.i z)
    (ht : ∀ g i j, α (D.i ((r g).val i j)) = D.i ((r g).val i j)) :
    ∀ g i j, α (D.i ((s g).val i j)) = D.i ((s g).val i j) := by
  have hx := fixed (P:=P) (α:=α) (D:=D)
    (fun z hz ↦ h _ (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hz)))))
  have hy := fixed (P:=P⁻¹) (α:=α) (D:=D)
    (fun z hz ↦ h _ (Finset.mem_union.mpr (.inr hz)))
  intro g i j
  have hg : α.toRingHom.mapMatrix (D.i.mapMatrix (r g).val) = D.i.mapMatrix (r g).val :=
    Matrix.ext (ht g)
  have hs : α.toRingHom.mapMatrix (D.i.mapMatrix (s g).val) = D.i.mapMatrix (s g).val := by
    rw [← a,Units.val_mul,Units.val_mul,map_mul,map_mul,map_mul,map_mul,hx,hg,hy]
  exact congrArg (fun M ↦ M i j) hs

end Transport
end Hodge
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ConjugatingHodgeBases
section



/-! # Hodge–Tate bases for a conjugate representation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
namespace Hodge
namespace Transport
variable {K E L Ω ι : Type u} [Field K] [Field E] [Field L] [Field Ω] [CharZero Ω]
    [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {κ : ℤ_[p] →+* E} {β : ℤ_[p] →+* L}
    {i : E →+* Ω} {j : L →+* Ω}
    {r s : GK K →* GL ι E} {D : CompletionData κ}
    {b : ι → ℤ} {τ : AlgebraicClosure K →+* E}
    (q : E ≃+* L) (hq : ∀ x, q (κ x) = β x)
    (hβ : AlgebraicAt β)
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 220000


variable {P : GL ι E}

theorem basis (a : ∀ g, P * r g * P⁻¹ = s g)
    (h : D.BasisAt r τ b) : D.BasisAt s τ b := by
  classical
  obtain ⟨S,X,hX⟩ := h
  refine ⟨locks S P,GeneralLinearGroup.map D.i P * X,?_⟩
  intro α hc hz hs
  obtain ⟨ha,hb⟩ := hX α hc hz
    (fun z h ↦ hs _ (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl h)))))
  refine ⟨conjugate_fixed a hs ha,?_⟩
  intro g hg
  have hx := fixed (P:=P) (α:=α) (D:=D)
    (fun z h ↦ hs _ (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr h)))))
  have he : (s g).val * P.val = P.val * (r g).val := by
    rw [← a,Units.val_mul,Units.val_mul,Units.inv_mul_cancel_right]
  rw [Units.val_mul,map_mul]
  change D.i.mapMatrix (s g).val *
      (α.toRingHom.mapMatrix (D.i.mapMatrix P.val) * α.toRingHom.mapMatrix X.val) =
    D.i.mapMatrix P.val * X.val * _
  rw [hx,← Matrix.mul_assoc,← map_mul,he,map_mul,Matrix.mul_assoc,hb g hg,
    Matrix.mul_assoc]

variable [NumberField K] {a : (K →ₐ[ℚ] Ω) → ι → ℤ}

theorem conjugate (a₀ : ∀ g, P * r g * P⁻¹ = s g)
    (h : graded κ i r a) : graded κ i s a := by
  obtain ⟨hi,D,hD⟩ := h
  exact ⟨hi,D,fun τ ↦ basis a₀ (hD τ)⟩

include hq hβ in
theorem transfer {t : GK K →* GL ι L} (P : GL ι L) (he : ∀ x, j (q x) = i x)
    (hc : ChangeOfRealization.Intertwines q P r t) (h : graded κ i r a) : graded β j t a :=
  conjugate (r:=(GeneralLinearGroup.map q.toRingHom).comp r) (s:=t) (P:=P) hc (weights q hq hβ h he)

end Transport
end Hodge
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.StrongFromGood
section


/-! # The strong local statements follow from weak transfer of Satake parameters -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 450000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

open Form.Normalized
variable {W : Weil R} {i : Closure V.D ≃+* Ω}


namespace FromGood
open Uniqueness
variable {S : Satake.Data K (Fintype.card ι)} {W' : Weil S}
    {q : GK K →* GL ι (Closure V.D)}

open Dwork.Correction
variable {R' : Satake.Data N (Fintype.card ι)} {U' : Weil R'}
    {r' : GK N →* GL ι (Closure V.D)} {η : GK N →* ℂˣ}


theorem restriction [IsGalois N K] (E : Arithmetic.{u}) (C : Chebotarev K)
    (Z : FieldView N K) (a : AttachedAll R) (b : AttachedAll S) (h : R.transfer S) :
    Satake.Data.Restriction Z R S := by
  refine ⟨h,fun v w hw ↦ (at_place E C Z a b h v w hw).1,?_⟩
  intro v
  obtain ⟨w,hw⟩ := prime_above v
  exact (at_place E C Z a b h v w hw).2

theorem twist (E : Arithmetic.{u}) (C : Chebotarev N) (a : AttachedAll R)
    (b : AttachedAll R') (hc : IsLocallyConstant η) (h : TwistGood R R' η) :
    Satake.Data.Twist R R' η := by
  refine ⟨h,?_⟩
  intro v
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨p,hp,hv,V,hV⟩ := auxiliary.{u} (Primes.below v)
  haveI := hp
  haveI := hV
  obtain ⟨c⟩ := comparison_exists V.D
  obtain ⟨W,ha⟩ := a
  obtain ⟨U,hb⟩ := b
  obtain ⟨t,ht⟩ := ha V c
  obtain ⟨r,hr⟩ := hb V c
  obtain ⟨B,hB⟩ := conjugate_twist E C ht hr hc h
  obtain ⟨F⟩ := (ht.galois E).inertial _ hv _ hw
  obtain ⟨D⟩ := (hr.galois E).inertial _ hv _ hw
  exact local_twist F D (R.finitePart.lc _ _ _) (R'.finitePart.lc _ _ _) hc
    ⟨_,W.nil _⟩ ⟨_,U.nil _⟩ hB
end FromGood
end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.WeakCyclicOperations
section



/-! # Weak prime cyclic base change and twisting on good Frobenius classes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake

namespace Catalogue
variable (S : Catalogue.{u}) {R : Data N n} {T : Data K n}

open Primes.Marking.Ambient.Projection LocalComparison.Common
variable {D : DefiniteCatalogue.{u}}

/-- These operations specify no relation at the ramified places. -/
structure WeakOperations (S : Catalogue.{u}) : Prop where
  twist : ∀ {N L : Type u} [Field N] [Field L] [NumberField N] [NumberField L] [Algebra L N]
    {n : ℕ} (Q : FieldView L N) (R : Data N n) (χ : GK N →* ℂˣ),
    S.polarized Q R → IsLocallyConstant χ →
    ∃ U, S.polarized Q U ∧ FromGood.TwistGood R U χ
  quadratic : ∀ {N K : Type u} [Field N] [NumberField N] [Field K] [NumberField K] [Algebra N K]
    {n : ℕ} (Z : FieldView N K) (R : Data N n),
    CM Z → S.real R → Data.NoTwist Z R →
    ∃ T, S.polarized Z T ∧ R.transfer T
  cyclic : ∀ {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K]
    [Algebra A K] [IsGalois N K] {n : ℕ} (Q : FieldView L N)
    (W : FieldView A K) (Z : FieldView N K) (R : Data N n), CM Q → CM W →
    S.polarized Q R → S.csd Q R →
    (finrank N K = 1 ∨ ((finrank N K).Prime ∧ Data.NoTwist Z R)) →
    ∃ T, S.polarized W T ∧ R.transfer T

theorem index_type (n : ℕ) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : LinearOrder ι), Fintype.card ι = n := by
  let ι := ULift.{u} (Fin n)
  letI := LinearOrder.lift' ULift.down (show Function.Injective (ULift.down : ι → Fin n)
    from ULift.down_injective)
  exact ⟨ι,inferInstance,inferInstance,by simp [ι]⟩

end Catalogue
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.StrengthenCyclic
section


/-! # Strong local consequences of weak cyclic base change and twisting -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 620000

open Dwork.Hecke Conjugation
namespace Satake

namespace Catalogue
variable (S : Catalogue.{u}) {R : Data N n} {T : Data K n}

open Primes.Marking.Ambient.Projection LocalComparison.Common
variable {D : DefiniteCatalogue.{u}}

variable {S}

theorem WeakOperations.strong (i : S.WeakOperations) (h : Families S D) (E : Arithmetic.{u})
    (C : ∀ (F : Type u) [Field F] [NumberField F], Chebotarev F) : S.Operations where
  twist := by
    intro N L _ _ _ _ _ n Q R χ hR hχ
    obtain ⟨ι,_,_,rfl⟩ := index_type.{u} n
    obtain ⟨U,hU,hg⟩ := i.twist Q R χ hR hχ
    exact ⟨U,hU,FromGood.twist (ι:=ι) E (C N) (FromGood.at_cm h hR)
      (FromGood.at_cm h hU) hχ hg⟩
  quadratic := by
    intro N K _ _ _ _ _ n Z R hc hR hn
    obtain ⟨ι,_,_,rfl⟩ := index_type.{u} n
    letI : Algebra.IsQuadraticExtension N K := ⟨hc.degree⟩
    obtain ⟨U,hU,hg⟩ := i.quadratic Z R hc hR hn
    exact ⟨U,hU,FromGood.restriction (ι:=ι) E (C K) Z (FromGood.at_real h hc.real hR)
      (FromGood.at_cm h hU) hg⟩
  cyclic := by
    intro K L N A _ _ _ _ _ _ _ _ _ _ _ _ n Q W Z R hQ hW hR hc hn
    obtain ⟨ι,_,_,rfl⟩ := index_type.{u} n
    obtain ⟨U,hU,hg⟩ := i.cyclic Q W Z R hQ hW hR hc hn
    exact ⟨U,hU,FromGood.restriction (ι:=ι) E (C K) Z (FromGood.at_cm h hR)
      (FromGood.at_cm h hU) hg⟩

end Catalogue
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.WeilRepresentationExt
section



/-! # Weil representations are determined by inertia and any one geometric Frobenius -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.LocalWeil
open Primes Reduction
universe u v
variable {K : Type u} [Field K] (z : Frobenius K)
    {a : GK K} {M : Type v} [Monoid M]

theorem change_lift {H : Subgroup (GK K)} (hi : inertia z.w ≤ H)
    {a b : GK K} (ha : IsFrobenius z.w z.v a) (hb : IsFrobenius z.w z.v b)
    (h : b ∈ H) : a ∈ H := by
  have hu := RelativeFrobenius.iterate ha 1
  have hv := RelativeFrobenius.iterate hb 1
  rw [pow_one,pow_one] at hu hv
  have hd : a*b⁻¹ ∈ H := hi (RelativeFrobenius.coincident hu hv)
  have hh := H.mul_mem hd h
  rwa [mul_assoc,inv_mul_cancel,mul_one] at hh

def geometricLift (ha : IsFrobenius z.w z.v a) : group z :=
  ⟨a⁻¹,(group z).inv_mem (change_lift z (contains z) ha z.frob (frob z).prop)⟩

theorem hom_ext {r s : group z →* M} (ha : IsFrobenius z.w z.v a)
    (hf : r (geometricLift z ha) = s (geometricLift z ha))
    (hi : ∀ x, r (incl z x) = s (incl z x)) : r = s := by
  let H := (r.eqLocus s).map (group z).subtype
  have h₁ : inertia z.w ≤ H := fun x hx ↦ ⟨incl z ⟨x,hx⟩,hi _,rfl⟩
  have h₂ : a⁻¹ ∈ H := ⟨geometricLift z ha,hf,rfl⟩
  have hg : group z ≤ H :=
    lifted_iff h₁ (change_lift z h₁ z.frob ha (H.inv_mem_iff.mp h₂))
  ext x
  obtain ⟨y,hy,he⟩ := hg x.prop
  exact (show y = x from Subtype.ext he) ▸ (show r y = s y from hy)

end BUFM.PositiveBG.PlaceRing.LocalWeil

end
end


-- Positive.WeilIrreducibleUnramified
section





/-! # An irreducible unramified complex Weil representation has dimension one -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments
open Matrix Module Reduction SingleBlock Primes PlaceRing PlaceRing.LocalWeil
open LocalComparison.Common
universe u v
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 360000
variable {n a b : ℕ} {N : Type u} [Field N] [NumberField N] {y : Place N}
    {w : RootIdeal N} {z : Frobenius N} {Y : Classes.{u}} {P : Y.WeilTable}

omit [NumberField N] in
theorem unramified_cyclic {G : Type v} [Group G] (s : group z →* G)
    (h : ∀ g, s (LocalWeil.incl z g) = 1) (a : group z) :
    s a ∈ Subgroup.zpowers (s (LocalWeil.frob z)) := by
  let C := (Subgroup.zpowers (s (LocalWeil.frob z))).comap s
  let H := C.map (group z).subtype
  have hi : inertia z.w ≤ H := by
    intro g hg
    refine ⟨LocalWeil.incl z ⟨g,hg⟩,?_,rfl⟩
    exact (Subgroup.mem_comap.mpr (by rw [h]; exact Subgroup.one_mem _))
  have hf : z.φ ∈ H :=
    ⟨LocalWeil.frob z,Subgroup.mem_comap.mpr (Subgroup.mem_zpowers _),rfl⟩
  have hg : group z ≤ H := sup_le hi (Subgroup.zpowers_le.mpr hf)
  obtain ⟨d,hd,he⟩ := hg a.property
  exact (show d = a from Subtype.ext he) ▸ (show d ∈ C from hd)

omit [NumberField N] in
theorem unramified_dimension (s : group z →* GL (Fin a) ℂ)
    (ha : 0 < a) (hi : Simple s.range)
    (h : ∀ g, s (LocalWeil.incl z g) = 1) : a = 1 := by
  haveI : NeZero a := ⟨ha.ne'⟩
  let r := SingleBlock.action.comp s
  have hc (g k : group z) : Commute (s g) (s k) := by
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (unramified_cyclic s h g)
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (unramified_cyclic s h k)
    rw [← hi,← hj]
    exact (Commute.refl _).zpow_zpow _ _
  obtain ⟨x,hx,he⟩ := commuting_line (r:=r) (by
    intro g k v
    exact congrArg (fun t : Module.End ℂ (Fin a → ℂ) ↦ t v)
      ((hc g k).map SingleBlock.action).eq)
  let W := Submodule.span ℂ {x}
  have hw : Invariant s.range W := by
    rintro _ ⟨g,rfl⟩ v hv
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨c,hh⟩ := he g
    change r g (d • x) ∈ W
    rw [map_smul,hh,smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have hf : finrank ℂ W = 1 := finrank_span_singleton hx
  rcases hi W hw with e | e
  · rw [e,finrank_bot] at hf
    contradiction
  rw [e,finrank_top,finrank_pi,Fintype.card_fin] at hf
  exact hf

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments

end
end


-- Positive.DimensionOfTheLongestSegment
section


/-! # Recognizing the single segment by its length -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments
open Matrix Module Reduction SingleBlock Primes PlaceRing PlaceRing.LocalWeil
open LocalComparison.Common
universe u v
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 360000
variable {n a b : ℕ} {N : Type u} [Field N] [NumberField N] {y : Place N}
    {w : RootIdeal N} {z : Frobenius N} {Y : Classes.{u}} {P : Y.WeilTable}

/-- For each segment record the degree of its supercuspidal base,
its length, and whether the base is an unramified character. -/
structure Segments (n : ℕ) where
  count : ℕ
  degree : Fin count → ℕ
  length : Fin count → ℕ
  degree_pos : ∀ i, 0 < degree i
  length_pos : ∀ i, 0 < length i
  total : ∑ i, degree i * length i = n
  unramified : Fin count → Prop

namespace Segments
variable (T : Segments n)

def Principal := ∀ i, T.degree i = 1 ∧ T.unramified i

def Spherical := T.Principal ∧ ∀ i, T.length i = 1

def Special := ∃ i, (∀ j, j = i) ∧ T.degree i = 1 ∧ T.unramified i

theorem length_le (i : Fin T.count) : T.length i ≤ n := by
  have h : T.degree i * T.length i ≤ ∑ j, T.degree j * T.length j :=
    Finset.single_le_sum (f:=fun j ↦ T.degree j * T.length j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [T.total] at h
  exact le_trans (Nat.le_mul_of_pos_left _ (T.degree_pos i)) h

theorem single (i : Fin T.count) (h : T.length i = n) (j : Fin T.count) : j = i := by
  by_contra hn
  have he : T.degree j * T.length j + T.degree i * T.length i ≤ n := by
    have hu := Finset.sum_le_sum_of_subset (f:=fun k ↦ T.degree k * T.length k)
      (Finset.subset_univ ({j,i} : Finset (Fin T.count)))
    rwa [Finset.sum_pair hn,T.total] at hu
  have hp := Nat.mul_pos (T.degree_pos j) (T.length_pos j)
  have hi := Nat.le_mul_of_pos_left (T.length i) (T.degree_pos i)
  omega

theorem special_iff : T.Special ↔ T.Principal ∧ ∃ i, T.length i = n := by
  constructor
  · rintro ⟨i,hu,hd,h⟩
    refine ⟨fun j ↦ (hu j).symm ▸ (show T.degree i = 1 ∧ T.unramified i from ⟨hd,h⟩),i,?_⟩
    have he := T.total
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hn ↦ (hn (hu j)).elim),hd,one_mul] at he
    exact he
  rintro ⟨h,i,hi⟩
  exact ⟨i,T.single i hi,h i⟩

end Segments
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments

end
end


-- Positive.GeneratingMonodromyChains
section


/-! # Monodromy strings on generating subspaces -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments
open Matrix Module Reduction SingleBlock Primes PlaceRing PlaceRing.LocalWeil
open LocalComparison.Common
universe u v
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 360000
variable {n a b : ℕ} {N : Type u} [Field N] [NumberField N] {y : Place N}
    {w : RootIdeal N} {z : Frobenius N} {Y : Classes.{u}} {P : Y.WeilTable}
abbrev Coordinates (n : ℕ) := Fin n → ℂ
abbrev Operator (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {T : Segments n} {M : Operator n}

/-- A vector in the last copy of each supercuspidal base generates
a chain under monodromy. The maps use a common basis in dimension n. -/
structure Chains (T : Segments n) (M : Operator n) where
  top : ∀ i, Coordinates (T.degree i) →ₗ[ℂ] Coordinates n
  last : ∀ i, Function.Injective (fun x ↦ (M ^ (T.length i - 1)) *ᵥ top i x)
  stop : ∀ i x, (M ^ T.length i) *ᵥ top i x = 0
  span : ∀ U : Submodule ℂ (Coordinates n),
    (∀ i, ∀ j < T.length i, ∀ x, (M ^ j) *ᵥ top i x ∈ U) → U = ⊤

namespace Chains
variable (C : Chains T M)

theorem injective (i : Fin T.count) : Function.Injective (C.top i) := by
  intro x y h
  apply C.last i
  dsimp only
  rw [h]

theorem ext {A B : Operator n}
    (h : ∀ i, ∀ j < T.length i, ∀ x, A *ᵥ (M ^ j) *ᵥ C.top i x =
      B *ᵥ (M ^ j) *ᵥ C.top i x) : A = B := by
  have he := C.span (LinearMap.ker (Matrix.toLin' (A-B))) (by
    intro i j hj x
    rw [LinearMap.mem_ker,Matrix.toLin'_apply,Matrix.sub_mulVec,h i j hj,sub_self])
  apply Matrix.ext_of_mulVec_single
  intro k
  have hk : Pi.single k (1:ℂ) ∈ LinearMap.ker (Matrix.toLin' (A-B)) := by rw [he]; trivial
  rwa [LinearMap.mem_ker,Matrix.toLin'_apply,Matrix.sub_mulVec,sub_eq_zero] at hk

theorem after (i : Fin T.count) (hj : T.length i ≤ b) (x : Coordinates (T.degree i)) :
    (M^b) *ᵥ C.top i x = 0 := by
  rw [← Nat.sub_add_cancel hj,pow_add,← Matrix.mulVec_mulVec,C.stop,Matrix.mulVec_zero]

end Chains
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments

end
end


-- Positive.MonodromyIndexFromLengths
section


/-! # Reading the nilpotence index from the lengths of all segments -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments
open Matrix Module Reduction SingleBlock Primes PlaceRing PlaceRing.LocalWeil
open LocalComparison.Common
universe u v
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 360000
variable {n a b : ℕ} {N : Type u} [Field N] [NumberField N] {y : Place N}
    {w : RootIdeal N} {z : Frobenius N} {Y : Classes.{u}} {P : Y.WeilTable}
variable {T : Segments n} {M : Operator n}
namespace Chains
variable (C : Chains T M)
include C

theorem exponent (m : ℕ) : M ^ m = 0 ↔ ∀ i, T.length i ≤ m := by
  constructor
  · intro he i
    by_contra! h
    have hu := pow_eq_zero_of_le (show m ≤ T.length i - 1 by omega) he
    haveI : NeZero (T.degree i) := ⟨(T.degree_pos i).ne'⟩
    obtain ⟨x,hx⟩ := exists_ne (0 : Coordinates (T.degree i))
    exact hx (C.last i (by simp only [hu,Matrix.zero_mulVec]))
  intro h
  apply C.ext
  intro i j _ x
  rw [Matrix.zero_mulVec,Matrix.mulVec_mulVec,← pow_add]
  exact C.after i (by have := h i; omega) x

theorem no_monodromy : M = 0 ↔ ∀ i, T.length i = 1 := by
  have h := C.exponent 1
  rw [pow_one] at h
  exact h.trans (forall_congr' fun i ↦ by have := T.length_pos i; omega)

theorem longest (hn : 0 < n) :
    (M^n = 0 ∧ ∀ m < n, M^m ≠ 0) ↔ ∃ i, T.length i = n := by
  constructor
  · intro h
    by_contra! he
    apply h.2 (n-1) (by omega)
    apply (C.exponent _).mpr
    intro i
    have hl := T.length_le i
    have hh := he i
    omega
  rintro ⟨i,hi⟩
  exact ⟨(C.exponent n).mpr T.length_le,fun m hm h ↦
    (not_le_of_gt hm) (hi.ge.trans ((C.exponent m).mp h i))⟩

end Chains
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments

end
end


-- Positive.InertiaOnLocalSegments
section


/-! # Inertia on each irreducible base and on all of its monodromy translates -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments
open Matrix Module Reduction SingleBlock Primes PlaceRing PlaceRing.LocalWeil
open LocalComparison.Common
universe u v
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 360000
variable {n a b : ℕ} {N : Type u} [Field N] [NumberField N] {y : Place N}
    {w : RootIdeal N} {z : Frobenius N} {Y : Classes.{u}} {P : Y.WeilTable}

variable {T : Segments n} {M : Operator n} {s : inertia w →* GL (Fin n) ℂ}

structure LocalModel (T : Segments n) (M : Operator n) (y : Place N)
    (s : inertia w →* GL (Fin n) ℂ) where
  chains : Chains T M
  lift : GK N
  above : IsFrobenius w y lift
  base : ∀ i, group (⟨y,w,lift,above⟩ : Frobenius N) →* GL (Fin (T.degree i)) ℂ
  simple : ∀ i, Simple (base i).range
  degree_one : ∀ i, T.degree i = 1 →
    (T.unramified i ↔ ∀ g, base i (LocalWeil.incl _ g) = 1)
  commutes : ∀ g, Commute (s g).val M
  intertwines : ∀ i g x, (s g).val *ᵥ chains.top i x =
    chains.top i ((base i (LocalWeil.incl _ g)).val *ᵥ x)

namespace LocalModel
variable (A : LocalModel T M y s)
omit [NumberField N]

theorem on_base (h : s = 1) (i : Fin T.count) (g : inertia w) :
    A.base i (LocalWeil.incl _ g) = 1 := by
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro k
  apply A.chains.injective i
  have hg : s g = 1 := by rw [h,MonoidHom.one_apply]
  rw [← A.intertwines,hg,Units.val_one,Matrix.one_mulVec,Units.val_one,Matrix.one_mulVec]

theorem on_chains (i : Fin T.count) (g : inertia w)
    (hi : A.base i (LocalWeil.incl _ g) = 1) (j : ℕ) (x : Coordinates (T.degree i)) :
    (s g).val *ᵥ (M ^ j) *ᵥ A.chains.top i x = (M ^ j) *ᵥ A.chains.top i x := by
  rw [Matrix.mulVec_mulVec,((A.commutes g).pow_right j).eq,← Matrix.mulVec_mulVec,
    A.intertwines,hi,Units.val_one,Matrix.one_mulVec]

include A in
theorem principal_iff : T.Principal ↔ s = 1 := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro g
    apply Units.ext
    apply A.chains.ext
    intro i j _ x
    rw [MonoidHom.one_apply,Units.val_one,Matrix.one_mulVec]
    exact A.on_chains i g ((A.degree_one i (h i).1).mp (h i).2 g) j x
  intro h i
  have hi := A.on_base h i
  have hd := unramified_dimension (A.base i) (T.degree_pos i) (A.simple i) hi
  exact ⟨hd,(A.degree_one i hd).mpr hi⟩

end LocalModel
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments

end
end


-- Positive.RecognitionByLocalSegments
section


/-! # Three tests for the segment description of a complex local representation -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments
open Matrix Module Reduction SingleBlock Primes PlaceRing PlaceRing.LocalWeil
open LocalComparison.Common
universe u v
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 360000
variable {n a b : ℕ} {N : Type u} [Field N] [NumberField N] {y : Place N}
    {w : RootIdeal N} {z : Frobenius N} {Y : Classes.{u}} {P : Y.WeilTable}

variable {T : Segments n} {R : Satake.Data N n}

def Realizes (T : Segments n) (R : Satake.Data N n) (y : Place N) : Prop :=
  ∀ w hw, Nonempty (LocalModel T (R.monodromy y) y (R.finitePart.act y w hw))

namespace Realizes
omit [NumberField N]

theorem principal (h : Realizes T R y) : T.Principal ↔
    ∀ w hw, R.finitePart.act y w hw = 1 := by
  constructor
  · intro hp w hw
    obtain ⟨A⟩ := h w hw
    exact A.principal_iff.mp hp
  intro hp
  obtain ⟨w,hw⟩ := prime_above y
  obtain ⟨A⟩ := h w hw
  exact A.principal_iff.mpr (hp w hw)

theorem spherical (h : Realizes T R y) : T.Spherical ↔ UnramifiedParameter R y := by
  obtain ⟨w,hw⟩ := prime_above y
  obtain ⟨A⟩ := h w hw
  rw [Segments.Spherical,h.principal,← A.chains.no_monodromy,and_comm]
  rfl

theorem special (h : Realizes T R y) : T.Special ↔
    (∀ w hw, R.finitePart.act y w hw = 1) ∧ SingleString R y := by
  obtain ⟨w,hw⟩ := prime_above y
  obtain ⟨A⟩ := h w hw
  rw [Segments.special_iff,h.principal,← A.chains.longest R.positive]
  rfl

end Realizes
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments

end
end


-- Positive.InertiaOnASingleString
section


/-! # Inertia is scalar on a single full monodromy string -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments
open Matrix Module Reduction SingleBlock Primes PlaceRing PlaceRing.LocalWeil
open LocalComparison.Common
universe u v
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 360000
variable {n a b : ℕ} {N : Type u} [Field N] [NumberField N] {y : Place N}
    {w : RootIdeal N} {z : Frobenius N} {Y : Classes.{u}} {P : Y.WeilTable}

variable {T : Segments n} {M : Operator n} {s : inertia w →* GL (Fin n) ℂ}

namespace LocalModel
variable (A : LocalModel T M y s)
omit [NumberField N]

theorem one_dim (i : Fin T.count) (hi : T.length i = n) : T.degree i = 1 := by
  have hh := T.total
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj ↦ (hj (T.single i hi j)).elim)] at hh
  exact Nat.eq_of_mul_eq_mul_right (T.length_pos i) (hh.trans (hi.symm.trans (one_mul _).symm))

theorem scalar_base (i : Fin T.count) (hi : T.degree i = 1) (g : inertia w) :
    ∃ a : ℂ, ∀ x : Coordinates (T.degree i),
      (A.base i (LocalWeil.incl _ g)).val *ᵥ x = a • x := by
  let o : Fin (T.degree i) := ⟨0,T.degree_pos i⟩
  have ho (j : Fin (T.degree i)) : j = o := Fin.ext (by have := j.isLt; change j.val = 0; omega)
  refine ⟨(A.base i (LocalWeil.incl _ g)).val o o,fun x ↦ ?_⟩
  funext j
  rw [ho j,Matrix.mulVec,dotProduct,Finset.sum_eq_single_of_mem o (Finset.mem_univ _)
    (fun l _ hl ↦ (hl (ho l)).elim)]
  rfl

include A in
theorem scalar (hn : 0 < n) (hl : M ^ (n-1) ≠ 0) (g : inertia w) :
    ∃ a : ℂ, (s g).val = a • (1 : Operator n) := by
  obtain ⟨i,hi⟩ := (A.chains.longest hn).mp
    ⟨(A.chains.exponent n).mpr T.length_le,
      fun j hj he ↦ hl (pow_eq_zero_of_le (by omega) he)⟩
  obtain ⟨a,ha⟩ := A.scalar_base i (one_dim i hi) g
  refine ⟨a,A.chains.ext ?_⟩
  intro j r _ x
  obtain rfl := T.single i hi j
  rw [Matrix.mulVec_mulVec,((A.commutes g).pow_right r).eq,← Matrix.mulVec_mulVec,
    A.intertwines,ha,map_smul,Matrix.mulVec_smul,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]

end LocalModel
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments

end
end


-- Positive.FiniteStringCharacter
section


/-! # The finite inertia character in arbitrary coefficients -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments
open Matrix Module Reduction SingleBlock Primes PlaceRing PlaceRing.LocalWeil
open LocalComparison.Common
universe u v
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 360000
variable {n a b : ℕ} {N : Type u} [Field N] [NumberField N] {y : Place N}
    {w : RootIdeal N} {z : Frobenius N} {Y : Classes.{u}} {P : Y.WeilTable}

variable {T : Segments n} {M : Operator n} {s : inertia w →* GL (Fin n) ℂ}

variable {F : Type v} [Field F]
omit [NumberField N]
theorem finite_character (j : ℂ →+* F) (hn : 0 < n) (hs : IsLocallyConstant s)
    (he : ∀ g, ∃ a : ℂ, (s g).val = a • (1 : Operator n)) :
    ∃ δ : inertia w →* Fˣ, IsLocallyConstant δ ∧
      ∀ g, j.mapMatrix (s g).val = (δ g).val • (1 : Matrix (Fin n) (Fin n) F) := by
  let o : Fin n := ⟨0,hn⟩
  let b := fun g ↦ (s g).val o o
  have hb (g) : (s g).val = b g • (1 : Operator n) := by
    obtain ⟨a,ha⟩ := he g
    have h : b g = a := by simp [b,ha]
    rw [h,ha]
  let f : inertia w →* F := {
    toFun g := j (b g)
    map_one' := by simp [b]
    map_mul' g h := by
      rw [← map_mul]
      apply congrArg j
      change (s (g*h)).val o o = _
      rw [map_mul,Units.val_mul,hb g,hb h,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul]
      simp }
  refine ⟨f.toHomUnits,?_,fun g ↦ ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro g
    obtain ⟨U,hU,hu,he⟩ := (IsLocallyConstant.iff_exists_open _).mp hs g
    refine ⟨U,hU,hu,fun z hz ↦ Units.ext ?_⟩
    change j ((s z).val o o) = j ((s g).val o o)
    rw [he z hz]
  change _ = j (b g) • (1 : Matrix (Fin n) (Fin n) F)
  rw [hb g,Matrix.smul_one_eq_diagonal,Matrix.smul_one_eq_diagonal]
  ext i l
  by_cases e : i = l
  · subst l; simp
  · simp [e,Matrix.diagonal_apply_ne _ e]

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalSegments

end
end


-- Positive.IntrinsicCMClasses
section


/-! # Polarizability as a property of a class over the CM field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

structure Intrinsic.{a} where
  C : Type a
  [field : Field C]
  [zero : CharZero C]
  [closed : IsAlgClosed C]
  complex : C ≃+* ℂ
  classes : ∀ (N : Type a) [Field N] [NumberField N] (n : ℕ), LocalClasses N n
  polar : ∀ {N : Type a} [Field N] [NumberField N] {n : ℕ}, (classes N n).Rep → Prop
  labels : ∀ {N ι : Type a} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι],
    (classes N (Fintype.card ι)).Rep → ((N →ₐ[ℚ] C) → ι → ℤ) → Prop

attribute [instance] Intrinsic.field Intrinsic.zero Intrinsic.closed

namespace Intrinsic
variable (Y : Intrinsic.{u})

def data : Classes.{u} where
  C := Y.C
  complex := Y.complex
  classes := Y.classes
  polar := fun {_ _} _ _ _ _ _ {_} _ ↦ Y.polar
  labels := Y.labels

variable {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]

def polarized (P : ParameterData N ι Y.C) (a : (N →ₐ[ℚ] Y.C) → ι → ℤ) :=
  ∃ π : (Y.classes N (Fintype.card ι)).Rep, Y.polar π ∧ Y.labels π a ∧
    Describes Y.complex ((Y.classes N _).parameter π) P

theorem cm_iff {H : Type u} [Field H] [NumberField H] [Algebra H N] (Q : FieldView H N)
    (P : ParameterData N ι Y.C) (a : (N →ₐ[ℚ] Y.C) → ι → ℤ) :
    Y.data.forms.cm Q P a ↔ CM Q ∧ Y.polarized P a := Iff.rfl

end Intrinsic

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal

end
end


-- Positive.ClassicalCatalogue
section



/-! # The unitary literature input without an assumed integral group model -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open PositiveBG PositiveBG.Completions PositiveBG.DescentPrime

def classical (D : DefiniteCatalogue.{u}) : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (J : FieldView K L) (n : ℕ), 0 < n → RealBase K → Nonreal L →
    finrank K L = 2 → 4 ∣ finrank ℚ K → (∀ v, Nonsplit.Clear J v) →
    (D.group J n).ClassicalLaws

theorem classical.descends {D : DefiniteCatalogue.{u}} (h : D.classical) (E : Arithmetic.{u}) :
    D.descends := by
  intro K K' _ _ _ _ _ ι Z R _ _ _ _ _ P d ν ρ S p hp J a ha
  exact (h J (Fintype.card ι) Fintype.card_pos ha.real ha.complex ha.degree ha.four
    ha.clean).inputs E ha

end BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue

end
end
