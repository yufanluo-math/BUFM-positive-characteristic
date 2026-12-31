import BUFM.RootMarking
import BUFM.UnramifiedLayers
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import CoreBatch00300
import BUFM.SeparationAt
import BUFM.FlagCoordinates
import BUFM.FormalFlagPoint
import BUFM.DemuExtension
import Mathlib.RingTheory.Jacobson.Ring
import BUFM.LocalFlag


-- Positive.LocalAbelianization
section




/-! # Torsion in the topological abelianization and finite quotients -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

def projection (D : Type u) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] :
    D →* TopologicalAbelianization D :=
  QuotientGroup.mk' (commutator D).topologicalClosure

theorem torsion_of_projection {p a : ℕ} {x : D} (h : projection D x ^ (p^a) = 1) :
    TorsionClass p a x := by
  intro E _ _ _ f hf
  have e : x^(p^a) ∈ (commutator D).topologicalClosure :=
    (QuotientGroup.eq_one_iff _).mp ((map_pow (projection D) x _).trans h)
  rw [← map_pow]
  exact Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker f)
    (hf.isClosed_fiber 1) e

end BUFM.Primes.NormSymbol

end
end


-- Positive.ReciprocityOnRoots
section


/-! # The local Artin homomorphism restricted to roots of unity in the henselization -/
noncomputable section
namespace BUFM.Primes.NormSymbol
open Primes
universe u v w
set_option maxHeartbeats 1200000

open CompactSupport Ordinary Reduction
variable {K : Type u} [Field K] [NumberField K] {w : RootIdeal K} {p a b : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 110000

def fixedRoots (w : RootIdeal K) : Subgroup (AlgebraicClosure K)ˣ where
  carrier := {x | IsOfFinOrder x ∧ ∀ g : decomp w, actOn g.val x.val = x.val}
  one_mem' := ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨1,one_pos,pow_one _⟩,fun _ ↦ map_one _⟩
  mul_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨hx.mul hy,fun g ↦ by rw [Units.val_mul,map_mul,ex,ey]⟩
  inv_mem' := by
    rintro x ⟨hx,ex⟩
    exact ⟨hx.inv,fun g ↦ by rw [Units.val_inv_eq_inv_val,map_inv₀,ex]⟩

structure Reciprocity (w : RootIdeal K) where
  art : fixedRoots w →* TopologicalAbelianization (decomp w)
  units : ∀ u, ∃ x : decomp w, InertiaAt w x.val ∧ projection _ x = art u

def fixedOf {n : ℕ} (hn : 0 < n) {ξ : AlgebraicClosure K} (h : ξ^n = 1)
    (hf : ∀ g : decomp w, actOn g.val ξ = ξ) : fixedRoots w := by
  have hx : ξ ≠ 0 := fun e ↦ zero_ne_one ((zero_pow hn.ne').symm.trans (e ▸ h))
  let u := Units.mk0 ξ hx
  have e : u^n = 1 := Units.ext ((Units.val_pow_eq_pow_val _ _).trans h)
  exact ⟨u,isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,e⟩,hf⟩

omit [Fact p.Prime] in
theorem fixed_pow {n : ℕ} (hn : 0 < n) {ξ : AlgebraicClosure K} (h : ξ^n = 1)
    (hf : ∀ g : decomp w, actOn g.val ξ = ξ) : fixedOf hn h hf ^ n = 1 := by
  apply Subtype.ext
  exact Units.ext ((Units.val_pow_eq_pow_val _ _).trans h)

end BUFM.Primes.NormSymbol

end
end


-- Positive.AssociatedColonPrimes
section


/-! # Associated primes defined by annihilators of nonzero classes -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}


def associated (I : Ideal A) : Set (Ideal A) :=
  {P | P.IsPrime ∧ ∃ t, t ∉ I ∧ colon I t = P}

theorem colon_ne (h : t ∉ I) : colon I t ≠ ⊤ := by
  apply (Ideal.ne_top_iff_one _).mpr
  rw [mem_colon,one_mul]
  exact h

theorem colon_prime (hp : I.IsPrime) (ht : t ∉ I) : colon I t = I :=
  le_antisymm (fun _ h ↦ (hp.mem_or_mem (mem_colon.mp h)).resolve_right ht) le_colon

theorem colon_grows : colon I t ≤ colon I (a*t) := by
  intro b hb
  rw [mem_colon,mul_left_comm]
  exact I.mul_mem_left a (mem_colon.mp hb)

theorem colon_same (hp : (colon I t).IsPrime) (ha : a ∉ colon I t) :
    colon I (a*t) = colon I t := by
  refine le_antisymm ?_ colon_grows
  intro b hb
  apply (hp.mem_or_mem (x:=b) (y:=a) ?_).resolve_right ha
  rw [mem_colon,mul_assoc]
  exact mem_colon.mp hb

theorem colon_decompose (hu : z ∈ I) (he : z + a*s = t) :
    colon I t = colon (colon I a) s := by
  subst t
  ext b
  rw [mem_colon,mem_colon,mem_colon,mul_add,← mul_assoc,mul_right_comm b a s]
  exact I.add_mem_iff_right (I.mul_mem_left _ hu)

end BUFM.Geometry.FlatCut

end
end


-- Positive.AssociatedPrimeSplit
section


/-! # A prime annihilator in an ideal extension -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}


theorem associated_split (I : Ideal A) (a : A) :
    associated I ⊆ associated (colon I a) ∪ associated (I ⊔ Ideal.span {a}) := by
  rintro P ⟨hp,t,ht,rfl⟩
  let J := I ⊔ Ideal.span {a}
  have h : colon I t ≤ colon J t :=
    fun r hr ↦ mem_colon.mpr (show r*t ∈ J from (show I ≤ J from le_sup_left) (mem_colon.mp hr))
  rcases h.eq_or_lt with he|hl
  · refine Or.inr ⟨hp,t,?_,he.symm⟩
    intro ht'
    have hone : (1:A) ∈ colon J t := mem_colon.mpr (by rwa [one_mul])
    exact (Ideal.ne_top_iff_one _).mp hp.ne_top (he.symm ▸ hone)
  · obtain ⟨r,hr,hr'⟩ := SetLike.exists_of_lt hl
    obtain ⟨z,hz,d,hd,he⟩ := Submodule.mem_sup.mp (mem_colon.mp hr)
    obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hd
    have he' := (colon_decompose hz he).symm.trans (colon_same hp hr')
    refine Or.inl ⟨hp,s,?_,he'⟩
    intro hs
    have hone : (1:A) ∈ colon (colon I a) s := mem_colon.mpr (by rwa [one_mul])
    exact (Ideal.ne_top_iff_one _).mp hp.ne_top (he' ▸ hone)

end BUFM.Geometry.FlatCut

end
end


-- Positive.FiniteAssociatedPrimes
section


/-! # Finiteness of prime annihilators over a Noetherian ring -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}


theorem associated_finite [IsNoetherianRing A] (I : Ideal A) :
    (associated I).Finite := by
  induction I using (IsNoetherian.wf (inferInstance : IsNoetherian A A)).induction with
  | h I ih =>
    by_cases ht : I = ⊤
    · apply Set.finite_empty.subset
      rintro P ⟨_,t,h,_⟩
      exact (h (by rw [ht]; exact Submodule.mem_top)).elim
    by_cases hp : Ideal.IsPrime I
    · apply (Set.finite_singleton I).subset
      rintro P ⟨_,t,h,rfl⟩
      exact colon_prime hp h
    rw [Ideal.isPrime_iff, and_iff_right ht] at hp
    push_neg at hp
    obtain ⟨a,b,hab,ha,hb⟩ := hp
    have h₁ : I < colon I a := by
      refine lt_of_le_of_ne le_colon fun he ↦ hb ?_
      rw [he,mem_colon,mul_comm]
      exact hab
    have h₂ : I < I ⊔ Ideal.span {a} :=
      left_lt_sup.mpr (fun h ↦ ha ((Ideal.span_singleton_le_iff_mem I).mp h))
    exact ((ih _ h₁).union (ih _ h₂)).subset (associated_split I a)

end BUFM.Geometry.FlatCut

end
end


-- Positive.ZeroDivisorAssociated
section


/-! # Zero divisors on a quotient are covered by its associated primes -/
noncomputable section
namespace BUFM.Geometry.FlatCut
open IsLocalRing
universe u v
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {I J : Ideal A} {f : A →+* B} {s : A} {x : B} {n : ℕ}
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 48000

open scoped Classical
variable {P : Ideal A} {a t z : A} {S : Set (Ideal A)}


theorem avoids_associated (h : RegularMod I a) (hp : P ∈ associated I) : a ∉ P := by
  obtain ⟨_,t,ht,rfl⟩ := hp
  exact fun ha ↦ ht (h (mem_colon.mpr (by rw [mul_comm]; exact mem_colon.mp ha)))

theorem regular_of_avoids [IsNoetherianRing A] (h : ∀ P ∈ associated I, a ∉ P) :
    RegularMod I a := by
  intro t ht
  by_contra hn
  have hat : a ∈ colon I t := mem_colon.mpr (by rw [mul_comm]; exact mem_colon.mp ht)
  let S : Set (Ideal A) := {P | ∃ s, s ∉ I ∧ colon I s = P ∧ a ∈ P}
  obtain ⟨P,⟨s,hs,rfl,ha⟩,hmax⟩ := (IsNoetherian.wf (inferInstance : IsNoetherian A A)).has_min S
    ⟨colon I t,t,hn,rfl,hat⟩
  apply h (colon I s) ⟨?_,s,hs,rfl⟩ ha
  refine Ideal.isPrime_iff.mpr ⟨colon_ne hs,fun {x y} hxy ↦ ?_⟩
  by_cases hy : y ∈ colon I s
  · exact .inr hy
  left
  have hl : colon I s ≤ colon I (y*s) := colon_grows
  have he := hl.eq_or_lt.resolve_right (hmax _ ⟨_,mt mem_colon.mpr hy,rfl,hl ha⟩)
  rw [he,mem_colon,← mul_assoc]
  exact mem_colon.mp hxy

end BUFM.Geometry.FlatCut

end
end


-- Positive.MapsAtFinitePrecision
section



/-! # Extending a map to each quotient of a complete local target -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace Completion
variable {P : Ideal A} {I : Ideal T} {M : Ideal Λ} {c : A →+* T} {f : A →+* Λ}

theorem level (h : SameJets c P I) (hf : P ≤ Ideal.comap f M) (n : ℕ) :
    ∃ d : T →+* Λ ⧸ M^n, d.comp c = (Ideal.Quotient.mk _).comp f ∧ I^n ≤ RingHom.ker d := by
  obtain ⟨q,he,hk⟩ := h n
  have hi : P^n ≤ Ideal.comap f (M^n) := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hf) _
  let b := Ideal.Quotient.lift (P^n) ((Ideal.Quotient.mk (M^n)).comp f)
    (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hi hx))
  refine ⟨b.comp q,?_,?_⟩
  · rw [RingHom.comp_assoc,he]
    rfl
  rw [← hk]
  exact fun _ hx ↦ RingHom.mem_ker.mpr (by rw [RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero])

theorem same_at (h : SameJets c P I) {n : ℕ} {u v : T →+* B}
    (hu : I^n ≤ RingHom.ker u) (hv : I^n ≤ RingHom.ker v)
    (he : u.comp c = v.comp c) : u = v := by
  apply RingHom.ext
  intro x
  obtain ⟨y,hy⟩ := h.dense x n
  have h₁ := RingHom.mem_ker.mp (hu hy)
  have h₂ := RingHom.mem_ker.mp (hv hy)
  rw [map_sub,sub_eq_zero] at h₁ h₂
  exact h₁.trans ((DFunLike.congr_fun he y).trans h₂.symm)

end Completion
end BUFM.Incidence

end
end


-- Positive.ExtendingFromJets
section


/-! # Compatibility of the maps at all precisions and the induced ring homomorphism -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace Completion
variable {P : Ideal A} {I : Ideal T} {M : Ideal Λ} {c : A →+* T} {f : A →+* Λ}

variable {d : ∀ n : ℕ, T →+* Λ ⧸ M^n}

theorem compatible (h : SameJets c P I)
    (he : ∀ n, (d n).comp c = (Ideal.Quotient.mk _).comp f)
    (hk : ∀ n, I^n ≤ RingHom.ker (d n)) {i j : ℕ} (hij : i ≤ j) :
    d i = (Ideal.Quotient.factor (Ideal.pow_le_pow_right hij)).comp (d j) := by
  refine same_at h ((Ideal.pow_le_pow_right hij).trans (hk i)) ?_ ?_
  · intro x hx
    rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp (hk _ hx),map_zero]
  rw [RingHom.comp_assoc,he,he,← RingHom.comp_assoc,Ideal.Quotient.factor_comp_mk]

theorem converge [IsPrecomplete M Λ] (h : SameJets c P I)
    (he : ∀ n, (d n).comp c = (Ideal.Quotient.mk _).comp f)
    (hk : ∀ n, I^n ≤ RingHom.ker (d n)) (x : T) :
    ∃ y : Λ, ∀ n, Ideal.Quotient.mk (M^n) y = d n x := by
  choose g hg using fun n ↦ Ideal.Quotient.mk_surjective (d n x)
  obtain ⟨y,hy⟩ := IsPrecomplete.prec' (I:=M) g (by
    intro i j hij
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq,
      hg,compatible h he hk hij,RingHom.comp_apply,← hg,Ideal.Quotient.factor_mk])
  refine ⟨y,fun n ↦ ?_⟩
  have eq := hy n
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq,hg] at eq
  exact eq.symm

theorem extend [IsAdicComplete M Λ] (h : SameJets c P I)
    (hf : P ≤ Ideal.comap f M) :
    ∃ g : T →+* Λ, g.comp c = f := by
  choose d he hk using level h hf
  choose b hb using converge h he hk
  let g : T →+* Λ := {
    toFun := b
    map_one' := Patch.eq_of_precisions M fun n ↦ by rw [hb,map_one,map_one]
    map_zero' := Patch.eq_of_precisions M fun n ↦ by rw [hb,map_zero,map_zero]
    map_add' x y := Patch.eq_of_precisions M fun n ↦ by rw [map_add,hb,hb,hb,map_add]
    map_mul' x y := Patch.eq_of_precisions M fun n ↦ by rw [map_mul,hb,hb,hb,map_mul] }
  refine ⟨g,RingHom.ext fun a ↦ Patch.eq_of_precisions M (fun n ↦ ?_)⟩
  exact (hb _ n).trans (DFunLike.congr_fun (he n) a)

end Completion
end BUFM.Incidence

end
end


-- Positive.UniversalCompletedMaps
section



/-! # Residues and uniqueness for complete local coefficient rings -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace Completion
variable {P : Ideal A} {I : Ideal T} {M : Ideal Λ} {c : A →+* T} {f : A →+* Λ}

variable [IsLocalRing T] [IsLocalRing Λ]

theorem residue_onto (h : SameJets c P (maximalIdeal T)) :
    Function.Surjective ((residue T).comp c) := by
  intro x
  obtain ⟨y,rfl⟩ := residue_surjective x
  obtain ⟨a,ha⟩ := h.dense y 1
  rw [pow_one,← residue_eq_zero_iff,map_sub,sub_eq_zero] at ha
  exact ⟨a,ha.symm⟩

theorem kernel (h : SameJets c P (maximalIdeal T)) :
    RingHom.ker ((residue T).comp c) = P := by
  rw [← h.center]
  ext x
  exact residue_eq_zero_iff (c x)

theorem precision_kernel (f : T →+* Λ) [IsLocalHom f] (n : ℕ) :
    maximalIdeal T ^ n ≤ RingHom.ker ((Ideal.Quotient.mk (maximalIdeal Λ ^ n)).comp f) := by
  have h : maximalIdeal T ^ n ≤ Ideal.comap f (maximalIdeal Λ ^ n) := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr (fun _ ↦ map_nonunit f _)) n
  exact fun _ hx ↦ RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (h hx))

theorem unique_map (h : SameJets c P (maximalIdeal T)) (hΛ : Coefficient p Λ)
    {u v : T →+* Λ} (he : u.comp c = v.comp c) : u = v := by
  haveI := hΛ.complete
  haveI := hΛ.residue
  haveI := Series.toward_finite u
  haveI := Series.toward_finite v
  refine RingHom.ext (fun x ↦ Patch.eq_of_precisions (maximalIdeal Λ) fun n ↦ ?_)
  exact DFunLike.congr_fun (same_at h (precision_kernel u n) (precision_kernel v n)
    (by rw [RingHom.comp_assoc,RingHom.comp_assoc,he])) x

end Completion
end BUFM.Incidence

end
end


-- Positive.CompletionAtClosedPoints
section




/-! # Finiteness and characteristic of the residue field at a closed point -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace Completion
variable {P : Ideal A} {I : Ideal T} {M : Ideal Λ} {c : A →+* T} {f : A →+* Λ}

/-- Completion of a Noetherian ring at a maximal ideal is complete
Noetherian local and induces the isomorphisms of all quotients by
powers of that ideal. -/
def AtMaximal.{a} : Prop :=
  ∀ (A : Type a) [CommRing A] [IsNoetherianRing A] (P : Ideal A), P.IsMaximal →
    ∃ (T : Type a) (_ : CommRing T) (_ : IsLocalRing T) (c : A →+* T),
      IsNoetherianRing T ∧ IsAdicComplete (maximalIdeal T) T ∧ SameJets c P (maximalIdeal T)

variable [IsLocalRing R] [IsLocalRing T] {j : R →+* A} [Fact p.Prime]

theorem local_map (h : SameJets c P (maximalIdeal T))
    (ho : Ideal.comap j P = maximalIdeal R) : IsLocalHom (c.comp j) := by
  constructor
  intro x hx
  by_contra h'
  have hm : x ∈ maximalIdeal R := h'
  rw [← ho,← h.center] at hm
  exact hm hx

theorem coefficient (h : SameJets c P (maximalIdeal T))
    (ho : Ideal.comap j P = maximalIdeal R) (hj : j.FiniteType) (hR : Coefficient p R)
    (ht : IsNoetherianRing T) (hc : IsAdicComplete (maximalIdeal T) T) : Coefficient p T := by
  haveI := local_map h ho
  haveI := hR.residue
  haveI := hR.prime
  refine ⟨ht,hc,?_,Ordinary.push_char (c.comp j)⟩
  let b := ResidueField.map (c.comp j)
  have hb : b.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f:=residue R)
    rw [show b.comp (residue R) = _ from ResidueField.map_comp_residue (c.comp j),
      ← RingHom.comp_assoc]
    exact (RingHom.FiniteType.of_surjective _ (residue_onto h)).comp hj
  letI := b.toAlgebra
  haveI : Algebra.FiniteType (ResidueField R) (ResidueField T) := hb
  haveI := finite_of_finite_type_of_isJacobsonRing (ResidueField R) (ResidueField T)
  exact Module.finite_of_finite (ResidueField R)

end Completion
end BUFM.Incidence

end
end


-- Positive.FrameOpen
section



/-! # Equations in a trivialization of the universal flags -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

/-- An affine open on which the universal flags have adapted bases.
The two mapping properties express that the open immersion is a
monomorphism and contains a local point if it contains its reduction. -/
structure FrameOpen (o : J → Index ι) (l : K →+* R) (s : K →+* S) where
  A : Type u
  [ring : CommRing A]
  [noetherian : IsNoetherianRing A]
  j : R →+* A
  b : S →+* A
  equality : b.comp s = j.comp l
  ft : j.FiniteType
  U : Frames J ι A
  separated : ∀ {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ],
    ∀ f g : A →+* Λ, f.comp j = g.comp j → f.comp b = g.comp b →
    transition o (change f U) (change g U) → f = g
  localPoint : ∀ {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    (u : R →+* Λ) (a : S →+* Λ) (V : Frames J ι Λ), a.comp s = u.comp l →
    ∀ g : A →+* ResidueField Λ, g.comp j = (residue Λ).comp u →
      g.comp b = (residue Λ).comp a → transition o (change g U) (change (residue Λ) V) →
        ∃ f : A →+* Λ, f.comp j = u ∧ f.comp b = a ∧
          (residue Λ).comp f = g ∧ transition o (change f U) V

attribute [instance] FrameOpen.ring FrameOpen.noetherian

variable (C : FrameOpen o l s)

def FrameOpen.closedEquations (F : FlagFamily R o) : Ideal C.A :=
  Ideal.map C.j F.I ⊔
    Ideal.span {y | ∃ j x i k, ¬ upper (rankOf (o j)) i k ∧ y = F.conj C.j C.U j x i k} ⊔
    Ideal.span {y | ∃ j e i, y = F.conj C.j C.U j (F.pick j e) i i - C.j (F.diag j e i)}

end FlagFamily
end BUFM.Incidence

end
end


-- Positive.UnrestrictedFlags
section


/-! # The product of flag varieties without incidence equations -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
/-- A tuple of bases over a test ring with the two given scalar maps. -/
structure Framed (J ι : Type u) [Fintype ι] [DecidableEq ι]
    (l : K →+* R) (s : K →+* S) (Λ : Type u) [CommRing Λ] where
  u : R →+* Λ
  a : S →+* Λ
  comp : a.comp s = u.comp l
  U : Frames J ι Λ

def Framed.map (d : Framed J ι l s A) (f : A →+* B) : Framed J ι l s B :=
  ⟨f.comp d.u,f.comp d.a,congrArg f.comp d.comp,change f d.U⟩

def Lies.framed {u : R →+* Λ} {a : S →+* Λ} {U : Frames J ι Λ}
    (h : F.Lies l s u a U) : Framed J ι l s Λ :=
  ⟨u,a,h.comp,U⟩

def Framed.incident (d : Framed J ι l s Λ) (F : FlagFamily R o) :=
  F.Lies l s d.u d.a d.U

def FrameOpen.tautological (C : FrameOpen o l s) : Framed J ι l s C.A :=
  ⟨C.j,C.b,C.equality,C.U⟩

def kernelPoint (f : A →+* E) : PrimeSpectrum A :=
  ⟨RingHom.ker f,RingHom.ker_isPrime f⟩

theorem kernelPoint_comp (f : A →+* B) (g : B →+* E) :
    kernelPoint (g.comp f) = PrimeSpectrum.comap f (kernelPoint g) :=
  PrimeSpectrum.ext (RingHom.comap_ker g f).symm

/-- The product of complete flag schemes before any matrix or ideal
conditions are imposed. -/
structure FlagSpace (o : J → Index ι) (l : K →+* R) (s : K →+* S) where
  Y : Type u
  [top : TopologicalSpace Y]
  [finite : NoetherianSpace Y]
  [t0 : T0Space Y]
  [sober : QuasiSober Y]
  P : Projection R Y
  point : ∀ {E : Type u} [Field E], Framed J ι l s E → Y
  over : ∀ {E : Type u} [Field E] (d : Framed J ι l s E),
    P.atPoint (point d) = RingHom.ker d.u
  basis : ∀ {E : Type u} [Field E] (d e : Framed J ι l s E),
    d.u = e.u → d.a = e.a → transition o d.U e.U → point d = point e
  extend : ∀ {E E' : Type u} [Field E] [Field E'] (d : Framed J ι l s E) (f : E →+* E'),
    point (d.map f) = point d
  specialize : ∀ {A E E' : Type u} [CommRing A] [IsDomain A] [Field E] [Field E']
    (d : Framed J ι l s A) (f : A →+* E) (g : A →+* E'), Function.Injective f →
      point (d.map f) ⤳ point (d.map g)

attribute [instance] FlagSpace.top FlagSpace.finite FlagSpace.t0 FlagSpace.sober

end FlagFamily
end BUFM.Incidence

end
end


-- Positive.LiesOnAffine
section


/-! # Cutting out the incidence functor by matrix entries -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

namespace FrameOpen
variable (C : FrameOpen o l s)

theorem conjugates (F : FlagFamily R o) (f : C.A →+* Λ) (j : J) (x : F.L j) :
    F.conj (f.comp C.j) (change f C.U) j x = f.mapMatrix (F.conj C.j C.U j x) := by
  unfold conj
  rw [map_mul,map_mul]
  rfl

theorem satisfies (F : FlagFamily R o) (f : C.A →+* Λ) :
    C.closedEquations F ≤ RingHom.ker f ↔
      F.Lies l s (f.comp C.j) (f.comp C.b) (change f C.U) := by
  rw [closedEquations,sup_le_iff,sup_le_iff,Ideal.map_le_iff_le_comap,
    RingHom.comap_ker,Ideal.span_le,Ideal.span_le]
  constructor
  · rintro ⟨⟨hi,hp⟩,hg⟩
    refine ⟨hi,by rw [RingHom.comp_assoc,C.equality,RingHom.comp_assoc],?_,?_⟩
    · intro j x i k h
      rw [C.conjugates]
      exact hp ⟨j,x,i,k,h,rfl⟩
    intro j e i
    have h := RingHom.mem_ker.mp (hg (show F.conj C.j C.U j (F.pick j e) i i -
      C.j (F.diag j e i) ∈ _ from ⟨j,e,i,rfl⟩))
    rw [map_sub,sub_eq_zero] at h
    rw [C.conjugates]
    exact h
  intro h
  refine ⟨⟨h.ideal,?_⟩,?_⟩
  · rintro y ⟨j,x,i,k,ht,rfl⟩
    have hi := h.preserve j x i k ht
    rw [C.conjugates] at hi
    exact hi
  rintro y ⟨j,e,i,rfl⟩
  rw [SetLike.mem_coe,RingHom.mem_ker,map_sub,sub_eq_zero]
  have hi := h.graded j e i
  rw [C.conjugates] at hi
  exact hi

end FrameOpen
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.FlagTrivialization
section


/-! # Field points and affine charts of a flag variety -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

/-- A trivializing affine open in the product of flag varieties. -/
structure Trivialization (X : FlagSpace o l s) where
  C : FrameOpen o l s
  incl : PrimeSpectrum C.A → X.Y
  emb : IsOpenEmbedding incl
  atField : ∀ {E : Type u} [Field E] (f : C.A →+* E),
    incl (kernelPoint f) = X.point (C.tautological.map f)
  chart : ∀ {E : Type u} [Field E] (d : Framed J ι l s E)
    (q : PrimeSpectrum C.A), X.point d = incl q →
      ∃ f : C.A →+* E, kernelPoint f = q ∧ f.comp C.j = d.u ∧ f.comp C.b = d.a ∧
        transition o (change f C.U) d.U

def Covered (X : FlagSpace o l s) : Prop :=
  ∀ x : X.Y, ∃ H : Trivialization X, ∃ q, H.incl q = x

def locus (X : FlagSpace o l s) (F : FlagFamily R o) : Set X.Y :=
  {x | ∃ (E : Type u) (_ : Field E) (d : Framed J ι l s E), d.incident F ∧ X.point d = x}

theorem point_mem (X : FlagSpace o l s) {d : Framed J ι l s E} (h : d.incident F) :
    X.point d ∈ X.locus F := ⟨E,inferInstance,d,h,rfl⟩

theorem generic_point (q : PrimeSpectrum A) :
    ∃ (E : Type u) (_ : Field E) (f : A →+* E), kernelPoint f = q := by
  let g := algebraMap (A ⧸ q.asIdeal) (FractionRing (A ⧸ q.asIdeal))
  refine ⟨_,inferInstance,g.comp (Ideal.Quotient.mk _),PrimeSpectrum.ext ?_⟩
  exact (RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _)).trans (Ideal.mk_ker)

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.AffineIncidenceRing
section


/-! # Universal incidence data over the closed affine piece -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

namespace FrameOpen
variable (C : FrameOpen o l s)

variable (F)

abbrev algebra := C.A ⧸ C.closedEquations F
abbrev quotient := Ideal.Quotient.mk (C.closedEquations F)
abbrev base := (C.quotient F).comp C.j
abbrev aux := (C.quotient F).comp C.b
abbrev frame := change (C.quotient F) C.U

theorem finiteType : (C.base F).FiniteType :=
  (RingHom.FiniteType.of_surjective (C.quotient F) Ideal.Quotient.mk_surjective).comp C.ft

theorem universal : F.Lies l s (C.base F) (C.aux F) (C.frame F) :=
  (C.satisfies F _).mp (by rw [quotient,Ideal.mk_ker])

variable {F}

theorem detects [IsLocalRing Λ] [IsNoetherianRing Λ] {f g : C.algebra F →+* Λ}
    (hj : f.comp (C.base F) = g.comp (C.base F))
    (hb : f.comp (C.aux F) = g.comp (C.aux F))
    (ht : transition o (change f (C.frame F)) (change g (C.frame F))) :
    f = g := by
  apply Ideal.Quotient.ringHom_ext
  exact C.separated _ _ hj hb ht

theorem points : F.AffinePoints l s (C.base F) := by
  intro E _ _ f
  refine ⟨fun x ↦ x.val.comp (C.aux F),fun x ↦ change x.val (C.frame F),?_,?_⟩
  · intro x
    have h := (C.universal F).map x.val
    rw [x.property] at h
    exact h
  intro x y he ht
  exact Subtype.ext (C.detects (x.property.trans y.property.symm) he ht)

end FrameOpen
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.ClosedIncidenceLocus
section



/-! # Closedness of the incidence locus in the product of flag schemes -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

namespace Trivialization
variable (H : Trivialization X) (F)

theorem on_open :
    H.incl ⁻¹' X.locus F = PrimeSpectrum.zeroLocus (H.C.closedEquations F : Set H.C.A) := by
  ext q
  change H.incl q ∈ X.locus F ↔ H.C.closedEquations F ≤ q.asIdeal
  constructor
  · rintro ⟨E,_,d,hd,he⟩
    obtain ⟨f,hf,hj,hb,ht⟩ := H.chart d q he
    rw [← hf]
    change H.C.closedEquations F ≤ RingHom.ker f
    rw [H.C.satisfies,hj,hb]
    exact Lies.adapt hd ht.symm
  intro h
  obtain ⟨E,_,f,rfl⟩ := generic_point q
  rw [H.atField]
  exact X.point_mem ((H.C.satisfies F f).mp h)

theorem over (q : PrimeSpectrum H.C.A) :
    X.P.atPoint (H.incl q) = Ideal.comap H.C.j q.asIdeal := by
  obtain ⟨E,_,f,rfl⟩ := generic_point q
  rw [H.atField,X.over]
  exact (RingHom.comap_ker f _).symm

end Trivialization

theorem Covered.closed (h : X.Covered) (F : FlagFamily R o) : IsClosed (X.locus F) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨H,q,rfl⟩ := h x
  let U := H.incl ⁻¹' (X.locus F)ᶜ
  have ho : IsOpen U := by
    rw [show U = (H.incl ⁻¹' X.locus F)ᶜ from rfl,H.on_open]
    exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  exact ⟨H.incl '' U,Set.image_preimage_subset _ _,H.emb.isOpenMap U ho,q,hx,rfl⟩

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end
