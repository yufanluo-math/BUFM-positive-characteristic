import CoreBatch00197
import CoreBatch00195
import BUFM.RationalStart
import BUFM.AbsoluteCyclotomy
import CoreBatch00200


-- Positive.RationalCyclotomy
section





/-! # Total ramification in the full rational cyclotomic tower -/
noncomputable section
namespace BUFM.Primes.Rational
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField IntermediateField
set_option synthInstance.maxHeartbeats 180000

open PadicInt

theorem rational_inertia : RationalInertia.{u} := by
  intro F _ _ hF p _ x hx w hw a
  haveI := compact_galois (K := F)
  let U (n : ℕ) := {g : GK F | toZModPow n (epsilon F p g).val = toZModPow n a.val}
  have hc (n) : IsClosed (U n) := by
    have h := finite_levels (show Continuous (cyclotomic F p) from
      Units.continuous_val.comp (epsilon_continuous F)) n
    exact h.isClosed_fiber (toZModPow n a.val)
  suffices ∀ t : Finset ℕ, ((inertia w : Set (GK F)) ∩ ⋂ n ∈ t, U n).Nonempty by
    obtain ⟨s,hs,ha⟩ := (closed_inertia w).isCompact.inter_iInter_nonempty U hc this
    exact ⟨s,hs,Units.ext (ext_of_toZModPow.mp (Set.mem_iInter.mp ha))⟩
  intro t
  obtain ⟨s,hs,he⟩ := level hF hx hw a (t.sup id)
  refine ⟨s,hs,Set.mem_iInter₂.mpr (fun n hn ↦ ?_)⟩
  have hle : n ≤ t.sup id := Finset.le_sup (f := id) hn
  change toZModPow n (epsilon F p s).val = toZModPow n a.val
  rw [← cast_toZModPow _ _ hle, ← cast_toZModPow _ _ hle, he]

end BUFM.Primes.Rational

end
end


-- Positive.InertialUnits
section




/-! # Local reciprocity on the free coordinates and the two weights of a twist -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary Polar Pattern
namespace OrderedFlag
variable {ι R G : Type u} [Fintype ι] [DecidableEq ι] [CommRing R] [Group G]
    {p : ℕ} {V : Curves.Valuation.{u} p} (o : Index ι)

open Isobaric
variable {o} [TopologicalSpace G] {A : AtP p G}

/-- The cyclotomic character is written here with the inverse convention.
The norm on local units kills their p-power torsion when the local field
contains the p-th roots of unity and the fourth roots at two. -/
structure Coordinates (A : AtP p G) (R : Type u) [CommRing R] where
  I : Type u
  [inertia : Group I]
  D : Type u
  [torsion : CommGroup D]
  E : Type u
  [free : CommGroup E]
  σ : I →* G
  into : ∀ z, A.inInertia (σ z)
  maps : Reciprocity p σ D E
  ε : E →* Rˣ
  infinite : ∃ z, ¬ IsOfFinOrder (ε (maps.ab (σ z)).2)

attribute [instance] Coordinates.inertia Coordinates.torsion Coordinates.free

namespace Coordinates
variable (a : Coordinates A R)

abbrev onUnits := (MonoidHom.snd a.D a.E).comp (a.maps.ab.comp a.σ)
abbrev weight := a.ε.comp a.onUnits

variable [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]

omit [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] in
theorem power (m : ℤ) :
    ∃ ξ : a.E →* Rˣ, ∀ z, ξ (a.maps.ab (a.σ z)).2 = a.weight z ^ m :=
  ⟨a.ε ^ m,fun _ ↦ rfl⟩

theorem half (m : ℤ) (ht : (2 : ResidueField R) ≠ 0)
    (hu : ∀ x, residue R (a.ε x).val = 1) {c : a.I → Rˣ}
    (h : ∀ z, residue R (c z).val = 1) (h₂ : ∀ z, (c z)^2 = a.weight z ^ m) :
    ∃ ξ : a.E →* Rˣ, ∀ z, ξ (a.maps.ab (a.σ z)).2 = c z := by
  have h₀ (x : a.E) : residue R ((a.ε ^ m) x).val = 1 := by
    have h₁ : Units.map (residue R).toMonoidHom (a.ε x) = 1 := Units.ext (hu x)
    have he : Units.map (residue R).toMonoidHom ((a.ε ^ m) x) = 1 := by
      change Units.map (residue R).toMonoidHom ((a.ε x) ^ m) = 1
      rw [map_zpow,h₁,one_zpow]
    exact congrArg Units.val he
  obtain ⟨q⟩ := principal_root ht h₀
  exact ⟨q.r,fun z ↦ square_eq ht (q.red _) (h z) ((q.square _).trans (h₂ z).symm)⟩

end Coordinates

end OrderedFlag

end BUFM.PositiveBG

end
end


-- Positive.OrdinaryFraction
section


/-! # From ordinary lines in the fraction field to integral initial inertia -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary Polar Pattern
namespace OrderedFlag
variable {ι R G : Type u} [Fintype ι] [DecidableEq ι] [CommRing R] [Group G]
    {p : ℕ} {V : Curves.Valuation.{u} p} (o : Index ι)

open Isobaric
variable {o} [TopologicalSpace G] {A : AtP p G}

variable (a : Coordinates A V.D) {r : G →* GL ι V.D}

def InOrder (r : G →* GL ι V.D) (o : Index ι) (c : a.I → V.Dˣ) : Prop :=
  ∃ B : GL ι (FractionRing V.D),
    (∀ g, On (upper (rankOf o)) (conjugate r B g)) ∧
    ∀ z j, conjugate r B (a.σ z) j j =
      inc V (c z * a.weight z ^ (o j).val).val

variable {a}
theorem InOrder.initial {c : a.I → V.Dˣ} (h : InOrder a r o c)
    (H : IwasawaGL.{u} p) (hc : ∃ ξ : a.E →* V.Dˣ, ∀ z, ξ (a.maps.ab (a.σ z)).2 = c z) :
    ∃ S : GL ι V.D, Nonempty (InitialInertia A o (transport S⁻¹ r)) := by
  obtain ⟨B,hB,hg⟩ := h
  obtain ⟨S,hS,hd⟩ := integral (V := V) H hB
  obtain ⟨ξ,hξ⟩ := hc
  refine ⟨S,⟨⟨a.I,a.D,a.E,a.σ,a.into,a.maps,ξ,a.ε,a.infinite,hS,?_⟩⟩⟩
  intro z j
  apply IsFractionRing.injective V.D (FractionRing V.D)
  rw [hξ]
  exact (hd _ _).trans (hg z j)

end OrderedFlag

end BUFM.PositiveBG

end
end


-- Positive.TwistedOrder
section


/-! # The ordinary flag after a square-root twist or an integral Tate twist -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary Polar Pattern
namespace OrderedFlag
variable {ι R G : Type u} [Fintype ι] [DecidableEq ι] [CommRing R] [Group G]
    {p : ℕ} {V : Curves.Valuation.{u} p} (o : Index ι)

open Isobaric
variable {o} [TopologicalSpace G] {A : AtP p G}

variable {r : G →* GL ι V.D} {a : Coordinates A V.D} {c : a.I → V.Dˣ}

inductive Correction (a : Coordinates A V.D) (c : a.I → V.Dˣ) : Prop
  | power (m : ℤ) (value : ∀ z, c z = a.weight z ^ m)
  | half (m : ℤ) (odd : p ≠ 2) (norm : ∀ x, residue V.D (a.ε x).val = 1)
    (principal : ∀ z, residue V.D (c z).val = 1)
    (value : ∀ z, c z ^ 2 = a.weight z ^ m)

theorem Correction.factor [Fact p.Prime] (h : Correction a c) :
    ∃ ξ : a.E →* V.Dˣ, ∀ z, ξ (a.maps.ab (a.σ z)).2 = c z := by
  cases h with
  | power m he =>
    obtain ⟨ξ,hξ⟩ := a.power m
    exact ⟨ξ,fun z ↦ (hξ z).trans (he z).symm⟩
  | half m hp hu hr he =>
    refine a.half m ?_ hu hr he
    intro h
    have hd := (CharP.cast_eq_zero_iff (ResidueField V.D) p 2).mp (by simpa using h)
    exact hp (le_antisymm (Nat.le_of_dvd (by decide) hd) (Fact.out : p.Prime).two_le)

def OrdinaryLines (A : AtP p G) (r : G →* GL ι V.D) (o : Index ι) :=
  ∃ (a : Coordinates A V.D) (c : a.I → V.Dˣ), InOrder a r o c ∧ Correction a c

theorem OrdinaryLines.initial [Fact p.Prime] (h : OrdinaryLines A r o)
    (H : IwasawaGL.{u} p) :
    ∃ S : GL ι V.D, Nonempty (InitialInertia A o (transport S⁻¹ r)) := by
  obtain ⟨_,_,h,hc⟩ := h
  exact h.initial H hc.factor

end OrderedFlag

end BUFM.PositiveBG

end
end


-- Positive.CoefficientCyclotomic
section


/-! # Passing the free character to the valuation ring of the realization -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary Polar Induction PadicInt CyclicUnits
namespace PrincipalWeight
variable {p : ℕ} [Fact p.Prime] {G I D E : Type u} [Group G] [TopologicalSpace G]
    [Group I] [CommGroup D] [CommGroup E] {σ : I →* G}
    {f : G →* ℤ_[p]ˣ} {x y : G}

variable {R : Type u} [CommRing R] [IsLocalRing R] [CharP (ResidueField R) p]
    {κ : ℤ_[p] →+* R}

omit [TopologicalSpace G] in
theorem inverse (h : Normalized f) : Normalized (f⁻¹) := by
  intro g
  have he := congrArg (fun a : ℤ_[p]ˣ ↦ toZModPow 2 a.val) (inv_mul_cancel (f g))
  change toZModPow 2 ((f g)⁻¹ * f g : ℤ_[p]ˣ).val = toZModPow 2 (1 : ℤ_[p]ˣ).val at he
  rw [Units.val_mul,map_mul,h,mul_one,Units.val_one,map_one] at he
  exact he

omit [TopologicalSpace G] in
theorem coeff_norm (h : Normalized f) (κ : ℤ_[p] →+* R) (g : G) :
    residue R (κ (f g).val) = 1 := by
  obtain ⟨a,ha⟩ := zero_iff.mp (normalized_first h g)
  have he := congrArg ((residue R).comp κ) ha
  rw [map_sub,map_one,map_mul,map_natCast,CharP.cast_eq_zero _ p,zero_mul] at he
  exact sub_eq_zero.mp he

omit [IsLocalRing R] [CharP (ResidueField R) p] in
theorem infinite {y : ℤ_[p]ˣ} (hk : Function.Injective κ) (hy : ¬ IsOfFinOrder y) :
    ¬ IsOfFinOrder (Units.map κ.toMonoidHom y) := by
  intro h
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  apply hy
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Units.map_injective (f := κ.toMonoidHom) hk ?_⟩
  rw [map_pow,map_one,he]

end PrincipalWeight

end BUFM.PositiveBG

end
end
