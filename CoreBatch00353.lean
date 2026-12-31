import CoreBatch00331
import CoreBatch00340
import CoreBatch00348
import CoreBatch00341
import BUFM.AffineTransfer
import BUFM.RootMarking
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Fixed
import BUFM.AbsoluteLocal
import Mathlib.FieldTheory.Galois.Infinite


-- Positive.ConeSequenceOrders
section








/-! # The alternating product of orders in the compact-support sequence -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000

theorem cone_orders [Fintype V] [IsTopologicalGroup G] (ha : IsLocallyConstant A)
    (hi : DegreeThreeInjective A S) :
    Nat.card (strictClasses A S) * H₁ A S * h₂ A * Nat.card (HCThree A S) =
      h₁ A * Nat.card (HcTwo A S) * H₂ A S := by
  have h := alternating (local_one_exact A S) (compact_two_exact A S)
    (global_two_exact A S) (local_two_exact A S) (last_surjective ha hi)
  have e : Nat.card (LOne A S) = H₁ A S := Nat.card_pi
  rw [strict_order,e,two_order,ltwo_order] at h
  exact h

theorem cycles_finite [Finite M] (A : Action G M) [Finite (HOne A)] (ha : IsLocallyConstant A) :
    Finite (cocycles A) := by
  have h : (dZero A).range ≤ cocycles A := by
    rintro _ ⟨x,rfl⟩
    exact coboundary ha x
  letI : Finite (dZero A).range := Finite.of_surjective _ (dZero A).rangeRestrict_surjective
  apply (Nat.card_pos_iff.mp ?_).2
  rw [count_classes h]
  exact Nat.mul_pos (Nat.card_pos (α := HOne A)) Nat.card_pos

end BUFM.CompactSupport.Segment

end
end


-- Positive.DualityFromCompactCup
section



/-! # Surjectivity onto compact-support characters and the degree-two order -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000
variable [IsTopologicalGroup G] {t : ClassTrace D S}
    {tr : Trace (W := W) S} {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}

theorem on_characters (h : Function.Surjective (dualCup t ha hd)) :
    PTsurjective t ha hd := by
  intro χ
  obtain ⟨ξ,rfl⟩ := h χ
  obtain ⟨y,rfl⟩ := onto _ _ ξ
  exact ⟨y.val,y.property,fun x hx ↦ (dualCup_apply y ⟨x,hx⟩).symm⟩

theorem compact_order [Finite (HOne (dual A D))] (h : Function.Bijective (dualCup t ha hd)) :
    Nat.card (HcTwo A S) = h₁ (dual A D) :=
  (dual_finiteness (AddEquiv.ofBijective _ h)).2

end BUFM.CompactSupport.Segment

end
end


-- Positive.CohomologicalDuality
section




/-! # Finite-group cohomological statements from arithmetic duality -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000
variable [IsTopologicalGroup G] {t : ClassTrace D S}
    {tr : Trace (W := W) S} {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}

structure FiniteCohomology (A : Action G M) (S : Places G V) : Prop where
  one : Finite (HOne A)
  two : Finite (HTwo A)
  one_at : ∀ v, Finite (HOne (A.comp (S.i v)))
  two_at : ∀ v, Finite (HTwo (A.comp (S.i v)))

structure CupDuality (t : ClassTrace D S) (ha : IsLocallyConstant A)
    (hd : IsLocallyConstant D) : Prop where
  degree_two : Function.Bijective (dualCup t ha hd)
  degree_three : Function.Bijective (dualThree t A)

local instance [Finite M] [Finite W] : Finite (M →+ W) :=
  Finite.of_injective (fun f : M →+ W ↦ (f : M → W)) DFunLike.coe_injective

omit [IsTopologicalGroup G] in
theorem third_order [Finite M] [Finite W] (h : Function.Bijective (dualThree t A)) :
    Nat.card (HCThree A S) = h₀ (dual A D) :=
  (Nat.card_congr (AddEquiv.ofBijective _ h).toEquiv).trans (dual_order _)

theorem recover_orders [Fintype V] [Finite M] [Finite W] (fin : FiniteCohomology A S)
    (fin' : Finite (HOne (dual A D))) (hi : DegreeThreeInjective A S)
    (h : CupDuality t ha hd) : TateOrders A D S := by
  letI := fin.one
  letI := fin.two
  letI := fin.one_at
  letI := fin.two_at
  refine ⟨cycles_finite _ ha,fun v ↦ cycles_finite _ (ha.comp_continuous (S.cont v)),
    cycles_finite _ (dual_lc ha hd),?_,?_,?_⟩
  · rw [← two_order]
    exact Nat.card_pos
  · rw [← ltwo_order]
    exact Nat.card_pos
  · rw [← third_order h.degree_three,← compact_order h.degree_two]
    exact cone_orders ha hi

end BUFM.CompactSupport.Segment

end
end


-- Positive.FinitenessFromEuler
section


/-! # Finiteness in degree two follows from degree one and Euler characteristics -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000
open Polar
variable {T J X : Type u} [Fintype T] [Fintype X]
    {Ω : Places G (T ⊕ J ⊕ X)} {d : T → ℕ}

theorem second_of_order (h : 0 < h₂ A) : Finite (HTwo A) := by
  rw [← two_order] at h
  exact (Nat.card_pos_iff.mp h).2

theorem euler_finiteness [Finite M] (h : ArithmeticEuler A Ω d)
    (h₁g : Finite (HOne A)) (h₁v : ∀ v, Finite (HOne (A.comp (Ω.i v)))) :
    FiniteCohomology A Ω := by
  have hp : 0 < h₁ A := Nat.card_pos (α := HOne A)
  have hv (v) : 0 < h₁ (A.comp (Ω.i v)) :=
    Nat.card_pos (α := HOne (A.comp (Ω.i v)))
  refine ⟨h₁g,second_of_order ?_,h₁v,fun v ↦ second_of_order ?_⟩
  · have hr : 0 < realProduct A Ω := Finset.prod_pos fun _ _ ↦ Nat.card_pos
    have hh := Nat.mul_pos hp hr
    rw [← h.global_order] at hh
    exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hh)
  · have hh := hv v
    rcases v with i|j|x
    · rw [h.at_old i] at hh
      exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hh)
    · rw [h.at_aux j] at hh
      exact Nat.pos_of_mul_pos_right hh
    · rw [h.at_real x] at hh
      exact hh

end BUFM.CompactSupport.Segment

end
end


-- Positive.CatalogueFiniteness
section





/-! # Local and global finiteness on the specified restricted quotient -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes
universe u v w
set_option maxHeartbeats 1200000

open Polar CompactSupport CompactSupport.AtReal PadicInt Induction
variable {G K T J M : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {L : Catalogue S T} {π : GK K →* G} {z : J → Frobenius K}
    {p a : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
open CompactSupport.Segment Reduction.Classes
set_option synthInstance.maxHeartbeats 110000

omit [NumberField K] in
theorem local_finite_one [Finite M] (hπ : Continuous π) (l : LocalGeneration K)
    (ha : IsLocallyConstant A) (v : T ⊕ J ⊕ L.real.W) :
    Finite (HOne (A.comp ((L.places z hπ).i v))) := by
  suffices hh : Finite (cocycles (A.comp ((L.places z hπ).i v))) from classes_finite _ _
  have hl : IsLocallyConstant (A.comp ((L.places z hπ).i v)) :=
    ha.comp_continuous ((L.places z hπ).cont v)
  rcases v with i|j|x
  · obtain ⟨Y,hY,y,hy⟩ := l _ _ (L.above i)
    exact finite_cocycles (G := (L.places z hπ).D (old i)) hy hl
  · obtain ⟨Y,hY,y,hy⟩ := l _ _ (z j).frob.1
    exact finite_cocycles (G := (L.places z hπ).D (aux j)) hy hl
  · haveI : Finite ((L.places z hπ).D (infinity x)) := RealLift.finite (L.real.lift x)
    exact inferInstanceAs (Finite (cocycles (A.comp ((L.places z hπ).i (infinity x)))))

theorem catalogue_finite [Finite M] [Fintype T] [Fintype J]
    (u : HilbertClass K) (l : LocalGeneration K) (hs : S.Finite)
    (q : Restricted (expand S z) π) (ha : IsLocallyConstant A) {d : T → ℕ}
    (h : ArithmeticEuler A (L.places z q.quotient.continuous) d) :
    FiniteCohomology A (L.places z q.quotient.continuous) :=
  euler_finiteness h (h_one_finite u l (hs.union (Set.finite_range _)) q ha)
    (local_finite_one q.quotient.continuous l ha)

end BUFM.Primes.Catalogue

end
end


-- Positive.FiniteAndGlobalEuler
section


/-! # The local Euler formulas at finite places and the global formula -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
set_option synthInstance.maxHeartbeats 110000
open Polar
variable {T J X : Type u} [Fintype T] [Fintype X]
    {Ω : Places G (T ⊕ J ⊕ X)} {d : T → ℕ}

structure FiniteAndGlobalEuler (A : Action G M) (Ω : Places G (T ⊕ J ⊕ X))
    (d : T → ℕ) : Prop where
  degree : ∑ v, d v = Fintype.card X
  at_old : ∀ i, h₁ (A.comp (Ω.i (old i))) =
    h₂ (A.comp (Ω.i (old i))) * h₀ (A.comp (Ω.i (old i))) * Nat.card M ^ d i
  at_aux : ∀ j, h₁ (A.comp (Ω.i (aux j))) =
    h₂ (A.comp (Ω.i (aux j))) * h₀ (A.comp (Ω.i (aux j)))
  global_order : h₀ A * h₂ A * Nat.card M ^ Fintype.card X = h₁ A * realProduct A Ω

theorem FiniteAndGlobalEuler.assemble (h : FiniteAndGlobalEuler A Ω d)
    (hr : ∀ i, h₁ (A.comp (Ω.i (infinity i))) = h₂ (A.comp (Ω.i (infinity i)))) :
    ArithmeticEuler A Ω d := ⟨h.degree,h.at_old,h.at_aux,hr,h.global_order⟩

end BUFM.CompactSupport.Segment

end
end


-- Positive.ArithmeticCupTheorems
section




/-! # Cohomological inputs in the form of duality maps and Euler characteristics -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes
universe u v w
set_option maxHeartbeats 1200000

open Polar CompactSupport CompactSupport.AtReal PadicInt Induction
variable {G K T J M : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {L : Catalogue S T} {π : GK K →* G} {z : J → Frobenius K}
    {p a : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
open CompactSupport.Segment Reduction.Classes
set_option synthInstance.maxHeartbeats 110000
variable [IsTopologicalGroup G] [Fintype T] [Fintype J]

structure ArithmeticCupTheorems {hπ : Continuous π}
    (t : ClassTrace (Tate K e a) (L.places z hπ)) (d : T → ℕ)
    (hd : IsLocallyConstant (Tate K e a)) : Prop where
  invariant : ∀ v, FaithfulInvariant t v
  modules : ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M),
    ∀ ha : IsLocallyConstant A, (∀ x, p^a • x = (0 : M)) →
      DegreeThreeInjective A (L.places z hπ) ∧ CupDuality t ha hd ∧
      FiniteAndGlobalEuler A (L.places z hπ) d

theorem recover_laws (u : HilbertClass K) (l : LocalGeneration K)
    (hs : S.Finite) (q : Restricted (expand S z) π)
    (he : ∀ g, e (π g) = cyclotomic K p g)
    {t : ClassTrace (Tate K e a) (L.places z q.quotient.continuous)} {d : T → ℕ}
    {hd : IsLocallyConstant (Tate K e a)} (h : ArithmeticCupTheorems t d hd) :
    TateLaws t d (p^a) hd := by
  refine ⟨fun j ↦ h.invariant (aux j),?_⟩
  intro U _ _ B hb hn
  obtain ⟨hi,hc,hf⟩ := h.modules U B hb hn
  have eu := hf.assemble (infinite_order q.quotient.continuous)
  haveI := finite_mu K p a
  haveI : Finite (U →+ Mu K p a) := Finite.of_injective
    (fun f : U →+ Mu K p a ↦ (f : U → Mu K p a)) DFunLike.coe_injective
  have fin := catalogue_finite u l hs q hb eu
  have fin' := h_one_finite u l (hs.union (Set.finite_range _)) q (dual_lc hb hd)
  exact ⟨on_characters hc.degree_two.2,recover_orders fin fin' hi hc,eu,
    fun i ↦ infinite_perfect q.quotient.continuous he i hn (h.invariant _) hb hd⟩

end BUFM.Primes.Catalogue

end
end


-- Positive.ClassicalFieldTrace
section



/-! # One compatible class trace for the finite duality pairings -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes
universe u v w
set_option maxHeartbeats 1200000

open Polar CompactSupport CompactSupport.AtReal PadicInt Induction
variable {G K T J M : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {L : Catalogue S T} {π : GK K →* G} {z : J → Frobenius K}
    {p a : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
open CompactSupport.Segment Reduction.Classes
set_option synthInstance.maxHeartbeats 110000
open Ordinary
variable [Fintype T]

structure TraceSystem (L : Catalogue S T) (p : ℕ) [Fact p.Prime]
    (ξ : ℕ → AlgebraicClosure K) where
  degree : T → ℕ
  root : ∀ i, ℕ → L.oldGroup i
  inertia : ∀ i b, InertiaAt (L.w i) (root i b).val
  torsion : ∀ i b, TorsionClass p b (root i b)
  trace : ∀ {J : Type u} [Fintype J] (z : J → Frobenius K),
    Function.Injective (fun j ↦ (z j).v) → (∀ j, (z j).v ∉ S) → (∀ j, below (z j).v ≠ p) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted (expand S z) π)
      (e : G →* ℤ_[p]) (he : FiniteLevels e), (∀ g, e (π g) = cyclotomic K p g) →
      ∀ b, 0 < b →
      ∃ t : ClassTrace (Tate K e b) (L.places z q.quotient.continuous),
        ArithmeticCupTheorems t degree (scale_lc (he b)) ∧
        ∀ i a, 0 < a → ArtinEvaluation t (old i) (decomp (L.w i)).subtype (ξ a) (root i a)

def fieldOfTrace (u : HilbertClass K) (l : LocalGeneration K) (hs : S.Finite)
    {ξ : ℕ → AlgebraicClosure K} (hξ : ∀ b, IsPrimitiveRoot (ξ b) (p^b))
    (H : TraceSystem L p ξ) : L.FieldDuality p where
  degree := H.degree
  ξ := ξ
  primitive := hξ
  root := H.root
  trace := by
    intro J _ z inj out away G _ _ _ _ π q e he h b hb
    obtain ⟨t,ht,hr⟩ := H.trace z inj out away π q e he h b hb
    exact ⟨t,recover_laws u l hs q h ht,hr⟩

def FullDuality (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {S : Set (Place K)}, S.Finite → ContainsP S p →
    ∀ {T : Type u} [Fintype T] (L : Catalogue S T),
      ∀ ξ : ℕ → AlgebraicClosure K, (∀ b, IsPrimitiveRoot (ξ b) (p^b)) →
        Nonempty (TraceSystem L p ξ)

theorem FullDuality.with_units (h : FullDuality K p) (u : HilbertClass K)
    (l : LocalGeneration K) : DualityWithUnits K p := by
  intro S hs hp T _ L
  obtain ⟨ξ,hξ⟩ := primitive_family K p
  obtain ⟨H⟩ := h hs hp L ξ hξ
  exact ⟨fieldOfTrace u l hs hξ H,H.inertia,H.torsion⟩

end BUFM.Primes.Catalogue

end
end


-- Positive.LocalSymbolsAndGlobalDuality
section



/-! # Arithmetic duality with the local cyclic norm-residue formula -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes
universe u v w
set_option maxHeartbeats 1200000

open Polar CompactSupport CompactSupport.AtReal PadicInt Induction
variable {G K T J M : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {L : Catalogue S T} {π : GK K →* G} {z : J → Frobenius K}
    {p a : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
open CompactSupport.Segment Reduction.Classes
set_option synthInstance.maxHeartbeats 110000
open NormSymbol
variable [Fintype T]

structure SymbolSystem (L : Catalogue S T) (p : ℕ) [Fact p.Prime] where
  degree : T → ℕ
  reciprocity : ∀ i, NormSymbol.Reciprocity (L.w i)
  trace : ∀ {J : Type u} [Fintype J] (z : J → Frobenius K),
    Function.Injective (fun j ↦ (z j).v) → (∀ j, (z j).v ∉ S) → (∀ j, below (z j).v ≠ p) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted (expand S z) π)
      (e : G →* ℤ_[p]) (he : FiniteLevels e), (∀ g, e (π g) = cyclotomic K p g) →
      ∀ b, 0 < b →
      ∃ t : ClassTrace (Tate K e b) (L.places z q.quotient.continuous),
        ArithmeticCupTheorems t degree (scale_lc (he b)) ∧
        ∀ i, Matches t (old i) (decomp (L.w i)).subtype (MonoidHom.id _) (reciprocity i)

theorem SymbolSystem.traces (H : SymbolSystem L p) {ξ : ℕ → AlgebraicClosure K}
    (hξ : ∀ a, IsPrimitiveRoot (ξ a) (p^a)) : Nonempty (TraceSystem L p ξ) := by
  choose x hx using fun i a ↦ representative (H.reciprocity i) (hξ a)
  refine ⟨H.degree,x,fun i a ↦ (hx i a).inertia,fun i a ↦ (hx i a).torsion,?_⟩
  intro J _ z inj out away G _ _ _ _ π q e he h b hb
  obtain ⟨t,ht,hr⟩ := H.trace z inj out away π q e he h b hb
  refine ⟨t,ht,fun i a _ hf ↦ ?_⟩
  let u := fixedOf (NeZero.pos (p^a)) (hξ a).pow_eq_one
    (w := L.w i) hf
  exact artin_evaluation (hr i u (x i a) ((hx i a).agreement hf)) hf

def ArithmeticDualityTheorems (K : Type u) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] : Prop :=
  ∀ {S : Set (Place K)}, S.Finite → ContainsP S p →
    ∀ {T : Type u} [Fintype T] (L : Catalogue S T), Nonempty (SymbolSystem L p)

theorem units_of_symbols (h : ArithmeticDualityTheorems K p)
    (u : HilbertClass K) (l : LocalGeneration K) : DualityWithUnits K p := by
  refine FullDuality.with_units ?_ u l
  intro S hs hp T _ L ξ hξ
  obtain ⟨H⟩ := h hs hp L
  exact H.traces hξ

end BUFM.Primes.Catalogue

end
end


-- Positive.IntegralOrbitPolynomial
section


/-! # The orbit polynomial has invariant integral coefficients -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

namespace Action
variable (A : Action G R)

abbrev Orbit (x : R) := Set.range fun a ↦ A.act a x

def shift (x : R) (a : G) : A.Orbit x ≃ A.Orbit x where
  toFun y := ⟨A.act a y.val,by
    obtain ⟨y,b,rfl⟩ := y
    exact ⟨a*b,A.mul ..⟩⟩
  invFun y := ⟨A.act a⁻¹ y.val,by
    obtain ⟨y,b,rfl⟩ := y
    exact ⟨a⁻¹*b,A.mul ..⟩⟩
  left_inv y := Subtype.ext (by change A.act a⁻¹ (A.act a y.val) = _;rw [← A.mul,inv_mul_cancel,A.one])
  right_inv y := Subtype.ext (by change A.act a (A.act a⁻¹ y.val) = _;rw [← A.mul,mul_inv_cancel,A.one])

variable [CompactSpace G]
instance orbitFinite (x : R) : Fintype (A.Orbit x) := (A.lc x).range_finite.fintype

def normPolynomial (x : R) := ∏ y : A.Orbit x, (X - C y.val)

theorem fixed (x : R) (i : ℕ) (a : G) :
    A.act a ((A.normPolynomial x).coeff i) = (A.normPolynomial x).coeff i := by
  rw [← coeff_map]
  apply congrArg (fun p : R[X] ↦ p.coeff i)
  rw [normPolynomial,Polynomial.map_prod]
  exact Fintype.prod_equiv (A.shift x a) _ _ (fun y ↦ by rw [Polynomial.map_sub,map_X,map_C];rfl)

end Action

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.PolynomialConjugacy
section



/-! # Comparing residue maps simultaneously on the coefficients of a polynomial -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

namespace Action
variable (A : Action G R)

variable [CompactSpace G] [IsDomain E]

theorem lift_one (h : ∀ x, (∀ a, A.act a x = x) → f x = g x) (x : R) :
    ∃ a, f (A.act a x) = g x := by
  have he : (A.normPolynomial x).map f = (A.normPolynomial x).map g := by
    ext i
    simp only [coeff_map,h _ (A.fixed x i)]
  have hz : ((A.normPolynomial x).map f).eval (g x) = 0 := by
    rw [he,normPolynomial,Polynomial.map_prod,Polynomial.eval_prod,Finset.prod_eq_zero_iff]
    exact ⟨⟨x,1,A.one x⟩,mem_univ _,by rw [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C,sub_self]⟩
  rw [normPolynomial,Polynomial.map_prod,Polynomial.eval_prod,Finset.prod_eq_zero_iff] at hz
  obtain ⟨⟨y,a,rfl⟩,_,hy⟩ := hz
  rw [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C,sub_eq_zero] at hy
  exact ⟨a,hy.symm⟩

theorem lift_polynomial (h : ∀ x, (∀ a, A.act a x = x) → f x = g x) (p : R[X]) :
    ∃ a, ∀ j, f (A.act a (p.coeff j)) = g (p.coeff j) := by
  have he (y : R[X]) (hy : ∀ a, A.polynomial.act a y = y) :
      mapRingHom f y = mapRingHom g y := by
    ext j
    change (y.map f).coeff j = (y.map g).coeff j
    rw [coeff_map,coeff_map]
    refine h _ (fun a ↦ ?_)
    rw [← coeff_map]
    exact congrArg (fun q : R[X] ↦ q.coeff j) (hy a)
  obtain ⟨a,ha⟩ := A.polynomial.lift_one he p
  refine ⟨a,fun j ↦ ?_⟩
  rw [← coeff_map,← coeff_map,← coeff_map]
  exact congrArg (fun q : E[X] ↦ q.coeff j) ha

end Action

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.ConjugateReductionMaps
section


/-! # Conjugacy of maps agreeing on a compact group's invariants -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

namespace Action
variable (A : Action G R)

variable [CompactSpace G] [IsDomain E]

theorem lift_finset (h : ∀ x, (∀ a, A.act a x = x) → f x = g x) (s : Finset R) :
    ∃ a, ∀ x ∈ s, f (A.act a x) = g x := by
  let u := Fintype.equivFin ↥s
  let p := ∑ j : s, monomial (u j).val j.val
  obtain ⟨a,ha⟩ := A.lift_polynomial h p
  refine ⟨a,fun x hx ↦ ?_⟩
  let i : s := ⟨x,hx⟩
  have he : p.coeff (u i).val = x := by
    unfold p
    rw [finset_sum_coeff]
    simp only [coeff_monomial,Fin.val_inj,Equiv.apply_eq_iff_eq]
    rw [Finset.sum_ite_eq' _ i,if_pos (mem_univ i)]
  exact he ▸ ha (u i).val

theorem lift (h : ∀ x, (∀ a, A.act a x = x) → f x = g x) :
    ∃ a, ∀ x, f (A.act a x) = g x := by
  let U (x : R) := {a | f (A.act a x) = g x}ᶜ
  have hu (x : R) : IsOpen (U x) :=
    ((A.lc x).comp f).isClosed_fiber (g x) |>.isOpen_compl
  by_contra! hn
  have hp : (Set.univ : Set G) ⊆ ⋃ x, U x := by
    intro a _
    obtain ⟨x,hx⟩ := hn a
    exact Set.mem_iUnion.mpr ⟨x,hx⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hu hp
  obtain ⟨a,ha⟩ := A.lift_finset h s
  obtain ⟨x,hx,hnx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ a))
  exact hnx (ha x hx)

end Action

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.StabilizerConstants
section


/-! # Conjugating elements fixed by the stabilizer of a radical -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

namespace Action
variable (A : Action G R)

variable {b : R}

def stabilizer (b : R) : Subgroup G where
  carrier := {a | A.act a b = b}
  one_mem' := A.one b
  mul_mem' := fun {a d} ha hd ↦ by
    change A.act (a*d) b = b
    rw [A.mul,show A.act d b = b from hd];exact ha
  inv_mem' := fun {a} ha ↦ by
    change A.act a⁻¹ b = b
    calc
      _ = A.act a⁻¹ (A.act a b) := congrArg _ (show A.act a b = b from ha).symm
      _ = _ := by rw [← A.mul,inv_mul_cancel,A.one]

def onStabilizer (b : R) : Action (A.stabilizer b) R where
  act a := A.act a.val
  one := A.one
  mul a d := A.mul a.val d.val
  lc x := (A.lc x).comp_continuous continuous_subtype_val

def constants (b : R) : Submonoid R where
  carrier := {x | ∀ a : A.stabilizer b, A.act a.val x = x}
  one_mem' a := map_one _
  mul_mem' := fun {x y} hx hy a ↦ by rw [map_mul,hx a,hy a]

theorem act_eq (x : A.constants b) (a d : G) (h : A.act a b = A.act d b) :
    A.act a x.val = A.act d x.val := by
  have hh : d⁻¹ * a ∈ A.stabilizer b := by
    change A.act (d⁻¹*a) b = b
    rw [A.mul,h,← A.mul,inv_mul_cancel,A.one]
  have he : A.act (d⁻¹*a) x.val = x.val := x.property ⟨_,hh⟩
  calc
    _ = A.act d (A.act (d⁻¹*a) x.val) := by rw [← A.mul,mul_inv_cancel_left]
    _ = _ := by rw [he]

variable [CompactSpace G]

theorem compact_stabilizer (b : R) : CompactSpace (A.stabilizer b) :=
  isCompact_iff_compactSpace.mp ((A.lc b).isClosed_fiber b).isCompact

end Action

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.InertialSeparation
section


/-! # Distinct reductions on the conjugate embeddings of an unramified radical -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

namespace Action
variable (A : Action G R)

variable {b : R}

def agent (y : A.Orbit b) : G := y.property.choose

theorem reaches (y : A.Orbit b) : A.act (A.agent y) b = y.val := y.property.choose_spec

def conjugate (x : A.constants b) (y : A.Orbit b) := A.act (A.agent y) x.val

theorem conjugate_eq (x : A.constants b) (y : A.Orbit b) (a : G) :
    A.act a (A.conjugate x y) = A.conjugate x (A.shift b a y) := by
  rw [conjugate,← A.mul]
  refine A.act_eq x _ _ ?_
  rw [A.mul,A.reaches,A.reaches]
  rfl

def reduction (f : R →+* E) (y : A.Orbit b) : A.constants b →* E :=
  (f.toMonoidHom.comp (A.act (A.agent y)).toMonoidHom).comp (A.constants b).subtype

def inertiallyFixed (f : R →+* E) (b : R) :=
  ∀ a, (∀ x, f (A.act a x) = f x) → A.act a b = b

theorem separate [CompactSpace G] [IsDomain E] (hb : ∀ y : A.Orbit b, A.inertiallyFixed f y.val) :
    Function.Injective (A.reduction (b:=b) f) := by
  haveI := A.compact_stabilizer b
  intro y z h
  have hm (x : R) (hx : ∀ t, (A.onStabilizer b).act t x = x) :
      (f.comp (A.act (A.agent y))) x = (f.comp (A.act (A.agent z))) x :=
    DFunLike.congr_fun h (⟨x,hx⟩ : A.constants b)
  obtain ⟨t,ht⟩ := (A.onStabilizer b).lift hm
  have he : A.act (A.agent y * t.val * (A.agent z)⁻¹) z.val = z.val := by
    apply hb z
    intro x
    have hu := ht (A.act (A.agent z)⁻¹ x)
    change f (A.act (A.agent y) (A.act t.val _)) = f (A.act (A.agent z) _) at hu
    rw [← A.mul,← A.mul,← A.mul,mul_inv_cancel,A.one] at hu
    exact hu
  have ht' : A.act t.val b = b := t.property
  rw [← A.reaches z,← A.mul,inv_mul_cancel_right, A.mul,ht',A.reaches,A.reaches] at he
  exact Subtype.ext he

end Action

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.InertiaTraceDescent
section



/-! # An invariant multiple of a radical with nonzero residue multiplier -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

namespace Action
variable (A : Action G R)

variable {b : R} [CompactSpace G] [IsDomain E]

def orbitTrace (x : A.constants b) := ∑ y : A.Orbit b, y.val * A.conjugate x y

theorem trace_fixed (x : A.constants b) (a : G) :
    A.act a (A.orbitTrace x) = A.orbitTrace x := by
  rw [orbitTrace,map_sum]
  refine Fintype.sum_equiv (A.shift b a) _ _ ?_
  intro y
  rw [map_mul,A.conjugate_eq]
  rfl

theorem nonzero_trace (hb : ∀ y : A.Orbit b, A.inertiallyFixed f y.val)
    (d : A.Orbit b → R) (hd : ∀ y, f (d y) ≠ 0) :
    ∃ x : A.constants b, f (∑ y, d y * A.conjugate x y) ≠ 0 := by
  have hl := (linearIndependent_monoidHom (A.constants b) E).comp _ (A.separate hb)
  by_contra! h
  have he : ∑ y : A.Orbit b, f (d y) • (⇑(A.reduction f y)) = 0 := by
    ext x
    rw [Finset.sum_apply]
    have hx := h x
    simp only [map_sum,map_mul] at hx
    exact hx
  let y : A.Orbit b := ⟨b,1,A.one b⟩
  exact hd y (Fintype.linearIndependent_iff.mp hl _ he y)

theorem descent (hb : ∀ y : A.Orbit b, A.inertiallyFixed f y.val)
    (h : ∀ y : A.Orbit b, ∃ d, f d ≠ 0 ∧ y.val = b * d) :
    ∃ c : R, f c ≠ 0 ∧ ∀ a, A.act a (b * c) = b * c := by
  choose d hd hmul using h
  obtain ⟨x,hx⟩ := A.nonzero_trace hb d hd
  refine ⟨_,hx,fun a ↦ ?_⟩
  have he : b * ∑ y, d y * A.conjugate x y = A.orbitTrace x := by
    rw [mul_sum,orbitTrace]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hmul y,mul_assoc]
  rw [he,A.trace_fixed]

end Action

end RootAction
end BUFM.PositiveBG

end
end


-- Positive.IntegralRadicalActions
section




/-! # The integral action on the algebraic closure and its fixed ring -/
noncomputable section
namespace BUFM.PositiveBG
open Finset Polynomial Reduction Primes
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
namespace RootAction
variable {G : Type u} [Group G] [TopologicalSpace G]
    {R E : Type u} [CommRing R] [CommRing E] {f g : R →+* E}
set_option maxHeartbeats 2550000

open NumberField
namespace Radical
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K} {a b x y : AInt K} {m n : ℕ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 215000

def absAct (K : Type u) [Field K] : Action (GK K) (AInt K) where
  act g := {
    toFun := applyInt g
    map_zero' := Subtype.ext (map_zero (actOn g))
    map_one' := Subtype.ext (map_one (actOn g))
    map_add' a b := Subtype.ext (map_add (actOn g) a.val b.val)
    map_mul' a b := Subtype.ext (map_mul (actOn g) a.val b.val) }
  one := apply_one
  mul := apply_mul
  lc x := (IsLocallyConstant.iff_exists_open _).mpr fun g ↦ open_apply g x

abbrev emb (K : Type u) [Field K] : OK K →+* AInt K := algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K))

omit [NumberField K] in
theorem fixed_scalar (g : GK K) (a : OK K) :
    (absAct K).act g (emb K a) = emb K a :=
  Subtype.ext ((actOn g).commutes a.val)

omit [NumberField K] in
theorem emb_injective : Function.Injective (emb K) :=
  fun _ _ h ↦ Subtype.ext ((algebraMap K (AlgebraicClosure K)).injective (congrArg Subtype.val h))

omit [NumberField K] in
theorem over (hw : Above w v) (a : OK K) : emb K a ∈ w ↔ a ∈ v.val := by
  rw [hw.2]
  exact ⟨fun h ↦ ⟨_,h,rfl⟩,fun ⟨b,hb,he⟩ ↦ (show b = emb K a from Subtype.ext he) ▸ hb⟩

theorem rational (h : ∀ g, (absAct K).act g x = x) :
    ∃ a : OK K, emb K a = x := by
  have hx : x.val ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K (AlgebraicClosure K)),IntermediateField.fixingSubgroup_bot,
      IntermediateField.mem_fixedField_iff]
    exact fun g _ ↦ congrArg Subtype.val (h g)
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp hx
  refine ⟨⟨a,?_⟩,Subtype.ext ha⟩
  change IsIntegral ℤ a
  rw [← isIntegral_algebraMap_iff (algebraMap K (AlgebraicClosure K)).injective,ha]
  exact x.property

end Radical

end RootAction
end BUFM.PositiveBG

end
end
