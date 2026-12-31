import CoreBatch00281
import CoreBatch00274
import CoreBatch00203
import CoreBatch00198
import BUFM.CurvePoint
import Mathlib.SetTheory.Cardinal.Continuum
import BUFM.SplitFrobenius
import CoreBatch00250
import BUFM.TorsionUnipotent
import BUFM.Stabilization
import BUFM.AbsoluteCM
import CoreBatch00116
import Mathlib.NumberTheory.GaussSum
import BUFM.FrobDescent
import BUFM.ViewBelow


-- Positive.CompatibleLifts
section




/-! # The simultaneous diagonal action on the three local levels -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}
variable {C : Grid.{u}} [MulAction C.GroupAt A] {W W' : C.Shape}
    {c : T.Part C.GroupAt}
open Common
variable {Δ ι : Type u} [CommGroup Δ] {χ : U →* Δ}
variable [MulAction Δ X] [MulAction Δ Y] [MulAction Δ Z]

open Panel
variable {J : Type u} {L₀ : J → Panel.Place.{u}} [Fintype ι] [LinearOrder ι]
    [MulAction (ProductGroup L₀ ι) A] {q : T.Part (ProductGroup L₀ ι)}
    {U₁ U₂ U₃ : Subgroup T.H} {U₄ : Subgroup (ProductGroup L₀ ι)}

theorem Lifts.together (h : Lifts q c χ R P Q D) (E : Outside q V)
    (r : T.At P U₁) (s : T.At Q U₂) (t : T.At D U₃)
    (f : Box q U₁ (Panel.iw L₀ ι) V) (l : Box q U₂ U₄ V)
    (b : Box q U₃ (hyperspecial L₀ ι) V) (k : U₃ = kernelGroup χ) :
    Panel.compatible L₀ ι (f.cut E r) (b.cut E t) (l.cut E s) Δ := by
  intro d
  obtain ⟨u,rfl,hu,_⟩ := h.supported d
  have hn := b.outside_normal _ (kerNormal k u)
  exact ⟨E.move u.val,l.transfer E s hn _ (h.small u hu),
    f.transfer E r hn _ (h.iw u hu),b.transfer E t hn _ (h.hyp u),E.comm hn hu⟩

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.TowerImplication
section


/-! # Passing from the packet data to the Galois conditions at all levels -/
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
set_option maxHeartbeats 2700000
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


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000


omit [CharP (ResidueField O) p] in
theorem Tower.map_rows {P₁ : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
    (h : Tower p j a ιw Ω H₃ D φ P At) (hr : ∀ w r, P w r → P₁ w r) :
    Tower p j a ιw Ω H₃ D φ P₁ At := by
  cases h with
  | levels Z₀ square depth rows localData =>
    exact .levels Z₀ square depth (fun i ↦ hr _ _ (rows i)) localData

end Cover
end BUFM.Control

end
end


-- Positive.RationalUniqueness
section


/-! # Uniqueness of the prime above each rational prime in degree one -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes NumberField
namespace DescentPrime
open Sites
variable {F K : Type u} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

theorem below_injective (h : finrank ℚ F = 1) :
    Function.Injective (Primes.below (K := F)) := by
  classical
  intro x y hxy
  let p := Primes.below y
  haveI : Fact p.Prime := ⟨RationalSet.prime y⟩
  haveI := rational_max p
  have he := (Ideal.sum_ramification_inertia (𝓞 F) (rational p) ℚ F (rational_ne p)).trans h
  let f (P : Ideal (𝓞 F)) := Ideal.ramificationIdx (algebraMap ℤ (𝓞 F)) (rational p) P *
    (rational p).inertiaDeg P
  have a : 0 < f x.val := by
    have ha := Completions.degree_positive x
    rwa [Sites.degree,hxy] at ha
  have b : 0 < f y.val := Completions.degree_positive y
  have hh {z : Place F} (hz : Primes.below z = p) :
      z.val ∈ (UniqueFactorizationMonoid.factors (extendsTo F p)).toFinset :=
    Multiset.mem_toFinset.mpr ((fibre_factor _).mpr
      ⟨z.property.1,z.property.2,(not_iff_not.mp below_ne).mp hz⟩)
  by_contra hn
  have hn' : x.val ≠ y.val := mt Subtype.ext hn
  have hu : ({x.val,y.val} : Finset _) ⊆
      (UniqueFactorizationMonoid.factors (extendsTo F p)).toFinset :=
    Finset.insert_subset (hh hxy) (Finset.singleton_subset_iff.mpr (hh rfl))
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hu (fun _ _ _ ↦ Nat.zero_le _)
  have ht := hs.trans he.le
  have hb : f x.val + f y.val ≤ 1 := (Finset.sum_pair (f := f) hn').symm.le.trans ht
  omega

end DescentPrime
end BUFM.PositiveBG

end
end


-- Positive.DiscreteDigits
section


/-! # Expansion in powers of a uniformizer -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient.Digits
open IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {π : R}
    {a : ResidueField R → R} {d e : ℕ → ResidueField R}

def trunc (π : R) (a : ResidueField R → R) (d : ℕ → ResidueField R) : ℕ → R
  | 0 => 0
  | n+1 => a (d 0) + π * trunc π a (d ∘ Nat.succ) n

omit [IsAdicComplete (maximalIdeal R) R] in
theorem trunc_compatible {m n : ℕ} (h : m ≤ n) :
    π^m ∣ trunc π a d m - trunc π a d n := by
  induction m generalizing n d with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [trunc,trunc,add_sub_add_left_eq_sub,← mul_sub,pow_succ']
      exact mul_dvd_mul_left π (ih (Nat.le_of_succ_le_succ h))

omit [IsAdicComplete (maximalIdeal R) R] in
theorem congr (hp : Irreducible π) (m : ℕ) (x y : R) :
    (x ≡ y [SMOD (maximalIdeal R ^ m) • (⊤ : Submodule R R)]) ↔ π^m ∣ x - y := by
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,(irreducible_iff_uniformizer π).mp hp,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem limit_exists (hp : Irreducible π) (a : ResidueField R → R) (d : ℕ → ResidueField R) :
    ∃ x : R, ∀ n : ℕ, π^n ∣ trunc π a d n - x := by
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' (I:=maximalIdeal R) (trunc π a d)
    (fun h ↦ (congr hp _ _ _).mpr (trunc_compatible h))
  exact ⟨x,fun n ↦ (congr hp n _ x).mp (hx n)⟩

def series (hp : Irreducible π) (a : ResidueField R → R) (d : ℕ → ResidueField R) : R :=
  (limit_exists hp a d).choose

theorem error (hp : Irreducible π) (a : ResidueField R → R) (d : ℕ → ResidueField R) (n : ℕ) :
    π^n ∣ trunc π a d n - series hp a d :=
  (limit_exists hp a d).choose_spec n

omit [IsAdicComplete (maximalIdeal R) R] in
theorem unique (hp : Irreducible π) (x y : R) (h : ∀ n : ℕ, π^n ∣ x - y) : x = y := by
  apply sub_eq_zero.mp
  apply IsHausdorff.haus' (I:=maximalIdeal R)
  intro n
  rw [congr hp,sub_zero]
  exact h n

end BUFM.PositiveBG.Coefficient.Digits

end
end


-- Positive.FirstDigit
section


/-! # Recovering the first digit and the remaining tail -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient.Digits
open IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {π : R}
    {a : ResidueField R → R} {d e : ℕ → ResidueField R}

theorem step (hp : Irreducible π) (a : ResidueField R → R) (d : ℕ → ResidueField R) :
    series hp a d = a (d 0) + π * series hp a (d ∘ Nat.succ) := by
  apply unique hp
  intro n
  have h := error hp a d (n+1)
  have k := mul_dvd_mul_left π (error hp a (d ∘ Nat.succ) n)
  rw [trunc] at h
  rw [← pow_succ'] at k
  apply dvd_trans (pow_dvd_pow π (Nat.le_succ n))
  convert dvd_sub k h using 1
  ring

omit [IsAdicComplete (maximalIdeal R) R] in
theorem mod_zero (hp : Irreducible π) : residue R π = 0 := by
  rw [residue_eq_zero_iff,(irreducible_iff_uniformizer π).mp hp,Ideal.mem_span_singleton]

theorem first (hp : Irreducible π) (ha : Function.RightInverse a (residue R))
    (d : ℕ → ResidueField R) : residue R (series hp a d) = d 0 := by
  rw [step hp a d,map_add,map_mul,mod_zero hp,zero_mul,add_zero,ha _]

theorem tail (hp : Irreducible π) (ha : Function.RightInverse a (residue R))
    (he : series hp a d = series hp a e) :
    series hp a (d ∘ Nat.succ) = series hp a (e ∘ Nat.succ) := by
  have h : d 0 = e 0 := by rw [← first hp ha d,he,first hp ha]
  rw [step hp a d,step hp a e,h,add_right_inj] at he
  exact mul_left_cancel₀ hp.ne_zero he

theorem injective (hp : Irreducible π) (ha : Function.RightInverse a (residue R)) :
    Function.Injective (series hp a) := by
  intro d e he
  funext n
  induction n generalizing d e with
  | zero => rw [← first hp ha d,he,first hp ha]
  | succ n ih => exact ih (tail hp ha he)

end BUFM.PositiveBG.Coefficient.Digits

end
end


-- Positive.DigitCoordinates
section


/-! # All residue sequences occur in a complete discrete valuation ring -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient.Digits
open IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {π : R}
    {a : ResidueField R → R} {d e : ℕ → ResidueField R}

omit [IsAdicComplete (maximalIdeal R) R] in
theorem split (hp : Irreducible π) (ha : Function.RightInverse a (residue R)) :
    ∃ f : R → R, ∀ x : R, x = a (residue R x) + π * f x := by
  have h (x : R) : π ∣ x - a (residue R x) := by
    rw [← Ideal.mem_span_singleton,← (irreducible_iff_uniformizer π).mp hp,
      ← residue_eq_zero_iff,map_sub,ha _,sub_self]
  choose f hf using h
  exact ⟨f,fun x ↦ by rw [← hf x,add_sub_cancel]⟩

omit [IsAdicComplete (maximalIdeal R) R] in
theorem split_mod {f : R → R} (hf : ∀ x : R, x = a (residue R x) + π * f x)
    (x : R) (n : ℕ) :
    π^n ∣ trunc π a (fun k ↦ residue R (f^[k] x)) n - x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [trunc,pow_succ']
    convert mul_dvd_mul_left π (ih (f x)) using 1
    change a (residue R x) + π * trunc π a (fun k ↦ residue R (f^[k] (f x))) n - x = _
    rw [mul_sub,add_comm,add_sub_assoc,← neg_sub x (a (residue R x)),show x - a (residue R x) = π * f x from
      sub_eq_iff_eq_add'.mpr (hf x),← sub_eq_add_neg]

theorem surjective (hp : Irreducible π) (ha : Function.RightInverse a (residue R)) :
    Function.Surjective (series hp a) := by
  obtain ⟨f,hf⟩ := split hp ha
  intro x
  refine ⟨fun k ↦ residue R (f^[k] x),unique hp _ x ?_⟩
  intro n
  simpa only [sub_sub_sub_cancel_left] using
    dvd_sub (split_mod hf x n) (error hp a (fun k ↦ residue R (f^[k] x)) n)

def digits (hp : Irreducible π) (ha : Function.RightInverse a (residue R)) :
    (ℕ → ResidueField R) ≃ R :=
  Equiv.ofBijective _ ⟨injective hp ha,surjective hp ha⟩

end BUFM.PositiveBG.Coefficient.Digits

end
end


-- Positive.DigitCardinality
section



/-! # The size of the coefficient ring -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient.Digits
open IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 1200000

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] {π : R}
    {a : ResidueField R → R} {d e : ℕ → ResidueField R}

open Cardinal

theorem cardinal (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] : #R = 𝔠 := by
  obtain ⟨π,hp⟩ := exists_irreducible R
  obtain ⟨a,ha⟩ := (residue_surjective (R:=R)).hasRightInverse
  have hs : Function.RightInverse a (residue R) := ha
  rw [← mk_congr (digits hp hs),mk_arrow,mk_nat,lift_aleph0,lift_id']
  have hl : 2 ≤ #(ResidueField R) := two_le_iff.mpr ⟨0,1,zero_ne_one⟩
  apply le_antisymm
  · exact (power_le_power_right mk_lt_aleph0.le).trans_eq aleph0_power_aleph0
  · exact two_power_aleph0.symm.trans_le (power_le_power_right hl)

end BUFM.PositiveBG.Coefficient.Digits

end
end


-- Positive.FrobeniusDense
section


/-! # Geometric Frobenius elements outside a finite exceptional set -/
noncomputable section
namespace BUFM.Primes
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [CharZero K]

def geometricOutside (S : Set (Place K)) : Set (GK K) :=
  {g | ∃ z : Frobenius K, z.v ∉ S ∧ z.φ⁻¹ = g}

theorem Chebotarev.dense_outside (C : Chebotarev K) {S : Set (Place K)} (hS : S.Finite) :
    Dense (geometricOutside S) := by
  rw [dense_iff_inter_open]
  intro V hV hn
  obtain ⟨z,hz,he⟩ := C.geometric hS hV hn
  exact ⟨z.φ⁻¹,he,z,hz,rfl⟩

end BUFM.Primes

end
end


-- Positive.DiamondProjector
section


/-! # Equivariant projections onto individual weights -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset LinearMap
universe u v w
set_option maxHeartbeats 1200000

namespace Pieces

namespace Diamond
variable {Δ K V : Type u} [CommGroup Δ] [Fintype Δ] [Field K]
    [AddCommGroup V] [Module K V] {ρ : Δ →* Module.End K V}
    {a b : Δ →* Kˣ} {x : V}

def projector (ρ : Δ →* Module.End K V) (a : Δ →* Kˣ) : Module.End K V :=
  (Fintype.card Δ : K)⁻¹ • average ρ a

theorem projects (ρ : Δ →* Module.End K V) (a : Δ →* Kˣ) (x : V) :
    projector ρ a x ∈ weight ρ a :=
  (weight ρ a).smul_mem _ (image ρ a x)

theorem intertwines (ρ : Δ →* Module.End K V) (a : Δ →* Kˣ)
    (t : Module.End K V) (h : ∀ g x, t (ρ g x) = ρ g (t x)) (x : V) :
    t (projector ρ a x) = projector ρ a (t x) := by
  simp only [projector,LinearMap.smul_apply,map_smul,apply_average,map_sum,h]

theorem fixed [CharZero K] (hx : x ∈ weight ρ a) : projector ρ a x = x := by
  rw [projector,LinearMap.smul_apply,diagonal hx,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

theorem vanishes (h : b ≠ a) (hx : x ∈ weight ρ b) : projector ρ a x = 0 := by
  rw [projector,LinearMap.smul_apply,off h hx,smul_zero]

theorem maps {W : Submodule K V} (h : ∀ g x, x ∈ W → ρ g x ∈ W)
    (a : Δ →* Kˣ) (hx : x ∈ W) : projector ρ a x ∈ W := by
  rw [projector,LinearMap.smul_apply,apply_average]
  exact W.smul_mem _ (W.sum_mem fun g _ ↦ W.smul_mem _ (h g _ hx))

def components [CharZero K] (ρ : Δ →* Module.End K V) : Family (weight ρ) where
  proj := projector ρ
  range := projects ρ
  here _ _ := fixed
  other _ _ h _ := vanishes h

end Diamond

end Pieces
end BUFM.Control.Adeles

end
end


-- Positive.DiamondResolution
section


/-! # The sum of the character projectors is the identity -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset LinearMap
universe u v w
set_option maxHeartbeats 1200000

namespace Pieces

namespace Diamond
variable {Δ K V : Type u} [CommGroup Δ] [Fintype Δ] [Field K]
    [AddCommGroup V] [Module K V] {ρ : Δ →* Module.End K V}
    {a b : Δ →* Kˣ} {x : V}

variable [CharZero K] [IsAlgClosed K]
variable (K) in
theorem separates [Fintype (Δ →* Kˣ)] (g : Δ) (hg : g ≠ 1) :
    ∑ a : Δ →* Kˣ, value a g = 0 := by
  let e : (Δ →* Kˣ) →* K := (Units.coeHom K).comp (MonoidHom.eval g)
  have he : e ≠ 1 := by
    obtain ⟨a,ha⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Δ K hg
    exact fun h ↦ ha (Units.ext (DFunLike.congr_fun h a))
  exact sum_hom_units_eq_zero e he

def weights (Δ K : Type u) [CommGroup Δ] [Fintype Δ] [Field K] [CharZero K] [IsAlgClosed K] :
    Fintype (Δ →* Kˣ) :=
  Fintype.ofEquiv Δ
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Δ K).some.toEquiv.symm

theorem complete [Fintype (Δ →* Kˣ)] (ρ : Δ →* Module.End K V) (x : V) :
    ∑ a, projector ρ a x = x := by
  have hh : Fintype.card (Δ →* Kˣ) = Fintype.card Δ :=
    Fintype.card_congr (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Δ K).some.toEquiv
  simp only [projector,LinearMap.smul_apply,apply_average]
  rw [← Finset.smul_sum,sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [sum_eq_single_of_mem 1 (mem_univ _) (fun g _ h ↦ ?_)]
  · simp only [inv_one,map_one,sum_const,card_univ,Module.End.one_apply,nsmul_eq_mul,
      mul_one,hh]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') _
  · rw [separates K _ (inv_ne_one.mpr h),zero_smul]

end Diamond

end Pieces
end BUFM.Control.Adeles

end
end


-- Positive.WeightRefinement
section


/-! # Refinement of any algebraic direct sum preserved by the diamond operators -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset LinearMap
universe u v w
set_option maxHeartbeats 1200000

namespace Pieces

namespace Diamond
variable {Δ K V : Type u} [CommGroup Δ] [Fintype Δ] [Field K]
    [AddCommGroup V] [Module K V] {ρ : Δ →* Module.End K V}
    {a b : Δ →* Kˣ} {x : V}

variable {I : Type u} {W : I → Submodule K V} 

def split (W : I → Submodule K V) (ρ : Δ →* Module.End K V) (i : I × (Δ →* Kˣ)) :=
  W i.1 ⊓ weight ρ i.2

structure Invariant (W : I → Submodule K V) (ρ : Δ →* Module.End K V) : Prop where
  preserve : ∀ i g x, x ∈ W i → ρ g x ∈ W i
  indep : iSupIndep W

namespace Invariant
variable (h : Invariant W ρ)
variable [CharZero K]

def refineFamily (h : Invariant W ρ) : Family (split W ρ) where
  proj i := (projector ρ i.2).comp ((family h.indep).proj i.1)
  range i y := ⟨maps (h.preserve _) _ ((family h.indep).range _ _),projects _ _ _⟩
  here i y hy := by rw [comp_apply,(family h.indep).here _ _ hy.1,fixed hy.2]
  other i j hn y hy := by
    rw [comp_apply]
    by_cases hi : j.1 = i.1
    · rw [← hi,(family h.indep).here _ _ hy.1]
      exact vanishes (fun he ↦ hn (Prod.ext hi he)) hy.2
    rw [(family h.indep).other _ _ hi _ hy.1,map_zero]

include h

theorem independent : iSupIndep (split W ρ) :=
  h.refineFamily.independent (p := LinearMap.id) Function.injective_id

theorem total [IsAlgClosed K] : iSup W ≤ iSup (split W ρ) := by
  letI := weights Δ K
  refine iSup_le fun i x hx ↦ ?_
  rw [← complete ρ x]
  exact Submodule.sum_mem _ (fun a _ ↦
    (le_iSup (split W ρ) (i,a)) ⟨maps (h.preserve i) _ hx, projects ρ a x⟩)

end Invariant

end Diamond

end Pieces
end BUFM.Control.Adeles

end
end


-- Positive.GoodCongruence
section




/-! # The auxiliary good subgroup at a split place above the original prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes NumberField
namespace DescentPrime
variable {F K : Type u} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]

variable {p ℓ : ℕ} [Fact p.Prime] {ι O : Type u} [Fintype ι] [DecidableEq ι]
    [CommRing O] [IsLocalRing O] [CharP (ResidueField O) p]

def goodAt (ι O : Type u) [Fintype ι] [DecidableEq ι] [CommRing O] [IsLocalRing O] :
    Subgroup (GL ι O) := (GeneralLinearGroup.map (residue O)).ker

include p in
theorem no_torsion (hℓ : ℓ.Prime) (hd : ℓ ≠ p)
    (x : GL ι O) (hx : x ∈ goodAt ι O) (he : x^ℓ = 1) : x = 1 := by
  have hm : ¬p ∣ ℓ := mt (Nat.dvd_prime hℓ).mp
    (not_or.mpr ⟨(Fact.out : p.Prime).ne_one,Ne.symm hd⟩)
  have ho : (residue O).mapMatrix x.val = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hx)
  apply Units.ext
  exact tame_torsion_identity ho (by rw [← Units.val_pow_eq_pow_val,he,Units.val_one]) hm

omit [Fact p.Prime] [CharP (ResidueField O) p] in
theorem compact_open [TopologicalSpace (GL ι O)] [CompactSpace (GL ι O)] [ContinuousMul (GL ι O)]
    (h : IsLocallyConstant (GeneralLinearGroup.map (n := ι) (residue O))) :
    IsCompact (goodAt ι O : Set (GL ι O)) ∧ IsOpen (goodAt ι O : Set (GL ι O)) := by
  have ho : IsOpen (goodAt ι O : Set (GL ι O)) := h.isOpen_fiber 1
  exact ⟨((goodAt ι O).isClosed_of_isOpen ho).isCompact,ho⟩

end DescentPrime
end BUFM.PositiveBG

end
end


-- Positive.TagGenerator
section


/-! # The twisting tag on finite-field units and its order -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset Matrix
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {m : ℕ} {α ι : Type u} [Fintype α] [Fintype ι] {s : ι → ZMod m}
    {B : Type w} [CommGroup B] {Ω : Type v} [Field Ω]
    {X : ZMod m → B →* Ω} {u v : α → ZMod m}

variable [NeZero m] {F E K : Type v} [Field F] [Fintype F] [Field E] [Field K]
    {f : F →+* E} {d : m ∣ Fintype.card F - 1}
    {β : rootsOfUnity m E →* K} {a : K →+* Ω}

theorem tag_val (f : F →+* E) (d : m ∣ Fintype.card F - 1) (y : Fˣ) :
    ((tag f d y).val : E) = (f y ^ ((Fintype.card F-1)/m))⁻¹ := by
  rw [tag,dif_neg y.ne_zero,Subgroup.coe_inv,Units.val_inv_eq_inv_val]
  rfl

def tagHom (f : F →+* E) (d : m ∣ Fintype.card F - 1) :
    Fˣ →* rootsOfUnity m E where
  toFun y := tag f d y
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    rw [tag_val]
    simp
  map_mul' x y := by
    apply Subtype.ext
    apply Units.ext
    rw [tag_val,Subgroup.coe_mul,Units.val_mul,Units.val_mul,tag_val,tag_val]
    simp [mul_pow,mul_comm]

theorem tag_generator (f : F →+* E) (d : m ∣ Fintype.card F - 1) :
    ∃ y : Fˣ, IsPrimitiveRoot (tag f d y) m := by
  obtain ⟨y,hy⟩ := IsCyclic.exists_generator (α := Fˣ)
  have h := IsPrimitiveRoot.orderOf y
  rw [orderOf_eq_card_of_forall_mem_zpowers hy,Nat.card_eq_fintype_card,Fintype.card_units] at h
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hb : (Fintype.card F - 1) / m ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (by omega) d) (NeZero.pos m)).ne'
  have h' := ((IsPrimitiveRoot.coe_units_iff.mpr h).map_of_injective f.injective).pow_of_dvd
    hb (Nat.div_dvd_of_dvd d)
  rw [Nat.div_div_self d (by omega)] at h'
  exact ⟨y,IsPrimitiveRoot.coe_submonoidClass_iff.mp (IsPrimitiveRoot.coe_units_iff.mp
    (by rw [tag_val];exact h'.inv))⟩


end BUFM.Dwork.Fermat

end
end


-- Positive.TwistCharacters
section


/-! # Power characters over the coefficient field and their Kummer values -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset Matrix
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {m : ℕ} {α ι : Type u} [Fintype α] [Fintype ι] {s : ι → ZMod m}
    {B : Type w} [CommGroup B] {Ω : Type v} [Field Ω]
    {X : ZMod m → B →* Ω} {u v : α → ZMod m}

variable [NeZero m] {F E K : Type v} [Field F] [Fintype F] [Field E] [Field K]
    {f : F →+* E} {d : m ∣ Fintype.card F - 1}
    {β : rootsOfUnity m E →* K} {a : K →+* Ω}

def twist (β : rootsOfUnity m E →* K) (b : ZMod m) :
    rootsOfUnity m E →* K := β.comp (powMonoidHom b.val)

theorem twist_add (β : rootsOfUnity m E →* K) (b c : ZMod m) (x : rootsOfUnity m E) :
    twist β (b+c) x = twist β b x * twist β c x := by
  have h : x^m = 1 := Subtype.ext ((mem_rootsOfUnity _ x.val).mp x.prop)
  change β (x^(b+c).val) = β (x^b.val) * β (x^c.val)
  rw [ZMod.val_add,← pow_eq_pow_mod _ h,pow_add,map_mul]

def single (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    (β : rootsOfUnity m E →* K) (b : ZMod m) : MulChar F K :=
  MulChar.ofUnitHom ((twist β b).comp (tagHom f d)).toHomUnits

theorem single_unit (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    (β : rootsOfUnity m E →* K) (b : ZMod m) (y : Fˣ) :
    single f d β b y = twist β b (tag f d y) := by
  rw [single,MulChar.ofUnitHom_coe]
  rfl

def orbit (f : F →+* E) (d : m ∣ Fintype.card F - 1) (β : rootsOfUnity m E →* K) :
    AddChar (ZMod m) (MulChar F K) where
  toFun := single f d β
  map_zero_eq_one' := by
    apply MulChar.ext
    intro y
    rw [single_unit,MulChar.one_apply_coe]
    change β ((tag f d y)^(0:ZMod m).val) = 1
    rw [ZMod.val_zero,pow_zero,map_one]
  map_add_eq_mul' b c := by
    apply MulChar.ext
    intro y
    rw [MulChar.mul_apply,single_unit,single_unit,single_unit,twist_add]

theorem orbit_agree (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    (β : rootsOfUnity m E →* K) (b : ZMod m) (y : F) (hy : y ≠ 0) :
    twist β b (tag f d y) = orbit f d β b y :=
  (single_unit f d β b (Units.mk0 y hy)).symm

theorem orbit_distinct (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    (hβ : Function.Injective β) : Function.Injective (orbit f d β) := by
  intro b c he
  obtain ⟨y,hy⟩ := tag_generator f d
  apply ZMod.val_injective
  refine hy.pow_inj (ZMod.val_lt b) (ZMod.val_lt c) (hβ ?_)
  change twist β b (tag f d y) = twist β c (tag f d y)
  rw [orbit_agree _ _ _ _ _ y.ne_zero,orbit_agree _ _ _ _ _ y.ne_zero,he]


end BUFM.Dwork.Fermat

end
end


-- Positive.CoefficientCharacters
section



/-! # Descent and existence of the auxiliary additive character -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Finset Matrix
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {m : ℕ} {α ι : Type u} [Fintype α] [Fintype ι] {s : ι → ZMod m}
    {B : Type w} [CommGroup B] {Ω : Type v} [Field Ω]
    {X : ZMod m → B →* Ω} {u v : α → ZMod m}

variable [NeZero m] {F E K : Type v} [Field F] [Fintype F] [Field E] [Field K]
    {f : F →+* E} {d : m ∣ Fintype.card F - 1}
    {β : rootsOfUnity m E →* K} {a : K →+* Ω}

theorem orbit_descent (f : F →+* E) (d : m ∣ Fintype.card F - 1)
    (β : rootsOfUnity m E →* K) (a : K →+* Ω) (b : ZMod m) (y : F) :
    a (orbit f d β b y) = orbit f d (a.toMonoidHom.comp β) b y := by
  by_cases h : y = 0
  · rw [h,MulChar.map_zero,MulChar.map_zero,map_zero]
  rw [← orbit_agree f d β _ _ h,← orbit_agree f d _ _ _ h]
  rfl

theorem exists_primitive (F Ω : Type v) [Field F] [Fintype F] [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] : ∃ ψ : AddChar F Ω, ψ.IsPrimitive := by
  have h : ringChar Ω ≠ ringChar F := by
    simpa only [ringChar.eq_zero] using (CharP.ringChar_ne_zero_of_finite F).symm
  let ψ := AddChar.FiniteField.primitiveChar F Ω h
  let e := IsCyclotomicExtension.algEquiv ψ.n Ω (CyclotomicField ψ.n Ω) Ω
  exact ⟨_, AddChar.IsPrimitive.compMulHom_of_isPrimitive
    (f := (e : CyclotomicField ψ.n Ω →* Ω)) ψ.prim e.injective⟩


end BUFM.Dwork.Fermat

end
end


-- Positive.FrobeniusBelow
section



/-! # The residue identities for Frobenius after restriction and iteration -/
noncomputable section
namespace BUFM.PositiveBG.RelativeFrobenius
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField Primes
variable {K B : Type u} [Field K] [NumberField K] [Field B] [NumberField B] [Algebra K B]
    {v : Place K} {l : RootIdeal K} {a b : GK K} {q : ℕ}
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2200000

def Action (l : RootIdeal K) (a : GK K) (q : ℕ) : Prop :=
  ∀ x : AInt K, Ideal.Quotient.mk l (applyInt a x) = Ideal.Quotient.mk l x ^ q

omit [NumberField K] in
theorem iterate (ha : IsFrobenius l v a) (d : ℕ) :
    Action l (a^d) (Primes.norm v ^ d) := by
  induction d with
  | zero => intro x; rw [pow_zero,pow_zero,Primes.apply_one,pow_one]
  | succ d ih =>
    intro x
    rw [pow_succ',Primes.apply_mul,frob_red ha,ih x,← pow_mul,pow_succ]

omit [NumberField K] [NumberField B] in
theorem pull (Y : FieldView K B) (z : Frobenius B) :
    Action (Y.pullPrime z.w) (Y.emb z.φ) (Primes.norm z.v) := by
  intro x
  rw [← map_pow,Ideal.Quotient.eq]
  change Y.integers (applyInt (Y.emb z.φ) x - x ^ Primes.norm z.v) ∈ z.w
  rw [map_sub,Y.integral_compat,map_pow,← Ideal.Quotient.eq,map_pow,frob_red z.frob]

omit [NumberField K] in
theorem coincident (ha : Action l a q) (hb : Action l b q) : InertiaAt l (a * b⁻¹) := by
  rw [inert_eq]
  intro x
  rw [Primes.apply_mul,ha _,← hb _,← Primes.apply_mul,mul_inv_cancel,Primes.apply_one]

end BUFM.PositiveBG.RelativeFrobenius

end
end
