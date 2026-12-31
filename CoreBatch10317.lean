import CoreBatch10272
import CoreBatch00248
import CoreBatch00369
import CoreBatch00283
import CoreBatch00744
import CoreBatch00154
import CoreBatch00195
import CoreBatch00754
import CoreBatch10276
import Mathlib.FieldTheory.Normal.Closure
import CoreBatch00198


-- Positive.HalfNorm
section



/-! # The square root of the modulus in local reciprocity coordinates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Primes.Marking.Ambient.Projection Topology
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {F : Type u} [Field F] {K : Type u} [Field K] [NumberField K]
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

open Primes Reduction
namespace LocalWeil
variable {z : Frobenius K} (b : Primes.Pair z)

omit [NumberField K] in
theorem equal_on_weil {H : Type u} [Monoid H] {f g : group z →* H}
    (hi : ∀ x, f (incl z x) = g (incl z x)) (hf : f (frob z) = g (frob z)) :
    ∀ x, f x = g x := by
  have h : group z ≤ (f.eqLocus g).map (group z).subtype :=
    lifted_iff (fun x hx ↦ ⟨incl z ⟨x,hx⟩,hi _,rfl⟩) ⟨frob z,hf,rfl⟩
  intro x
  obtain ⟨y,hy,he⟩ := h x.prop
  exact (Subtype.ext he : y = x) ▸ (show f y = g y from hy)

def half (d : P.Valuation) (w : Fˣ) : P.Fˣ →* Fˣ where
  toFun x := w ^ d.order x
  map_one' := by rw [d.toDiscrete.one,zpow_zero]
  map_mul' x y := by rw [d.mul,zpow_add]

theorem power (d : P.Valuation) (w : Fˣ) (n : ℕ) (t : P.Fˣ) :
    d.unramified (pow_ne_zero n w.ne_zero) t = (half d w t ^ n).val := by
  change (w.val^n) ^ d.order t = ((w ^ d.order t)^n).val
  rw [Units.val_pow_eq_pow_val,Units.val_zpow_eq_zpow_val,← zpow_natCast,
    ← zpow_natCast,← zpow_mul,← zpow_mul,mul_comm]

end LocalWeil

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.CyclotomyOnWeil
section



/-! # The cyclotomic character on the full local Weil subgroup away from p -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Primes.Marking.Ambient.Projection Topology
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {F : Type u} [Field F] {K : Type u} [Field K] [NumberField K]
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

open Primes Reduction
namespace LocalWeil
variable {z : Frobenius K} (b : Primes.Pair z)

open AtCoefficient
variable {p : ℕ} [Fact p.Prime] {O : Curves.Valuation.{u} p} [Algebra O.D F]
    {A : ReciprocitySystem.{u}} (D : ArtinMap A z)

theorem cyclotomic (κ : ℤ_[p] →+* O.D) (hv : Primes.below z.v ≠ p)
    {w : Fˣ} (hw : w.val^2 = (Primes.norm z.v : F)) (x : group z) :
    Tate.pass F (Tate.cyc K κ) x.val =
      ((half (panelVal z.v) w (D.toUnits x))^2)⁻¹ := by
  let c := Tate.pass F (Tate.cyc K κ)
  let t := (half (panelVal z.v) w).comp D.toUnits
  change c.comp (group z).subtype x = ((t^2)⁻¹) x
  apply equal_on_weil _ _ x
  · intro y
    have h : epsilon K p y.val = 1 := inertia_law z.frob.1 (below_ne.mp hv) y.prop
    have hc : c y.val = 1 := by
      unfold c Tate.pass Tate.cyc
      rw [MonoidHom.comp_apply,MonoidHom.comp_apply,h,map_one,map_one]
    change c y.val = ((w ^ (panelVal z.v).order (D.toUnits (incl z y)))^2)⁻¹
    rw [hc,D.restriction,Panel.Place.Valuation.zero_units,zpow_zero,one_pow,inv_one]
  · have hc : c z.φ⁻¹ = (w^2)⁻¹ := Tate.cyclotomic_frob z hv hw
    rw [map_inv,_root_.inv_inj] at hc
    change c z.φ = ((w ^ (panelVal z.v).order (D.toUnits (frob z)))^2)⁻¹
    rw [hc,D.valuation,zpow_neg,zpow_one,inv_pow,inv_inv]

end LocalWeil

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.PeriodsOfPrincipalSeries
section




/-! # Semisimple compatibility for each inducing character at p -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1200000


open PositiveBG.PlaceRing Periods Periods.LocalComparison Isobaric Patch.Monodromy.Expansion
namespace Frame
variable {K : Place.{u}} {F G H I ι W : Type u}
    [Field F] [Group G] [Group H] [Group I] [Fintype ι] [LinearOrder ι]
    [TopologicalSpace G] [TopologicalSpace F] [TopologicalSpace K.F] [IsTopologicalRing K.F]
    [AddCommGroup W] [Module F W]
    {q : ℕ} {ν : Jacquet.Slope F q} {ε₀ : I → F} {u : I →* H}
    {δ : I →* K.Fˣ} {w₀ : Fˣ} {σ : G →* G} {ε : G →* Fˣ} {C : Ranks ι}
    {B : C.Choices σ ε} {π : H →* G} {r : GL ι K.F →* Module.End F W}
    (D : Frame K ι (Fintype.card ι)) (d : K.Valuation)
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 250000

def CuspidalPeriods (w : Fˣ) (r : GL ι K.F →* Module.End F W) (B : C.Choices σ ε)
    (π : H →* G) (u : I →* H) (δ : I →* K.Fˣ) (ε₀ : I → F) (ν : Jacquet.Slope F q) : Prop :=
  ∀ ψ, D.PrincipalEmbedding d w.ne_zero r ψ →
    ∃ (S : Type u) (_ : Fintype S) (_ : Nonempty S) (T : Theory H I S F)
      (Y : C.InfinityType S) (x : ∀ i, Fin (C.a i) → K.Fˣ →* F)
      (η : C.A → K.Fˣ → Fˣ) (τ : Equiv.Perm ι),
        (∀ i t, ψ i t = terms C (fun j l ↦ ⇑(x j l)) (LocalWeil.half d w) t (τ i)) ∧
        Inputs T Y B π x η K.uniformizer δ w ∧ T.comparison u ε₀ ν

variable {D d}
theorem CuspidalPeriods.apply [Nonempty ι]
    (h : D.CuspidalPeriods d w₀ r B π u δ ε₀ ν)
    (hδ : ∀ t, d.order (δ t) = 0)
    (ψ : ι → K.Fˣ →* F) (hp : D.PrincipalEmbedding d w₀.ne_zero r ψ) :
    SmoothPrincipal.FromWeil (D.supportOf w₀.val δ ψ)
      ((C.packet B 1 1).comp π) u ε₀ ν := by
  obtain ⟨S,_,_,T,Y,x,η,τ,hp',hi,hT⟩ := h ψ hp
  have hv : LocalWeil.half d w₀ K.uniformizer = w₀ := by
    change w₀ ^ d.order _ = w₀
    rw [d.uniformizer,zpow_one]
  have hu (t : I) : LocalWeil.half d w₀ (δ t) = 1 := by
    change w₀ ^ d.order _ = 1
    rw [hδ,zpow_zero]
  exact hi.periods hT D.e.toEquiv (ψ:=ψ) _ hv hu τ hp'

end Frame

end BUFM.Control.Panel

end
end


-- Positive.FiniteTestsForLocalArtin
section


/-! # The valuation and all integral coordinates are detected in finite quotients -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

def orderMod (v : Place K) (n : ℕ) :
    (panel v).Fˣ →* ULift.{u} (Multiplicative (ZMod n)) where
  toFun x := ⟨Multiplicative.ofAdd ((panelVal v).order x : ZMod n)⟩
  map_one' := by rw [(panelVal v).toDiscrete.one,Int.cast_zero]; rfl
  map_mul' x y := by rw [(panelVal v).mul,Int.cast_add,ofAdd_add]; rfl

theorem order_smooth (v : Place K) (n : ℕ) :
    IsLocallyConstant ((orderMod v n).comp (toField v)) := by
  have he : ⇑((orderMod v n).comp (toField v)) = Function.const _ 1 := by
    funext x
    change ULift.up (Multiplicative.ofAdd ((panelVal v).order (toField v x) : ZMod n)) = _
    rw [order_units,Int.cast_zero]
    rfl
  rw [he]
  exact IsLocallyConstant.const _

def unitMod (v : Place K) (n : ℕ) : (O v)ˣ →* (Jet v.val n)ˣ :=
  Units.map (eval v.val n).toMonoidHom

omit [NumberField K] in
theorem unit_smooth (v : Place K) (n : ℕ) : IsLocallyConstant (unitMod v n) := by
  have he : IsLocallyConstant (fun x : (O v)ˣ ↦ eval v.val n x.val) :=
    eval_lc.comp_continuous Units.continuous_val
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  exact ((IsLocallyConstant.iff_eventually_eq _).mp he x).mono (fun _ h ↦ Units.ext h)

namespace Symbol
variable (A : Symbol v w)

theorem order_zero {x : (panel v).Fˣ} (hx : A.recMap x = 1) : (panelVal v).order x = 0 := by
  let m := (panelVal v).order x
  let n := m.natAbs + 1
  haveI : NeZero n := ⟨Nat.succ_ne_zero _⟩
  have he := A.finite_tests hx (orderMod v n) (order_smooth v n)
  have h : (m : ZMod n) = 0 := congrArg (fun z ↦ Multiplicative.toAdd z.down) he
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((CharP.intCast_eq_zero_iff _ n m).mp h)
    (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)

theorem trivial_unit (x : (O v)ˣ) (hx : A.recMap (toField v x) = 1) : x = 1 := by
  have ha : (panelVal v).order (panel v).uniformizer⁻¹ = -1 := by
    rw [(panelVal v).inverse,(panelVal v).uniformizer]
  apply Units.ext
  apply PlaceRing.eq
  intro n
  haveI : Finite (Jet v.val n) := jets_finite v n
  obtain ⟨g,_,_,hg⟩ := A.extend_character ha _ (unit_smooth v n)
  have h : unitMod v n x = unitMod v n 1 := by rw [← hg x,hx,map_one,map_one]
  exact congrArg Units.val h

theorem injective : Function.Injective A.recMap := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  obtain ⟨u,rfl⟩ := unit_exists _ (A.order_zero (MonoidHom.mem_ker.mp hx))
  rw [A.trivial_unit u (MonoidHom.mem_ker.mp hx),map_one]
  exact Subgroup.one_mem _

end Symbol

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.InverseArtinOnInertia
section



/-! # The inverse on inertia is a quotient and controls every finite abelian character -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

universe a b c

def through {X : Type a} {Y : Type b} {Z : Type c} [Group X] [Group Y] [Group Z]
    (f : X →* Z) (hi : Function.Injective f) (g : Y →* Z)
    (h : g.range ≤ f.range) : Y →* X :=
  (MonoidHom.ofInjective hi).symm.toMonoidHom.comp
    (g.codRestrict f.range (fun y ↦ h ⟨y,rfl⟩))

theorem through_eq {X : Type a} {Y : Type b} {Z : Type c} [Group X] [Group Y] [Group Z]
    {f : X →* Z} {hi : Function.Injective f} {g : Y →* Z}
    {h : g.range ≤ f.range} (y : Y) : f (through f hi g h y) = g y :=
  congrArg Subtype.val ((MonoidHom.ofInjective hi).apply_symm_apply
    (g.codRestrict f.range (fun y ↦ h ⟨y,rfl⟩) y))

namespace Symbol
variable (A : Symbol v w)

def δ : inertia w →* (O v)ˣ :=
  through (A.recMap.comp (toField v)) (A.injective.comp (faithful v)) (onInertia w) A.units.ge

theorem value (x : inertia w) : A.recMap (toField v (A.δ x)) = onInertia w x :=
  through_eq (f:=A.recMap.comp (toField v)) (g:=onInertia w)
    (hi:=A.injective.comp (faithful v)) (h:=A.units.ge) x

theorem surj : Function.Surjective A.δ := by
  intro y
  obtain ⟨x,hx⟩ := A.units.le (show A.recMap (toField v y) ∈
    (A.recMap.comp (toField v)).range from ⟨y,rfl⟩)
  exact ⟨x,faithful v (A.injective ((A.value x).trans hx))⟩

theorem continuous_δ : Continuous A.δ := by
  haveI := separated w
  haveI := units_compact (O v)
  have hi : Function.Injective (A.recMap.comp (toField v)) := A.injective.comp (faithful v)
  apply (A.continuous.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
  rw [show (A.recMap.comp (toField v)) ∘ A.δ = onInertia w from funext A.value]
  have h : Continuous (proj w) := QuotientGroup.continuous_mk
  exact h.comp (continuous_subtype_val.subtype_mk _)

theorem quotient : IsQuotientMap A.δ := by
  haveI := compact_inertia w
  exact A.continuous_δ.isClosedMap.isQuotientMap A.continuous_δ A.surj

omit [Finite G] in
theorem kernel (f : decomp w →* G) (hf : IsLocallyConstant f) :
    A.δ.ker ≤ (f.comp (AtCoefficient.incl w)).ker := by
  intro x hx
  have h : onInertia w x = 1 := by
    rw [← A.value,MonoidHom.mem_ker.mp hx,map_one,map_one]
  have he : AtCoefficient.incl w x ∈ (commutator (decomp w)).topologicalClosure :=
    (QuotientGroup.eq_one_iff _).mp h
  exact Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker f)
    (hf.isClosed_fiber 1) he

end Symbol

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.UnitCharacterAtFrobenius
section


/-! # Normalization at any Frobenius lift of a finite unit character -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

namespace Symbol
variable (A : Symbol v w)

theorem preimage (g : decomp w) (h : IsFrobenius w v g.val) :
    ∃ a : (panel v).Fˣ, (panelVal v).order a = -1 ∧ A.recMap a = proj w g := by
  obtain ⟨u,hu⟩ := A.units.ge (A.uniformizer g h)
  refine ⟨(panel v).uniformizer⁻¹ * toField v u,?_,?_⟩
  · rw [(panelVal v).mul,(panelVal v).inverse,(panelVal v).uniformizer,order_units,add_zero]
  change A.recMap (toField v u) = _ at hu
  rw [map_mul,map_inv,hu,inv_mul_cancel_left]

theorem preimage_lift {φ s : GK K} (hφ : IsFrobenius w v φ) (hs : InertiaAt w (s * φ⁻¹)) :
    ∃ a : (panel v).Fˣ, (panelVal v).order a = -1 ∧
      ∀ x : decomp w, x.val = s → A.recMap a = proj w x := by
  let g : decomp w := ⟨φ,frob_decomp hφ⟩
  let i : inertia w := ⟨s * φ⁻¹,hs⟩
  obtain ⟨a,ha,he⟩ := A.preimage g hφ
  refine ⟨toField v (A.δ i)*a,by rw [(panelVal v).mul,order_units,ha,zero_add],?_⟩
  intro x hx
  have h : AtCoefficient.incl w i * g = x := Subtype.ext ((inv_mul_cancel_right s φ).trans hx.symm)
  rw [map_mul,he,A.value,← h,map_mul]
  rfl

theorem normalized (f : (O v)ˣ →* G) (hf : IsLocallyConstant f)
    (φ : GK K) (hφ : IsFrobenius w v φ) (s : GK K) (hs : InertiaAt w (s * φ⁻¹)) :
    ∃ g : decomp w →* G, IsLocallyConstant g ∧
      (∀ x : decomp w, x.val = s → g x = 1) ∧ g.comp (AtCoefficient.incl w) = f.comp A.δ := by
  obtain ⟨a,ha,he⟩ := A.preimage_lift hφ hs
  obtain ⟨g,hg,h₀,hu⟩ := A.extend_character ha f hf
  refine ⟨g.comp (proj w),hg.comp_continuous (show Continuous (proj w) from
    QuotientGroup.continuous_mk),?_,?_⟩
  · intro x hx
    rw [MonoidHom.comp_apply,← he x hx,h₀]
  ext i
  change g (onInertia w i) = f (A.δ i)
  rw [← A.value,hu]

def inverse : Artin v w := ⟨A.δ,A.quotient,A.kernel,A.normalized⟩

end Symbol

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.DirectSymbolOnWeilGroup
section


/-! # Recovering the map on the Weil group from the direct symbol -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil

def fromWeil (z : Frobenius K) : group z →* ab z.w :=
  (proj z.w).comp (Subgroup.inclusion (inside z))

variable (z : Frobenius K) (A : Symbol z.v z.w)

theorem weil_range : (fromWeil z).range ≤ A.recMap.range := by
  let H := A.recMap.range.comap (proj z.w)
  have he : group z ≤ H.map (decomp z.w).subtype := by
    apply sup_le
    · intro i hi
      let t : inertia z.w := ⟨i,hi⟩
      exact ⟨AtCoefficient.incl _ t,⟨_,A.value t⟩,rfl⟩
    apply Subgroup.zpowers_le.mpr
    let g : decomp z.w := ⟨z.φ,frob_decomp z.frob⟩
    obtain ⟨a,_,ha⟩ := A.preimage g z.frob
    exact ⟨g,⟨a,ha⟩,rfl⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨g,hg,hg'⟩ := he x.prop
  have e : g = Subgroup.inclusion (inside z) x := Subtype.ext hg'
  rw [e] at hg
  exact hg

def weilInverse : group z →* (panel z.v).Fˣ :=
  through A.recMap A.injective (fromWeil z) (weil_range z A)

theorem weil_value (x : group z) : A.recMap (weilInverse z A x) = fromWeil z x :=
  through_eq (f:=A.recMap) (hi:=A.injective) (g:=fromWeil z) (h:=weil_range z A) x

theorem weil_frobenius : (panelVal z.v).order (weilInverse z A (frob z)) = -1 := by
  obtain ⟨a,ha,he⟩ := A.preimage (Subgroup.inclusion (inside z) (frob z)) z.frob
  rw [A.injective ((weil_value z A (frob z)).trans he.symm),ha]

theorem weil_inertia (i : inertia z.w) : weilInverse z A (LocalWeil.incl z i) = toField z.v (A.δ i) := by
  apply A.injective
  rw [weil_value,A.value]
  rfl

structure Family.{a} where
  atPlace : ∀ {K : Type a} [Field K] [NumberField K] (v : Place K) (w : RootIdeal K),
    Above w v → Symbol v w

namespace Family
variable (P : Family.{u})

def inertiaSystem : ReciprocitySystem.{u} :=
  ⟨fun _ _ _ v w h ↦ (P.atPlace v w h).inverse⟩

def weilSystem : LocalWeil.Reciprocity P.inertiaSystem where
  atFrob z :=
    let A := P.atPlace z.v z.w z.frob.1
    ⟨weilInverse z A,weil_frobenius z A,weil_inertia z A⟩

theorem formula (x : group z) :
    (P.atPlace z.v z.w z.frob.1).recMap ((P.weilSystem.atFrob z).toUnits x) = fromWeil z x :=
  weil_value z _ x

end Family

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.OpenUnitConditionsInsideTheMultiplicativeLocalField
section




/-! # The image of a unit condition is open in the multiplicative group of the field -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil



theorem openUnits (v : Place K) :
    letI := (placeTopology v).top
    IsOpenEmbedding (toField v) := by
  letI := (placeTopology v).top
  have h : Continuous (toField v) := by
    apply Units.continuous_iff.mpr
    exact ⟨(into_continuous v).comp Units.continuous_val,
      (into_continuous v).comp Units.continuous_coe_inv⟩
  haveI := units_compact (O v)
  refine ⟨(h.isClosedEmbedding (faithful v)).isEmbedding,?_⟩
  have he : Set.range (toField v) = {u : (panel v).Fˣ | (panelVal v).order u = 0} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact order_units y
    · exact unit_exists x
  rw [he]
  exact (placeTopology v).unit_open (panelVal v)

def atUnits (v : Place K) (U : OpenSubgroup (O v)ˣ) :
    letI := (placeTopology v).top
    OpenSubgroup (panel v).Fˣ :=
  letI := (placeTopology v).top
  ⟨U.toSubgroup.map (toField v), (openUnits v).isOpenMap _ U.isOpen⟩

end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.AllRepresentativesOfTheArtinClassOfALocalUnit
section




/-! # The full inverse image of the Artin class of a unit in the decomposition group -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil



theorem kernel_inertia (hw : Above w v) :
    (proj w).ker ≤ (inertia w).subgroupOf (decomp w) := by
  have h : commutator (decomp w) ≤ (inertia w).subgroupOf (decomp w) := by
    rw [commutator,Subgroup.commutator_le]
    intro g _ t _
    have e := IntegralLevels.residue_abelian v w hw g⁻¹ t⁻¹
    rw [_root_.mul_inv_rev,inv_inv,inv_inv,← mul_assoc] at e
    exact e
  intro x hx
  apply (commutator (decomp w)).topologicalClosure_minimal h
    ((closed_inertia w).preimage continuous_subtype_val)
  exact (QuotientGroup.eq_one_iff x).mp (MonoidHom.mem_ker.mp hx)

namespace Symbol

theorem allRepresentatives (A : Symbol v w) (hw : Above w v) (x : (O v)ˣ)
    (g : decomp w) :
    proj w g = A.recMap (toField v x) ↔
      ∃ i : inertia w, A.δ i = x ∧ AtCoefficient.incl w i = g := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := A.surj x
    have h₁ : proj w (AtCoefficient.incl w i) = proj w g := by
      rw [h,← hi]
      exact (A.value i).symm
    have hg : g * (AtCoefficient.incl w i)⁻¹ ∈ (proj w).ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,h₁,mul_inv_cancel]
    have hu : g ∈ (inertia w).subgroupOf (decomp w) := by
      have hb : AtCoefficient.incl w i ∈ (inertia w).subgroupOf (decomp w) := i.property
      simpa using Subgroup.mul_mem _ (kernel_inertia hw hg) hb
    refine ⟨⟨g.val,hu⟩,?_,rfl⟩
    apply faithful v
    apply A.injective
    rw [A.value]
    exact h
  · rintro ⟨i,rfl,rfl⟩
    exact (A.value i).symm

end Symbol
end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.FactorizationOfTheLocalCharactersThroughTheDirectSymbol
section


/-! # Characters on an open group of units descend to the topological abelianization -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000

namespace DirectArtin
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {G : Type u} [CommGroup G] [Finite G]
open LocalWeil



namespace Symbol
variable {E : Type u} [Field E]

theorem factorCharacter (A : Symbol v w) (hw : Above w v) (χ : decomp w →* Eˣ)
    (U : OpenSubgroup (O v)ˣ) (b : (panel v).Fˣ → E) (h₁ : b 1 = 1)
    (h : ∀ x ∈ U, ∀ i : inertia w, A.δ i = x →
      (χ (AtCoefficient.incl w i)).val = b (toField v x)) :
    ∃ ψ : ab w →* Eˣ, (∀ g, ψ (proj w g) = χ g) ∧
      ∀ x ∈ atUnits v U, (ψ (A.recMap x)).val = b x := by
  have hk : (commutator (decomp w)).topologicalClosure ≤ χ.ker := by
    intro g hg
    have hg' : proj w g = A.recMap (toField v 1) := by
      rw [map_one,map_one]
      exact (QuotientGroup.eq_one_iff _).mpr hg
    obtain ⟨i,hi,rfl⟩ := (A.allRepresentatives hw 1 g).mp hg'
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    rw [h 1 U.one_mem i hi,map_one,h₁,Units.val_one]
  let ψ : ab w →* Eˣ := QuotientGroup.lift _ χ hk
  have hp : ∀ g, ψ (proj w g) = χ g := fun g ↦ rfl
  refine ⟨ψ,hp,?_⟩
  rintro x ⟨y,hy,rfl⟩
  obtain ⟨i,hi⟩ := A.surj y
  have hh := (A.allRepresentatives hw y (AtCoefficient.incl w i)).mpr ⟨i,hi,rfl⟩
  rw [← hh,hp,h y hy i hi]

end Symbol
end DirectArtin
end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.ClosureAtAPlace
section



/-! # An algebraic closure of the completion at a finite place -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

structure LocalClosure (v : Place K) where
  F : Type u
  [field : NontriviallyNormedField F]
  [complete : CompleteSpace F]
  [base : Algebra K F]
  [zero : CharZero F]
  dense : DenseRange (algebraMap K F)
  place : Induces (algebraMap K F) v
  C : Type u
  [normed : NormedField C]
  [localBase : NormedAlgebra F C]
  [cl : IsAlgClosure F C]
  [global : Algebra K C]
  [tower : IsScalarTower K F C]

attribute [instance] LocalClosure.field LocalClosure.complete LocalClosure.base
  LocalClosure.zero LocalClosure.normed LocalClosure.localBase LocalClosure.cl
  LocalClosure.global LocalClosure.tower

namespace LocalClosure
variable {v : Place K} (D : LocalClosure v)

omit [NumberField K]

theorem place_on_closure : Induces (algebraMap K D.C) v := by
  have eq (x : K) : ‖algebraMap K D.C x‖ = ‖algebraMap K D.F x‖ := by
    rw [IsScalarTower.algebraMap_apply K D.F D.C,norm_algebraMap']
  constructor
  · intro a
    rw [eq]
    exact D.place.bounded a
  intro a
  rw [eq]
  exact D.place.reduction a

theorem invariant (σ : D.C ≃ₐ[D.F] D.C) (x : D.C) :
    ‖σ x‖ = ‖x‖ := by
  haveI := IsAlgClosure.isAlgebraic (R:=D.F) (K:=D.C)
  exact SinglePlace.Hodge.Norms.algebraic (F:=D.F) σ.toRingEquiv.toRingHom
    (RingHom.id D.C) (fun t ↦ (congrArg Norm.norm (σ.commutes t)).trans (norm_algebraMap' D.C t))
    (norm_algebraMap' D.C) x

end LocalClosure

end BUFM.PositiveBG.Specialization

end
end


-- Positive.FiniteFieldOfLocalDefinition
section



/-! # Descent of an affine point to a finite Galois extension of the completion -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

namespace LocalClosure
variable {v : Place K} (D : LocalClosure v)
omit [NumberField K]

open IntermediateField

theorem field_of_definition [Algebra.FiniteType K A] (P : A →ₐ[K] D.C) :
    ∃ E : IntermediateField D.F D.C, Module.Finite D.F E ∧ IsGalois D.F E ∧
      ∀ a, P a ∈ E := by
  classical
  haveI := IsAlgClosure.isAlgebraic (R:=D.F) (K:=D.C)
  haveI := IsAlgClosure.isAlgClosed (R:=D.F) (K:=D.C)
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R:=K) (A:=A)
  let t := s.image P
  let B := IntermediateField.adjoin D.F (t : Set D.C)
  haveI : FiniteDimensional D.F B :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let E := normalClosure D.F B D.C
  haveI : FiniteDimensional D.F E := by unfold E; infer_instance
  haveI : IsGalois D.F E := by unfold E; infer_instance
  refine ⟨E,inferInstance,inferInstance,?_⟩
  let U := (B.toSubalgebra.restrictScalars K).comap P
  have hU : ⊤ ≤ U := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro a ha
    exact IntermediateField.subset_adjoin D.F (t : Set D.C)
      (show P a ∈ t from Finset.mem_image_of_mem P ha)
  intro a
  exact le_normalClosure B (show P a ∈ B from hU (Algebra.mem_top : a ∈ (⊤ : Subalgebra K A)))

end LocalClosure

end BUFM.PositiveBG.Specialization

end
end


-- Positive.InvariantLocalOpen
section


/-! # Open conditions on affine points over finite Galois extensions -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

namespace LocalClosure
variable {v : Place K} (D : LocalClosure v)
omit [NumberField K]

/-- The open set is specified in evaluation coordinates and restricted
to the affine points. Only a nonempty intersection with the latter is required. -/
structure Condition (A : Type u) [CommRing A] [Algebra K A] where
  E : IntermediateField D.F D.C
  finite : Module.Finite D.F E
  galois : IsGalois D.F E
  Ω : Set (A → E)
  isOpen : IsOpen Ω
  stable : ∀ (σ : E ≃ₐ[D.F] E) (P : A → E), P ∈ Ω → (fun a ↦ σ (P a)) ∈ Ω
  point : ∃ P : A →ₐ[K] E, (fun a ↦ P a) ∈ Ω

theorem finite_invariant (E : IntermediateField D.F D.C) (σ : E ≃ₐ[D.F] E) (x : E) :
    ‖σ x‖ = ‖x‖ := by
  exact SinglePlace.Hodge.Norms.algebraic (F:=D.F) σ.toRingEquiv.toRingHom
    (RingHom.id E) (fun t ↦ (congrArg Norm.norm (σ.commutes t)).trans (norm_algebraMap' E t))
    (norm_algebraMap' E) x

theorem finite_lift [Algebra.FiniteType K A] (P : A →ₐ[K] D.C) :
    ∃ (E : IntermediateField D.F D.C) (_ : Module.Finite D.F E) (_ : IsGalois D.F E)
      (Q : A →ₐ[K] E), ∀ a, (Q a).val = P a := by
  obtain ⟨E,hE,hg,h⟩ := D.field_of_definition P
  refine ⟨E,hE,hg,?_,?_⟩
  · exact P.codRestrict (E.toSubalgebra.restrictScalars K) h
  intro a
  rfl

end LocalClosure

end BUFM.PositiveBG.Specialization

end
end


-- Positive.LocalRatioOpen
section


/-! # Nonempty Galois invariant opens cut out by a local ratio -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

namespace LocalClosure
variable {v : Place K} (D : LocalClosure v)
omit [NumberField K]

theorem realize_ratio [Algebra.FiniteType K A] (a b : A) {q : ℕ}
    (hq : q.Prime) (hv : Primes.below v = q)
    (P : A →ₐ[K] AlgebraicClosure K) (hb : P b ≠ 0)
    (ha : P a = (q : AlgebraicClosure K) * P b) :
    ∃ U : D.Condition A, ∀ X ∈ U.Ω, ‖X a‖ < ‖X b‖ := by
  haveI := IsAlgClosure.isAlgClosed (R:=D.F) (K:=D.C)
  let i : AlgebraicClosure K →ₐ[K] D.C := IsAlgClosed.lift
  have hn : 0 < ‖i (P b)‖ := norm_pos_iff.mpr ((map_ne_zero_iff _ i.injective).mpr hb)
  have ht : ‖i (P a)‖ < ‖i (P b)‖ := by
    rw [ha,map_mul,map_natCast,norm_mul]
    exact mul_lt_of_lt_one_left hn (D.place_on_closure.at_prime hq hv)
  obtain ⟨E,hE,hg,Q,hQ⟩ := D.finite_lift (i.comp P)
  let Ω : Set (A → E) := {X | ‖X a‖ < ‖X b‖}
  have hop : IsOpen Ω := isOpen_lt (continuous_apply a).norm (continuous_apply b).norm
  have hs (σ : E ≃ₐ[D.F] E) (X : A → E) (hx : X ∈ Ω) : (fun c ↦ σ (X c)) ∈ Ω := by
    change ‖σ (X a)‖ < ‖σ (X b)‖
    rwa [D.finite_invariant E σ,D.finite_invariant E σ]
  have hq' : (fun c ↦ Q c) ∈ Ω := by
    change ‖(Q a).val‖ < ‖(Q b).val‖
    rw [hQ,hQ]
    exact ht
  exact ⟨⟨E,hE,hg,Ω,hop,hs,Q,hq'⟩,fun _ h ↦ h⟩

end LocalClosure

end BUFM.PositiveBG.Specialization

end
end


-- Positive.AffineMoretBailly
section



/-! # Totally real approximation with avoidance for invariant open subsets -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance
open scoped TensorProduct

/-- BLGGT, Annals 179 (2014), Proposition 3.1.1 with K₀ = K, in affine
coordinates. At real places take the whole real locus. At finite places
specify a finite Galois extension of the completion and a nonempty
invariant open. We retain only the induced local embeddings of L. -/
def MoretBailly.{a} : Prop :=
  ∀ (K : Type a) [Field K] [NumberField K], RealBase K →
  ∃ D : ∀ v : Place K, LocalClosure v,
  ∀ (A : Type a) [CommRing A] [Algebra K A], Algebra.Smooth K A →
    IsDomain (A ⊗[K] AlgebraicClosure K) → RealPoints K A →
  ∀ (S : Set (Place K)), S.Finite →
  ∀ (U : ∀ v : S, (D v.val).Condition A),
  ∀ B : AlgebraicField K, FiniteDimensional K B → IsGalois K B →
    ∃ (L : Type a) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : IsGalois K L) (W : FieldView K L) (P : A →ₐ[K] L),
      RealBase L ∧ W.subfield.fieldRange ⊓ B = ⊥ ∧
      ∀ w : Place L, ∀ hw : Reduction.below K w ∈ S,
        let V := U ⟨Reduction.below K w, hw⟩
        ∃ i : L →ₐ[K] V.E, Induces i.toRingHom w ∧ (fun a ↦ i (P a)) ∈ V.Ω

end BUFM.PositiveBG.Specialization

end
end


-- Positive.SpecializationFromOpens
section


/-! # Specialization at all primes over a chosen finite rational set -/
noncomputable section
namespace BUFM.PositiveBG.Specialization
open Primes Reduction NumberField
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 320000

variable {K L A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [CommRing A] [Algebra K A]

open Completions Avoidance

theorem MoretBailly.approximation (M : MoretBailly.{u}) : Approximation.{u} := by
  intro K f n hK A r k hs hg hR S a b hp B hB hG
  obtain ⟨D,hD⟩ := M K hK
  let T := RationalSet.atField K (↑S)
  have ht : T.Finite := RationalSet.finite K S.finite_toSet
  have hu (v : T) : ∃ U : (D v.val).Condition A,
      ∀ X ∈ U.Ω, ‖X (a (Primes.below v.val))‖ < ‖X (b (Primes.below v.val))‖ := by
    obtain ⟨hq,P,hb,ha⟩ := hp (Primes.below v.val) v.prop
    exact (D v.val).realize_ratio _ _ hq rfl P hb ha
  choose U hU using hu
  obtain ⟨L,f',n',k',g,W,P,hL,hw,h⟩ := hD A hs hg hR T ht U B hB hG
  refine ⟨L,f',n',k',g,W,P,hL,hw,?_⟩
  intro q hq w he
  have he' : Primes.below (Reduction.below K w) = q := (RationalSet.same K w).trans he
  have ht' : Reduction.below K w ∈ T := show Primes.below _ ∈ S from he'.symm ▸ hq
  obtain ⟨i,hi,hp'⟩ := h w ht'
  have hsmall := hi.small (hU ⟨Reduction.below K w,ht'⟩ _ hp')
  simpa only [he'] using hsmall

end BUFM.PositiveBG.Specialization

end
end
