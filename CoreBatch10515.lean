import CoreBatch10215
import Mathlib.Algebra.Equiv.TransferInstance
import CoreBatch00248
import CoreBatch00257
import CoreBatch00315
import CoreBatch00287
import CoreBatch10498
import BUFM.MatrixAction
import BUFM.PolynomialTwist
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import CoreBatch10275
import CoreBatch10283
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Unramified.Finite
import CoreBatch10236
import CoreBatch00107
import BUFM.TowerRoute
import CoreBatch10249


-- AnyLowerValues
section


/-! # Lower triangular depth at levels with stabilizers

Pullback acts directly on the localized ordinary functions downstairs.
Only the deeper set of cosets needs a free action.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 370000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Γ X Y A I : Type u} [CommRing O] [CommGroup Γ]
    [Finite Γ] [MulAction Γ Y]
    {R : Representatives A I} {T : Site R O Γ Y}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]
    {P : Level A X} {H : RawHecke I O (X → O)} {v : Y → X}

namespace Shallow
variable (L : GoodLabels I O) (a : Formulas R P H) (b : P.Compatible T.P v)

abbrev functions (H : RawHecke I O (X → O)) (L : GoodLabels I O) :=
  LinearMap.range (H.projector L)

omit [Finite Γ] in
include a b in
theorem selected (x : functions H L) :
    T.H.projector L (pull O v x.val) = pull O v x.val := by
  rw [← (a.intertwine T.reads b).projector (H.selected L) (T.H.selected L) x.val,
    (H.idempotent L).fixed x]

def lift (a : Formulas R P H) (b : P.Compatible T.P v) :
    functions H L →ₗ[O] T.M L where
  toFun x := T.pack L _ (selected L a b x)
  map_add' x y := by
    apply T.values_injective L
    rw [Site.values_pack,map_add,Site.values_pack,Site.values_pack]
    exact map_add (pull O v) x.val y.val
  map_smul' r x := by
    apply T.values_injective L
    rw [Site.values_pack,RingHom.id_apply,map_smul,Site.values_pack]
    exact map_smul (pull O v) r x.val

theorem values_lift (x : functions H L) :
    T.values L (lift L a b x) = pull O v x.val := T.values_pack L _ (selected L a b x)

theorem lift_bijective (h : Lowering R P T.P) : Function.Bijective (lift L a b) := by
  constructor
  · intro x y e
    have hp := congrArg (T.values L) e
    rw [values_lift,values_lift] at hp
    exact Subtype.ext (b.injective hp)
  intro z
  obtain ⟨g,hg,he⟩ := selected_lifts L h a T.reads v b _ (T.values_fixed L z)
  refine ⟨⟨g,g,hg⟩,T.values_injective L ?_⟩
  rw [values_lift]
  exact he

def pullback (a : Formulas R P H) (b : P.Compatible T.P v) (h : Lowering R P T.P) :
    functions H L ≃ₗ[O] T.M L :=
  LinearEquiv.ofBijective (lift L a b) (lift_bijective L a b h)

theorem values_pullback (h : Lowering R P T.P) (x : functions H L) :
    T.values L (pullback L a b h x) = pull O v x.val := values_lift L a b x

end Shallow
end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.Shallow.lift_bijective


end


-- AnyLowerModule
section



/-! # The actual diagonal group ring on shallow ordinary functions -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 370000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Γ X Y A I : Type u} [CommRing O] [CommGroup Γ]
    [Finite Γ] [MulAction Γ Y]
    {R : Representatives A I} {T : Site R O Γ Y}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]
    {P : Level A X} {H : RawHecke I O (X → O)} {v : Y → X}

namespace Shallow
variable (L : GoodLabels I O) (a : Formulas R P H) (b : P.Compatible T.P v)


variable (h : Lowering R P T.P)

abbrev action (a : Formulas R P H) (b : P.Compatible T.P v) (h : Lowering R P T.P) :
    Module (MonoidAlgebra O Γ) (functions H L) :=
  (pullback L a b h).toAddEquiv.module _

def identification (a : Formulas R P H) (b : P.Compatible T.P v) (h : Lowering R P T.P) :
    letI := action L a b h
    functions H L ≃ₗ[MonoidAlgebra O Γ] T.M L :=
  letI := action L a b h
  { toAddEquiv := (pullback L a b h).toAddEquiv
    map_smul' := fun t x ↦ (pullback L a b h).apply_symm_apply (t • pullback L a b h x) }

include a b h in
theorem scalar :
    letI := action L a b h
    IsScalarTower O (MonoidAlgebra O Γ) (functions H L) :=
  (pullback L a b h).isScalarTower _

variable [MulAction Γ X]

include a b h in
theorem acts (he : ∀ d : Γ, ∀ y, v (d • y) = d • v y) :
    letI := action L a b h
    ∀ (d : Γ) (x : functions H L), (of O Γ d • x).val = shift d x.val := by
  letI := action L a b h
  intro d x
  apply b.injective (O:=O)
  rw [← values_pullback L a b h]
  change T.values L (identification L a b h (of O Γ d • x)) = _
  rw [map_smul,T.values_shift]
  change shift d (T.values L (pullback L a b h x)) = _
  rw [values_pullback]
  exact (Site.pull_equivariant (O:=O) he d x.val).symm

omit [MulAction Γ X] in
include a b h in
theorem finite_free (hm : Module.Finite (MonoidAlgebra O Γ) (T.M L))
    (hf : Module.Free (MonoidAlgebra O Γ) (T.M L)) :
    letI := action L a b h
    Module.Finite (MonoidAlgebra O Γ) (functions H L) ∧
      Module.Free (MonoidAlgebra O Γ) (functions H L) := by
  letI := action L a b h
  let E := (identification L a b h).symm
  exact ⟨Module.Finite.of_surjective E.toLinearMap E.surjective,Module.Free.of_equiv E⟩

end Shallow
end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.Shallow.acts
#print axioms BUFM.Control.FixedDepth.Shallow.finite_free

end


-- AnyLowerGeometric
section


/-! # Ordinary functions at any shallower lower triangular depth -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8100000
set_option synthInstance.maxHeartbeats 370000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Γ X Y A I : Type u} [CommRing O] [CommGroup Γ]
    [Finite Γ] [MulAction Γ Y]
    {R : Representatives A I} {T : Site R O Γ Y}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]
    {P : Level A X} {H : RawHecke I O (X → O)} {v : Y → X}

namespace Shallow

variable [MulAction Γ X]

/- Each group action can be lifted separately. -/
omit [Finite Γ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] in
theorem equivariant (b : P.Compatible T.P v)
    (h : ∀ g : Γ, ∃ z : A → A, (∀ x, P.π (z x) = g • P.π x) ∧
      (∀ x, T.P.π (z x) = g • T.P.π x)) (g : Γ) (y : Y) :
    v (g • y) = g • v y := by
  obtain ⟨a,rfl⟩ := T.P.onto y
  obtain ⟨z,hx,hy⟩ := h g
  rw [← hy,b,b,hx]

open Adeles.CompactPoints
variable {C : Grid.{u}} [Fintype C.V] [MulAction C.GroupAt A] {W' : C.Shape}

theorem of_depths (L : GoodLabels I O)
    (reps : Lists (allFactors C.N) C.s R.positive)
    (d : Grid.Depths W' R P T.P)
    (h : ∀ g : Γ, ∃ z : A → A, (∀ x, P.π (z x) = g • P.π x) ∧
      (∀ x, T.P.π (z x) = g • T.P.π x))
    (hm : Module.Finite (MonoidAlgebra O Γ) (T.M L))
    (hf : Module.Free (MonoidAlgebra O Γ) (T.M L)) :
    ∃ (H : RawHecke I O (X → O)) (_ : Formulas R P H) (v : Y → X)
      (_ : P.Compatible T.P v) (_ : Module (MonoidAlgebra O Γ) (functions H L)),
      IsScalarTower O (MonoidAlgebra O Γ) (functions H L) ∧
      (∀ (g : Γ) (x : functions H L), (of O Γ g • x).val = shift g x.val) ∧
      Module.Finite (MonoidAlgebra O Γ) (functions H L) ∧
      Module.Free (MonoidAlgebra O Γ) (functions H L) ∧
      ∃ E : functions H L ≃ₗ[MonoidAlgebra O Γ] T.M L,
        ∀ x, T.values L (E x) = pull O v x.val := by
  obtain ⟨_,ends⟩ := d.ends
  have w := ends.path.lower reps
  obtain ⟨v,hv⟩ := w.compatible
  obtain ⟨H,a⟩ := T.reads.descend hv (ends.initial.effective reps)
  letI := action L a hv w
  obtain ⟨hm',hf'⟩ := finite_free L a hv w hm hf
  exact ⟨H,a,v,hv,action L a hv w,scalar L a hv w,acts L a hv w (equivariant hv h),
    hm',hf',identification L a hv w,values_pullback L a hv w⟩

end Shallow
end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.Shallow.of_depths


end


-- AnyPanelQuotient
section



/-! # Diagonal quotients with independent exponents at the auxiliary primes -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u
variable {J ι : Type u} {L : J → Place.{u}} {p u₀ n : ℕ} {a : J → ℕ}

abbrev VariableGroup (p : ℕ) {J : Type u} (a : J → ℕ) (ι : Type u) :=
  ∀ z : J × ι, Multiplicative (ZMod (p ^ a z.1))

def variableRetained (δ : ∀ k, (L k).Kˣ →* Multiplicative (ZMod (p ^ a k)))
    (ι : Type u) [LinearOrder ι] [Fintype ι] : iw L ι →* VariableGroup p a ι where
  toFun g t := δ t.1 (diagonalUnit L t.1 t.2 g)
  map_one' := by funext t; simp
  map_mul' g h := by funext t; simp

theorem variableRetained_onto (δ : ∀ k, (L k).Kˣ →* Multiplicative (ZMod (p ^ a k)))
    (ι : Type u) [LinearOrder ι] [Fintype ι] (ho : ∀ k, Function.Surjective (δ k)) :
    Function.Surjective (variableRetained (L:=L) (a:=a) δ ι) := by
  intro y
  choose r hr using (fun k i ↦ ho k (y (k,i)))
  let d := fun k i ↦ (L k).lift (r k i)
  let g : iw L ι := ⟨fun k ↦ (L k).torus (d k),
    (iw_entry _).mpr fun k ↦ (L k).torus_ok (d k)⟩
  refine ⟨g,?_⟩
  funext z
  obtain ⟨k,i⟩ := z
  change δ k (diagonalUnit L k i g) = y (k,i)
  rw [diagonal_read g k i (d k i) ((L k).torus_at (d k) i)]
  exact (congrArg (δ k) ((L k).lifted (r k i))).trans (hr k i)

theorem variableRetained_const {j : ℕ} (δ : ∀ k, (L k).Kˣ →* Component p j)
    (ι : Type u) [LinearOrder ι] [Fintype ι] :
    variableRetained (L:=L) (a:=fun _ ↦ 2*j) δ ι = retained δ ι := rfl

variable [Fact p.Prime]

theorem variable_kill {F : Type u} [Field F] [Finite F]
    (φ : Fˣ →* Multiplicative (ZMod (p^n)))
    (hq : p^(n+u₀) ∣ Nat.card F - 1) {x : Fˣ} (hx : x^(p^u₀) = 1) :
    φ x = 1 := by
  let ψ : Fˣ →* ULift.{u} (Multiplicative (ZMod (p^n))) :=
    MulEquiv.ulift.symm.toMonoidHom.comp φ
  have t (y : Fˣ) : ψ y ^ (p^n) = 1 := by
    apply MulEquiv.ulift.injective
    rw [map_pow,map_one]
    exact cycle_power _
  exact congrArg ULift.down (away_kill ψ t hq hx)

theorem variable_residue (L : J → Place.{u}) (a : J → ℕ)
    (hq : ∀ k, p^(a k+u₀) ∣ Nat.card (L k).K - 1) :
    ∃ δ : ∀ k, (L k).Kˣ →* Multiplicative (ZMod (p ^ a k)),
      (∀ k, Function.Surjective (δ k)) ∧
      (∀ k x, δ k x = 1 ↔ ∃ y, y ^ (p ^ a k) = x) ∧
      ∀ k x, x^(p^u₀) = 1 → δ k x = 1 := by
  have local_map (k : J) :
      ∃ f : (L k).Kˣ →* Multiplicative (ZMod (p ^ a k)),
        Function.Surjective f ∧ ∀ x, f x = 1 ↔ ∃ y, y ^ (p ^ a k) = x := by
    obtain ⟨t,ht⟩ := IsCyclic.exists_monoid_generator (α := (L k).Kˣ)
    have h : Primitive p t := by
      intro x
      obtain ⟨m,rfl⟩ := ht x
      exact ⟨m,1,by rw [one_pow,mul_one]⟩
    have hd : p ^ a k ∣ Nat.card (L k).Kˣ := by
      rw [Nat.card_units]
      exact (pow_dvd_pow p (Nat.le_add_right _ _)).trans (hq k)
    obtain ⟨f,⟨-,ho,hk⟩,-⟩ := h.normal hd
    exact ⟨f,ho,hk⟩
  choose δ ho hk using local_map
  exact ⟨δ,ho,hk,fun k _ hx ↦ variable_kill (δ k) (hq k) hx⟩

end BUFM.Control.Panel
end
#print axioms BUFM.Control.Panel.variable_residue
#print axioms BUFM.Control.Panel.variableRetained_onto

end


-- AnyPanelOpen
section



/-! # Openness of the kernel at the distinct auxiliary depths -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
namespace BUFM.PositiveBG.OrdinaryGroup
open Control Control.Adeles Common Panel Matrix
universe u
variable {ι J A : Type u} [Fintype ι] [LinearOrder ι]
  {L : J → Panel.Place.{u}} {T : CompactPoints A}
  [MulAction (Panel.ProductGroup L ι) A] {q : T.Part (Panel.ProductGroup L ι)}
  {p : ℕ} {a : J → ℕ}

theorem principal_variable (δ : ∀ k, (L k).Kˣ →* Multiplicative (ZMod (p ^ a k)))
    {u : iw L ι} (hu : ∀ k, Principal (L k) 1 (u.val k)) :
    variableRetained (L:=L) (a:=a) δ ι u = 1 := by
  funext t
  have he : residueMat L ι t.1 u = 1 := (hu _).trivial Nat.one_pos
  have hd : diagonalUnit L t.1 t.2 u = 1 := by
    apply Units.ext
    change (residueMat L ι t.1 u).val t.2 t.2 = 1
    rw [he,Units.val_one,Matrix.one_apply_eq]
  change δ t.1 (diagonalUnit L t.1 t.2 u) = 1
  rw [hd,map_one]

theorem PrincipalNeighborhoods.open_variable [Fintype J] (h : PrincipalNeighborhoods q)
    (δ : ∀ k, (L k).Kˣ →* Multiplicative (ZMod (p ^ a k))) :
    q.OpenAt (kernelGroup (variableRetained (L:=L) (a:=a) δ ι)) := by
  apply h.openAt (fun _ ↦ 1)
  intro g hg
  exact kernel_mem (χ:=variableRetained (L:=L) (a:=a) δ ι)
    ⟨g,principal_iw hg⟩ (principal_variable δ hg)

end BUFM.PositiveBG.OrdinaryGroup
end
#print axioms BUFM.PositiveBG.OrdinaryGroup.PrincipalNeighborhoods.open_variable

end


-- AnyPanelStabilizer
section



/-! # Both factors of the character on a compact arithmetic stabilizer

The local exponent at an auxiliary prime may be chosen independently.
The bound on the primary part of the stabilizer comes from the same
faithful integral representation used for the old and weight factors.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 560000
noncomputable section
namespace BUFM.Control
open MulAction IsLocalRing Adeles Panel Matrix
universe u
variable {A J ι Δ : Type u} [Fintype ι] [LinearOrder ι] [CommGroup Δ]
    {p u₀ : ℕ} {a : J → ℕ} {L : J → Panel.Place.{u}}

omit [Fintype ι] [LinearOrder ι] in
theorem Panel.variable_pgroup [Fintype J] : IsPGroup p (VariableGroup p a ι) := by
  intro y
  refine ⟨Finset.univ.sup a,?_⟩
  funext k
  rw [Pi.pow_apply]
  exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (cycle_power (y k))).trans
    (pow_dvd_pow p (Finset.le_sup (f:=a) (Finset.mem_univ k.1))))

variable [Fact p.Prime]

theorem Panel.variable_retained_kill
    (δ : ∀ k, (L k).Kˣ →* Multiplicative (ZMod (p ^ a k)))
    (hq : ∀ k, p^(a k+u₀) ∣ Nat.card (L k).K - 1) (g : iw L ι)
    (hg : g^(p^u₀) = 1) : variableRetained (L:=L) (a:=a) δ ι g = 1 := by
  funext k
  exact variable_kill (δ k.1) (hq k.1) (x:=diagonalUnit L k.1 k.2 g)
    (by rw [← map_pow,hg,map_one])

namespace Adeles.CompactPoints
variable {T : CompactPoints A} {U : Subgroup T.H} {χ : U →* Δ}

theorem DiagonalCoordinates.kill_primary (c : T.DiagonalCoordinates p u₀ ι χ)
    (hu : IsCompact (U : Set T.H)) (hp : IsPGroup p Δ)
    (g : U) (z : A) (hz : T.translate g.val z = z) : χ g = 1 := by
  haveI := finite_stabilizer (Γ:=T.Γ) hu (T.point.symm z)
  have hg : g ∈ stabilizer U (T.point.symm z) := by
    apply mem_stabilizer_iff.mpr
    apply T.point.injective
    exact hz.trans (T.point.apply_symm_apply z).symm
  cases c with
  | diagonal C hf _ he =>
    exact (C.stabilizer (T.point.symm z)).trivial (fine_of_depth hf) he hp ⟨g,hg⟩

theorem DiagonalCoordinates.kill_variable [MulAction (ProductGroup L ι) A]
    (c : T.DiagonalCoordinates p u₀ ι χ)
    (hu : IsCompact (U : Set T.H))
    (δ : ∀ k, (L k).Kˣ →* Multiplicative (ZMod (p ^ a k)))
    (hq : ∀ k, p^(a k+u₀) ∣ Nat.card (L k).K - 1) (q : T.Part (ProductGroup L ι))
    (g : U) (hg : q.proj g.val ∈ iw L ι)
    (z : A) (hz : T.translate g.val z = z) :
    variableRetained (L:=L) (a:=a) δ ι ⟨_,hg⟩ = 1 := by
  haveI := finite_stabilizer (Γ:=T.Γ) hu (T.point.symm z)
  have hs : g ∈ stabilizer U (T.point.symm z) := by
    apply mem_stabilizer_iff.mpr
    apply T.point.injective
    exact hz.trans (T.point.apply_symm_apply z).symm
  let x : stabilizer U (T.point.symm z) := ⟨g,hs⟩
  obtain ⟨e,m,hm,hx⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (orderOf_pos x).ne' p (Fact.out : p.Prime).ne_one
  have h : (x^m)^(p^u₀) = 1 := by
    cases c with
    | diagonal C _ _ he =>
      have hj := (C.stabilizer (T.point.symm z)).injective
      have ht := power_bound (p:=p) (x:=x^m) hj
        ⟨e,by rw [← pow_mul,mul_comm,← hx,pow_orderOf_eq_one]⟩
      exact orderOf_dvd_iff_pow_eq_one.mp
        ((orderOf_dvd_of_pow_eq_one ht).trans (pow_dvd_pow p he))
  let y : iw L ι := ⟨_,hg⟩
  have hy : (y^m)^(p^u₀) = 1 := by
    apply Subtype.ext
    have ht := congrArg (q.proj.comp (U.subtype.comp (stabilizer U (T.point.symm z)).subtype)) h
    rw [map_pow,map_pow,map_one] at ht
    exact ht
  have hk := variable_retained_kill δ hq _ hy
  rw [map_pow] at hk
  funext k
  apply orderOf_eq_one_iff.mp
  refine Nat.eq_one_of_dvd_coprimes
    ((Fact.out : p.Prime).coprime_pow_of_not_dvd (m:=a k.1) hm)
    (orderOf_dvd_of_pow_eq_one ?_) (orderOf_dvd_of_pow_eq_one (cycle_power _))
  exact congrFun hk k

end Adeles.CompactPoints
end BUFM.Control
end
#print axioms BUFM.Control.Adeles.CompactPoints.DiagonalCoordinates.kill_primary
#print axioms BUFM.Control.Adeles.CompactPoints.DiagonalCoordinates.kill_variable

end


-- AnyAuxArithmetic
section



/-! # From arithmetic coordinates to three regular actions with arbitrary auxiliary quotient -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 13200000
set_option synthInstance.maxHeartbeats 990000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Polar Control Spherical Matrix
universe u
variable {K : Type u} [Field K] [NumberField K] {ι : Type u}
    [Fintype ι] [LinearOrder ι] {T : Type u} {S : Set (Place K)}
    {L : Catalogue S T} {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime]
    {b₀ : ℕ} {X : Catalogue.FullSpace L p b₀ ι O} [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ}
open BUFM.Diagonal Adeles BUFM.PositiveBG BUFM.PositiveBG.OrdinaryGroup
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ θ k} {a b : ℕ} {r : LocalUnits X}
    {t s : X.t → ℕ}

open Catalogue.FullSpace CompactPoints Common Cover Iwahori.Alcove
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {j : ℕ}
variable [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A Y₀ I₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A I₀}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
variable (B : ThreeParts q c₀ o w₀ (Panel.hyperspecial W₁ ι) (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
variable {Δ : Type u} [CommGroup Δ] (δ : Panel.iw W₁ ι →* Δ)
    (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
variable {F : Type u} [Field F] [CharZero F] [Algebra O F] {W' : T₀.SmoothPieces F}
    (j₀ : ℂ ≃+* F) (hι : Function.Injective (algebraMap O F))
    (hw : ∀ i, T₀.AutomorphicPart (W'.space i))
    (hr : h.Range C v₀) (hf : ∀ g ∈ T₀.Γ, c₀.proj g v₀ = 1 → g = 1)
    (hd : Grid.Deeper w₀ (lower X ht))
    (hp : c₀.OpenAt (allFactors (lower X ht).K))
    (htop : c₀.OpenAt (allFactors (h.level ht).K))
    (haway : o.OpenAt (kernelGroup (C.levels ι).oldMap))
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)

include j₀ hι hw hr hf hd hp htop haway reps in
theorem regular_three
    (hδ : Function.Surjective δ)
    (hi : q.OpenAt (Panel.iw W₁ ι)) (hk : q.OpenAt (kernelGroup δ))
    (hq : ∀ (u : raisedAt ht c₀ U₀) (hg : q.proj u.val ∈ Panel.iw W₁ ι) (a : A),
      T₀.translate u.val a = a → δ ⟨_,hg⟩ = 1)
    (d : ∀ H : Subgroup (primary X).GroupAt, LocalModels F T₀
      (q.refineAt (o.refineAt (c₀.refineAt U₀ H) (kernelGroup (C.levels ι).oldMap))
        (kernelGroup δ)) R₀) :
    let A₁ := kernelGroup (h.action ht B C)
    let S := h.level ht
    AnyAux.Regular O c₀ S R₀ (q.refineAt A₁ (kernelGroup δ)) (totalWith B C δ h ht) ∧
      AnyAux.Regular O c₀ S R₀ (q.refineAt A₁ (Panel.iw W₁ ι))
        (AnyAux.forget q (h.action ht B C) (Panel.iw W₁ ι)) ∧
      AnyAux.Regular O c₀ S R₀ A₁ (h.action ht B C) := by
  obtain ⟨V,hV⟩ := h.extends_auxiliary ht B C
  have he := h.diagonal_test ht B hr hf
  have hu := (B.raised hd hp).2.1
  have hχ : Kills T₀ (h.action ht B C) :=
    he.kill_primary hu (factors_pgroup Cover.power_diagonal)
  have dm : LocalModels F T₀
      (q.refineAt (kernelGroup (h.action ht B C)) (kernelGroup δ)) R₀ := by
    rw [h.action_kernel ht B C]
    exact d _
  exact AnyAux.Regular.three j₀ hι hw (h.supported_lifts ht B C hd) B.ce hV
    (Panel.iw_le _ _) (h.resulting_level ht B C hd htop haway) hδ hi hk hχ hq reps dm
    (associate _ _ _)

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.regular_three

end


-- MatrixImageUnits
section





/-! # Units inside a matrix image

Replace the commutative translation algebra by its image. An invertible
matrix acts surjectively on the column module. The module is finite
and faithful over the image, so the determinant trick places the inverse
in the image as well. The argument uses no finiteness of the base ring.
-/
noncomputable section
namespace BUFM.Patch
open Matrix
open scoped Pointwise
universe u
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {B C κ : Type u} [CommRing B] [CommRing C] [Algebra B C]
    [Fintype κ] [DecidableEq κ]

theorem unit_of_matrix (φ : C →+* Matrix κ κ B) (ha : OverBase φ)
    (hf : Function.Injective φ) {x : C} (hx : IsUnit (φ x)) : IsUnit x := by
  letI := matrixModule φ
  letI := IsScalarTower.of_algebraMap_smul (overBase_smul φ ha)
  letI := Module.Finite.of_restrictScalars_finite B C (κ → B)
  let J := Ideal.span {x}
  have hs : (⊤ : Submodule C (κ → B)) ≤ J • ⊤ := by
    intro v _
    have he : φ x * (↑hx.unit⁻¹ : Matrix κ κ B) = 1 := hx.unit.mul_inv
    let w := (↑hx.unit⁻¹ : Matrix κ κ B) *ᵥ v
    have hw : x • w = v := by
      change φ x *ᵥ ((↑hx.unit⁻¹ : Matrix κ κ B) *ᵥ v) = v
      rw [mulVec_mulVec,he,one_mulVec]
    rw [← hw]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton x)) Submodule.mem_top
  obtain ⟨c,hc,ht⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J
    (⊤ : Submodule C (κ → B)) Module.Finite.fg_top hs
  have h0 : c ∈ Module.annihilator C (κ → B) := Module.mem_annihilator.mpr
    (fun v ↦ ht v Submodule.mem_top)
  rw [ann_matrix φ,RingHom.mem_ker] at h0
  have hz := hf (h0.trans (map_zero φ).symm)
  have hj : (1 : C) ∈ J := by simpa only [hz,zero_sub,neg_neg] using J.neg_mem hc
  exact isUnit_of_dvd_one (Ideal.mem_span_singleton.mp hj)

theorem quotient_scalars (φ : C →+* Matrix κ κ B) (h : OverBase φ) :
    OverBase (RingHom.kerLift φ) := by
  intro t
  rw [IsScalarTower.algebraMap_apply B C,Ideal.Quotient.algebraMap_eq,
    RingHom.kerLift_mk,h]

theorem quotient_unit (φ : C →+* Matrix κ κ B) (h : OverBase φ)
    {x : C} (hx : IsUnit (φ x)) :
    IsUnit (Ideal.Quotient.mk (RingHom.ker φ) x) := by
  apply unit_of_matrix (RingHom.kerLift φ) (quotient_scalars φ h) (RingHom.kerLift_injective φ)
  rw [RingHom.kerLift_mk]
  exact hx

theorem quotient_value {N : ℕ} (v : Fin N → B) (x : C) (J : Ideal C) :
    Diagonal.value v (Ideal.Quotient.mk J x) = Ideal.Quotient.mk J (Diagonal.value v x) := by
  simp only [Diagonal.value, map_add, map_one, map_sum, map_mul, map_pow,
    IsScalarTower.algebraMap_apply B C (C ⧸ J), Ideal.Quotient.algebraMap_eq]

end BUFM.Patch
end
#print axioms BUFM.Patch.quotient_unit


end


-- PacketChain
section



/-! # Cyclic base change starting at a specified packet

Keep the actual packet, the comparison of coefficient fields, and the composite
on absolute Galois groups. Each arrow records all power sums at good places
and conjugacy of the restrictions to each inertia group. The successive
fields, including changes of realization, can be read off the constructors.
-/

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange
open Matrix Module IsLocalRing Reduction Primes SingleBlock
open AtCoefficient Polar Pattern CyclicTower Completions
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 370000

/-- The endpoint is indexed by both the map on absolute Galois groups and
the packet, so two independent choices of cuspidal lifts cannot be combined. -/
inductive PacketChain (Ψ : Packets.{u}) (p : ℕ) {n : ℕ} {N : Type u}
    [Field N] [NumberField N] (P : Packet N n) :
    ∀ {K : Type u} [Field K] [NumberField K], (GK K →* GK N) → Packet K n → Prop where
  | here : PacketChain Ψ p P (MonoidHom.id (GK N)) P
  | extend {L M A K : Type u} [Field L] [NumberField L] [Field M] [NumberField M]
      [Algebra L M] [Field A] [NumberField A] [Field K] [NumberField K] [Algebra A K]
      [Algebra M K] [IsGalois M K] {U : Packet M n} {T : Packet K n}
      {f : GK M →* GK N} (Q : FieldView L M) (V : FieldView A K) (Z : FieldView M K)
      (prev : PacketChain Ψ p P f U) (hQ : CM Q) (hV : CM V)
      (hd : finrank M K = 1 ∨ (finrank M K).Prime)
      (hU : Ψ.cusp Q p U) (hT : Ψ.cusp V p T) (h : Strong Z U T) :
        PacketChain Ψ p P (f.comp Z.emb) T

namespace PacketChain

variable {N M L A K : Type u} [Field N] [NumberField N] [Field M] [NumberField M]
    [Field L] [NumberField L] [Field A] [NumberField A] [Field K] [NumberField K]
    {Ψ : Packets.{u}} {p : ℕ} [Fact p.Prime] {n : ℕ}
    {D : Curves.Valuation.{u} p} [CharZero D.D] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {f : GK K →* GK N}

theorem clean {P : Packet N n} {T : Packet K n} (h : PacketChain Ψ p P f T) :
    ∀ g, P.finitePart.clean (f g) → T.finitePart.clean g := by
  induction h with
  | here => exact fun _ hg ↦ hg
  | extend _ _ Z _ _ _ _ _ _ hz ih =>
    exact fun g hg ↦ hz.kernel g (ih (Z.emb g) hg)

theorem matchesAt {P : Packet N (Fintype.card ι)} {T : Packet K (Fintype.card ι)}
    {c : Coefficient.Comparison D.D} {r : GK N →* GL ι D.D}
    (h : PacketChain Ψ p P f T) (hr : Matches c P r) :
    Matches c T (r.comp f) := by
  induction h with
  | here => exact hr
  | extend _ _ _ _ _ _ _ _ _ hz ih => exact ih.restrict hz

variable {c : Coefficient.Comparison D.D} {P : Packet N (Fintype.card ι)}
    {θ : GK N →* D.Dˣ} {r : GK N →* GL ι D.D}

def continues (Ψ : Packets.{u}) (p : ℕ) (P : Packet N n) : Property N :=
  fun Q Z ↦ ∃ T, Ψ.cusp Q p T ∧ PacketChain Ψ p P Z.emb T

theorem step [Nonempty ι] (E : Arithmetic.{u}) (hc : Ψ.strongChange)
    (h : SteinbergModel p r) (hP : Matches c P (Dwork.Correction.twist r θ)) :
    Transfer (continues Ψ p P) := by
  intro L M A K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Z V Z' Y hQ hV hd hy hab
  obtain ⟨U,hu,hU⟩ := hab
  have hr := hU.matchesAt hP
  have hb : finrank M K = 1 ∨ ((finrank M K).Prime ∧
      ∃ χ : GK M →* ℂˣ, χ.ker = Y.emb.range ∧ ¬ FixedBy U χ) := by
    rcases hd with hd|hd
    · exact Or.inl hd
    obtain ⟨χ,hn,hχ⟩ := character Y hd
    exact Or.inr ⟨hd,χ,hχ,fun hf ↦ no_self_twist E h Z Y θ (hr.vanishing hn hχ hf)⟩
  obtain ⟨T,ht,hT⟩ := hc Q V Y hQ hV (Fintype.card_pos (α:=ι)) hu hb
  have he : Z.emb.comp Y.emb = Z'.emb := MonoidHom.ext hy
  refine ⟨T,ht,?_⟩
  rw [← he]
  exact hU.extend Q V Y hQ hV hd hu ht hT

theorem soluble [Nonempty ι] [Algebra L N] [Algebra L M] [Algebra M K] [Algebra N K]
    {Q : FieldView L N} {V : FieldView M K} {R : FieldView L M} {Z : FieldView N K}
    (E : Arithmetic.{u}) (hc : Ψ.strongChange) (h : SteinbergModel p r)
    (hQ : CM Q) (hV : CM V) (t : TwoSteps R)
    (he : ∀ g, Q.emb (Z.emb g) = R.emb (V.emb g))
    (hp : Ψ.cusp Q p P) (hP : Matches c P (Dwork.Correction.twist r θ)) :
    ∃ T, Ψ.cusp V p T ∧ PacketChain Ψ p P Z.emb T ∧
      Matches c T ((Dwork.Correction.twist r θ).comp Z.emb) := by
  have hs : continues Ψ p P V Z := by
    refine transfer (step E hc h hP) hQ hV ?_ t he
    have h₀ : (FieldView.identity N).emb = MonoidHom.id (GK N) :=
      MonoidHom.ext fun g ↦ FieldView.id_point g
    refine ⟨P,hp,?_⟩
    rw [h₀]
    exact .here
  obtain ⟨T,ht,hT⟩ := hs
  exact ⟨T,ht,hT,hT.matchesAt hP⟩

end PacketChain
end BUFM.PositiveBG.SinglePlace.BaseChange


end
end


-- SurfConnected
section








/-! # Reducing finite étale covers of an affine Noetherian base to connected covers

Splitting at an idempotent gives two strictly larger kernels for the
maps out of the original algebra.  Noetherian induction controls this
process, including the case of the empty cover.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option Elab.async false
open scoped TensorProduct
noncomputable section
universe u
namespace BUFM.ConnectedCovers
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]

theorem product_etale [IsNoetherianRing R] {I : Type} [Fintype I]
    {W : I → Type u} [∀ i, CommRing (W i)] [∀ i, Algebra R (W i)]
    [∀ i, Module.Finite R (W i)] [∀ i, Algebra.Etale R (W i)] :
    Algebra.Etale R (∀ i, W i) where
  formallyEtale := (Algebra.FormallyEtale.pi_iff W).mpr (fun _ ↦ inferInstance)
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp
    (Module.Finite.finiteType (∀ i, W i))

theorem product_flat {I : Type} [Fintype I]
    {W : I → Type u} [∀ i, CommRing (W i)] [∀ i, Algebra R (W i)]
    [∀ i, Module.Flat R (W i)] :
    Module.Flat R (∀ i, W i) := by
  classical
  exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R I W).symm

theorem factor_of_idempotent [Algebra.Etale R A] [Module.Flat R A] {e : A} (he : IsIdempotentElem e) :
    Module.Flat R (A ⧸ Ideal.span {e}) ∧ Algebra.Etale R (A ⧸ Ideal.span {e}) := by
  let I := Ideal.span ({e} : Set A)
  letI : IsLocalization.Away (1-e) (A ⧸ I) :=
    IsLocalization.away_of_isIdempotentElem he.one_sub
      (by rw [Ideal.Quotient.algebraMap_eq,Ideal.mk_ker,sub_sub_cancel])
      Ideal.Quotient.mk_surjective
  letI : Module.Flat A (A ⧸ I) := IsLocalization.flat _ (Submonoid.powers (1-e))
  letI : Algebra.Etale A (A ⧸ I) := Algebra.Etale.of_isLocalization_Away (1-e)
  exact ⟨Module.Flat.trans R A _, Algebra.Etale.comp R A _⟩

/-- A nonzero element killed on passing to a summand makes the kernel grow. -/
theorem larger_kernel (f : A →ₐ[R] B) (hf : Function.Surjective f) {e : B}
    (hne : e ≠ 0) :
    RingHom.ker f < RingHom.ker ((Ideal.Quotient.mkₐ R (Ideal.span {e})).comp f) := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · change Ideal.Quotient.mk _ (f x) = 0
    rw [show f x = 0 from hx,map_zero]
  intro hle
  obtain ⟨x,rfl⟩ := hf e
  exact hne (hle (show Ideal.Quotient.mk (Ideal.span {f x}) (f x) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))))

theorem split_at_idempotent {e : A} (he : IsIdempotentElem e)
    (J : Bool → Ideal A) (h₀ : J false = Ideal.span {e})
    (h₁ : J true = Ideal.span {1-e}) :
    Nonempty (A ≃ₐ[R] (∀ i, A ⧸ J i)) := by
  have hc : IsCoprime (J false) (J true) := by
    rw [h₀,h₁,Ideal.isCoprime_span_singleton_iff]
    exact ⟨1,1,by rw [one_mul,one_mul,add_sub_cancel]⟩
  have hpair : Pairwise (Function.onFun IsCoprime J) := by
    intro i j hij
    cases i <;> cases j
    · exact False.elim (hij rfl)
    · exact hc
    · exact hc.symm
    · exact False.elim (hij rfl)
  have hsep : J false ⊓ J true = ⊥ := by
    rw [Ideal.inf_eq_mul_of_isCoprime hc,h₀,h₁,Ideal.span_singleton_mul_span_singleton,
      he.mul_one_sub_self,Ideal.span_singleton_eq_bot]
  let F : A →ₐ[R] (∀ i, A ⧸ J i) := Pi.algHom R (fun i ↦ A ⧸ J i) (fun i ↦ Ideal.Quotient.mkₐ R (J i))
  refine ⟨AlgEquiv.ofBijective F ⟨?_,?_⟩⟩
  · intro x y h
    have ha (i : Bool) : x-y ∈ J i := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact (map_sub _ x y).trans (sub_eq_zero.mpr (congrFun h i))
    have hxy : x-y ∈ J false ⊓ J true := ⟨ha false,ha true⟩
    rw [hsep,Ideal.mem_bot] at hxy
    exact sub_eq_zero.mp hxy
  · intro z
    obtain ⟨x,hx⟩ := Ideal.quotientInfToPiQuotient_surj hpair z
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨y,hx⟩

/-- Induction on covers using only connected nonempty inputs, the empty
product and binary products. In particular the ground algebra is not
required to admit a finite presentation chosen in advance. -/
theorem connected_induction [IsNoetherianRing R]
    (P : ∀ (V : Type u) [CommRing V] [Algebra R V], Prop)
    (one : ∀ (V : Type u) [CommRing V] [Algebra R V] [Module.Finite R V]
      [Module.Flat R V] [Algebra.Etale R V] [Nontrivial V],
      (∀ e : V, IsIdempotentElem e → e = 0 ∨ e = 1) → P V)
    (sum : ∀ (V : Type u) [CommRing V] [Algebra R V] (I : Type) [Fintype I]
      (W : I → Type u) [∀ i, CommRing (W i)] [∀ i, Algebra R (W i)],
      (V ≃ₐ[R] (∀ i, W i)) → (∀ i, P (W i)) → P V)
    (A : Type u) [CommRing A] [Algebra R A] [Module.Finite R A]
    [Algebra.Etale R A] [Module.Flat R A] : P A := by
  haveI : IsNoetherianRing A := IsNoetherianRing.of_finite R A
  suffices aux : ∀ I : Ideal A,
      ∀ (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B]
        [Algebra.Etale R B] [Module.Flat R B] (f : A →ₐ[R] B),
        Function.Surjective f → I = RingHom.ker f → P B from
    aux _ A (AlgHom.id R A) (fun a ↦ ⟨a,rfl⟩) rfl
  intro I
  have wf : WellFounded (fun J I : Ideal A ↦ J > I) := wellFounded_gt
  induction I using wf.induction with
  | h I ih =>
    intro B _ _ _ _ _ f hf hI
    subst I
    cases subsingleton_or_nontrivial B with
    | inl hb =>
      let p := Pi.algHom R (fun _ : Empty ↦ B) (fun _ ↦ AlgHom.id R B)
      exact sum B Empty (fun _ ↦ B)
        (AlgEquiv.ofBijective p ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
          fun x ↦ ⟨0,funext (fun i ↦ i.elim)⟩⟩) (fun i ↦ i.elim)
    | inr hb =>
      by_cases conn : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1
      · exact one B conn
      push_neg at conn
      obtain ⟨e,he,hz,hu⟩ := conn
      let z : Bool → B := fun i ↦ if i then 1-e else e
      have idem (i) : IsIdempotentElem (z i) := by
        cases i
        · exact he
        · exact he.one_sub
      have nz (i) : z i ≠ 0 := by
        cases i
        · exact hz
        · exact sub_ne_zero.mpr hu.symm
      let J : Bool → Ideal B := fun i ↦ Ideal.span {z i}
      obtain ⟨g⟩ := split_at_idempotent (R:=R) he J rfl rfl
      refine sum B Bool (fun i ↦ B ⧸ J i) g (fun i ↦ ?_)
      obtain ⟨hflat,het⟩ := factor_of_idempotent (R:=R) (idem i)
      refine ih _ (larger_kernel f hf (nz i)) (B ⧸ J i)
        ((Ideal.Quotient.mkₐ R (J i)).comp f) ?_ rfl
      exact Ideal.Quotient.mk_surjective.comp hf

end BUFM.ConnectedCovers

#print axioms BUFM.ConnectedCovers.connected_induction
#print axioms BUFM.ConnectedCovers.product_etale
#print axioms BUFM.ConnectedCovers.product_flat

end
end


-- SurfModels
section


/-! # Base change of extensions and products of extensions

For P → U ← A the cover over P has a model over A if the two
become isomorphic over U. Base change compares two such diagrams
through the commuting squares of ring maps.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000
open scoped TensorProduct
noncomputable section
universe u
namespace BUFM.ConnectedCovers
variable {P A B U V X : Type u} [CommRing P] [CommRing A] [CommRing B]
    [CommRing U] [CommRing V] [CommRing X]
    [Algebra P U] [Algebra A U] [Algebra P X]

def HasModel (P A U X : Type u) [CommRing P] [CommRing A] [CommRing U] [CommRing X]
    [Algebra P U] [Algebra A U] [Algebra P X] : Prop :=
  ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C)
    (_ : Module.Finite A C) (_ : Module.Flat A C) (_ : Algebra.Etale A C),
    Nonempty ((U ⊗[P] X) ≃ₐ[U] (U ⊗[A] C))

section BaseChange
variable [Algebra P V] [Algebra A B] [Algebra B V] [Algebra A V] [Algebra U V]
    [IsScalarTower P U V] [IsScalarTower A U V] [IsScalarTower A B V]

variable (B V) in
theorem HasModel.change (h : HasModel P A U X) : HasModel P B V X := by
  obtain ⟨C,_,_,_,_,_,⟨q⟩⟩ := h
  let a := Algebra.TensorProduct.cancelBaseChange P U V V X
  let b := Algebra.TensorProduct.congr (AlgEquiv.refl : V ≃ₐ[V] V) q
  let c := Algebra.TensorProduct.cancelBaseChange A U V V C
  let d := Algebra.TensorProduct.cancelBaseChange A B V V C
  exact ⟨B ⊗[A] C,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    ⟨a.symm.trans (b.trans (c.trans d.symm))⟩⟩

end BaseChange

theorem HasModel.product [IsNoetherianRing A] {I : Type} [Fintype I]
    {W : I → Type u} [∀ i, CommRing (W i)] [∀ i, Algebra P (W i)]
    (e : X ≃ₐ[P] (∀ i, W i))
    (h : ∀ i, HasModel P A U (W i)) :
    HasModel P A U X := by
  classical
  choose C hc ha hf hl ht he using h
  let a := Algebra.TensorProduct.congr (AlgEquiv.refl : U ≃ₐ[U] U) e
  let b := Algebra.TensorProduct.piRight P U U W
  let c := AlgEquiv.piCongrRight (fun i ↦ (he i).some)
  let d := Algebra.TensorProduct.piRight A U U C
  exact ⟨(∀ i, C i),inferInstance,inferInstance,inferInstance,product_flat,product_etale,
    ⟨a.trans (b.trans (c.trans d.symm))⟩⟩

end BUFM.ConnectedCovers

#print axioms BUFM.ConnectedCovers.HasModel.change
#print axioms BUFM.ConnectedCovers.HasModel.product

end
end


-- SurfSection
section



/-! # Connected étale covers with a section

For a section s, apply 1 ⊗ s to the tensor for separability. The
resulting idempotent has image one under s, so it is one on a
connected cover. This makes the section an inverse to the structure map.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 950000
open scoped TensorProduct
noncomputable section
universe u
namespace BUFM.ConnectedCovers
variable {P A U X : Type u} [CommRing P] [CommRing A] [CommRing U] [CommRing X]
    [Algebra P U] [Algebra A U] [Algebra P X]

theorem section_iso [Algebra.Etale P X] [Nontrivial X]
    (conn : ∀ e : X, IsIdempotentElem e → e = 0 ∨ e = 1)
    (s : X →ₐ[P] P) : Function.Bijective s := by
  let p := (Algebra.ofId P X).comp s
  let q := Algebra.TensorProduct.productMap (AlgHom.id P X) p
  have hp (x : X) : p (p x) = p x := by
    change algebraMap P X (s (algebraMap P X (s x))) = algebraMap P X (s x)
    rw [s.commutes]
    rfl
  have hmult (z : X ⊗[P] X) :
      p (q z) = p (Algebra.TensorProduct.lmul' P z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change p (a * p b) = p (a * b)
      rw [map_mul,map_mul,hp]
    | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  obtain ⟨t,ht,hu⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct
    (R:=P) (S:=X)).mp inferInstance
  have hu' : p (q t) = 1 := (hmult t).trans ((congrArg p hu).trans (map_one p))
  have hv (x : X) : (p x - x) * q t = 0 := by
    have h := congrArg q (ht x)
    rw [map_mul,map_sub,map_zero] at h
    simpa only [q,Algebra.TensorProduct.productMap_left_apply,
      Algebra.TensorProduct.productMap_right_apply,AlgHom.id_apply] using h
  have he : IsIdempotentElem (q t) := by
    have h := hv (q t)
    rw [hu',sub_mul,one_mul,sub_eq_zero] at h
    exact h.symm
  have hn : q t ≠ 0 := fun eq ↦ zero_ne_one
    ((map_zero p).symm.trans ((congrArg p eq.symm).trans hu'))
  have hq := (conn _ he).resolve_left hn
  have fix (x : X) : algebraMap P X (s x) = x := by
    have h := hv x
    rw [hq,mul_one,sub_eq_zero] at h
    exact h
  exact ⟨Function.LeftInverse.injective fix,fun r ↦ ⟨algebraMap P X r,s.commutes r⟩⟩

theorem self_etale (A : Type u) [CommRing A] : Algebra.Etale A A := by
  letI : IsLocalization.Away (1 : A) A :=
    IsLocalization.away_of_isIdempotentElem_of_mul (by rw [IsIdempotentElem,one_mul])
      (fun x y ↦ by rw [one_mul,one_mul];rfl) (fun a ↦ ⟨a,rfl⟩)
  exact Algebra.Etale.of_isLocalization_Away 1

theorem section_model [Algebra.Etale P X] [Nontrivial X]
    (conn : ∀ e : X, IsIdempotentElem e → e = 0 ∨ e = 1)
    (s : X →ₐ[P] P) : HasModel P A U X := by
  let e : X ≃ₐ[P] P := AlgEquiv.ofBijective s (section_iso conn s)
  let a := Algebra.TensorProduct.congr (AlgEquiv.refl : U ≃ₐ[U] U) e
  let b := Algebra.TensorProduct.rid P U U
  let c := Algebra.TensorProduct.rid A U U
  exact ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,self_etale A,
    ⟨a.trans (b.trans c.symm)⟩⟩

end BUFM.ConnectedCovers

#print axioms BUFM.ConnectedCovers.section_model

end
end


-- DiskRoute
section




/-! # Both movements of a spanning point now use the global disks
formed from a common initial representation and its prescribed local base.
-/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "Vars" => Position ξ ι T J
local notation "SeriesRing" => MvPowerSeries Vars Λ
local notation "baseMap" => MvPowerSeries.C Vars Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Flags Series Curves
variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    [Fintype T] [Fintype ξ] [Fintype J] [Finite Z] [CompactSpace U]
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField Λ) p]
    [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)]
    {F : FixedBase d p} {v : U →* F.Γ} {u : ℕ → U →* F.Γ}
    {root : ∀ i, ℕ → L i} {H₀ : Subgroup F.Γ}
    {E : Type u} [Field E] [IsAlgClosed E] [CharZero E] {e : U} {loss deg δ : ℕ}
    {z : Z} {ω : Z →* Oˣ} {D₀ n : T → ℕ}
    [Fintype (Cells P)] {X₀ : LocalValues L d ν}
    {ρ : F.Γ →* Point d (induced (residue Λ) ν)}
    (M : Tower F K m X₀ e H₀ v u root E loss)
    (hu : M.UniformReal z deg)
    (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (D : ResidualData F v H₀ m X₀ ρ)
    (hpair : (ρ (v e)).mat.val = perm (d.π (ρ (v e)).tag))
    (B : BlockPlan F X₀ root z)
    {A : Presentation w d ν K m a} (hA : A.AtResidual X₀ (ρ.comp v))
open Geometry
namespace Tower
include M hu CA norm D hpair B hA

open Incidence Path
variable {X : Type u} [TopologicalSpace X] {x : X}
    {W : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Finite (ResidueField W)] [CharP (ResidueField W) p] {π : W}
    [IsAdicComplete (Path.ideal π) W]
    {s : MvPowerSeries (Position ξ ι T J) Λ →+* W}
    {ys : Cells P → U} {a₀ r : ℕ}

set_option maxHeartbeats 2350000 in
theorem direct_route_on_disks (N : Neighborhood x A.ideal) (hloc : NormalLocal Λ)
    {j : ℕ} (hj : ringKrullDim Λ = j)
    (hy : ∀ i, F.q (v (ys i)) = 1)
    (hp : Irreducible π) (hr : a₀*4 < r)
    (hs : Ideal.map s (maximalIdeal _) ≤ maximalIdeal W)
    (ht : A.ideal ≤ RingHom.ker s) {w₀ : Wˣ}
    (hv : s (A.raw.basisElement ys) = w₀.val * π^a₀)
    {t : Λ →+* W} (b : Two π (r+a₀*4) (s.comp baseMap) t) :
    ∃ f : SeriesRing →+* W, ∃ hf : A.ideal ≤ RingHom.ker f,
      Ideal.map f (maximalIdeal _) ≤ maximalIdeal W ∧
      (∀ y, f (baseMap y) = t y) ∧
      Move (Formal.image N s ht) (Formal.image N f hf) ∧ UniqueAt (Formal.image N f hf) := by
  obtain ⟨Y⟩ := hA.origin D.lc D.tags D.kernel D.cyclo
  obtain ⟨M',_⟩ := hA.tower M hu
  obtain ⟨σ,hd⟩ := Marked.select K A.dense
  have he : (ρ.comp v e).tag = z := (D.tags _).trans (M.arch_tag hu)
  have hb' : BlockPlan F X₀ root (ρ.comp v e).tag := he.symm ▸ B
  let cfg := hA.configuration hpair hb'
  haveI := residue_series (τ := Vars) (Λ := Λ)
  have hl (Q : Ideal SeriesRing) [Q.IsPrime] (hq : A.ideal ≤ Q)
      (hn : A.raw.basisElement ys ∉ Q) : NormalLocal (layer A.ideal Q) := by
    obtain ⟨_,_,_,hg⟩ := Presentation.regular M' Y hd (sharp := true) (fun _ ↦ ⟨cfg⟩)
      CA norm hj hq ⟨ys,hy,hn⟩
    exact (hg rfl).2.2.1 hloc
  obtain ⟨_,f,_,_,_,_,_,hf,hf',hl',hm,huni⟩ :=
    Presentation.consecutive_paths M' Y hd cfg N hp
      (fun Q _ hq hn ↦ (hl Q hq hn).2.1) hr hy hs ht hv b
  exact ⟨endValue f,hf,hf',hl',hm,huni⟩

set_option maxHeartbeats 2350000 in
theorem route_on_disks (N : Neighborhood x A.ideal) (hloc : NormalLocal Λ)
    {dim j : ℕ} (hj : ringKrullDim Λ = j)
    (hb : dim + loss = j + Fintype.card ι * Fintype.card J)
    (hy : ∀ i, F.q (v (ys i)) = 1)
    (hp : Irreducible π) (hr : a₀*4 < r)
    (hs : Ideal.map s (maximalIdeal _) ≤ maximalIdeal W)
    (ht : A.ideal ≤ RingHom.ker s) {w₀ : Wˣ}
    (hv : s (A.raw.basisElement ys) = w₀.val * π^a₀)
    {t : Λ →+* W} (b : Two π (r+a₀*4) (s.comp baseMap) t) :
    ∃ f : SeriesRing →+* W, ∃ hf : A.ideal ≤ RingHom.ker f,
      Ideal.map f (maximalIdeal _) ≤ maximalIdeal W ∧
      (∀ y, f (baseMap y) = t y) ∧
      Move (Formal.image N s ht) (Formal.image N f hf) ∧ UniqueAt (Formal.image N f hf) := by
  obtain ⟨Y⟩ := hA.origin D.lc D.tags D.kernel D.cyclo
  obtain ⟨M',_⟩ := hA.tower M hu
  obtain ⟨σ,hd⟩ := Marked.select K A.dense
  have he : (ρ.comp v e).tag = z := (D.tags _).trans (M.arch_tag hu)
  have hb' : BlockPlan F X₀ root (ρ.comp v e).tag := he.symm ▸ B
  let cfg := hA.configuration hpair hb'
  haveI := residue_series (τ := Vars) (Λ := Λ)
  have hl := (completed_locus M hu CA norm D hpair B hA hloc hj hb).2
  obtain ⟨_,f,_,_,_,_,_,hf,hf',hl',hm,huni⟩ :=
    Presentation.consecutive_paths M' Y hd cfg N hp
      (fun Q _ hq hn ↦ (hl Q hq ⟨ys,hy,hn⟩).2.1) hr hy hs ht hv b
  exact ⟨endValue f,hf,hf',hl',hm,huni⟩

end Tower
end BUFM.Polar

end
end


-- AnyAuxIdentify
section



/-! # Recovering the common character and level from each Cartan description -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 13200000
set_option synthInstance.maxHeartbeats 990000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Polar Control Spherical Matrix
universe u
variable {K : Type u} [Field K] [NumberField K] {ι : Type u}
    [Fintype ι] [LinearOrder ι] {T : Type u} {S : Set (Place K)}
    {L : Catalogue S T} {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime]
    {b₀ : ℕ} {X : Catalogue.FullSpace L p b₀ ι O} [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ}
open BUFM.Diagonal Adeles BUFM.PositiveBG BUFM.PositiveBG.OrdinaryGroup
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ θ k} {a b : ℕ} {r : LocalUnits X}
    {t s : X.t → ℕ}

open Catalogue.FullSpace CompactPoints Common Cover Iwahori.Alcove
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {j : ℕ}
variable {A I Ω : Type u} [CommGroup Ω] [MulAction (primary X).GroupAt A]
    {D : CompactPoints A} {c : D.Part (primary X).GroupAt} {V U N : Subgroup D.H}
    {ψ : V →* Ω} {R : Representatives A I}
    {χ : U →* GroupOf X.WeightIndex (p^a) × Ω}
    {h : DeepAxes D₁ a r t} {ht : ∀ v, 0 < t v}

variable {Y : Type u} [MulAction (GroupOf X.WeightIndex (p^a) × Ω) Y]
    {S' : Site R O (GroupOf X.WeightIndex (p^a) × Ω) Y} {J : Ray D c S'}

theorem Describes.identify (d : Describes c ψ h ht χ) (j : CartanAt ψ h ht J) :
    D.At S'.P (kernelGroup χ) ∧
    ∀ (u : U) a, S'.P.π (D.translate u.val a) = χ u • S'.P.π a := by
  have hj : U = J.U := d.1.trans j.base.symm
  have ha (u : U) (w : J.U) (he : u.val = w.val) : χ u = J.η w := by
    have hm : u.val ∈ c.refineAt V (allFactors (lower X ht).K) := d.1 ▸ u.prop
    let y : V := ⟨u.val,hm.1⟩
    let x : allFactors (lower X ht).K := ⟨_,hm.2⟩
    exact (d.2 u x y rfl rfl).trans
      (j.read w x y (congrArg c.proj he.symm) he.symm).symm
  have hk : kernelGroup χ = kernelGroup J.η := by
    apply le_antisymm
    · rintro _ ⟨u,hu,rfl⟩
      exact kernel_mem ⟨u.val,hj ▸ u.prop⟩ ((ha _ _ rfl).symm.trans hu)
    rintro _ ⟨w,hw,rfl⟩
    exact kernel_mem ⟨w.val,hj.symm ▸ w.prop⟩ ((ha _ _ rfl).trans hw)
  refine ⟨hk.symm ▸ J.localLevel.level,?_⟩
  intro u a
  let w : J.U := ⟨u.val,hj ▸ u.prop⟩
  rw [ha u w rfl]
  exact J.acts w a

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.Describes.identify

end


-- AnyAuxCartanFlags
section


/-! # Flag geometry for any pair of Cartan systems above the same primary depth -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 13200000
set_option synthInstance.maxHeartbeats 990000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Polar Control Spherical Matrix
universe u
variable {K : Type u} [Field K] [NumberField K] {ι : Type u}
    [Fintype ι] [LinearOrder ι] {T : Type u} {S : Set (Place K)}
    {L : Catalogue S T} {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime]
    {b₀ : ℕ} {X : Catalogue.FullSpace L p b₀ ι O} [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ}
open BUFM.Diagonal Adeles BUFM.PositiveBG BUFM.PositiveBG.OrdinaryGroup
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ θ k} {a b : ℕ} {r : LocalUnits X}
    {t s : X.t → ℕ}

open Catalogue.FullSpace CompactPoints Common Cover Iwahori.Alcove
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {j : ℕ}
variable [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A Y₀ I₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A I₀}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
variable (B : ThreeParts q c₀ o w₀ (Panel.hyperspecial W₁ ι) (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
variable
    (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
variable {M N : Type u}
    [MulAction (actionGroup X a j) M] [MulAction (actionGroup X a j) N]
    {S' : Site R₀ O (actionGroup X a j) M} {S'' : Site R₀ O (actionGroup X a j) N}
    {J' : Ray T₀ c₀ S'} {J'' : Ray T₀ c₀ S''}
    {Γ₀ : Type u} [CommGroup Γ₀] {U' : Subgroup T₀.H} {χ₀ : U' →* Γ₀}

theorem cartan_flags
    (hd : Grid.Deeper w₀ (lower X ht))
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hv : ∀ k, p^b₀ ∣ Nat.card (W₁ k).K - 1)
    (dc : T₀.DiagonalCoordinates p b₀ ι χ₀)
    (hi : raisedAt ht c₀ U₀ ≤ U')
    (dl : CartanAt (oldOnly B C) h ht J')
    (dx : CartanAt (oldIwahori B C) h ht J'') :
    ∃ F : Fibres (actionGroup X a j) M N (Panel.Flags W₁ ι),
      FlagsOver p (Panel.ProductGroup W₁ ι) S'.P S''.P F := by
  have hs := (describe_three B C (1 : Panel.iw W₁ ι →* PUnit.{u+1}) h ht).2
  obtain ⟨l,al⟩ := hs.2.identify dl
  obtain ⟨x,ax⟩ := hs.1.identify dx
  rw [AnyAux.forget_kernel] at x
  obtain ⟨V,b⟩ := h.extends_auxiliary ht B C
  have aw (u : raisedAt ht c₀ U₀) (hu : q.proj u.val = 1) (a : A) :
      S''.P.π (T₀.translate u.val a) = h.action ht B C u • S''.P.π a := by
    have hm : q.proj u.val ∈ Panel.iw W₁ ι := hu.symm ▸ (Panel.iw W₁ ι).one_mem
    exact ax ⟨u.val,u.prop,hm⟩ a
  have act : Lifts q c₀ (h.action ht B C) R₀ S''.P S''.P S'.P :=
    ⟨h.supported_lifts ht B C hd,al,aw,aw⟩
  exact geometric dc ((included rfl).trans hi) b hq hv l x act

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.cartan_flags

end


-- AnyAuxSplitting
section


/-! # Ordinary integral flags and their two splittings for arbitrary common cuts -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 13200000
set_option synthInstance.maxHeartbeats 990000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Polar Control Spherical Matrix
universe u
variable {K : Type u} [Field K] [NumberField K] {ι : Type u}
    [Fintype ι] [LinearOrder ι] {T : Type u} {S : Set (Place K)}
    {L : Catalogue S T} {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime]
    {b₀ : ℕ} {X : Catalogue.FullSpace L p b₀ ι O} [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ}
open BUFM.Diagonal Adeles BUFM.PositiveBG BUFM.PositiveBG.OrdinaryGroup
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ θ k} {a b : ℕ} {r : LocalUnits X}
    {t s : X.t → ℕ}

open Catalogue.FullSpace CompactPoints Common Cover Iwahori.Alcove
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {j : ℕ}
variable [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A Y₀ I₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A I₀}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
variable (B : ThreeParts q c₀ o w₀ (Panel.hyperspecial W₁ ι) (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
variable
    (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
variable {M N : Type u}
    [MulAction (actionGroup X a j) M] [MulAction (actionGroup X a j) N]
    {S' : Site R₀ O (actionGroup X a j) M} {S'' : Site R₀ O (actionGroup X a j) N}
    {J' : Ray T₀ c₀ S'} {J'' : Ray T₀ c₀ S''}
    {Γ₀ : Type u} [CommGroup Γ₀] {U' : Subgroup T₀.H} {χ₀ : U' →* Γ₀}
open IsLocalRing
variable [Fintype J] [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p]

theorem cartan_split
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hd : Grid.Deeper w₀ (lower X ht))
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hv : ∀ k, p^b₀ ∣ Nat.card (W₁ k).K - 1)
    (dc : T₀.DiagonalCoordinates p b₀ ι χ₀)
    (hi : raisedAt ht c₀ U₀ ≤ U')
    (dl : CartanAt (oldOnly B C) h ht J')
    (dx : CartanAt (oldIwahori B C) h ht J'') :
    SplitFlags p (Panel.ProductGroup W₁ ι) (Panel.Flags W₁ ι) S' S'' := by
  obtain ⟨F,hF⟩ := cartan_flags B C h ht hd hq hv dc hi dl dx
  exact hF.split (B.ec.off reps) (fun i j ↦ ((B.good i j).narrow ⊤ ⊤).outside)

/-- Applies at every depth chosen by `select_nested`, including the
initial retained weight quotient. -/
theorem split_at_range
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hd : Grid.Deeper w₀ (lower X ht))
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hv : ∀ k, p^b₀ ∣ Nat.card (W₁ k).K - 1)
    (hr : h.Range C v₀)
    (hf : ∀ g ∈ T₀.Γ, c₀.proj g v₀ = 1 → g = 1)
    (dl : CartanAt (oldOnly B C) h ht J')
    (dx : CartanAt (oldIwahori B C) h ht J'') :
    SplitFlags p (Panel.ProductGroup W₁ ι) (Panel.Flags W₁ ι) S' S'' :=
  cartan_split B C h ht reps hd hq hv (h.diagonal_test ht B hr hf) le_rfl dl dx

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.cartan_split
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.split_at_range

end
