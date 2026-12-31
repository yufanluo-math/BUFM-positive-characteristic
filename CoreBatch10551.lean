import BUFM.CorrectFrames
import BUFM.OneCocycles
import BUFM.ConeMap
import CoreBatch10519
import BUFM.PointClasses
import LocalScopeStable
import CoreBatch10336
import CoreBatch00746
import CoreBatch00269
import CoreBatch10242
import CoreBatch10535
import BUFM.OrdinaryChart
import CoreBatch00335
import BUFM.DescendPushout
import CoreBatch00474
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Finite
import BUFM.DualObstruction
import BUFM.FiniteAvoidance
import Mathlib.FieldTheory.LinearDisjoint


-- LocalScopeDifference
section


/-! Local differences of two genuine lifts, in the actual kernel. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
namespace BUFM.CompactSupport.Lifts
universe u
variable {G V M T R : Type u} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [Group T] [Group R] {A : Action G M} {S : Places G V}
    {E : Extension M T R} (d : Lifts A S E)

theorem difference_at (v : V) {t : S.D v →* T} (ht : IsLocallyConstant t)
    (he : ∀ g, E.pr (t g) = d.r (S.i v g)) :
    ∃ z : S.D v → M, Z₁ (A.comp (S.i v)) z ∧
      ∀ g, t g = E.j (z g) * d.l v g := by
  let z (g : S.D v) := E.log (t g * (d.l v g)⁻¹)
  have hz (g : S.D v) : t g = E.j (z g) * d.l v g :=
    (E.diff ((he _).trans (d.local_lift v g).symm)).symm
  refine ⟨z,Z₁.of_rule (ht.comp₂ (d.local_lc v)
    (fun x y ↦ E.log (x*y⁻¹))) ?_,hz⟩
  intro g k
  apply E.inj
  apply mul_right_cancel (b := d.l v (g*k))
  rw [← hz,map_mul,hz,hz,E.mul,MonoidHom.comp_apply,map_mul,
    mul_assoc,← mul_assoc (d.l v g),d.local_conj]
  simp only [mul_assoc]

end BUFM.CompactSupport.Lifts
#print axioms BUFM.CompactSupport.Lifts.difference_at


end
end


-- LocalScopeInflate
section



/-! Inflation and coefficient change on actual continuous H¹ quotients. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
namespace BUFM.CompactSupport.CentralInflation
open Topology
universe u
variable {G Δ X Y : Type u} [Group G] [Group Δ]
    [TopologicalSpace G] [TopologicalSpace Δ]
    [AddCommGroup X] [AddCommGroup Y]
    {A : Action G X} {B : Action Δ Y}
    {q : G →* Δ} {C : AddSubgroup X}

variable (hA : IsLocallyConstant A) (hB : IsLocallyConstant B)
    (hq : Continuous q) {f : Y →+ X}
    (hf : Equivariant (B.comp q) A f)

def onCycles (hq : Continuous q) (hf : Equivariant (B.comp q) A f) :
    cocycles B →+ cocycles A where
  toFun y := ⟨fun g ↦ f (y.val (q g)),by
    refine Z₁.of_rule ((y.property.1.comp_continuous hq).comp f) ?_
    intro g k
    have hy : Z₁ B y.val := y.property
    rw [map_mul,hy.rule,map_add,show f (B (q g) _) = A g (f _) from hf g _]⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero f)
  map_add' y z := Subtype.ext (funext fun _ ↦ map_add f _ _)

def onHOne (hB : IsLocallyConstant B) (hA : IsLocallyConstant A)
    (hq : Continuous q) (hf : Equivariant (B.comp q) A f) :
    HOne hB →+ HOne hA :=
  QuotientAddGroup.map _ _ (onCycles hq hf) (by
    rintro _ ⟨y,rfl⟩
    refine ⟨f y,Subtype.ext (funext fun g ↦ ?_)⟩
    change A g (f y) - f y = f (B (q g) y - y)
    rw [map_sub,← hf g y]
    rfl)

def pushHOne {a : X →+ X} (ha : Equivariant A A a) :
    HOne hA →+ HOne hA :=
  onHOne hA hA (q := MonoidHom.id G) continuous_id ha

theorem image_criterion {y : cocycles A} (z : cocycles B) (x : X)
    (he : ∀ g, y.val g = f (z.val (q g)) + d₀ A x g) :
    QuotientAddGroup.mk' (bd hA).range y ∈ (onHOne hB hA hq hf).range := by
  refine ⟨QuotientAddGroup.mk' _ z,?_⟩
  change QuotientAddGroup.mk' (bd hA).range (onCycles hq hf z) = _
  apply QuotientAddGroup.eq.mpr
  refine ⟨x,Subtype.ext (funext fun g ↦ ?_)⟩
  change d₀ A x g = -f (z.val (q g)) + y.val g
  rw [he,neg_add_cancel_left]

end BUFM.CompactSupport.CentralInflation
#print axioms BUFM.CompactSupport.CentralInflation.image_criterion


end
end


-- LocalScopeHOne
section



/-! The inflation image and kernel calculations on the continuous quotient groups. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
namespace BUFM.CompactSupport.CentralInflation
open Topology
universe u
variable {G Δ X Y : Type u} [Group G] [Group Δ]
    [TopologicalSpace G] [TopologicalSpace Δ]
    [AddCommGroup X] [AddCommGroup Y]
    {A : Action G X} {B : Action Δ Y}
    {q : G →* Δ} {C : AddSubgroup X}

variable {D : Action Δ C} (hA : IsLocallyConstant A) (hD : IsLocallyConstant D)
    (hq : IsQuotientMap q) (hi : Equivariant (D.comp q) A C.subtype)

theorem image {a : X →+ X} (ha : Equivariant A A a)
    (y : cocycles A) (m : X) (w : Δ → X) (hw : ∀ d, w d ∈ C)
    (he : ∀ g, a (y.val g) - d₀ A m g = w (q g)) :
    pushHOne hA ha (QuotientAddGroup.mk' _ y) ∈
      (onHOne hD hA hq.continuous hi).range := by
  let z : Δ → C := fun d ↦ ⟨w d,hw d⟩
  let Y := onCycles (q := MonoidHom.id G) continuous_id (B := A) (A := A) (f := a) ha y
  have hY : Z₁ A (Y.val - d₀ A m) := (cocycles A).sub_mem Y.property (coboundary hA m)
  have hZ : Z₁ D z := by
    apply Z₁.of_rule
    · apply constant_below hq
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      filter_upwards [hY.1.eventually_eq g] with k hk
      apply Subtype.ext
      change w (q k) = w (q g)
      rw [← he,← he]
      exact hk
    · intro d d'
      obtain ⟨g,rfl⟩ := hq.surjective d
      obtain ⟨k,rfl⟩ := hq.surjective d'
      apply Subtype.ext
      change w (q g * q k) = w (q g) + C.subtype ((D.comp q) g (z (q k)))
      rw [hi,← map_mul]
      change w (q (g*k)) = w (q g) + A g (w (q k))
      rw [← he,← he,← he]
      exact hY.rule g k
  exact image_criterion hA hD hq.continuous hi (y := Y) ⟨z,hZ⟩ m
    (fun g ↦ sub_eq_iff_eq_add.mp (he g))

def centralScale {a : X →+ X} (hc : ∀ x : C, a x.val ∈ C) : ↥C →+ ↥C :=
  (a.restrict C).codRestrict C hc

include hi hq in
theorem central_equiv {a : X →+ X} (ha : Equivariant A A a)
    (hc : ∀ x : C, a x.val ∈ C) :
    Equivariant D D (centralScale hc) := by
  intro d x
  obtain ⟨g,rfl⟩ := hq.surjective d
  apply C.subtype_injective
  change a (C.subtype ((D.comp q) g x)) = C.subtype ((D.comp q) g (centralScale hc x))
  rw [hi,hi,ha]
  rfl

theorem kernel {a : X →+ X} (ha : Equivariant A A a)
    (hc : ∀ x : C, a x.val ∈ C) (hfix : ∀ x : X, (∀ g : q.ker, A g.val x = x) → a x ∈ C) :
    (onHOne hD hA hq.continuous hi).ker ≤
      (pushHOne hD (central_equiv hq hi ha hc)).ker := by
  intro z hz
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  change QuotientAddGroup.mk' (bd hA).range (onCycles hq.continuous hi w) = 0 at hz
  obtain ⟨x,hx⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
  have he (g : G) : A g x - x = (w.val (q g)).val :=
    congrFun (congrArg Subtype.val hx) g
  have hm : a x ∈ C := by
    apply hfix
    intro g
    have hw : Z₁ D w.val := w.property
    have h0 : w.val 1 = 0 := by
      have hh := hw.rule 1 1
      rw [one_mul,map_one] at hh
      exact (add_eq_left.mp hh.symm)
    apply sub_eq_zero.mp
    rw [he,MonoidHom.mem_ker.mp g.property,h0]
    rfl
  change QuotientAddGroup.mk' (bd hD).range
    (onCycles (q := MonoidHom.id Δ) continuous_id (B := D) (A := D) (f := centralScale hc)
      (central_equiv hq hi ha hc) w) = 0
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨⟨a x,hm⟩,Subtype.ext (funext fun d ↦ C.subtype_injective ?_)⟩
  obtain ⟨g,rfl⟩ := hq.surjective d
  change C.subtype ((D.comp q) g ⟨a x,hm⟩ - ⟨a x,hm⟩) = a (w.val (q g)).val
  rw [map_sub,hi,← he,map_sub,ha]
  rfl

end BUFM.CompactSupport.CentralInflation
#print axioms BUFM.CompactSupport.CentralInflation.image
#print axioms BUFM.CompactSupport.CentralInflation.kernel


end
end


-- LocalScopeDenominator
section




/-! # The three denominator bounds on continuous cohomology for the arithmetic point -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace BUFM.Polar
open CompactSupport Matrix Pattern Dual Tame Polynomial IsLocalRing
universe u
variable {ι Z G T J W B : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    [CommRing B] [IsNoetherianRing B] [Group G] [TopologicalSpace G]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Bˣ}
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {r : G →* Point d ν} {f : J → B[X]}
    {a : T} {j : J} {i : W}

open Characters
variable [IsLocalRing B]
    {C : Type u} [Field C] {p b : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]}
    {tr : Trace (W := Tors p b (Additive Cˣ)) Ω}

open Induction
local notation "Coeffs" => Tors p b (Additive Cˣ)
local notation "AD" => MonoidHom.comp (restricted d ν) r
local notation "Twist" => cyclo (Additive Cˣ) ε b
local notation "TD" => dual (MonoidHom.comp (restricted d ν) r) (cyclo (Additive Cˣ) ε b)
variable [Fintype T] [Fintype J] [Fintype W] (H : AtPoint s r f ε tr)

variable {α : B} {ξ U D : Type u} [Group U] [Group D] [TopologicalSpace U] [TopologicalSpace D]
    {w : ξ → U} {p₀ : U →* D} {q₁ : G →* D}
    {K : Type u} [Fintype K] {l : ι → K}
local notation "Signed" => signedChar ε (MonoidHom.comp Point.sign r)
namespace AtPoint

variable [IsTopologicalGroup G] (E : Tests (C := C) s r ε α b)
    [Finite B] [CharP (ResidueField B) p]
    {χ : B →+ Tors p b (Additive Cˣ)}

open CentralInflation Topology
local notation "scl" => fun a : B ↦ onCoeff Coeffs (times (Space P B) a)

omit [TopologicalSpace G] [IsLocalRing B] [IsTopologicalGroup G] [Finite B]
  [CharP (ResidueField B) p] in
theorem dual_scalar (a : B) :
    Equivariant TD TD (scl a) :=
  fun g m ↦ (dual_comp AD Twist (scalar_equiv a) g m).symm

/-- The central subgroup is defined using the actual matrix traces, with its
action induced by the quotient, not a chosen splitting of the group. -/
theorem cohomology_denominator (h : PerfectCharacter χ) :
    letI : TopologicalSpace E.Δ := TopologicalSpace.coinduced E.q ‹TopologicalSpace G›
    let hq : IsQuotientMap E.q := ⟨E.onto,rfl⟩
    let Z₀ := centralValues (system r (red ε b) H.cast) χ
    let hA := H.dual_continuous E.continuous
    ∃ (D : Action E.Δ Z₀) (hD : IsLocallyConstant D)
      (hi : Equivariant (D.comp E.q) TD Z₀.subtype),
      (∀ y : cocycles TD, Selmer AD Twist Ω tr (localChoices s r f) y.val →
        pushHOne hA (dual_scalar (α^4)) (QuotientAddGroup.mk' _ y) ∈
          (onHOne hD hA hq.continuous hi).range) ∧
      (onHOne hD hA hq.continuous hi).ker ≤
        (pushHOne hD (central_equiv hq hi (dual_scalar α)
          (central_scale (system r (red ε b) H.cast) α))).ker ∧
      (∀ m ∈ invariants TD, scl α m ∈ Z₀ ⊓ invariants TD) := by
  letI : TopologicalSpace E.Δ := TopologicalSpace.coinduced E.q ‹TopologicalSpace G›
  let hq : IsQuotientMap E.q := ⟨E.onto,rfl⟩
  let t := system r (red ε b) H.cast
  let Z₀ := centralValues t χ
  let hA := H.dual_continuous E.continuous
  have k := kernelAction r (red ε b) H.cast E.q E.tags E.onto E.cycloKernel
  obtain ⟨D,hD,hi⟩ := descent (C := Z₀) hq hA
    (central_stable r (red ε b) H.cast) (central_fixed_at t k)
  have hfix : ∀ m, (∀ g : E.q.ker, TD g.val m = m) → scl α m ∈ Z₀ :=
    scale_into_center t h k E.denominator
  refine ⟨D,hD,hi,?_,CentralInflation.kernel hA hD hq hi
      (dual_scalar α) (central_scale t α) hfix,?_⟩
  · intro y hy
    obtain ⟨m,w,hw,he⟩ := H.central_classes E h y.val hy
    exact CentralInflation.image hA hD hq hi (dual_scalar (α^4)) y m
      (asChar t χ ∘ w) (fun d ↦ ⟨w d,hw d,rfl⟩) he
  · intro m hm
    have hh := (mem_invariants _).mp hm
    refine ⟨hfix m (fun g ↦ hh g.val),(mem_invariants _).mpr (fun g ↦ ?_)⟩
    exact ((dual_scalar (r := r) (ε := ε) (b := b) (C := C) α) g m).symm.trans
      (congrArg (scl α) (hh g))

end AtPoint
end BUFM.Polar
#print axioms BUFM.Polar.AtPoint.cohomology_denominator


end
end


-- LocalScopeReverseMark
section


/-! Necessity of the tangent equation for a pair of arbitrary lifts of a marking.
There is no splitting assumption on the coefficient extension. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
namespace BUFM.Polar
open CompactSupport Matrix Pattern Dual Characters Tame Polynomial
universe u
variable {ι Z : Type u} [Fintype ι] [DecidableEq ι] [Group Z]
    {R S B : Type u} [CommRing B] [CommRing R] [CommRing S]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ}
    (e : Conormal.Small B R S)

theorem difference_polynomial {f g : R[X]} {n : ℕ}
    (hf : f ∈ degreeLT R n) (hg : g ∈ degreeLT R n)
    (he : g.map e.pr = f.map e.pr) :
    ∃ k ∈ degreeLT B n, g = f + delta e k := by
  let s : R → B := Function.invFun e.j
  have hs (x : B) : s (e.j x) = x := Function.leftInverse_invFun e.inj x
  have hz : s 0 = 0 := by simpa only [map_zero] using hs 0
  refine ⟨_,degree_transport s hz ((degreeLT R _).sub_mem hg hf),?_⟩
  have h : (g - f).map e.pr = 0 := by rw [Polynomial.map_sub,he,sub_self]
  apply sub_eq_iff_eq_add'.mp
  ext i
  have hh := congrArg (fun q : S[X] ↦ q.coeff i) h
  change ((g - f).map e.pr).coeff i = (0 : S[X]).coeff i at hh
  rw [coeff_map,coeff_zero] at hh
  obtain ⟨x,hx⟩ := (e.exactness _).mp hh
  rw [delta_coeff,coeff_transport,← hx,hs]

variable [IsNoetherianRing R] {x y : Point d ν} {f g : R[X]}

theorem MarkedAt.differentiate (h : MarkedAt x y f) {V W : Space P B}
    (h' : MarkedAt (moveBy e x V) (moveBy e y W) g)
    (he : g.map e.pr = f.map e.pr) :
    ∃ k ∈ degreeLT B (Fintype.card ι),
      condition ((project e).mapMatrix x.mat.val) ((project e).mapMatrix y.mat.val)
        (f.map (project e)) V.val W.val k := by
  obtain ⟨k,hk,rfl⟩ := difference_polynomial e h.degree h'.degree he
  refine ⟨k,hk,?_⟩
  have hq := h'.poly
  rw [moveBy_mat,moveBy_mat,first_order,← add_assoc,← h.poly] at hq
  exact (entries e).put_inj (add_left_cancel hq)

end BUFM.Polar
#print axioms BUFM.Polar.MarkedAt.differentiate


end
end


-- AnyWeightCompared
section





/-! # Comparing the chosen p-adic model with arithmetic inertia

A chosen local parameter has an abstract presentation and a lifting
property for inertia. Its finite tests yield a second presentation whose
inertia subgroup is the image of the actual inertia group.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Demushkin.Primary
open Primes Ordinary Tame
universe u

/-- The original projection may be any maximal pro-p quotient in the
finite-test sense of MaxProP. No identification with the canonical
quotient by the intersection of all test kernels is needed. -/
theorem tests_of_chart {G : Type u} [Group G] [TopologicalSpace G]
    {p : ℕ} (A : AtP p G) : ∃ x : Letters A.H → G, Relator p A.rel x := by
  choose x hx using fun j ↦ A.pro.onto.surjective (A.x j)
  refine ⟨x,?_,?_⟩
  · intro t
    obtain ⟨b,_,hb⟩ := descend_map A.pro.onto t.f (open_iff.mpr t.locally)
      (A.pro.ker t.primary t.f t.locally)
    have e : t.f ∘ x = b ∘ A.x := funext fun j ↦
      (hb (x j)).symm.trans (congrArg b (hx j))
    rw [e,← A.rel.word_map,A.pres.rel,map_one]
  intro F _ _ hp y hy
  obtain ⟨a,ha,he⟩ := A.pres.lift hp y hy
  refine ⟨a.comp A.pr,⟨ha.comp_continuous A.pro.onto.continuous,
    fun j ↦ (congrArg a (hx j)).trans (he j)⟩,?_⟩
  rintro f ⟨hf,ef⟩
  obtain ⟨b,hb,hbe⟩ := descend_map A.pro.onto f (open_iff.mpr hf) (A.pro.ker hp f hf)
  have e : b = a := Marked.determined A.pres.dense (open_iff.mp hb) ha fun j ↦
    (congrArg b (hx j).symm).trans ((hbe (x j)).trans ((ef j).trans (he j).symm))
  exact MonoidHom.ext fun g ↦ (hbe g).symm.trans (DFunLike.congr_fun e _)

variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {p : ℕ} [Fact p.Prime]

/-- Only the tame theorem away from the residue characteristic is used
to produce the actual unramified quotient. -/
theorem arithmetic_model (E : Arithmetic.{u}) (hw : Above w v)
    (A : AtP p (decomp w)) (hq : ∃ m : ℕ, A.q ∣ p^m) (hd : A.D = Sites.degree v) :
    Nonempty (Presentation v w p) := by
  obtain ⟨x,hx⟩ := tests_of_chart A
  have word : LocalWord p v w := ⟨A.H,A.handles,A.positive,A.q,x,hd,hq,hx⟩
  obtain ⟨g,hg⟩ := IntegralLevels.frobenius v w hw
  let z : Primes.Frobenius K := ⟨v,w,g,hg⟩
  have hex : ∃ r : ℕ, r.Prime ∧ below z.v ≠ r := by
    by_cases h : below z.v = 2
    · exact ⟨3,Nat.prime_three,by rw [h]; decide⟩
    exact ⟨2,Nat.prime_two,h⟩
  obtain ⟨r,hr,hne⟩ := hex
  obtain ⟨b,⟨U⟩⟩ := E.theorems.tame K r hr z hne
  exact word.presentation U.σ (unramified U)

end BUFM.PositiveBG.AtCoefficient.Demushkin.Primary

namespace BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
open Polar Reduction PositiveBG PositiveBG.AtCoefficient
universe u
variable {K : Type u} [Field K] [NumberField K] {ι T : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype T] {S : Set (Place K)} {L : Catalogue S T} {p b l : ℕ} [Fact p.Prime]
    {V : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* V.D} {θ : GK K →* V.Dˣ}
    {E : Arithmetic.{u}} {a : PositiveBG.LocalParameters L p b l ι V.D}
    {S₀ : (a.space E).Directions} {τ₀ : (a.space E).WeightIndex → V.Dˣ}
    {D₁ : ∀ v, UnitScalars S₀ τ₀ v}

/-- Every ready family supplies the comparison used in the three
congruence towers, with the very same chosen initial chart. -/
theorem Ready.compared (h : Ready S₀ τ₀ D₁ κ θ) :
    ∀ v, UnitScalars.Compared (a.space E) v := by
  intro v
  let i : overPrime L p := v
  let d := a.prime i
  obtain ⟨m⟩ := Demushkin.Primary.arithmetic_model E (L.above i) d.A d.tor (h.degree v)
  refine ⟨d.tor,m.model,⟨m.units⟩,?_,d.identified.torsion,m.maps⟩
  intro y hy
  obtain ⟨x,hx,he⟩ := d.identified.lift y hy
  exact ⟨⟨x.val,hx⟩,he⟩

end BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Ready.compared


end


-- AnyReadyMarking
section



/-! # The local presentations and ordinary control at the same marking -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 2200000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient DescentPrime Reduction SinglePlace
open Adeles Isobaric.Chamber TameGeometry Catalogue Catalogue.FullSpace Ordinary
open Patch.IntegralModel Patch.Coefficients Patch.IntegralHecke Patch.RawRing Control.Cover
open BUFM.PositiveBG.PlaceRing UnitScalars UnitScalars.DeepAxes
open scoped Classical
universe u

def readyAtEveryMarking (D : DefiniteCatalogue.{u}) (R₁ : ReciprocitySystem.{u})
    (E : Arithmetic.{u}) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {ι Z R T : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Group Z] [Field R] [Fintype T]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {L : Catalogue S T} {p : ℕ} [Fact p.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ψ : Z →* V.Dˣ}
    (J : FieldView K K') {ℓ : ℕ}, PositiveField J ρ → Admissible J S ℓ →
    ∀ (hs : ContainsP S p) (B₀ : Primes.Ground L p ρ)
    {κ : ℤ_[p] →+* V.D} {θ : GK K →* V.Dˣ}, Tate.Normalization κ ρ ψ θ →
    ∀ {b l : ℕ} (a : PositiveBG.LocalParameters L p b l ι V.D)
    [DecidableEq (a.space E).WeightIndex] {S₀ : (a.space E).Directions}
    {τ₀ : (a.space E).WeightIndex → V.Dˣ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k},
    Ready S₀ τ₀ D₁ κ θ → ∀ (c : Coefficient.Comparison V.D),
      letI := Valued.mk' c.A.valuation
      ∀ N : Marking L p ρ (E.primes K p) (FieldLevel.finite L) ∅,
        ∃ _ : DecidableEq N.J,
          (∀ v, UnitScalars.Compared (a.space E) v) ∧
          LocalDefiniteLevels N B₀ S₀ τ₀ D₁ κ θ (D.components J ι) c.j hs ∧
          ∀ {j : ℕ} (hj : OldDepth (a.space E) j) (v₀ : (a.space E).t),
            DeepAxes.ControlledRealization B₀ N D₁ (primaryUnits R₁ (a.space E))
              (oldUnits R₁ hj) κ θ hs c.j (D.components J ι) v₀

variable {D : DefiniteCatalogue.{u}} {E : Arithmetic.{u}} {R₁ : ReciprocitySystem.{u}}

theorem controlAtEveryMarking.ready (H : D.controlAtEveryMarking R₁ E) :
    D.readyAtEveryMarking R₁ E := by
  intro K K' _ _ _ _ _ ι Z R T _ _ _ _ _ _ P d ν ρ S L p _ V _ ψ J ℓ hp ha
  intro hs B₀ κ θ ht b l a _ S₀ τ₀ D₁ hR c
  letI := Valued.mk' c.A.valuation
  intro N
  obtain ⟨dec,hN⟩ := H J hp ha hs B₀ ht a hR c N
  exact ⟨dec,hR.compared,hN⟩

end BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
end
#check @BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.controlAtEveryMarking.ready
#print axioms BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.controlAtEveryMarking.ready


end


-- LocalScopeBlock
section




/-! # Coefficient changes of the actual ordinary block

The matrix relation defining the completed ordinary chart commutes with
coefficient changes. Consequently the quotient rings themselves form
pushouts whenever the ambient formal power series rings do.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Ordinary.BaseChange
open Geometry MvPowerSeries Matrix IsLocalRing
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 190000

section Block
variable {L B G ι : Type u} [CommRing L] [CommRing B] [Fintype ι] [DecidableEq ι]
    [DecidableEq G] (r : Relation G) {d : ι → ℕ} (hd : Function.Injective d) (k : L →+* B)

theorem generators (g : G) :
    (MvPowerSeries.map _ k).mapMatrix ((single L r hd).gen g).val =
      ((single B r hd).gen g).val := by
  change (MvPowerSeries.map _ k).mapMatrix
      (universal L (Function.Embedding.refl (Variables r d)) g).val =
    (universal B (Function.Embedding.refl (Variables r d)) g).val
  rw [universal_val, universal_val]
  ext i j : 1
  change MvPowerSeries.map _ k (matrix L _ g i j) = matrix B _ g i j
  rw [matrix, matrix, Matrix.of_apply, Matrix.of_apply]
  split
  · rw [MvPowerSeries.map_X]
  split
  · split
    · rw [map_add, map_one, MvPowerSeries.map_X]
    · rw [map_one]
  rw [map_zero]

theorem equations :
    Ideal.map (MvPowerSeries.map _ k) (idealOf (single L r hd)) =
      idealOf (single B r hd) := by
  let f := MvPowerSeries.map (Variables r d) k
  have h := maps_word (single L r hd) (M := (single B r hd).gen)
    (f := f) (generators r hd k)
  have e (i j : ι) :
      f ((((single L r hd).rel.word (single L r hd).gen).val - 1) i j) =
        (((single B r hd).rel.word (single B r hd).gen).val - 1) i j := by
    change (f.mapMatrix (_ - 1) : Matrix ι ι _) i j = _
    rw [map_sub, map_one, h]
    rfl
  rw [idealOf, idealOf, Ideal.map_span]
  apply congrArg Ideal.span
  ext z
  constructor
  · rintro ⟨_,⟨i,j,rfl⟩,rfl⟩
    exact ⟨i,j,e i j⟩
  rintro ⟨i,j,rfl⟩
  exact ⟨_,⟨i,j,rfl⟩,e i j⟩

theorem block_pushout (h : Pushout (C (Variables r d) L) k
    (MvPowerSeries.map _ k) (C _ B)) :
    ∃ j, Pushout (base (single L r hd)) k j (base (single B r hd)) := by
  have e := h.descend (Ideal.Quotient.mk_surjective (I := idealOf (single L r hd)))
  rw [Ideal.mk_ker, equations] at e
  exact e

end Block

variable {Λ R K B σ : Type u} [CommRing Λ] [CommRing R] [CommRing K] [CommRing B]
    {l : Λ →+* R} {k : Λ →+* K} {j : R →+* B} {i : K →+* B}

theorem series_of_quotient [IsNoetherianRing R] (hj : Function.Surjective j) :
    Pushout (C σ R) j (MvPowerSeries.map σ j) (C σ B) := by
  let m := MvPowerSeries.map σ j
  have hs : Function.Surjective m := Series.Variables.surjective hj
  refine ⟨MvPowerSeries.map_C j, ?_⟩
  intro V _ a b h
  have hker : RingHom.ker m ≤ RingHom.ker a := by
    rw [Series.Variables.kernel, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, h, RingHom.mem_ker.mp hx, map_zero]
  obtain ⟨u, hu⟩ := factor_map hs hker
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · intro x
    obtain ⟨t,rfl⟩ := hj x
    rw [← MvPowerSeries.map_C]
    exact (hu _).trans (h _)
  rintro w ⟨hw,_⟩
  ext1 x
  obtain ⟨t,rfl⟩ := hs x
  exact (hw _).trans (hu _).symm

theorem attach (h : Pushout l k j i)
    (t : Pushout (C σ R) j (MvPowerSeries.map σ j) (C σ B)) :
    Pushout ((C σ R).comp l) k (MvPowerSeries.map σ j) ((C σ B).comp i) := by
  refine ⟨fun x ↦ (t.comm _).trans (congrArg (C σ B) (h.comm x)), ?_⟩
  intro V _ a b e
  obtain ⟨g,⟨hg,hi⟩,hu⟩ := h.univ (a.comp (C σ R)) b e
  obtain ⟨v,⟨hv,hc⟩,hw⟩ := t.univ a g (fun x ↦ (hg x).symm)
  refine ⟨v,⟨hv,fun x ↦ (hc _).trans (hi x)⟩,?_⟩
  rintro w ⟨hw₁,hw₂⟩
  apply hw
  refine ⟨hw₁, ?_⟩
  have h' : w.comp (C σ B) = g := by
    apply hu
    refine ⟨?_,hw₂⟩
    intro x
    exact (congrArg w (t.comm x).symm).trans (hw₁ _)
  exact DFunLike.congr_fun h'

end BUFM.Ordinary.BaseChange
end

#print axioms BUFM.Ordinary.BaseChange.block_pushout
#print axioms BUFM.Ordinary.BaseChange.attach


end


-- LocalScopeFibre
section





/-! # Ordinary charts over residue fields and their finite extensions

Both base changes are pushouts of rings, including the free flag variables.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Ordinary.BaseChange
open Geometry MvPowerSeries IsLocalRing TameGeometry.TensorCompletion
open scoped TensorProduct
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 190000

variable {Λ R K B : Type u} [CommRing Λ] [CommRing R] [CommRing K] [CommRing B]
    {l : Λ →+* R} {k : Λ →+* K} {j : R →+* B} {i : K →+* B}

theorem surjective (h : Pushout l k j i) (hk : Function.Surjective k) :
    Function.Surjective j := by
  let a := j.rangeRestrict
  let b := i.codRestrict j.range (fun y ↦ by
    obtain ⟨x,rfl⟩ := hk y
    exact ⟨l x,h.comm x⟩)
  obtain ⟨v,⟨hv,hw⟩,_⟩ := h.univ a b (fun x ↦ Subtype.ext (h.comm x))
  have e : j.range.subtype.comp v = RingHom.id B := by
    apply (h.univ j i h.comm).unique
    · exact ⟨fun x ↦ congrArg Subtype.val (hv x),fun y ↦ congrArg Subtype.val (hw y)⟩
    exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
  intro x
  obtain ⟨r,hr⟩ := (v x).property
  exact ⟨r, hr.trans (DFunLike.congr_fun e x)⟩

theorem finite_series [Algebra Λ K] [Module.Free Λ K] [Module.Finite Λ K]
    (h : Pushout l (algebraMap Λ K) j i) (σ : Type u) :
    Pushout (C σ R) j (MvPowerSeries.map σ j) (C σ B) := by
  letI := l.toAlgebra
  letI := j.toAlgebra
  have h₀ : Pushout l (algebraMap Λ K) (firstMap Λ R K) (secondMap Λ R K) := ordinary
  obtain ⟨f,hf,_⟩ := h₀.univ j i h.comm
  obtain ⟨g,hg,_⟩ := h.univ _ _ h₀.comm
  let e : R ⊗[Λ] K ≃+* B := RingEquiv.ofRingHom f g
    (Fibres.Change.inverses h hg hf) (Fibres.Change.inverses h₀ hf hg)
  let a : R ⊗[Λ] K ≃ₗ[R] B :=
    { e.toAddEquiv with
      map_smul' := by
        intro r x
        change f (r • x) = r • f x
        rw [Algebra.smul_def,Algebra.smul_def,map_mul]
        exact congrArg (· * f x) (hf.1 r) }
  haveI := Module.Free.of_equiv a
  haveI := Module.Finite.of_surjective a.toLinearMap a.surjective
  exact TameGeometry.ScalarExtension.pushout (Module.Free.chooseBasis R B) σ

variable {H ι : Type u} [Fintype H] [Fintype ι] [DecidableEq H] [DecidableEq ι]
    {d : ι → ℕ} (hd : Function.Injective d) (q : ℕ)

theorem closed [IsLocalRing Λ] [IsNoetherianRing Λ]
    [IsNoetherianRing (block H q hd Λ)] :
    ∃ j, Pushout (base (standard H q hd Λ)) (residue Λ) j
      (base (standard H q hd (ResidueField Λ))) ∧
      Pushout (chartBase H q hd Λ) (residue Λ) (MvPowerSeries.map (Roots d) j)
        (chartBase H q hd (ResidueField Λ)) := by
  obtain ⟨j,h⟩ := block_pushout (relation H q) hd _ (series_of_quotient
    (residue_surjective (R := Λ)))
  exact ⟨j,h, attach h (series_of_quotient (surjective h residue_surjective))⟩

theorem extended [Algebra Λ K] [Module.Free Λ K] [Module.Finite Λ K] :
    ∃ j, Pushout (base (standard H q hd Λ)) (algebraMap Λ K) j
      (base (standard H q hd K)) ∧
      Pushout (chartBase H q hd Λ) (algebraMap Λ K) (MvPowerSeries.map (Roots d) j)
        (chartBase H q hd K) := by
  obtain ⟨j,h⟩ := block_pushout (relation H q) hd _
    (TameGeometry.ScalarExtension.pushout (Module.Free.chooseBasis Λ K) _)
  exact ⟨j,h, attach h (finite_series h _)⟩

end BUFM.Ordinary.BaseChange
end

#print axioms BUFM.Ordinary.BaseChange.closed
#print axioms BUFM.Ordinary.BaseChange.extended


end


-- LocalScopeObstruction
section


/-! Independence of the obstruction under a different cochain lift and permissible
changes of all reference local lifts. No vanishing hypothesis is used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
namespace BUFM.CompactSupport
universe u
variable {G V M T R D : Type u} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [Group T] [Group R] {A : Action G M} {S : Places G V}
    {E : Extension M T R} (d d' : Lifts A S E) {L : Choices S M}
    [AddCommGroup D] {δ : Action G D} {tr : Trace (W := D) S}

theorem Lifts.difference_relative (he : d.r = d'.r)
    (hl : ∀ v, ∃ x : M, ∃ z ∈ L v, ∀ g, d'.l v g = d.inFrame v x z g) :
    d.error - d'.error ∈ relative A S L := by
  let f (g : G) := E.log (d.s g * (d'.s g)⁻¹)
  have hf (g : G) : d.s g = E.j (f g) * d'.s g :=
    (E.diff (by rw [d.lift,he,d'.lift])).symm
  choose x z hz hg using hl
  refine (correct_iff A S L _).mpr ⟨f,d.lc.comp₂ d'.lc (fun x y ↦ E.log (x*y⁻¹)),x,z,hz,?_,?_⟩
  · funext g k
    have h := d.mul g k
    rw [hf,hf,hf,mul_assoc,← mul_assoc (d'.s g),d'.conj,mul_assoc (E.j _) (d'.s g),
        d'.mul,← mul_assoc (E.j _) (E.j _) (d'.s _),← E.mul,← mul_assoc,← E.mul,
        ← mul_assoc,← E.mul] at h
    have e := E.inj (mul_right_cancel h)
    change d.error.1 g k - d'.error.1 g k = f g + A g (f k) - f (g*k)
    rw [← sub_eq_iff_eq_add.mpr e.symm]
    abel
  · intro v g
    let b : G → M := fun i ↦ f i + d'.error.2 v g
    have h : d.change b (S.i v g) = d.inFrame v (x v) (z v) g := by
      rw [← hg,Lifts.change,hf,d'.restriction,← mul_assoc (E.j (f _)) (E.j _),← E.mul (f _)]
      change E.j (-b (S.i v g)) * (E.j (b (S.i v g)) * d'.l v g) = d'.l v g
      rw [E.neg,inv_mul_cancel_left]
    have eq := (d.change_local b v (x v) (z v) g).mp h
    change d.error.2 v g - d'.error.2 v g = _
    rw [eq]
    unfold b
    abel

variable [IsTopologicalGroup G] [Fintype V] (ht : KillsBounds δ S tr)
    (hA : IsLocallyConstant A) (hD : IsLocallyConstant δ)

omit [Fintype V] in
theorem obstruction_zero_iff {a : Cochain S M} (ha : Cycle A S a) :
    obstruction ht hA hD L ha = 0 ↔
    ∀ y, Selmer A δ S tr L y → pairing A δ S tr a y = 0 := by
  constructor
  · intro he y hy
    exact DFunLike.congr_fun he ⟨_,y,hy,rfl⟩
  · intro he
    apply AddMonoidHom.ext
    rintro ⟨_,y,hy,rfl⟩
    exact he y hy

theorem Lifts.same_obstruction (he : d.r = d'.r)
    (hl : ∀ v, ∃ x : M, ∃ z ∈ L v, ∀ g, d'.l v g = d.inFrame v x z g) :
    obstruction ht hA hD L d.cycle = obstruction ht hA hD L d'.cycle := by
  apply AddMonoidHom.ext
  rintro ⟨_,y,hy,rfl⟩
  have hy' : Selmer A δ S tr L y := hy
  have hm := hy'.orthogonal ht hA hD (d.difference_relative d' he hl)
  have hh := pairing_add_left (A := A) (D := δ) tr (d.error - d'.error) d'.error y
  rw [sub_add_cancel,hm,zero_add] at hh
  exact hh

end BUFM.CompactSupport
#print axioms BUFM.CompactSupport.Lifts.same_obstruction


end
end


-- AllExtensionsAvoid
section



/-! Finite avoidance for arbitrary algebraic extensions of a number field. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section

namespace BUFM.Reduction.Avoidance

open InfiniteGalois IntermediateField Induction Primes
open scoped Topology
universe u v w
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] [NumberField F] {D : Type v} [Group D]

/-- The extension need not have finite degree. Compactness of its absolute
Galois group suffices, since the avoidance subgroup is open. -/
theorem all_extensions (p : ℕ) [Fact p.Prime] {f : GK F →* D} (hf : IsLocallyConstant f) :
    ∃ A : AlgebraicField F, FiniteDimensional F A ∧ IsGalois F A ∧
    ∀ (K : Type u) [Field K] [Algebra F K] (V : FieldView F K),
      V.subfield.fieldRange ⊓ A = ⊥ →
        ((f.comp V.emb).prod (epsilon K p)).range = (f.prod (epsilon F p)).range ∧
        (epsilon K p).ker.map (f.comp V.emb) = (epsilon F p).ker.map f := by
  have hc : Continuous (Primes.cyclotomic F p) :=
    Units.continuous_val.comp (epsilon_continuous F)
  obtain ⟨N,hN,hn,hfull⟩ := preserve (Primes.finite_levels hc) hf
  obtain ⟨hi,ha⟩ := finite_galois hn hN
  refine ⟨fixedField N,hi,ha,?_⟩
  intro K _ _ V he
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  haveI := compact_galois (K := K)
  have hk : IsCompact (V.emb.range : Set (GK F)) := isCompact_range V.continuous
  have hl (g : GK F) : ∃ x : GK K, f (V.emb x) = f g ∧ epsilon K p x = epsilon F p g := by
    obtain ⟨_,⟨x,rfl⟩,hx,hg⟩ := hfull _ hk (sup_top hn V he) g
    exact ⟨x,hx,(V.cyclotomic p x).symm.trans (Units.ext hg)⟩
  constructor
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨V.emb x,Prod.ext rfl (V.cyclotomic p x)⟩
    rintro _ ⟨g,rfl⟩
    obtain ⟨x,hf,he⟩ := hl g
    exact ⟨x,Prod.ext hf he⟩
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨V.emb x,MonoidHom.mem_ker.mpr ((V.cyclotomic p x).trans hx),rfl⟩
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨x,hf,he⟩ := hl g
  exact ⟨x,MonoidHom.mem_ker.mpr (he.trans hg),hf⟩

variable {ι : Type w} {H : ι → Type v} [∀ i, Group (H i)]

/-- The joint map of a family of quotient maps, allowing different target groups. -/
def jointQuotients (f : ∀ i, GK F →* H i) : GK F →* (∀ i, H i) where
  toFun g i := f i g
  map_one' := funext fun i ↦ map_one (f i)
  map_mul' g h := funext fun i ↦ map_mul (f i) g h

/-- A single finite Galois extension works simultaneously for the whole finite
family, for every linearly disjoint algebraic extension and every choice of
algebraic closures. The two equalities concern the same family. -/
theorem joint_algebraic_extensions [Finite ι] (p : ℕ) [Fact p.Prime]
    (f : ∀ i, GK F →* H i) (hf : ∀ i, IsLocallyConstant (f i)) :
    ∃ A : AlgebraicField F, FiniteDimensional F A ∧ IsGalois F A ∧
    ∀ (K : Type u) [Field K] [Algebra F K] [Algebra.IsAlgebraic F K],
      Nonempty (FieldView F K) ∧
      ∀ V : FieldView F K, V.subfield.fieldRange.LinearDisjoint A →
        (((jointQuotients f).comp V.emb).prod (epsilon K p)).range =
          ((jointQuotients f).prod (epsilon F p)).range ∧
        (epsilon K p).ker.map ((jointQuotients f).comp V.emb) =
          (epsilon F p).ker.map (jointQuotients f) := by
  have hc : IsLocallyConstant (jointQuotients f) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have h : ∀ᶠ x in 𝓝 g, ∀ i, f i x = f i g :=
      Filter.eventually_all.mpr fun i ↦ (IsLocallyConstant.iff_eventually_eq _).mp (hf i) g
    exact h.mono fun _ hx ↦ funext hx
  obtain ⟨A,ha,hg,he⟩ := all_extensions p hc
  refine ⟨A,ha,hg,?_⟩
  intro K _ _ _
  exact ⟨⟨⟨IsAlgClosure.equiv F _ _⟩⟩,fun V h ↦ he K V h.inf_eq_bot⟩

end BUFM.Reduction.Avoidance

#print axioms BUFM.Reduction.Avoidance.joint_algebraic_extensions

end
end
