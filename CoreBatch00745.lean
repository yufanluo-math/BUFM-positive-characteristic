import CoreBatch00733
import CoreBatch00247


-- Positive.FiniteCyclicCoordinate
section


/-! # Cyclic coordinates in abelian quotients of a Demushkin group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

abbrev Cyclic.{a} (q : ℕ) := ULift.{a} (Multiplicative (ZMod q))
def gen (q : ℕ) : Cyclic.{u} q := ULift.up (Multiplicative.ofAdd 1)

theorem gen_pow (q m : ℕ) : (gen.{u} q)^m = ULift.up (Multiplicative.ofAdd (m : ZMod q)) := by
  apply MulEquiv.ulift.injective
  rw [map_pow]
  change Multiplicative.ofAdd (1 : ZMod q) ^ m = _
  rw [← ofAdd_nsmul,nsmul_eq_mul,mul_one]
  rfl

theorem gen_eq (q m : ℕ) : (gen.{u} q)^m = 1 ↔ q ∣ m := by
  rw [gen_pow]
  exact ULift.up_inj.trans ((Multiplicative.ofAdd.injective.eq_iff).trans
    (ZMod.natCast_zmod_eq_zero_iff_dvd m q))

theorem generated [NeZero q] (y : Cyclic.{u} q) : ∃ m : ℕ, gen q ^ m = y := by
  refine ⟨y.down.toAdd.val,?_⟩
  rw [gen_pow,ZMod.natCast_zmod_val]
  rfl

variable {m : ℕ}

theorem primary (hq : q ∣ p^m) : IsPGroup p (Cyclic.{u} q) := by
  haveI : NeZero q := ⟨ne_zero_of_dvd_ne_zero (pow_ne_zero m (Fact.out : p.Prime).ne_zero) hq⟩
  intro x
  obtain ⟨i,rfl⟩ := generated x
  exact ⟨m,by rw [pow_right_comm,(gen_eq _ _).mpr hq,one_pow]⟩

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.LiftCyclicGenerator
section


/-! # Maps out of a cyclic coordinate with prescribed generator image -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

theorem image_of_gen {y : C} (h : y^q = 1) :
    ∃ f : Cyclic.{u} q →* C, f (gen q) = y := by
  let g := zmultiplesHom (Additive C) (Additive.ofMul y)
  have he : g (q:ℤ) = 0 := by
    unfold g
    rw [zmultiplesHom_apply,natCast_zsmul,← ofMul_pow,h]
    rfl
  let f := ZMod.lift q ⟨g,he⟩
  have hf : f 1 = Additive.ofMul y := by
    have h₁ := ZMod.lift_coe q ⟨g,he⟩ (1:ℤ)
    rw [Int.cast_one] at h₁
    exact h₁.trans (by change g 1 = _; simp [g])
  let m : Multiplicative (ZMod q) →* C := f.toMultiplicative
  refine ⟨m.comp (MulEquiv.ulift.toMonoidHom : Cyclic.{u} q →* _),?_⟩
  exact hf

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.DemushkinCoordinates
section


/-! # Independent torsion and free coordinates from a one-relator presentation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

omit [Fintype H] [DecidableEq H] in
theorem abelian_word (r : Relation H) (a : H → C) :
    r.word a = a r.torsion ^ r.q := by
  have he : Relation.handles a r.pairs = 1 := by
    induction r.pairs with
    | nil => rfl
    | cons p t ih =>
      rw [Relation.handles,ih,mul_one,Relation.bracket_of_commute _ _ (mul_comm _ _)]
  rw [Relation.word,he,mul_one]

structure Axes (p : ℕ) (r : Relation H) (x : H → Δ) where
  tor : Δ →* Cyclic.{u} r.q
  continuous : IsLocallyConstant tor
  on_tor : ∀ j, tor (x j) = if j = r.torsion then gen r.q else 1
  free : {j : H // j ≠ r.torsion} → ∀ m : ℕ, Δ →* Cyclic.{u} (p^m)
  locally : ∀ j m, IsLocallyConstant (free j m)
  on_free : ∀ j m k, free j m (x k) = if k = j.val then gen (p^m) else 1

omit [Fintype H] in
theorem axes (h : Presented p r x) (hq : ∃ m : ℕ, r.q ∣ p^m) : Nonempty (Axes p r x) := by
  obtain ⟨m,hm⟩ := hq
  haveI : NeZero r.q :=
    ⟨ne_zero_of_dvd_ne_zero (pow_ne_zero m (Fact.out : p.Prime).ne_zero) hm⟩
  obtain ⟨t,ht,et⟩ := h.lift (primary.{u} hm)
    (fun k ↦ if k = r.torsion then gen _ else 1)
    (by rw [abelian_word,if_pos rfl]; exact (gen_eq _ _).mpr (dvd_refl _))
  choose a ha ea using fun (j : {j // j ≠ r.torsion}) (n : ℕ) ↦
    h.lift (primary.{u} (dvd_refl (p^n)))
      (fun k ↦ if k = j.val then gen _ else 1)
      (by rw [abelian_word,if_neg (Ne.symm j.prop),one_pow])
  exact ⟨t,ht,et,a,ha,ea⟩

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.TorsionFreeCoordinates
section


/-! # Testing at increasing exponents excludes all p-power torsion on the free axes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

namespace Axes
variable (A : Axes p r x) (h : Presented p r x)

omit [Fintype H]

variable {m n : ℕ}
include h

omit [Fact p.Prime] in
theorem reduce_free (f : Cyclic.{u} (p^m) →* Cyclic.{u} (p^n))
    (hf : f (gen _) = gen _) (j : {j // j ≠ r.torsion}) :
    f.comp (A.free j m) = A.free j n := by
  apply Marked.determined h.dense ((A.locally j m).comp f) (A.locally j n)
  intro k
  rw [MonoidHom.comp_apply,A.on_free,A.on_free]
  split
  · exact hf
  exact map_one f

theorem torsion_free (g : Δ) (j : {j // j ≠ r.torsion}) (k : ℕ)
    (hg : ∀ m, A.free j m g ^ p^k = 1) (n : ℕ) :
    A.free j n g = 1 := by
  have hd : p^n ∣ p^(n+k) := pow_dvd_pow _ (by omega)
  obtain ⟨f,hf⟩ := image_of_gen (C:=Cyclic.{u} (p^n)) ((gen_eq _ _).mpr hd)
  obtain ⟨a,ha⟩ := generated (A.free j (n+k) g)
  have he := hg (n+k)
  rw [← ha,← pow_mul,gen_eq,pow_add] at he
  have hc : p^n ∣ a := (mul_dvd_mul_iff_right (pow_ne_zero k (Fact.out : p.Prime).ne_zero)).mp he
  rw [← A.reduce_free h f hf j,MonoidHom.comp_apply,← ha,map_pow,hf]
  exact (gen_eq _ _).mpr hc

end Axes

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.OneCoordinateAtATime
section


/-! # Each cyclic coordinate controls the contribution of a single generator -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

namespace Axes
variable (A : Axes p r x) (h : Presented p r x)

omit [Fintype H]

def Agree (y z : Δ) : Prop :=
  A.tor y = A.tor z ∧ ∀ j m, A.free j m y = A.free j m z

include h
omit [Fact p.Prime] in
theorem one_axis (f : Δ →* C) (hp : IsPGroup p C) (i : H) :
    ∃ d : Δ →* C, IsLocallyConstant d ∧
    (∀ k, d (x k) = if k = i then f (x k) else 1) ∧
    ∀ y z, A.Agree y z → d y = d z := by
  by_cases hi : i = r.torsion
  · subst i
    have hf : f (x r.torsion) ^ r.q = 1 := by
      rw [← Function.comp_apply (f:=f) (g:=x),← abelian_word,← r.word_map,h.rel,map_one]
    obtain ⟨b,hb⟩ := image_of_gen hf
    refine ⟨b.comp A.tor,A.continuous.comp b,?_,fun _ _ he ↦ congrArg b he.1⟩
    intro k
    rw [MonoidHom.comp_apply,A.on_tor]
    split
    · subst k
      exact hb
    exact map_one _
  obtain ⟨n,hn⟩ := hp (f (x i))
  obtain ⟨b,hb⟩ := image_of_gen hn
  let j : {j // j ≠ r.torsion} := ⟨i,hi⟩
  refine ⟨b.comp (A.free j n),(A.locally j n).comp b,?_,
    fun _ _ he ↦ congrArg b (he.2 j n)⟩
  intro k
  rw [MonoidHom.comp_apply,A.on_free]
  simp only [j]
  split
  · subst k
    exact hb
  exact map_one _

end Axes

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.CharactersFromAxes
section


/-! # Finite abelian characters are determined by the Demushkin coordinates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

namespace Axes
variable (A : Axes p r x) (h : Presented p r x)

omit [Fintype H]

open Filter
include h

omit [Fact p.Prime] in
theorem determines [Fintype H] {y z : Δ} (e : A.Agree y z)
    (hp : IsPGroup p C) (f : Δ →* C) (hf : IsLocallyConstant f) : f y = f z := by
  choose a ha he hi using fun i ↦ A.one_axis h f hp i
  have hc : IsLocallyConstant (⇑(∏ i, a i)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [eventually_all.mpr fun i ↦ (ha i).eventually_eq g] with z hz
    rw [MonoidHom.finset_prod_apply,MonoidHom.finset_prod_apply]
    exact Finset.prod_congr rfl fun i _ ↦ hz i
  have hm : (∏ i, a i) = f := by
    apply Marked.determined h.dense hc hf
    intro k
    rw [MonoidHom.finset_prod_apply]
    simp [he]
  rw [← hm,MonoidHom.finset_prod_apply,MonoidHom.finset_prod_apply]
  exact Finset.prod_congr rfl fun i _ ↦ hi i _ _ e

end Axes

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.FreeCoordinateRange
section


/-! # The free part as the simultaneous range of the finite cyclic coordinates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

namespace Axes
variable (A : Axes p r x) (h : Presented p r x)

omit [Fintype H]

abbrev ProductGroup (p : ℕ) (r : Relation H) :=
  {j // j ≠ r.torsion} → (m : ℕ) → Cyclic.{u} (p^m)

def coordinates : Δ →* ProductGroup p r where
  toFun g j m := A.free j m g
  map_one' := funext fun j ↦ funext fun m ↦ map_one (A.free j m)
  map_mul' y z := funext fun j ↦ funext fun m ↦ map_mul (A.free j m) y z

def ab : Δ →* Cyclic.{u} r.q × A.coordinates.range :=
  A.tor.prod A.coordinates.rangeRestrict

omit [Fact p.Prime] in
theorem read : A.ab (x r.torsion) = (gen _,1) := by
  apply Prod.ext
  · exact (A.on_tor _).trans (if_pos rfl)
  apply Subtype.ext
  funext j m
  exact (A.on_free _ _ _).trans (if_neg (Ne.symm j.prop))

omit [Fact p.Prime] in
theorem onto [NeZero r.q] : Function.Surjective A.ab := by
  rintro ⟨d,e⟩
  obtain ⟨g,hg⟩ := e.prop
  obtain ⟨n,hn⟩ := generated (d * (A.tor g)⁻¹)
  refine ⟨x r.torsion ^ n * g,?_⟩
  rw [map_mul,map_pow,A.read]
  apply Prod.ext
  · change gen _ ^ n * A.tor g = _
    rw [hn,inv_mul_cancel_right]
  change 1 ^ n * A.coordinates.rangeRestrict g = e
  rw [one_pow,one_mul]
  exact Subtype.ext hg

include h in
theorem no_torsion (u : A.coordinates.range) (n : ℕ) (h₀ : u ^ p^n = 1) : u = 1 := by
  obtain ⟨g,hg⟩ := u.prop
  apply Subtype.ext
  rw [← hg]
  funext j m
  apply A.torsion_free h g j n _ m
  intro t
  have he : u.val ^ p^n = 1 := congrArg Subtype.val h₀
  rw [← hg] at he
  exact congrFun (congrFun he j) t

end Axes

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.TestFreeCoordinate
section


/-! # Finite tests on the free part and descent from the original local group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

namespace Axes
variable (A : Axes p r x) (h : Presented p r x)

omit [Fintype H]

def projection (j : {j // j ≠ r.torsion}) (m : ℕ) :
    A.coordinates.range →* Cyclic.{u} (p^m) where
  toFun e := e.val j m
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fact p.Prime] in
theorem separates (y : A.coordinates.range) (hy : y ≠ 1) :
    ∃ j m, A.projection j m y ≠ 1 := by
  by_contra! h
  apply hy
  exact Subtype.ext (funext fun j ↦ funext fun m ↦ h j m)

variable {π : G →* Δ}

omit [Fact p.Prime] in
theorem factor [Finite C] (hπ : MaxProP p π) (hp : IsPGroup p C) (f : G →* C)
    (hf : IsLocallyConstant f) :
    ∃ d : Δ →* C, IsLocallyConstant d ∧ ∀ y, d (π y) = f y := by
  let a := Function.surjInv hπ.onto.surjective
  have ha : Function.RightInverse a π := Function.surjInv_eq _
  let g : {g : G →* C // π.ker ≤ g.ker} := ⟨f,hπ.ker hp f hf⟩
  let d := MonoidHom.liftOfRightInverse π a ha g
  have he : d.comp π = f := MonoidHom.liftOfRightInverse_comp π a ha g
  refine ⟨d,?_,fun y ↦ DFunLike.congr_fun he y⟩
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro t
  rw [← hπ.onto.isOpen_preimage]
  change IsOpen ((d.comp π) ⁻¹' {t})
  rw [he]
  exact hf.isOpen_fiber _

include h in
omit [Fact p.Prime] in
theorem universal [Fintype H] (hπ : MaxProP p π) (s t : G)
    (he : A.ab (π s) = A.ab (π t)) : EquivalentAt p s t := by
  intro C _ _ hp f hf
  obtain ⟨d,hd,ed⟩ := factor hπ hp f hf
  have ha : A.Agree (π s) (π t) :=
    ⟨congrArg Prod.fst he,fun j m ↦ congrArg (fun u ↦ u.2.val j m) he⟩
  rw [← ed,← ed t,A.determines h ha hp d hd]

end Axes

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.DemushkinReciprocity
section


/-! # Splitting the torsion factor off the maximal abelian pro-p quotient -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

namespace Axes
variable (A : Axes p r x) (h : Presented p r x) {π : G →* Δ}
    {I : Type u} [Group I] (σ : I →* G) (z : I)
    (hz : π (σ z) = x r.torsion)

include hz
omit [Fintype H] [Fact p.Prime] [TopologicalSpace G] in
theorem from_inertia [NeZero r.q] (d : Cyclic.{u} r.q) :
    ∃ t : I, A.ab (π (σ t)) = (d,1) := by
  obtain ⟨m,rfl⟩ := generated d
  exact ⟨z^m,by rw [map_pow,map_pow,hz,map_pow,A.read]; exact Prod.ext rfl (one_pow m)⟩

include h in
theorem split [NeZero r.q] (hπ : MaxProP p π) :
    ∃ D : Ordinary.Reciprocity p σ (Cyclic.{u} r.q) A.coordinates.range,
      Function.Surjective D.ab := by
  choose root hroot using A.from_inertia σ z hz
  refine ⟨⟨A.ab.comp π,root,hroot,A.no_torsion h,?_,A.universal h hπ⟩,
    A.onto.comp hπ.onto.surjective⟩
  intro y hy
  obtain ⟨j,m,hm⟩ := A.separates y hy
  exact ⟨Cyclic.{u} (p^m),inferInstance,inferInstance,primary (dvd_refl _),
    A.projection j m,(A.locally j m).comp_continuous hπ.onto.continuous,hm⟩

end Axes

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.AbelianFromPresentation
section


/-! # Local abelian data deduced from the pro-p presentation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary Primes
namespace AtCoefficient
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w : RootIdeal K}

omit [NumberField K] in
theorem Presentation.abelian (M : Presentation v w p) : Nonempty (Abelian w p) := by
  obtain ⟨A⟩ := Demushkin.axes M.model.pres M.q
  obtain ⟨z,hz⟩ := M.lift _ M.tor
  obtain ⟨m,hm⟩ := M.q
  haveI : NeZero M.model.rel.q :=
    ⟨ne_zero_of_dvd_ne_zero (pow_ne_zero m (Fact.out : p.Prime).ne_zero) hm⟩
  obtain ⟨D,hD⟩ := A.split M.model.pres (incl w) z hz M.model.pro
  exact ⟨⟨_,_,D,hD,Demushkin.primary hm⟩⟩

def Presentations.{a} :=
  ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (v : Place K) (w : RootIdeal K), Above w v → (p : OK K) ∈ v.val →
    (∃ z : AlgebraicClosure K, IsPrimitiveRoot z (p^2) ∧ ∀ g ∈ decomp w, actOn g z = z) →
    Nonempty (Presentation v w p)

theorem Presentations.local_laws (h : Presentations.{u}) : LocalLaws.{u} := by
  intro K _ _ p _ v w hw hv hz
  obtain ⟨A⟩ := h K p v w hw hv hz
  exact ⟨⟨A⟩,A.abelian⟩

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.UnramifiedCoordinates
section



/-! # Finite unramified degrees and the Frobenius coordinate -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

variable {A : AtP p G} {b : A.FreeLetters} {n : ℕ}

/-- The unramified pro-p quotient, recorded at all finite degrees. -/
structure Degree (A : AtP p G) where
  d : ∀ m : ℕ, A.Δ →* Cyclic.{u} (p^m)
  locally : ∀ m, IsLocallyConstant (d m)
  frobenius : ∀ m, d m A.z = gen _
  kernel : ∀ y, y ∈ A.I ↔ ∀ m, d m y = 1

theorem coprime_generator {k : ℕ} (h : ¬ p ∣ k) (m : ℕ) :
    ∃ a : ℕ, (gen.{u} (p^m) ^ k)^a = gen (p^m) := by
  let u := ZMod.unitOfCoprime k
    (Nat.Coprime.pow_right m ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h).symm)
  refine ⟨u.inv.val,?_⟩
  rw [← pow_mul,gen_pow,Nat.cast_mul,ZMod.natCast_zmod_val]
  have he : (k : ZMod (p^m)) * u.inv = 1 := u.val_inv
  rw [he]
  rfl

namespace Degree
variable (U : Degree A)

omit [Fact p.Prime] in
theorem transition (m n : ℕ) (f : Cyclic.{u} (p^m) →* Cyclic.{u} (p^n))
    (hf : f (gen _) = gen _) :
    f.comp (U.d m) = U.d n := by
  apply Marked.determined A.cyclic ((U.locally m).comp f) (U.locally n)
  rintro ⟨y,hy|rfl⟩
  · change f (U.d m y) = U.d n y
    rw [(U.kernel y).mp hy,(U.kernel y).mp hy,map_one]
  change f (U.d m A.z) = U.d n A.z
  rw [U.frobenius,U.frobenius,hf]
end Degree

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.PrimitiveUnramifiedLetter
section


/-! # One of the free letters generates every unramified p-quotient -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

variable {A : AtP p G} {b : A.FreeLetters} {n : ℕ}

namespace Degree
variable (U : Degree A)

def Primitive (b : A.FreeLetters) := U.d 1 (A.x b.val) ≠ 1

theorem exists_primitive (ht : A.tor ∈ A.I) : ∃ b, U.Primitive b := by
  by_contra! h
  have he : U.d 1 = 1 := by
    apply Marked.determined A.pres.dense (U.locally 1) (IsLocallyConstant.const _)
    intro i
    by_cases hi : i = A.rel.torsion
    · subst i
      exact (U.kernel A.tor).mp ht 1
    exact Classical.byContradiction (h ⟨i,hi⟩)
  have hx : gen.{u} (p^1) ^ 1 = 1 := by
    rw [pow_one (gen.{u} (p^1)),← U.frobenius,he,MonoidHom.one_apply]
  rw [gen_eq,pow_one] at hx
  exact (Fact.out : p.Prime).not_dvd_one hx

variable {U}

theorem Primitive.power (h : U.Primitive b) (m : ℕ) :
    ∃ a : ℕ, U.d m (A.x b.val) ^ a = gen _ := by
  by_cases hm : m = 0
  · subst m
    exact ⟨0,(pow_zero _).trans (((gen_eq.{u} (p^0) 1).mpr (by simp)).symm.trans (pow_one _))⟩
  obtain ⟨f,hf⟩ := image_of_gen
    ((gen_eq.{u} (p^1) (p^m)).mpr (pow_dvd_pow _ (by omega)))
  obtain ⟨k,hk⟩ := generated (U.d m (A.x b.val))
  rw [← hk]
  apply coprime_generator
  intro hd
  apply h
  rw [← U.transition m 1 f hf, MonoidHom.comp_apply,← hk,map_pow,hf,gen_eq,pow_one]
  exact hd

end Degree

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.AdjustmentByPowers
section


/-! # Simultaneous adjustment into inertia by a limit of powers -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

variable {A : AtP p G} {b : A.FreeLetters} {n : ℕ}

namespace Degree
variable (U : Degree A)

variable {U}

def powers (g : Δ) := closure (Set.range (fun i : ℕ ↦ g ^ i))

theorem Primitive.approx (h : U.Primitive b) (m : ℕ) (g : A.Δ) :
    ∃ a : ℕ, U.d m ((A.x b.val) ^ a) = U.d m g := by
  obtain ⟨n,hn⟩ := h.power m
  obtain ⟨k,hk⟩ := generated (U.d m g)
  exact ⟨n*k,by rw [map_pow,pow_mul,hn,hk]⟩

theorem Primitive.adjust [CompactSpace A.Δ] (h : U.Primitive b) (g : A.Δ) :
    ∃ a ∈ powers (A.x b.val), g * a⁻¹ ∈ A.I := by
  let t (m : ℕ) := powers (A.x b.val) ∩ {y | U.d m y = U.d m g}
  have hc m : IsClosed (t m) := isClosed_closure.inter ((U.locally _).isClosed_fiber _)
  have hn m : (t m).Nonempty := by
    obtain ⟨i,hi⟩ := h.approx m g
    exact ⟨_,subset_closure ⟨i,rfl⟩,hi⟩
  have hd (m : ℕ) : t (m+1) ⊆ t m := by
    obtain ⟨f,hf⟩ := image_of_gen
      ((gen_eq.{u} (p^m) (p^(m+1))).mpr (pow_dvd_pow _ (by omega)))
    rintro x ⟨hx,hx'⟩
    exact ⟨hx,show U.d m x = U.d m g by
      rw [← U.transition _ _ f hf]
      exact congrArg f (show U.d (m+1) x = U.d (m+1) g from hx')⟩
  obtain ⟨a,ha⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hd hn (hc 0).isCompact hc
  have H := Set.mem_iInter.mp ha
  refine ⟨a,(H 0).1,(U.kernel _).mpr fun m ↦ ?_⟩
  rw [map_mul,map_inv,show U.d m a = U.d m g from (H m).2,mul_inv_cancel]

end Degree

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.InertialGenerators
section


/-! # Generators in inertia obtained by removing one free letter -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

variable {A : AtP p G} {b : A.FreeLetters} {n : ℕ}

namespace Degree
variable (U : Degree A)

omit [Fact p.Prime] in
theorem power_agreement {f h : Δ →* C} (hf : IsLocallyConstant f) (hh : IsLocallyConstant h)
    {g y : Δ} (he : f g = h g) (hy : y ∈ powers g) : f y = h y := by
  have h' : IsClosed {x | f x = h x} := by
    have ht : {x | f x = h x} = {x | f x * (h x)⁻¹ = 1} := by
      ext x
      exact mul_inv_eq_one.symm
    rw [ht]
    exact (hf.mul (hh.comp Inv.inv)).isClosed_fiber 1
  exact closure_minimal (by
    rintro _ ⟨i,rfl⟩
    change f (_^_) = h (_^_)
    rw [map_pow,he,map_pow]) h' hy

omit [Fact p.Prime] in
theorem remaining (b : A.FreeLetters) :
    Nonempty (Fin A.D ≃ {j : A.FreeLetters // j ≠ b}) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  have hc := A.letters_count
  rw [Fintype.card_option,Fintype.card_fin] at hc
  rw [Fintype.card_fin,Fintype.card_subtype_compl (fun j ↦ j = b),hc]
  simp

/-- All finite abelian p-group tests are allowed here. -/
structure InertiaBasis (A : AtP p G) where
  y : Fin A.D → A.I
  root : A.tor ∈ A.I
  detects : ∀ {C : Type u} [CommGroup C], IsPGroup p C →
    ∀ f : A.Δ →* C, IsLocallyConstant f → f A.tor = 1 →
      (∀ j, f (y j).val = 1) → ∀ g ∈ A.I, f g = 1

end Degree

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.UnramifiedOnLetter
section


/-! # Unramified characters with arbitrary p-primary value on the distinguished letter -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

variable {A : AtP p G} {b : A.FreeLetters} {n : ℕ}

namespace Degree
variable (U : Degree A)

variable {U}

theorem Primitive.assign (h : U.Primitive b) (hp : IsPGroup p C) (c : C) :
    ∃ f : A.Δ →* C, IsLocallyConstant f ∧ f (A.x b.val) = c ∧ ∀ y ∈ A.I, f y = 1 := by
  obtain ⟨m,hm⟩ := hp c
  obtain ⟨φ,hφ⟩ := image_of_gen hm
  obtain ⟨n,hn⟩ := h.power m
  let f := (φ.comp (U.d m)) ^ n
  have ht (y) : f y = φ ((U.d m y)^n) := by
    rw [map_pow]
    exact MonoidHom.pow_apply _ _ _
  refine ⟨f,?_,(ht _).trans (by rw [hn,hφ]),?_⟩
  · rw [show (⇑f) = (fun u ↦ φ (u^n)) ∘ (U.d m) from funext ht]
    exact (U.locally m).comp _
  intro y hy
  rw [ht,(U.kernel _).mp hy,one_pow,map_one]

abbrev Others (b : A.FreeLetters) := {j : A.FreeLetters // j ≠ b}

omit [Fact p.Prime] in
theorem determine {f d : A.Δ →* C} (hf : IsLocallyConstant f) (hd : IsLocallyConstant d)
    (ht : f A.tor = d A.tor) (hb : f (A.x b.val) = d (A.x b.val))
    (he : ∀ j : Others b, f (A.x j.val.val) = d (A.x j.val.val)) :
    f = d := by
  apply Marked.determined A.pres.dense hf hd
  intro i
  by_cases h : i = A.rel.torsion
  · subst i
    exact ht
  by_cases h' : (⟨i,h⟩ : A.FreeLetters) = b
  · rw [show i = b.val from congrArg Subtype.val h']
    exact hb
  exact he ⟨⟨i,h⟩,h'⟩

end Degree

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.PrimaryTests
section


/-! # Finite p-group tests and the maximal pro-p quotient -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
variable {p q : ℕ} [Fact p.Prime] {Δ G H C : Type u} [Group Δ] [TopologicalSpace Δ]
    [Group G] [TopologicalSpace G] [Fintype H] [DecidableEq H]
    [CommGroup C] {r : Relation H} {x : H → Δ}

open Topology
namespace Primary
variable {T : Type u} [Group T]

structure Test (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] where
  T : Type u
  [group : Group T]
  [finite : Finite T]
  primary : IsPGroup p T
  f : G →* T
  locally : IsLocallyConstant f

attribute [instance] Test.group Test.finite

omit [Fact p.Prime] [TopologicalSpace G] in
theorem product (h : IsPGroup p G) (k : IsPGroup p T) : IsPGroup p (G × T) := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := h x
  obtain ⟨b,hb⟩ := k y
  refine ⟨a+b,Prod.ext ?_ ?_⟩
  · change x^(p^(a+b)) = 1
    rw [pow_add,pow_mul,ha,one_pow]
  change y^(p^(a+b)) = 1
  rw [add_comm,pow_add,pow_mul,hb,one_pow]

def N (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] : Subgroup G :=
  ⨅ h : Test p G, h.f.ker

instance : (N p G).Normal := by
  constructor
  intro a ha b
  rw [N,Subgroup.mem_iInf] at ha ⊢
  exact fun i ↦ (inferInstance : i.f.ker.Normal).conj_mem a (ha i) b

abbrev Q (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] := G ⧸ N p G

abbrev π (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] : G →* Q p G :=
  QuotientGroup.mk' (N p G)

omit [Fact p.Prime] in
theorem max_pro : MaxProP p (π p G) where
  onto := QuotientGroup.isQuotientMap_mk (N p G)
  ker {T} _ _ hp f hf := by
    rw [QuotientGroup.ker_mk']
    exact iInf_le (fun h : Test p G ↦ h.f.ker) ⟨T,hp,f,hf⟩

omit [Fact p.Prime] in
theorem indistinguishable (a b : G) :
    π p G a = π p G b ↔ ∀ t : Test p G, t.f a = t.f b := by
  change (↑a : Q p G) = ↑b ↔ _
  simp only [QuotientGroup.eq,N,Subgroup.mem_iInf,MonoidHom.mem_ker,map_mul,
    map_inv,inv_mul_eq_one]

end Primary
end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end
