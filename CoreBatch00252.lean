import CoreBatch00247
import CoreBatch00202
import CoreBatch00209
import CoreBatch00198
import BUFM.CyclicDescent
import BUFM.LevelClasses
import CoreBatch00103


-- Positive.InertiaComparison
section


/-! # Comparing two presentations on the actual inertia group -/
noncomputable section
namespace BUFM.Ordinary.AtP
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {G C I : Type u} [Group G] [TopologicalSpace G]
    {A B : AtP p G} [CommGroup C] [Finite C] [Group I] {σ : I →* G}

open Tame

/-- The first model only has to lift a set of inertia generators to
actual inertia. A second model computes the unramified quotient. -/
structure Comparison (A B : AtP p G) (σ : I →* G) : Prop where
  lift : ∀ y ∈ A.I, ∃ x, A.pr (σ x) = y
  torsion : A.tor ∈ A.I
  maps : ∀ x, B.inInertia (σ x)

theorem unramified_values (U : B.UnitGroup) (hc : IsPGroup p C) (c : C) :
    ∃ f : B.Δ →* C, IsLocallyConstant f ∧ f B.z = c ∧ ∀ x ∈ B.I, f x = 1 := by
  obtain ⟨f,hf,ht,hz,he⟩ := U.prescribe hc c (fun _ ↦ 1)
  refine ⟨f,hf,hz,?_⟩
  intro x hx
  obtain ⟨a,rfl⟩ := B.pro.onto.surjective x
  exact U.total (f := f.comp B.pr) (h := 1) (hf.comp_continuous B.pro.onto.continuous)
    (IsLocallyConstant.const _) (fun _ ↦ hc _) (fun _ ↦ hc _) (U.root_trivial hc hf ht) he a hx

theorem Comparison.family (b : Comparison A B σ) (U : B.UnitGroup) (hc : IsPGroup p C) :
    ∃ f : C → A.Δ →* C, (∀ c, IsLocallyConstant (f c)) ∧
      (∀ c x, f c (A.pr (σ x)) = 1) ∧ Function.Injective f := by
  choose h hh hz he using fun c : C ↦ unramified_values U hc c
  have hs (c : C) := (hh c).comp_continuous B.pro.onto.continuous
  choose f hf ef using fun c : C ↦ descend_map A.pro.onto ((h c).comp B.pr)
    (open_iff.mpr (hs c)) (A.pro.ker hc _ (hs c))
  refine ⟨f,fun c ↦ open_iff.mp (hf c),fun c x ↦ (ef c _).trans (he _ _ (b.maps x)),?_⟩
  intro c d hcd
  obtain ⟨z,hz'⟩ := B.pro.onto.surjective B.z
  have hv : h c (B.pr z) = h d (B.pr z) :=
    (ef c z).symm.trans ((DFunLike.congr_fun hcd _).trans (ef d z))
  rwa [hz',hz,hz] at hv

end BUFM.Ordinary.AtP

end
end


-- Positive.AdjustUnramified
section


/-! # Adjusting the value of the unramified letter without changing inertia -/
noncomputable section
namespace BUFM.Ordinary.AtP
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {G C I : Type u} [Group G] [TopologicalSpace G]
    {A B : AtP p G} [CommGroup C] [Finite C] [Group I] {σ : I →* G}

open Tame
variable (b : Comparison A B σ) (U : B.UnitGroup) (S : A.UnitGroup) (hc : IsPGroup p C)

include b U hc

theorem Comparison.adjust (c : C) :
    ∃ f : A.Δ →* C, IsLocallyConstant f ∧ f A.z = c ∧
      (∀ x, f (A.pr (σ x)) = 1) ∧ ∀ y ∈ A.I, f y = 1 := by
  obtain ⟨f,hf,ht,hi⟩ := b.family U hc
  have hv : Function.Injective (fun a ↦ f a A.z) := by
    intro a d had
    apply hi
    apply Marked.determined A.cyclic (hf a) (hf d)
    rintro ⟨i,h|rfl⟩
    · obtain ⟨x,rfl⟩ := b.lift _ h
      exact (ht a x).trans (ht d x).symm
    exact had
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hv c
  refine ⟨f a,hf a,ha,ht a,?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := b.lift y hy
  exact ht a x

include S

theorem Comparison.agree {f g : A.Δ →* C}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (hf' : f A.tor = 1) (hg' : g A.tor = 1)
    (hu : ∀ i, f (A.pr (S.atUnit i)) = g (A.pr (S.atUnit i))) :
    ∀ x, f (A.pr (σ x)) = g (A.pr (σ x)) := by
  obtain ⟨d,hd,hz,he,hI⟩ := b.adjust U hc (f A.z / g A.z)
  have eq : f = d*g := by
    apply S.unique_finite hc hf (hd.mul hg) hf'
    · rw [MonoidHom.mul_apply,hI _ b.torsion,hg',one_mul]
    · rw [MonoidHom.mul_apply,hz,div_mul_cancel]
    intro i
    rw [MonoidHom.mul_apply,hI _ (S.inert _),one_mul,hu]
  intro x
  rw [eq,MonoidHom.mul_apply,he,one_mul]

end BUFM.Ordinary.AtP

end
end


-- Positive.InertialDetermination
section


/-! # Free coordinates determine finite abelian characters on inertia -/
noncomputable section
namespace BUFM.Ordinary.AtP
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {G C I : Type u} [Group G] [TopologicalSpace G]
    {A B : AtP p G} [CommGroup C] [Finite C] [Group I] {σ : I →* G}

open Tame
variable (b : Comparison A B σ) (U : B.UnitGroup) (S : A.UnitGroup) (hc : IsPGroup p C)

include b U S hc

theorem Comparison.determined {f g : G →* C}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (hf' : f A.gen = 1) (hg' : g A.gen = 1)
    (hu : ∀ i, f (S.atUnit i) = g (S.atUnit i)) :
    f.comp σ = g.comp σ := by
  obtain ⟨m,hm,em⟩ := descend_map A.pro.onto f (open_iff.mpr hf) (A.pro.ker hc f hf)
  obtain ⟨l,hl,el⟩ := descend_map A.pro.onto g (open_iff.mpr hg) (A.pro.ker hc g hg)
  have e := b.agree U S hc (open_iff.mp hm) (open_iff.mp hl)
    (by rw [← A.gen_eq,em,hf']) (by rw [← A.gen_eq,el,hg']) (fun i ↦ by rw [em,el,hu])
  ext x
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← em,← el,e]

theorem Comparison.kills {f : G →* C} (hf : IsLocallyConstant f) (ht : f A.gen = 1)
    (hu : ∀ i, f (S.atUnit i) = 1) :
    f.comp σ = 1 :=
  b.determined U S hc (g := 1) hf (IsLocallyConstant.const _) ht rfl hu

variable {T E : Type u} [CommGroup T] [CommGroup E] (L : Reciprocity p σ T E)

theorem Comparison.on_free {f g : E →* C} {a : ℕ} (ht : A.q ∣ p^a)
    (hf : IsLocallyConstant (f.comp L.projection)) (hg : IsLocallyConstant (g.comp L.projection))
    (hu : ∀ i, f (L.projection (S.atUnit i)) = g (L.projection (S.atUnit i))) :
    (f.comp L.projection).comp σ = (g.comp L.projection).comp σ := by
  have h₀ : L.projection A.gen = 1 := L.free_trivial (gen_torsion ht)
  exact b.determined U S hc hf hg (by rw [MonoidHom.comp_apply,h₀,map_one])
    (by rw [MonoidHom.comp_apply,h₀,map_one]) hu

end BUFM.Ordinary.AtP

end
end


-- Positive.FreeTests
section


/-! # Finite tests of divisibility in the free quotient of inertia -/
noncomputable section
namespace BUFM.Ordinary.AtP
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {G C I : Type u} [Group G] [TopologicalSpace G]
    {A B : AtP p G} [CommGroup C] [Finite C] [Group I] {σ : I →* G}

variable {T E : Type u} [CommGroup T] [CommGroup E] (L : Reciprocity p σ T E)
    {m : ℕ}

structure Test (L : Reciprocity p σ T E) where
  C : Type u
  [comm : CommGroup C]
  [fin : Finite C]
  primary : IsPGroup p C
  f : E →* C
  lc : IsLocallyConstant (f.comp L.projection)

attribute [instance] Test.comm Test.fin

instance : Nonempty (Test L) :=
  ⟨⟨PUnit.{u+1},fun _ ↦ ⟨0,Subsingleton.elim _ _⟩,
    1,IsLocallyConstant.const _⟩⟩

namespace Test
variable {L}

omit [Fact p.Prime] in
def pair (a b : Test L) : Test L where
  C := a.C × b.C
  primary := by
    rintro ⟨x,y⟩
    obtain ⟨m,hx⟩ := a.primary x
    obtain ⟨n,hy⟩ := b.primary y
    refine ⟨m+n,Prod.ext ?_ ?_⟩
    · change x^(p^(m+n)) = 1
      rw [pow_add,pow_mul,hx,one_pow]
    change y^(p^(m+n)) = 1
    rw [add_comm,pow_add,pow_mul,hy,one_pow]
  f := a.f.prod b.f
  lc := a.lc.prodMk b.lc

abbrev eval (a : Test L) := (a.f.comp L.projection).comp σ

def roots (m : ℕ) (t : I) (a : Test L) := {x : I | a.eval x ^ m = a.eval t}

omit [Fact p.Prime] in
theorem directed (m : ℕ) (t : I) : Directed (· ⊇ ·) (roots (L := L) m t) := by
  refine fun a b ↦ ⟨a.pair b,fun x hx ↦ ?_,fun x hx ↦ ?_⟩
  · exact congrArg Prod.fst (show (a.pair b).eval x ^ m = (a.pair b).eval t from hx)
  exact congrArg Prod.snd (show (a.pair b).eval x ^ m = (a.pair b).eval t from hx)

omit [Fact p.Prime] in
theorem closed [TopologicalSpace I] (hs : Continuous σ) (m : ℕ) (t : I)
    (a : Test L) : IsClosed (roots m t a) :=
  ((a.lc.comp_continuous hs).comp (fun y ↦ y^m)).isClosed_fiber (a.eval t)

end Test

end BUFM.Ordinary.AtP

end
end


-- Positive.DivisibleUnits
section


/-! # Simultaneous roots and finite primary tests on the local unit image -/
noncomputable section
namespace BUFM.Ordinary.AtP
set_option autoImplicit false
universe u v w
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {G C I : Type u} [Group G] [TopologicalSpace G]
    {A B : AtP p G} [CommGroup C] [Finite C] [Group I] {σ : I →* G}

variable {T E : Type u} [CommGroup T] [CommGroup E] (L : Reciprocity p σ T E)
    {m : ℕ}

namespace Test
variable {L}

omit [Fact p.Prime] in
theorem separate {x y : E} (h : ∀ a : Test L, a.f x = a.f y) : x = y := by
  by_contra hn
  obtain ⟨D,k,d,hp,f,hf,ne⟩ := L.separates (x/y) (mt div_eq_one.mp hn)
  have he : f x = f y := h ⟨D,hp,f,hf⟩
  exact ne (by rw [map_div,he,div_self'])

omit [Fact p.Prime] in
theorem simultaneous [TopologicalSpace I] [CompactSpace I] (hs : Continuous σ) (t : I)
    (h : ∀ a : Test L, ∃ x, a.eval x ^ m = a.eval t) :
    ∃ x : I, L.projection (σ x)^m = L.projection (σ t) := by
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (roots (L := L) m t) (directed m t) h (fun a ↦ (closed hs m t a).isCompact)
      (closed hs m t)
  refine ⟨x,separate (L := L) (fun a ↦ ?_)⟩
  rw [map_pow]
  exact Set.mem_iInter.mp hx a

abbrev powers (a : Test L) (m : ℕ) : Subgroup a.C :=
  ((powMonoidHom m).comp a.eval).range

abbrev modPowers (a : Test L) (m : ℕ) := (QuotientGroup.mk' (a.powers m)).comp a.f

omit [Fact p.Prime] in
theorem quotient_iff (a : Test L) (m : ℕ) (x : I) :
    a.modPowers m (L.projection (σ x)) = 1 ↔ ∃ y : I, a.eval y ^ m = a.eval x :=
  (QuotientGroup.eq_one_iff _).trans MonoidHom.mem_range

omit [Fact p.Prime] in
theorem bounded (a : Test L) (m : ℕ) (x : I) :
    (a.modPowers m (L.projection (σ x)))^m = 1 := by
  rw [← map_pow,MonoidHom.comp_apply,map_pow,QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]
  exact ⟨x,rfl⟩

end Test
end BUFM.Ordinary.AtP

end
end


-- Positive.AuxiliaryRay
section



/-! # The auxiliary modulus eliminates the quotient of a principal idele by its conjugate -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

open scoped NumberField Classical
variable {K : Type u} [Field K] [NumberField K] {c : K ≃ₐ[ℚ] K} {q : ℕ}
    {x : Kˣ} {u : (𝓞 K)ˣ}

def conjugate (c : K ≃ₐ[ℚ] K) := Units.map c.toAlgHom.toRingHom.toMonoidHom

abbrev roots (K : Type u) [Field K] [NumberField K] :=
  Fintype.card (NumberField.Units.torsion K)

theorem relative_torsion (h : ActsAsConjugation c) (he : asUnit K u = x / conjugate c x) :
    u ∈ NumberField.Units.torsion K := by
  apply (NumberField.Units.mem_torsion K).mpr
  rintro ⟨_,φ,rfl⟩
  change ‖φ (asUnit K u).val‖ = 1
  rw [he,Units.val_div_eq_div_val,map_div₀,norm_div]
  change ‖φ x.val‖ / ‖φ (c x.val)‖ = 1
  rw [h,Complex.norm_conj]
  exact div_self (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr x.ne_zero))

set_option synthInstance.maxHeartbeats 210000

theorem relative_trivial (h : ActsAsConjugation c) (hp : q.Prime) (hq : roots K < q)
    (he : asUnit K u = x / conjugate c x) (hu : (q : 𝓞 K) ∣ u.val - 1) :
    x = conjugate c x := by
  obtain ⟨I,hi,hl⟩ := separation_prime K hp (Fintype.card_pos (α:=NumberField.Units.torsion K)) hq
  have hpw : u.val ^ roots K = 1 := by
    let z : NumberField.Units.torsion K := ⟨u,relative_torsion h he⟩
    exact congrArg (fun y : NumberField.Units.torsion K ↦ y.val.val) (pow_card_eq_one (x:=z))
  have hx : Ideal.Quotient.mk I u.val = 1 := by
    obtain ⟨b,hb⟩ := hu
    apply sub_eq_zero.mp
    rw [← map_one (Ideal.Quotient.mk I),← map_sub (Ideal.Quotient.mk I) u.val 1,hb,map_mul,map_natCast,hi,zero_mul]
  have h1 : u = 1 := Units.ext (Primes.root_one (Ideal.Quotient.mk I) hl hpw hx)
  rw [h1,map_one,eq_comm,div_eq_one] at he
  exact he

end BUFM.Dwork.Hecke

end
end


-- Positive.RelativeIdeles
section



/-! # An extension problem on the finite ideles of an unramified CM extension -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

open scoped NumberField Classical
variable {K : Type u} [Field K] [NumberField K] {c : K ≃ₐ[ℚ] K} {q : ℕ}
    {x : Kˣ} {u : (𝓞 K)ˣ}

variable {I J : Type u} [CommGroup I] [CommGroup J] {Ω : Type v} [Field Ω] [IsAlgClosed Ω]
    {ω : J →* Ωˣ} {ψ₀ : Kˣ →* Ωˣ}

/-- Here I and J are the finite ideles upstairs and downstairs.
The value ψ₀ is the chosen archimedean character on principal elements
and ω is the finite part of the quadratic character of the extension. -/
structure RelativeIdeles (I : Type u) [CommGroup I]
    (c : K ≃ₐ[ℚ] K) (ω : J →* Ωˣ) (ψ₀ : Kˣ →* Ωˣ) where
  principal : Kˣ →* I
  base : J →* I
  σ : I →* I
  equiv : ∀ x, σ (principal x) = principal (conjugate c x)
  fixed : ∀ y, σ (base y) = base y
  real : ∀ x, x = conjugate c x → ∃ y, base y = principal x ∧ ω y = (ψ₀ x)⁻¹
  norms : ∀ t, ∃ y, base y = σ t*t ∧ ω y = 1
  units : ℕ → Subgroup I
  stable : ∀ q u, u ∈ units q → σ u ∈ units q
  integral : ∀ q x, principal x ∈ units q →
    ∃ u : (𝓞 K)ˣ, asUnit K u = x ∧ (q : 𝓞 K) ∣ u.val - 1
  unramified : ∀ q y, base y ∈ units q → ω y = 1

namespace RelativeIdeles
variable (D : RelativeIdeles I c ω ψ₀)

omit [IsAlgClosed Ω]

theorem relation {y : J} {t : I} (h : ActsAsConjugation c)
    (hp : q.Prime) (hq : roots K < q)
    (ht : t ∈ D.units q) (hr : D.principal x * D.base y * t = 1) :
    (ψ₀ x)⁻¹ * ω y = 1 := by
  have hc : D.principal (x / conjugate c x) ∈ D.units q := by
    have e : D.principal (conjugate c x) * D.base y * D.σ t = 1 := by
      simpa only [map_mul,map_one,D.equiv,D.fixed] using congrArg D.σ hr
    rw [mul_assoc] at hr e
    rw [map_div,eq_inv_of_mul_eq_one_left hr,
      eq_inv_of_mul_eq_one_left e,inv_div_inv,
      mul_div_mul_left_eq_div]
    exact (D.units q).div_mem (D.stable q _ ht) ht
  obtain ⟨u,hu,he⟩ := D.integral q _ hc
  obtain ⟨z,hz,hz'⟩ := D.real x (relative_trivial h hp hq hu he)
  rw [← hz',← map_mul]
  apply D.unramified q
  rw [map_mul,hz,eq_inv_of_mul_eq_one_left hr]
  exact (D.units q).inv_mem ht

end RelativeIdeles
end BUFM.Dwork.Hecke

end
end


-- Positive.QuadraticExtension
section


/-! # The finite character with prescribed infinity type and quadratic restriction -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

open scoped NumberField Classical
variable {K : Type u} [Field K] [NumberField K] {c : K ≃ₐ[ℚ] K} {q : ℕ}
    {x : Kˣ} {u : (𝓞 K)ˣ}

variable {I J : Type u} [CommGroup I] [CommGroup J] {Ω : Type v} [Field Ω] [IsAlgClosed Ω]
    {ω : J →* Ωˣ} {ψ₀ : Kˣ →* Ωˣ}

namespace RelativeIdeles
variable (D : RelativeIdeles I c ω ψ₀)

structure Corrects (D : RelativeIdeles I c ω ψ₀) (q : ℕ) (f : I →* Ωˣ) : Prop where
  arch : ∀ x, f (D.principal x) = (ψ₀ x)⁻¹
  base : ∀ y, f (D.base y) = ω y
  atUnits : ∀ u ∈ D.units q, f u = 1

omit [IsAlgClosed Ω] in
theorem Corrects.conj {f : I →* Ωˣ} (s : D.Corrects q f) (t : I) :
    f (D.σ t) * f t = 1 := by
  obtain ⟨y,hy,hn⟩ := D.norms t
  rw [← map_mul,← hy,s.base,hn]

theorem extend (h : ActsAsConjugation c) (hp : q.Prime) (hq : roots K < q) :
    ∃ f, D.Corrects q f := by
  let i := (D.principal.coprod D.base).coprod (D.units q).subtype
  let a := (ψ₀⁻¹.coprod ω).coprod (1 : D.units q →* Ωˣ)
  have hc : i.ker ≤ a.ker := by
    rintro ⟨⟨x,y⟩,t⟩ e
    change (ψ₀ x)⁻¹ * ω y * 1 = 1
    rw [mul_one]
    exact D.relation h hp hq t.prop e
  obtain ⟨f,hf⟩ := principal_extension i a hc
  refine ⟨f,?_,?_,?_⟩
  · intro x
    simpa [i,a] using hf ((x,1),1)
  · intro y
    simpa [i,a] using hf ((1,y),1)
  intro u hu
  simpa [i,a] using hf ((1,1),⟨u,hu⟩)

omit [IsAlgClosed Ω] in
theorem Corrects.locally [TopologicalSpace I] [IsTopologicalGroup I] {f : I →* Ωˣ}
    (s : D.Corrects q f) (ho : IsOpen (D.units q : Set I)) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have h : ContinuousAt (fun y ↦ y / x) x := by
    simp only [div_eq_mul_inv]
    exact (continuous_id.mul continuous_const).continuousAt
  filter_upwards [h.preimage_mem_nhds (ho.mem_nhds (by simp; exact (D.units q).one_mem))] with y hy
  exact div_eq_one.mp ((map_div f y x).symm.trans (s.atUnits _ hy))

end RelativeIdeles

end BUFM.Dwork.Hecke

end
end


-- Positive.UnitaryValues
section


/-! # Projecting extensions to the unit circle without changing prescribed values -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

open scoped NumberField Classical
variable {K : Type u} [Field K] [NumberField K] {c : K ≃ₐ[ℚ] K} {q : ℕ}
    {x : Kˣ} {u : (𝓞 K)ˣ}

variable {I J : Type u} [CommGroup I] [CommGroup J] {Ω : Type v} [Field Ω] [IsAlgClosed Ω]
    {ω : J →* Ωˣ} {ψ₀ : Kˣ →* Ωˣ}

namespace RelativeIdeles

variable {ω₀ : J →* ℂˣ} {ζ : Kˣ →* ℂˣ} (E : RelativeIdeles I c ω₀ ζ)

def radius : ℂˣ →* ℂˣ where
  toFun z := Units.mk0 (‖z.val‖ : ℂ)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero))
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by simp [norm_mul])

def angular : ℂˣ →* ℂˣ := MonoidHom.id _ / radius

theorem argument_norm (z : ℂˣ) : ‖(angular z).val‖ = 1 := by
  change ‖(z / radius z).val‖ = 1
  rw [Units.val_div_eq_div_val,norm_div]
  change ‖z.val‖ / ‖(‖z.val‖ : ℂ)‖ = 1
  rw [Complex.norm_real,norm_norm,div_self (norm_ne_zero_iff.mpr z.ne_zero)]

theorem angular_fixed {z : ℂˣ} (h : ‖z.val‖ = 1) : angular z = z := by
  have m : radius z = 1 := Units.ext (by change (‖z.val‖ : ℂ) = 1;rw [h,Complex.ofReal_one])
  exact (show z / radius z = z by rw [m,div_one])

theorem unitary (h : ActsAsConjugation c) (hp : q.Prime) (hq : roots K < q)
    (h₁ : ∀ x, ‖(ζ x).val‖ = 1) (h₂ : ∀ y, ‖(ω₀ y).val‖ = 1) :
    ∃ f, E.Corrects q f ∧ ∀ t, ‖(f t).val‖ = 1 := by
  obtain ⟨f,hf⟩ := E.extend h hp hq
  refine ⟨angular.comp f,⟨?_,?_,?_⟩,fun t ↦ argument_norm _⟩
  · intro x
    rw [MonoidHom.comp_apply,hf.arch,map_inv,angular_fixed (h₁ x)]
  · intro y
    rw [MonoidHom.comp_apply,hf.base,angular_fixed (h₂ y)]
  intro u hu
  rw [MonoidHom.comp_apply,hf.atUnits _ hu,map_one]

end RelativeIdeles

end BUFM.Dwork.Hecke

end
end


-- Positive.AvoidFiniteRay
section


/-! # Avoiding an arbitrary set of finitely many residue characteristics -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

open scoped NumberField Classical
variable {K : Type u} [Field K] [NumberField K] {c : K ≃ₐ[ℚ] K} {q : ℕ}
    {x : Kˣ} {u : (𝓞 K)ˣ}

variable {I J : Type u} [CommGroup I] [CommGroup J] {Ω : Type v} [Field Ω] [IsAlgClosed Ω]
    {ω : J →* Ωˣ} {ψ₀ : Kˣ →* Ωˣ}

namespace RelativeIdeles

variable {ω₀ : J →* ℂˣ} {ζ : Kˣ →* ℂˣ} (E : RelativeIdeles I c ω₀ ζ)

variable [TopologicalSpace I] [IsTopologicalGroup I] {S : Type w}
    {r : S → ℕ} {U : S → Subgroup I}

structure IntegralPlaces (E : RelativeIdeles I c ω₀ ζ) (r : S → ℕ) (U : S → Subgroup I) :
    Prop where
  opened : ∀ q, q.Prime → IsOpen (E.units q : Set I)
  away : ∀ q, q.Prime → ∀ s, r s ≠ q → U s ≤ E.units q

structure AuxiliaryCharacter (E : RelativeIdeles I c ω₀ ζ)
    (U : S → Subgroup I) (B : Set S) where
  f : I →* ℂˣ
  localFinite : IsLocallyConstant f
  unitary : ∀ t, ‖(f t).val‖ = 1
  restriction : ∀ y, f (E.base y) = ω₀ y
  infinity : ∀ x, f (E.principal x) = (ζ x)⁻¹
  conjugate : ∀ t, f (E.σ t) * f t = 1
  unramified : ∀ s ∈ B, ∀ u ∈ U s, f u = 1

theorem avoid (h : ActsAsConjugation c) (p : E.IntegralPlaces r U)
    (h₁ : ∀ x, ‖(ζ x).val‖ = 1) (h₂ : ∀ y, ‖(ω₀ y).val‖ = 1)
    {B : Set S} (hb : B.Finite) : Nonempty (AuxiliaryCharacter E U B) := by
  obtain ⟨b,he⟩ := (hb.image r).bddAbove
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (roots K + b + 1)
  obtain ⟨f,hf,hr⟩ := E.unitary h hp (by omega) h₁ h₂
  refine ⟨⟨f,hf.locally E (p.opened q hp),hr,hf.base,hf.arch,hf.conj E,?_⟩⟩
  intro s hs u hu
  have hle : r s ≤ b := he ⟨s,hs,rfl⟩
  exact hf.atUnits _ (p.away q hp s (by omega) hu)

end RelativeIdeles

end BUFM.Dwork.Hecke

end
end


-- Positive.AngularData
section



/-! # A uniform choice of correcting character for all discrete summands -/
noncomputable section
namespace BUFM.Dwork.Hecke
open NumberField
universe u v w
set_option maxHeartbeats 1200000

open scoped NumberField Classical
variable {K : Type u} [Field K] [NumberField K] {c : K ≃ₐ[ℚ] K} {q : ℕ}
    {x : Kˣ} {u : (𝓞 K)ˣ}

open RelativeIdeles Primes PositiveBG
variable {L : Type u} [Field L]

structure AngularData (L : Type u) [Field L] where
  K : Type u
  [fld : Field K]
  [nf : NumberField K]
  c : K ≃ₐ[ℚ] K
  cm : ActsAsConjugation c
  I : Type u
  J : Type u
  [g : CommGroup I]
  [f : CommGroup J]
  [t : TopologicalSpace I]
  [tg : IsTopologicalGroup I]
  ω : J →* ℂˣ
  ζ : Kˣ →* ℂˣ
  quadratic : ∀ y, ‖(ω y).val‖ = 1
  phase : ∀ x, ‖(ζ x).val‖ = 1
  relative : RelativeIdeles I c ω ζ
  U : Place L → Subgroup I
  atPlaces : relative.IntegralPlaces Primes.below U

attribute [instance] AngularData.fld AngularData.nf AngularData.g AngularData.f
  AngularData.t AngularData.tg

namespace AngularData
variable (D : AngularData L)

def bad (L : Type u) [Field L] (q : ℕ) := RationalSet.atField L {q}

theorem finite [NumberField L] (q : ℕ) : (bad L q).Finite :=
  RationalSet.finite L (Set.finite_singleton _)

abbrev Choice (D : AngularData L) (q : ℕ) :=
  AuxiliaryCharacter D.relative D.U (bad L q)ᶜ

theorem choose (hp : q.Prime) (hq : roots D.K < q) : Nonempty (D.Choice q) := by
  obtain ⟨f,hf,hu⟩ := D.relative.unitary D.cm hp hq D.phase D.quadratic
  exact ⟨⟨f,hf.locally D.relative (D.atPlaces.opened q hp),hu,hf.base,hf.arch,
    hf.conj D.relative,fun s hs u ht ↦ hf.atUnits _ (D.atPlaces.away q hp s hs ht)⟩⟩

theorem avoid_any {S : Set (Place L)} (h : S.Finite) :
    ∃ q, q.Prime ∧ Nonempty (D.Choice q) ∧ Disjoint S (bad L q) := by
  obtain ⟨b,hb⟩ := (h.image Primes.below).bddAbove
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (roots D.K + b + 1)
  refine ⟨q,hp,D.choose hp (by omega),Set.disjoint_left.mpr ?_⟩
  intro v hv he
  change Primes.below v = q at he
  have h₁ : Primes.below v ≤ b := hb ⟨v,hv,rfl⟩
  omega

end AngularData

end BUFM.Dwork.Hecke

end
end


-- BUFM.DeckGroups
section



/-! # Common depth for every retained p-adic diagonal coordinate -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open IsLocalRing Matrix
universe u
variable {p b u₀ : ℕ} [Fact p.Prime] {ι V J D X : Type u} [Fintype ι] [LinearOrder ι]
    [Fintype V] [Fintype J] [CommGroup D] [MulAction D X]
    {O : V → Type u} [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)] [∀ i, CharZero (O i)]
    [∀ i, IsDiscreteValuationRing (O i)] [∀ i, Finite (ResidueField (O i))]
    [∀ i, CharP (ResidueField (O i)) p]
    [∀ i, TopologicalSpace (O i)] [∀ i, IsTopologicalRing (O i)] [∀ i, T2Space (O i)]
    [∀ i, CompactSpace (O i)]
    {K : J → Type u} [∀ j, Field (K j)] [∀ j, Finite (K j)]

/-- The maps into the retained diagonal group. The value of a p-adic
coordinate at a nonunit can be defined arbitrarily and locally constantly. -/
structure Deck (p u₀ : ℕ) (ι D : Type u) [CommGroup D]
    (O : V → Type u) [∀ i, CommRing (O i)] [∀ i, TopologicalSpace (O i)]
    (K : J → Type u) [∀ j, Field (K j)] where
  place : V
  pad : ∀ i, ι → O i → D
  locally : ∀ i a, IsLocallyConstant (pad i a)
  torsion : ∀ i a x, x^(p^u₀) = 1 → pad i a x = 1
  away : ∀ j, ι → (K j)ˣ →* D
  exponent : J → ℕ
  quotient : ∀ j a x, away j a x ^ (p^exponent j) = 1
  depth : ∀ j, p^(exponent j+u₀) ∣ Nat.card (K j) - 1

namespace Deck
variable (d : Deck p u₀ ι D O K)

def Fine (b : ℕ) :=
  ∀ i a x, x^(p^u₀) - 1 ∈ modulus p (O i) ^ b → d.pad i a x = 1

open Filter

omit [Fact p.Prime] [LinearOrder ι] [Fintype J] [∀ j, Finite (K j)]
  [∀ i, CharZero (O i)] [∀ i, Finite (ResidueField (O i))] in
theorem sufficiently_fine : ∀ᶠ b in atTop, d.Fine b := by
  have hh (i : V) (a : ι) : ∀ᶠ b in atTop,
      ∀ x : O i, x^(p^u₀) - 1 ∈ modulus p (O i) ^ b → d.pad i a x = 1 := by
    obtain ⟨k,hk⟩ := roots_close p _ _ (d.locally i a) (d.torsion i a)
    filter_upwards [eventually_ge_atTop k] with b hb
    exact fun x hx ↦ hk x (Ideal.pow_le_pow_right hb hx)
  exact eventually_all.mpr fun i ↦ eventually_all.mpr (hh i)

end Deck
end BUFM.Control

end
end


-- BUFM.DeckFreeness
section


/-! # The diagonal action is free when its point stabilizers come from the finite arithmetic groups -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open IsLocalRing Matrix
universe u
variable {p b u₀ : ℕ} [Fact p.Prime] {ι V J D X : Type u} [Fintype ι] [LinearOrder ι]
    [Fintype V] [Fintype J] [CommGroup D] [MulAction D X]
    {O : V → Type u} [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)] [∀ i, CharZero (O i)]
    [∀ i, IsDiscreteValuationRing (O i)] [∀ i, Finite (ResidueField (O i))]
    [∀ i, CharP (ResidueField (O i)) p]
    [∀ i, TopologicalSpace (O i)] [∀ i, IsTopologicalRing (O i)] [∀ i, T2Space (O i)]
    [∀ i, CompactSpace (O i)]
    {K : J → Type u} [∀ j, Field (K j)] [∀ j, Finite (K j)]

namespace Deck
variable {d : Deck p u₀ ι D O K} {G : Type u} [Group G] [Finite G]

structure Records (d : Deck p u₀ ι D O K) (b : ℕ) (δ : G →* D) where
  atP : ∀ i, G →* Matrix ι ι (O i)
  injective : Function.Injective (atP d.place)
  upper : ∀ i g, (reduce p b (atP i) g).BlockTriangular id
  other : ∀ j, ι → G →* (K j)ˣ
  read : ∀ g, δ g =
    (∏ i, ∏ a, d.pad i a (atP i g a a)) * ∏ j, ∏ a, d.away j a (other j a g)

omit [∀ i, IsTopologicalRing (O i)] [∀ i, T2Space (O i)] [∀ i, CompactSpace (O i)] in
theorem Records.trivial {δ : G →* D} (R : Records d b δ) (hf : d.Fine b)
    (he : bound p (O d.place) ι ≤ u₀) (hp : IsPGroup p D) (g : G) : δ g = 1 := by
  refine stable_kill δ hp (fun x hx ↦ ?_) g
  have h := power_bound R.injective hx
  have hu : x^(p^u₀) = 1 := orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one h).trans (pow_dvd_pow p he))
  rw [R.read]
  have ha : (∏ i, ∏ a, d.pad i a (R.atP i x a a)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun a _ ↦ hf i a _
      (close_diagonal (R.upper i) x hu a)
  rw [ha,one_mul]
  refine Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun a _ ↦ ?_
  exact away_kill (d.away j a) (d.quotient j a) (d.depth j) (by rw [← map_pow,hu,map_one])

def ComesFrom (d : Deck p u₀ ι D O K) (b : ℕ) (X : Type u) [MulAction D X] :=
  ∀ x : X, ∀ z : D, z • x = x → ∃ (G : Type u) (_ : Group G) (_ : Finite G) (δ : G →* D),
    Nonempty (Records d b δ) ∧ ∃ g, δ g = z

omit [∀ i, IsTopologicalRing (O i)] [∀ i, T2Space (O i)] [∀ i, CompactSpace (O i)] in
theorem free (hf : d.Fine b) (he : bound p (O d.place) ι ≤ u₀) (hp : IsPGroup p D)
    (hc : d.ComesFrom b X) : Free D X := by
  intro x y z h
  have hh : (z⁻¹*y) • x = x := by rw [MulAction.mul_smul,show y • x = z • x from h,inv_smul_smul]
  obtain ⟨G,g,f,δ,⟨R⟩,v,hv⟩ := hc x _ hh
  exact (inv_mul_eq_one.mp (hv.symm.trans (R.trivial hf he hp v))).symm

end Deck
end BUFM.Control

end
end


-- BUFM.ArithmeticCover
section


/-! # Descent from the arithmetic point stabilizer to the deck group -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open IsLocalRing Matrix
universe u
variable {p b u₀ : ℕ} [Fact p.Prime] {ι V J D X : Type u} [Fintype ι] [LinearOrder ι]
    [Fintype V] [Fintype J] [CommGroup D] [MulAction D X]
    {O : V → Type u} [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)] [∀ i, CharZero (O i)]
    [∀ i, IsDiscreteValuationRing (O i)] [∀ i, Finite (ResidueField (O i))]
    [∀ i, CharP (ResidueField (O i)) p]
    [∀ i, TopologicalSpace (O i)] [∀ i, IsTopologicalRing (O i)] [∀ i, T2Space (O i)]
    [∀ i, CompactSpace (O i)]
    {K : J → Type u} [∀ j, Field (K j)] [∀ j, Finite (K j)]

variable {A H : Type u} [Group H] [MulAction H A] {d : Deck p u₀ ι D O K}
namespace Deck

/-- A description of the level points as the quotient by the kernel of a diagonal map. -/
structure Cover (d : Deck p u₀ ι D O K) (b : ℕ) (A H X : Type u) [Group H] [MulAction H A]
    [MulAction D X] where
  χ : H →* D
  onto : Function.Surjective χ
  π : A → X
  points : Function.Surjective π
  action : ∀ h a, π (h • a) = χ h • π a
  kernel : ∀ a a', π a = π a' → ∃ h, χ h = 1 ∧ h • a = a'
  fin : ∀ a : A, Finite (MulAction.stabilizer H a)
  entries : ∀ a : A, Records d b (χ.comp (MulAction.stabilizer H a).subtype)

namespace Cover
variable (C : Cover d b A H X)
include C

omit [Fact p.Prime] [∀ i, IsDomain (O i)] [∀ i, CharZero (O i)]
    [∀ i, IsDiscreteValuationRing (O i)] [∀ i, Finite (ResidueField (O i))]
    [∀ i, CharP (ResidueField (O i)) p]
    [∀ i, IsTopologicalRing (O i)] [∀ i, T2Space (O i)] [∀ i, CompactSpace (O i)]
    [∀ j, Finite (K j)] in
theorem originates : d.ComesFrom b X := by
  intro x z hz
  obtain ⟨a,rfl⟩ := C.points x
  obtain ⟨h,rfl⟩ := C.onto z
  obtain ⟨e,he,hfix⟩ := C.kernel a (h • a) (by rw [C.action,hz])
  have hs : e⁻¹*h ∈ MulAction.stabilizer H a :=
    MulAction.mem_stabilizer_iff.mpr (by rw [MulAction.mul_smul,← hfix,inv_smul_smul])
  refine ⟨_,_,C.fin a,_,⟨C.entries a⟩,⟨e⁻¹*h,hs⟩,?_⟩
  change C.χ (e⁻¹*h) = C.χ h
  rw [map_mul,map_inv,he,inv_one,one_mul]

omit [∀ i, IsTopologicalRing (O i)] [∀ i, T2Space (O i)] [∀ i, CompactSpace (O i)] in
theorem free (hf : d.Fine b) (he : bound p (O d.place) ι ≤ u₀) (hp : IsPGroup p D) :
    Free D X := Deck.free hf he hp C.originates

end Cover
end Deck
end BUFM.Control

end
end


-- Positive.ArithmeticCoordinates
section




/-! # Reading the diagonal action from the compact subgroup before taking stabilizers -/
noncomputable section
namespace BUFM.Control
open Module IsLocalRing MulAction
universe u v w
set_option maxHeartbeats 1200000




namespace Adeles
variable {H : Type u} [Group H] {Γ U : Subgroup H}

open Matrix
variable {p b u₀ : ℕ} {ι V J D X Y : Type u} [Fintype ι] [LinearOrder ι]
    [Fintype V] [Fintype J] [CommGroup D] [MulAction D Y]
    {O : V → Type u} [∀ i, CommRing (O i)] [∀ i, TopologicalSpace (O i)]
    {K : J → Type u} [∀ j, Field (K j)]
    {d : Deck p u₀ ι D O K} {χ : U →* D} {Q : Level (H ⧸ Γ) Y}

structure Coordinates (Γ : Subgroup H) (χ : U →* D) (d : Deck p u₀ ι D O K) (b : ℕ) where
  atP : ∀ i, U →* Matrix ι ι (O i)
  upper : ∀ i g, (reduce p b (atP i) g).BlockTriangular id
  other : ∀ j, ι → U →* (K j)ˣ
  read : ∀ g, χ g =
    (∏ i, ∏ a, d.pad i a (atP i g a a)) * ∏ j, ∏ a, d.away j a (other j a g)
  completion : Type u
  [grp : Group completion]
  localMap : H →* completion
  faithful : ∀ g ∈ Γ, localMap g = 1 → g = 1
  restricts : ∀ g : U, atP d.place g = 1 → localMap g.val = 1

attribute [instance] Coordinates.grp

def Coordinates.stabilizer (C : Coordinates Γ χ d b) (x : H ⧸ Γ) :
    d.Records b (χ.comp (MulAction.stabilizer U x).subtype) where
  atP i := (C.atP i).comp (MulAction.stabilizer U x).subtype
  injective := faithful_stabilizer C.localMap _ C.faithful C.restricts x
  upper i g := C.upper i g.val
  other j t := (C.other j t).comp (MulAction.stabilizer U x).subtype
  read g := C.read g.val

variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [DiscreteTopology Γ]

def Coordinates.deck (C : Coordinates Γ χ d b) (hu : IsCompact (U : Set H))
    (hs : Function.Surjective χ) (k : Kernel Q χ) (e : Realizes Q χ) :
    Deck.Cover d b (H ⧸ Γ) U Y where
  χ := χ
  onto := hs
  π := Q.π
  points := Q.onto
  action g a := (e g a).symm
  kernel a a' := (k a a').mp
  fin := finite_stabilizer hu
  entries := C.stabilizer

variable [Fact p.Prime] [∀ i, IsDomain (O i)] [∀ i, CharZero (O i)]
    [∀ i, IsDiscreteValuationRing (O i)] [∀ i, Finite (ResidueField (O i))]
    [∀ i, CharP (ResidueField (O i)) p] [∀ j, Finite (K j)]

variable {Δ : Type u} [CommGroup Δ] [MulAction Δ X] [MulAction Δ Y] {P : Level (H ⧸ Γ) X}

theorem Coordinates.cover (C : Coordinates Γ χ d b) (hu : IsCompact (U : Set H))
    (hs : Function.Surjective χ) (k : Kernel Q χ) (e : Realizes Q χ)
    (h : P.By U) (hp : Parallel P Q U Δ)
    (hf : d.Fine b) (he : bound p (O d.place) ι ≤ u₀) (hg : IsPGroup p D) :
    ∃ R : Cover Δ D X Y, P.Compatible Q R.π :=
  Kernel.cover h k e hs ((C.deck hu hs k e).free hf he hg) hp
end Adeles


end BUFM.Control

end
end


-- Positive.CompactPoints
section




/-! # A common homogeneous space for the finite adelic quotients -/
noncomputable section
namespace BUFM.Control.Adeles
open MulAction IsLocalRing
universe u v w
set_option maxHeartbeats 440000


variable {A X Y Z : Type u}

/-- The quotient uses inverse right translation. The rational group is
discrete and cocompact, as for a group compact at infinity. -/
structure CompactPoints (A : Type u) where
  H : Type u
  [group : Group H]
  [top : TopologicalSpace H]
  [tg : IsTopologicalGroup H]
  [sep : T2Space H]
  Γ : Subgroup H
  [disc : DiscreteTopology Γ]
  [compact : CompactSpace (H ⧸ Γ)]
  point : (H ⧸ Γ) ≃ A

attribute [instance] CompactPoints.group CompactPoints.top CompactPoints.tg
  CompactPoints.sep CompactPoints.disc CompactPoints.compact

def via (T : CompactPoints A) (P : Level A X) : Level (T.H ⧸ T.Γ) X :=
  ⟨P.π ∘ T.point,P.onto.comp T.point.surjective⟩

theorem via_compatible (T : CompactPoints A) {P : Level A X} {Q : Level A Y} {f : Y → X}
    (h : (via T P).Compatible (via T Q) f) : P.Compatible Q f := by
  intro a
  obtain ⟨z,rfl⟩ := T.point.surjective a
  exact h z

theorem via_finite (T : CompactPoints A) (P : Level A X) {U : Subgroup T.H}
    (hu : IsOpen (U : Set T.H)) (h : (via T P).By U) : Finite X :=
  finite_level (P:=via T P) hu h.same

theorem trivial_parallel {G Δ : Type u} [Group G] [MulAction G A]
    [CommGroup Δ] [Subsingleton Δ] [MulAction Δ X] [MulAction Δ Y]
    (P : Level A X) (Q : Level A Y) : Parallel P Q G Δ := by
  intro d
  rw [Subsingleton.elim d 1]
  exact ⟨id,fun a ↦ (one_smul _ _).symm,fun a ↦ (one_smul _ _).symm,fun _ _ ↦ rfl⟩

end BUFM.Control.Adeles

end
end
