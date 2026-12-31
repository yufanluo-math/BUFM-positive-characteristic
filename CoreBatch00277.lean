import CoreBatch00250
import CoreBatch00270
import CoreBatch00117
import CoreBatch00113
import CoreBatch00118
import CoreBatch00252
import CoreBatch00253
import CoreBatch00121


-- Positive.DescendEigenfunction
section



/-! # Integral descent of a simultaneous ordinary eigenfunction -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {O I M N J J' : Type u} [CommRing O] [AddCommGroup M] [Module O M]
    [AddCommGroup N] [Module O N] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    {b : Basis J O M} {b' : Basis J' O N} {c : Module.End O M} {c' : Module.End O N}

namespace Adeles
variable {X K : Type u} [Fintype X] [Field K] [Algebra O K] {a : K} {x : X → K}

variable {G : Type u} {T : Translates G} {P : Level G X}
    {D : Module.End O (X → O)} {L : Submodule O K}

variable [IsDomain O] [IsPrincipalIdealRing O] {m : Ideal O} [IsHausdorff m O]
    {B : Basis J O (X → O)} {E : Module.End O (X → O)}

/-- Neither the eigenfunction nor its ordinary eigenvalue has to descend
to the coefficient field. A scaled Hecke eigenvalue which already lies
in the ground ring does descend on a common nonzero column. -/
theorem Eigen.descend (he : Eigen P T x a) (hx : x ≠ 0)
    (hf : Function.Injective (algebraMap O K)) (ha : a ≠ 0) (hi : IsIntegral O a⁻¹)
    (hd : Formula T P D) (hE : OrdinaryPart m B D E) :
    ∃ y : X → O, y ≠ 0 ∧ E y = y ∧
      ∀ (S : Translates G) (A : Module.End O (X → O)) (c : K) (t r : O),
        Formula S P A → Eigen P S x c → algebraMap O K t * c = algebraMap O K r →
        t • A y = r • y := by
  obtain ⟨L,hL,hl⟩ := inverse_span hi x
  let v : ℕ → X → L := fun n i ↦ ⟨_,hl n i⟩
  have hv (i : X) : (v 0 i).val = x i := by
    change a⁻¹ ^ (0:ℕ) * x i = x i
    rw [pow_zero,one_mul]
  obtain ⟨f,hy⟩ := detects_value hf _ hv hx
  refine ⟨_,hy,hE.all_preimages _ (fun n ↦ ⟨_,hd.read_preimages f v (fun _ _ ↦ rfl) ha he n⟩),?_⟩
  exact fun _ _ _ _ _ hS hc ht ↦ hS.scaled_read f _ hv hc ht

end Adeles

end BUFM.Control

end
end


-- Positive.ScaledHecke
section



/-! # Descending the Satake coefficients without individual rational eigenvalues -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {O I M N J J' : Type u} [CommRing O] [AddCommGroup M] [Module O M]
    [AddCommGroup N] [Module O N] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    {b : Basis J O M} {b' : Basis J' O N} {c : Module.End O M} {c' : Module.End O N}

namespace Adeles
variable {X K : Type u} [Fintype X] [Field K] [Algebra O K] {a : K} {x : X → K}

variable {G : Type u} {T : Translates G} {P : Level G X}
    {D : Module.End O (X → O)} {L : Submodule O K}

open Spherical Matrix
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {u : Oˣ} {q : ℕ}
    {M₀ : Matrix ι ι O} {y : X → O} {β : ℕ → K}
    {A : ℕ → Module.End O (X → O)}

def ScaledHecke (A : ℕ → Module.End O (X → O)) (β : ℕ → K) (y : X → O) :=
  ∀ (j : ℕ) (t r : O), algebraMap O K t * β j = algebraMap O K r → t • A j y = r • y

omit [Fintype X]
theorem ScaledHecke.charpoly (h : ScaledHecke A β y)
    (hf : Function.Injective (algebraMap O K))
    (hs : Parameter q ((algebraMap O K).mapMatrix M₀) β (algebraMap O K u.val))
    (k : ℕ) : fullCoefficient (Fintype.card ι) q u A k y =
      M₀.charpoly.coeff k • y := by
  let f := algebraMap O K
  have ht : Parameter q (f.mapMatrix M₀) ((RingHom.id K) ∘ β) (RingHom.id K (f u.val)) := hs
  have hv := ht.coeff ((u.isUnit.map f).ne_zero) k
  rw [RingHom.id_apply,RingHom.mapMatrix_apply,Matrix.charpoly_map,Polynomial.coeff_map,
    coefficient] at hv
  rw [fullCoefficient]
  split_ifs at hv ⊢
  · apply h
    simpa only [labelScalar,map_mul,map_pow,map_neg,map_one,map_natCast,
      elementary,← mul_assoc] using hv
  · rw [← hf ((map_one f).trans hv),one_smul]
    rfl
  · rw [← hf ((map_zero f).trans hv),zero_smul]
    rfl

theorem ScaledHecke.trace [Nonempty ι] (h : ScaledHecke A β y)
    (hs : Parameter q ((algebraMap O K).mapMatrix M₀) β (algebraMap O K u.val)) :
    u.val • A 1 y = M₀.trace • y := by
  apply h
  rw [← hs.first ((u.isUnit.map _).ne_zero)]
  exact (AddMonoidHom.map_trace (algebraMap O K) M₀).symm

end Adeles

end BUFM.Control

end
end


-- Positive.ExactCoinvariants
section



/-! # Injectivity on Jacquet modules for smooth embeddings -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W I : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {r : G →* Module.End F V} {s : G →* Module.End F W}
    {f : I → V →ₗ[F] W} {v : V} {w : W}

variable {a : V →ₗ[F] W} {N H : Subgroup G} {u : G} {b c : F}

theorem small_to_full (h : N ≤ H) : coinvKer r N ≤ coinvKer r H := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g,z,rfl⟩ := hy
    exact Submodule.subset_span ⟨⟨g.val,h g.prop⟩,z,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul t y _ hy => exact Submodule.smul_mem _ t hy

variable (he : ∀ g v, a (r g v) = s g (a v))
include he

theorem compact_differences [CharZero F] (hi : Function.Injective a)
    (hr : Smooth r) (hs : Smooth s) (hv : a v ∈ differences s) :
    v ∈ differences r := by
  obtain ⟨y,hy,hvy⟩ := average_mod hr v
  have h := maps_differences a he hvy
  rw [map_sub] at h
  have hh : a y ∈ differences s := by simpa using (differences s).sub_mem hv h
  have hz := fixed_injective hs hh (fun g ↦ by rw [← he,hy g])
  have hp : y = 0 := hi (hz.trans (map_zero _).symm)
  rwa [hp,sub_zero] at hvy

theorem embedded_nonzero [CharZero F] (hi : Function.Injective a)
    (hr : Smooth (r.comp N.subtype)) (hs : Smooth (s.comp N.subtype))
    (hn : N ≤ H) (hu : u ∈ H.normalizer) (hex : Exhausts N H u)
    (hv : Torus.image r H v ≠ 0) : Torus.image s H (a v) ≠ 0 := by
  intro h
  have hd : a v ∈ coinvKer s H := (Submodule.Quotient.mk_eq_zero _).mp h
  obtain ⟨m,hm⟩ := exhaust hex hd
  have hk := hm m le_rfl
  rw [← he] at hk
  have ht : r (u^m) v ∈ coinvKer r N :=
    compact_differences (fun g ↦ he g.val) hi hr hs hk
  have hf := Torus.stable (H.normalizer.inv_mem (H.normalizer.pow_mem hu m))
    (small_to_full hn ht)
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply] at hf
  exact hv ((Submodule.Quotient.mk_eq_zero _).mpr hf)

theorem embedded_eigen (h : c • Torus.image r H (r u v) = b • Torus.image r H v) :
    c • Torus.image s H (s u (a v)) = b • Torus.image s H (a v) := by
  rw [← map_smul (Torus.image r H) c,← map_smul (Torus.image r H) b] at h
  have hd := (Submodule.Quotient.eq _).mp h
  have hf := maps_differences (s := s.comp H.subtype) (r := r.comp H.subtype)
    a (fun g ↦ he g.val) hd
  rw [map_sub,map_smul a c,map_smul a b,he] at hf
  rw [← map_smul (Torus.image s H) c,← map_smul (Torus.image s H) b]
  exact (Submodule.Quotient.eq _).mpr hf

end BUFM.Jacquet

end
end


-- Positive.LocalFactorAt
section



/-! # The actions of the local groups on the common adelic quotient -/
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


def translate (T : CompactPoints A) (g : T.H) (a : A) := T.point (g • T.point.symm a)

theorem translate_point (x : T.H ⧸ T.Γ) (g : T.H) : T.translate g (T.point x) = T.point (g • x) := by
  simp [translate]

theorem translate_mul (g h : T.H) (a : A) :
    T.translate (g*h) a = T.translate g (T.translate h a) := by
  simp [translate,mul_smul]

theorem translate_one (a : A) : T.translate 1 a = a := by
  simp [translate]

theorem commute {g h : T.H} (e : Commute g h) (a : A) :
    T.translate g (T.translate h a) = T.translate h (T.translate g a) := by
  rw [← translate_mul,e.eq,translate_mul]

def act (T : CompactPoints A) : MulAction T.H A where
  smul := T.translate
  one_smul := translate_one
  mul_smul := translate_mul

structure Part (T : CompactPoints A) (G : Type u) [Group G] [MulAction G A] where
  incl : G →* T.H
  proj : T.H →* G
  left : ∀ g, proj (incl g) = g
  other : ∀ g v, proj v = 1 → Commute (incl g) v
  acts : ∀ g a, g • a = T.translate (incl g) a

namespace Part
variable {e : T.Part G} {f : T.Part B}

def Apart (e : T.Part G) (f : T.Part B) := ∀ b, e.proj (f.incl b) = 1

theorem Apart.comm (h : Apart e f) (g : G) (b : B) (a : A) : b • g • a = g • b • a := by
  rw [e.acts,f.acts,f.acts,e.acts]
  exact T.commute (e.other _ _ (h b)).symm a

end Part

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.CompactBox
section


/-! # Factorization of a global compact subgroup at specified places -/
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

structure At (T : CompactPoints A) (P : Level A X) (U : Subgroup T.H) : Prop where
  opn : IsOpen (U : Set T.H)
  compact : IsCompact (U : Set T.H)
  byLevel : (via T P).By U

theorem At.finite (h : T.At P U) : Finite X := via_finite T P h.opn h.byLevel

theorem At.fibre (h : T.At P U) (a b : A) :
    P.π a = P.π b ↔ ∃ t : U, T.translate t.val a = b := by
  obtain ⟨x,rfl⟩ := T.point.surjective a
  obtain ⟨y,rfl⟩ := T.point.surjective b
  simpa only [translate_point,T.point.injective.eq_iff] using h.byLevel x y

structure Box (e : T.Part G) (U : Subgroup T.H) (K : Subgroup G) (V : Subgroup T.H) : Prop where
  zero : ∀ v ∈ V, e.proj v = 1
  product : ∀ x, x ∈ U ↔ ∃ (v : V) (k : K), v.val * e.incl k.val = x

theorem Box.cosets (h : Box e U K V) (l : T.At P U) :
    letI := T.act
    ProductCosets P K V := by
  letI := T.act
  constructor
  · intro g u a
    rw [e.acts,e.acts]
    exact T.commute (e.other _ _ (h.zero _ u.prop)) _
  intro a b
  rw [l.fibre]
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨v,k,hk⟩ := (h.product _).mp t.prop
    refine ⟨k⁻¹,v,?_⟩
    rw [Subgroup.coe_inv,inv_inv,e.acts,← hk,translate_mul]
    rfl
  rintro ⟨k,v,rfl⟩
  refine ⟨⟨_,(h.product _).mpr ⟨v,k⁻¹,rfl⟩⟩,?_⟩
  rw [translate_mul,e.acts]
  rfl

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.PartialCosets
section


/-! # The intermediate quotient by the compact level outside one set of places -/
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

structure Outside (e : T.Part G) (V : Subgroup T.H) where
  M : Type u
  [act : MulAction G M]
  q : Level A M
  away : ∀ a b, q.π a = q.π b ↔ ∃ v : V, T.translate v.val a = b
  equiv : ∀ (g : G) a, q.π (g • a) = g • q.π a

attribute [instance] Outside.act

theorem Box.outside (h : Box e U K V) : Nonempty (Outside e V) := by
  letI := T.act
  let S := Adeles.cosets A V
  have m : Descends S G := by
    constructor
    intro g a b he
    obtain ⟨v,rfl⟩ := (cosets_by A V _ _).mp he
    refine (cosets_by A V _ _).mpr ⟨v,?_⟩
    rw [e.acts,e.acts]
    exact T.commute (e.other _ _ (h.zero _ v.prop)).symm _
  obtain ⟨a,ha⟩ := m.action
  exact ⟨⟨_,S,cosets_by A V,fun g x ↦ (ha g x).symm⟩⟩

namespace Outside
variable (E : Outside e V)

def cut (P : Level A X) (h : ∀ a b, E.q.π a = E.q.π b → P.π a = P.π b) :
    Level E.M X where
  π := P.π ∘ E.q.sectionAt
  onto x := by
    obtain ⟨a,rfl⟩ := P.onto x
    exact ⟨E.q.π a,h _ _ (E.q.at_point _)⟩

theorem invariant (v : V) (a : A) : E.q.π (T.translate v.val a) = E.q.π a :=
  ((E.away a _).mpr ⟨v,rfl⟩).symm

end Outside

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.BoxProjection
section


/-! # Restriction of a coordinate projection to an adelic level -/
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

namespace Box
variable (h : Box e U K V) (E : Outside e V)

include h

theorem applied (v : V) (k : K) : e.proj (v.val*e.incl k.val) = k.val := by
  rw [map_mul,h.zero _ v.prop,one_mul,e.left]

theorem image (u : U) : e.proj u.val ∈ K := by
  obtain ⟨v,k,hk⟩ := (h.product _).mp u.prop
  rw [← hk,h.applied]
  exact k.prop

def restrict : U →* K := (e.proj.comp U.subtype).codRestrict K h.image

theorem onto : Function.Surjective h.restrict := by
  intro k
  refine ⟨⟨_,(h.product _).mpr ⟨1,k,rfl⟩⟩,Subtype.ext (h.applied 1 k)⟩

theorem ker (u : U) : h.restrict u = 1 ↔ u.val ∈ V := by
  constructor
  · intro hu
    have hp : e.proj u.val = 1 := congrArg Subtype.val hu
    obtain ⟨v,k,hk⟩ := (h.product _).mp u.prop
    rw [← hk,h.applied] at hp
    rw [← hk,hp,map_one,mul_one]
    exact v.prop
  exact fun hv ↦ Subtype.ext (h.zero _ hv)

theorem contains (v : V) : v.val ∈ U :=
  (h.product _).mpr ⟨v,1,by rw [Subgroup.coe_one,map_one,mul_one]⟩

end Box

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.CutByFactors
section


/-! # Passing each global level to its remaining local orbit map -/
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

namespace Box
variable (h : Box e U K V) (E : Outside e V)

include h in
theorem refines (l : T.At P U) (a b : A) (w : E.q.π a = E.q.π b) : P.π a = P.π b := by
  obtain ⟨v,rfl⟩ := (E.away _ _).mp w
  refine (l.fibre _ _).mpr ⟨⟨v.val,(h.product _).mpr ⟨v,1,?_⟩⟩,rfl⟩
  rw [Subgroup.coe_one,map_one,mul_one]

def cut (l : T.At P U) := E.cut P (h.refines E l)

theorem cut_π (l : T.At P U) (a : A) : (h.cut E l).π (E.q.π a) = P.π a :=
  h.refines E l _ _ (E.q.at_point (E.q.π a))

theorem cut_by (l : T.At P U) : (h.cut E l).By K := by
  intro x y
  obtain ⟨a,rfl⟩ := E.q.onto x
  obtain ⟨b,rfl⟩ := E.q.onto y
  rw [h.cut_π,h.cut_π,l.fibre]
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨v,k,hk⟩ := (h.product _).mp t.prop
    refine ⟨k,?_⟩
    rw [← hk,translate_mul,E.invariant,← e.acts,E.equiv]
    rfl
  rintro ⟨k,hk⟩
  obtain ⟨v,hv⟩ := (E.away (k.val • a) b).mp ((E.equiv _ _).trans hk)
  refine ⟨⟨_,(h.product _).mpr ⟨v,k,rfl⟩⟩,?_⟩
  rw [translate_mul,← e.acts,hv]

end Box

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.FreeCompactOpen
section


/-! # A free compact open subgroup on the adelic quotient -/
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

structure FreeOpen (T : CompactPoints A) where
  sub : Subgroup T.H
  opn : IsOpen (sub : Set T.H)
  compact : IsCompact (sub : Set T.H)
  free : ∀ g ∈ sub, ∀ a, T.translate g a = a → g = 1

def exceptional (T : CompactPoints A) (U : Subgroup T.H) (a : A) :=
  {g : stabilizer U (T.point.symm a) // g ≠ 1}

theorem exceptional_finite (hc : IsCompact (U : Set T.H)) (a : A) :
    Finite (T.exceptional U a) := by
  haveI := finite_stabilizer (Γ:=T.Γ) hc (T.point.symm a)
  unfold exceptional
  infer_instance

open Set
def badConjugates (T : CompactPoints A) (U : Subgroup T.H) (a : A) :=
  ⋃ g : T.exceptional U a, (fun y : T.H ↦ y * g.val.val.val * y⁻¹) '' (U : Set T.H)

theorem badConjugates_compact (hc : IsCompact (U : Set T.H)) (a : A) :
    IsCompact (T.badConjugates U a) := by
  haveI := exceptional_finite hc a
  exact isCompact_iUnion fun _ ↦ hc.image
    ((continuous_id.mul continuous_const).mul continuous_inv)

theorem outside_badConjugates (a : A) : 1 ∉ T.badConjugates U a := by
  intro h
  obtain ⟨g,y,_,he⟩ := mem_iUnion.mp h
  apply g.prop
  apply Subtype.ext
  apply Subtype.ext
  change g.val.val.val = 1
  exact mul_left_cancel (a:=y) (by rw [mul_one]; exact mul_inv_eq_one.mp he)

theorem At.bad (h : T.At P U) (g : T.H) (hg : g ∈ U) (hne : g ≠ 1)
    (a : A) (ha : T.translate g a = a) :
    g ∈ T.badConjugates U (P.sectionAt (P.π a)) := by
  let b := P.sectionAt (P.π a)
  obtain ⟨y,hy⟩ := (h.fibre b a).mp (P.at_point _)
  let z : U := y⁻¹ * ⟨g,hg⟩ * y
  have he : T.translate z.val b = b := by
    change T.translate (y.val⁻¹ * g * y.val) b = b
    rw [translate_mul, hy, translate_mul, ha, ← hy, ← translate_mul,inv_mul_cancel,translate_one]
  have hz : z ∈ stabilizer U (T.point.symm b) := by
    apply mem_stabilizer_iff.mpr
    apply T.point.injective
    exact he.trans (T.point.apply_symm_apply b).symm
  have hyz : y.val * z.val * y.val⁻¹ = g := by
    change y.val * (y.val⁻¹ * g * y.val) * y.val⁻¹ = g
    rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]
  have hx : (⟨z,hz⟩ : stabilizer U (T.point.symm b)) ≠ 1 := by
    intro hw
    have he : z.val = 1 := congrArg (fun w ↦ w.val.val) hw
    exact hne (hyz.symm.trans (by rw [he,mul_one,mul_inv_cancel]))
  exact mem_iUnion.mpr ⟨⟨⟨z,hz⟩,hx⟩,y.val,y.prop,hyz⟩

theorem At.freeOpen [NonarchimedeanGroup T.H] (h : T.At P U) :
    Nonempty T.FreeOpen := by
  haveI := h.finite
  let S := ⋃ x : X, T.badConjugates U (P.sectionAt x)
  have hS : IsCompact S := isCompact_iUnion fun x ↦ badConjugates_compact h.compact _
  have h1 : 1 ∈ Sᶜ := fun he ↦ by
    obtain ⟨x,hx⟩ := mem_iUnion.mp he
    exact outside_badConjugates _ hx
  have hm := (h.opn.inter hS.isClosed.isOpen_compl).mem_nhds ⟨U.one_mem,h1⟩
  obtain ⟨D,hD⟩ := NonarchimedeanGroup.is_nonarchimedean _ hm
  refine ⟨D.toSubgroup,D.isOpen,h.compact.of_isClosed_subset D.isClosed
    (fun x hx ↦ (hD hx).1),?_⟩
  intro g hg a ha
  by_contra hn
  exact (hD hg).2 (mem_iUnion.mpr ⟨P.π a,h.bad _ (hD hg).1 hn a ha⟩)
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.GlobalKernel
section




/-! # Forgetting the global diagonal action and normalizing the outside level -/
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
open Common
variable {Δ ι : Type u} [CommGroup Δ] {χ : U →* Δ}

theorem included (h : V = kernelGroup χ) : V ≤ U := by
  subst V
  rintro _ ⟨u,_,rfl⟩
  exact u.prop

theorem kerNormal (h : V = kernelGroup χ) (u : U) : u.val ∈ V.normalizer := by
  subst V
  have conj (t : U) (x : T.H) (hx : x ∈ kernelGroup χ) :
      t.val*x*t.val⁻¹ ∈ kernelGroup χ := by
    obtain ⟨v,hv,rfl⟩ := hx
    exact kernel_mem (t*v*t⁻¹) (by rw [map_mul,map_mul,show χ v = 1 from hv,
      mul_one,map_inv,mul_inv_cancel])
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  refine ⟨conj u g,fun h ↦ ?_⟩
  simpa only [Subgroup.coe_inv,inv_inv,← mul_assoc,inv_mul_cancel_left,
    inv_mul_cancel,one_mul,inv_mul_cancel_right] using conj u⁻¹ _ h

theorem Box.outside_normal (h : Box e U K V) (g : T.H) (hg : g ∈ U.normalizer) :
    g ∈ V.normalizer := by
  have he (x : T.H) : x ∈ V ↔ x ∈ U ∧ e.proj x = 1 := by
    refine ⟨fun xh ↦ ⟨h.contains ⟨_,xh⟩,h.zero _ xh⟩,fun ⟨xu,xe⟩ ↦ ?_⟩
    exact (h.ker ⟨x,xu⟩).mp (Subtype.ext xe)
  apply Subgroup.mem_normalizer_iff.mpr
  intro t
  rw [he,he,← (Subgroup.mem_normalizer_iff.mp hg t),map_mul,map_mul,map_inv,
    mul_inv_eq_one,mul_eq_left]

theorem kernel_at (h : V = kernelGroup χ) (v : T.At P V) : Kernel (via T P) χ := by
  subst V
  intro a b
  rw [v.byLevel]
  constructor
  · rintro ⟨⟨_,u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,rfl⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨⟨_,kernel_mem u hu⟩,rfl⟩

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.RegularCosets
section


/-! # Finite levels at free compact opens -/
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

variable {F : Type u} [Field F]

namespace FreeOpen
variable {D E L : T.FreeOpen}

def small (D : T.FreeOpen) (V : Subgroup T.H) (hv : IsOpen (V : Set T.H)) :
    T.FreeOpen where
  sub := D.sub ⊓ V
  opn := D.opn.inter hv
  compact := D.compact.inter_right (V.isClosed_of_isOpen hv)
  free g hg := D.free g hg.1

def meet (D E : T.FreeOpen) := D.small E.sub E.opn

theorem meet_le (D E : T.FreeOpen) : (D.meet E).sub ≤ D.sub := inf_le_left

theorem meet_le' (D E : T.FreeOpen) : (D.meet E).sub ≤ E.sub := inf_le_right

abbrev indices (D : T.FreeOpen) := letI := T.act; orbitRel.Quotient D.sub A
def level (D : T.FreeOpen) : Level A D.indices := letI := T.act; Adeles.cosets A D.sub

theorem atLevel (D : T.FreeOpen) : T.At D.level D.sub := by
  letI := T.act
  refine ⟨D.opn,D.compact,?_⟩
  intro a b
  change D.level.π (T.point a) = D.level.π (T.point b) ↔ _
  rw [show D.level.π (T.point a) = D.level.π (T.point b) ↔
      ∃ t : D.sub, T.translate t.val (T.point a) = T.point b from
    cosets_by A D.sub _ _]
  simp only [translate_point,T.point.injective.eq_iff]
  rfl

instance finite (D : T.FreeOpen) : Finite D.indices := D.atLevel.finite
instance inhabitedIndices (D : T.FreeOpen) : Nonempty D.indices :=
  ⟨D.level.π (T.point (QuotientGroup.mk (1:T.H)))⟩

abbrev π (D : T.FreeOpen) := D.level.π
abbrev rep (D : T.FreeOpen) := D.level.sectionAt

theorem at_rep (D : T.FreeOpen) (i : D.indices) : D.π (D.rep i) = i := D.level.at_point _

theorem same (D : T.FreeOpen) {g : T.H} (hg : g ∈ D.sub) (a : A) :
    D.π (T.translate g a) = D.π a := ((D.atLevel.fibre _ _).mpr ⟨⟨g,hg⟩,rfl⟩).symm

theorem lift (D : T.FreeOpen) (a : A) :
    ∃ t : D.sub, T.translate t.val (D.rep (D.π a)) = a :=
  (D.atLevel.fibre _ _).mp (D.at_rep _)

theorem free_eq (D : T.FreeOpen) {g h : D.sub} {a : A}
    (he : T.translate g.val a = T.translate h.val a) : g = h := by
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  apply D.free _ (D.sub.mul_mem (D.sub.inv_mem g.prop) h.prop) a
  rw [translate_mul,← he,← translate_mul,inv_mul_cancel,translate_one]

end FreeOpen
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.FreeRefinement
section


/-! # Uniform fibres of refinements at free levels -/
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

variable {F : Type u} [Field F]

namespace FreeOpen
variable {D E L : T.FreeOpen}

abbrev sheets (D E : T.FreeOpen) := E.sub ⧸ D.sub.subgroupOf E.sub

def pack (D E : T.FreeOpen) (x : E.indices × D.sheets E) :=
  D.π (T.translate x.2.out.val⁻¹ (E.rep x.1))

variable (h : D.sub ≤ E.sub)
include h

theorem agree {y z : A} (he : D.π y = D.π z) :
    E.π y = E.π z := by
  obtain ⟨u,rfl⟩ := (D.atLevel.fibre _ _).mp he
  exact (E.same (h u.prop) _).symm

theorem same_point (x : A) (y z : E.sub) :
    D.π (T.translate y.val⁻¹ x) = D.π (T.translate z.val⁻¹ x) ↔
      (y : D.sheets E) = z := by
  rw [QuotientGroup.eq,Subgroup.mem_subgroupOf,Subgroup.coe_mul,Subgroup.coe_inv]
  rw [D.atLevel.fibre]
  constructor
  · rintro ⟨t,ht⟩
    rw [← translate_mul] at ht
    let a : E.sub := ⟨t.val,h t.prop⟩
    have hh : a * y⁻¹ = z⁻¹ := E.free_eq (g:=a * y⁻¹) (h:=z⁻¹) ht
    have he : t.val * y.val⁻¹ = z.val⁻¹ := congrArg Subtype.val hh
    have e : y.val⁻¹ * z.val = t.val⁻¹ := by
      apply mul_left_cancel (a:=t.val)
      rw [← mul_assoc,he,inv_mul_cancel,mul_inv_cancel]
    rw [e]
    exact D.sub.inv_mem t.prop
  · intro ha
    have hb := D.sub.inv_mem ha
    rw [mul_inv_rev,inv_inv] at hb
    refine ⟨⟨_,hb⟩,?_⟩
    change T.translate (z.val⁻¹ * y.val) _ = _
    rw [← translate_mul,mul_inv_cancel_right]

theorem pack_bijective : Function.Bijective (D.pack E) := by
  constructor
  · rintro ⟨i,u⟩ ⟨j,v⟩ hx
    have hi := agree h hx
    simp only [pack,E.same (E.sub.inv_mem u.out.prop),E.same (E.sub.inv_mem v.out.prop),
      at_rep] at hi
    subst j
    have ht := (same_point h (E.rep i) u.out v.out).mp hx
    rw [QuotientGroup.out_eq',QuotientGroup.out_eq'] at ht
    rw [ht]
  · intro d
    obtain ⟨y,rfl⟩ := D.level.onto d
    obtain ⟨a,ha⟩ := E.lift y
    let z : D.sheets E := QuotientGroup.mk a⁻¹
    refine ⟨(E.π y,z),?_⟩
    have ht := (same_point h (E.rep (E.π y)) z.out a⁻¹).mpr (QuotientGroup.out_eq' z)
    rw [Subgroup.coe_inv,inv_inv,ha] at ht
    exact ht

def refineEquiv : E.indices × D.sheets E ≃ D.indices :=
  Equiv.ofBijective _ (pack_bijective h)

end FreeOpen
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.ProjectionFactor
section


/-! # The remaining orbit quotient is the quotient by the kernel of the local projection -/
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

namespace Box
variable (h : Box e U K V) (E : Outside e V)

theorem projection : Factor (via T E.q) h.restrict := by
  refine ⟨?_,?_,h.onto⟩
  · intro x y
    change E.q.π (T.point x) = E.q.π (T.point y) ↔ _
    rw [E.away]
    constructor
    · rintro ⟨v,hv⟩
      rw [translate_point] at hv
      exact ⟨⟨⟨v.val,h.contains v⟩,(h.ker _).mpr v.prop⟩,T.point.injective hv⟩
    · rintro ⟨u,rfl⟩
      exact ⟨⟨u.val.val,(h.ker _).mp u.prop⟩,translate_point _ _⟩
  intro u x
  change E.q.π (T.point (u.val • x)) = e.proj u.val • E.q.π (T.point x)
  obtain ⟨v,k,hk⟩ := (h.product _).mp u.prop
  rw [← translate_point,← hk,h.applied,translate_mul,E.invariant,← e.acts,E.equiv]

end Box

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.FreeMean
section


/-! # Compatibility of normalized counting measures without p-integral division -/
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

variable {F : Type u} [Field F]

namespace FreeOpen
variable {D E L : T.FreeOpen}

def Fixed (D : T.FreeOpen) (f : A → F) :=
  ∀ g ∈ D.sub, ∀ a, f (T.translate g a) = f a

variable {x y : A → F}

omit [Field F] in
theorem Fixed.descend (hx : D.Fixed x) (h : E.sub ≤ D.sub) : E.Fixed x :=
  fun g hg ↦ hx g (h hg)

omit [Field F] in
theorem Fixed.equal (hx : D.Fixed x) {a b : A} (he : D.π a = D.π b) :
    x a = x b := by
  obtain ⟨t,rfl⟩ := (D.atLevel.fibre _ _).mp he
  exact (hx _ t.prop _).symm

omit [Field F] in
theorem Fixed.rep (hx : D.Fixed x) (a : A) : x (D.rep (D.π a)) = x a :=
  hx.equal (D.at_rep _)

theorem Fixed.add (hx : D.Fixed x) (hy : D.Fixed y) : D.Fixed (x+y) :=
  fun _ hg a ↦ congrArg₂ (·+·) (hx _ hg a) (hy _ hg a)

theorem Fixed.smul (hx : D.Fixed x) (a : F) : D.Fixed (a • x) :=
  fun _ hg b ↦ congrArg (a * ·) (hx _ hg b)

omit [Field F] in
theorem Fixed.map {B : Type u} (hx : D.Fixed x) (u : F → B) :
    D.Fixed (fun a ↦ u (x a)) := fun _ hg b ↦ congrArg u (hx _ hg b)

theorem Fixed.mul (hx : D.Fixed x) (hy : D.Fixed y) : D.Fixed (x*y) :=
  fun _ hg b ↦ congrArg₂ (·*·) (hx _ hg b) (hy _ hg b)

instance fintype (D : T.FreeOpen) : Fintype D.indices := Fintype.ofFinite _

def mean (D : T.FreeOpen) (x : A → F) : F :=
  (Fintype.card D.indices : F)⁻¹ * ∑ i : D.indices, x (D.rep i)

variable [CharZero F]

theorem mean_refine (h : D.sub ≤ E.sub) (hx : E.Fixed x) :
    D.mean x = E.mean x := by
  let e := refineEquiv h
  let a := Classical.arbitrary E.indices
  haveI : Finite (D.sheets E) :=
    Finite.of_injective _ (e.injective.comp (Prod.mk_right_injective a))
  letI := Fintype.ofFinite (D.sheets E)
  have hn : (Fintype.card (D.sheets E) : F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have he : (∑ i, x (D.rep i)) = ∑ y : E.indices × D.sheets E, x (E.rep y.1) := by
    symm
    apply Fintype.sum_equiv e
    intro y
    change x _ = x (D.rep (D.π (T.translate y.2.out.val⁻¹ (E.rep y.1))))
    rw [(hx.descend h).rep, hx _ (E.sub.inv_mem y.2.out.prop)]
  unfold mean
  rw [he,Fintype.sum_prod_type,← Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  simp only [Finset.sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum]
  rw [mul_inv, mul_assoc,
    inv_mul_cancel_left₀ hn]

end FreeOpen
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.CutKernels
section



/-! # Diagonal kernels after passage to the local orbit space -/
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

namespace Box
variable (h : Box e U K V) (E : Outside e V)

variable {Δ : Type u} [CommGroup Δ] {χ : K →* Δ}
    (d : Box e U (Common.kernelGroup χ) V)

theorem kernel (l : T.At P U) : Kernel (d.cut E l) χ := by
  intro a b
  rw [d.cut_by E l]
  constructor
  · rintro ⟨⟨_,u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,rfl⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨⟨_,Common.kernel_mem u hu⟩,rfl⟩

variable [MulAction Δ X]

theorem units (l : T.At P U)
    (i : ∀ (u : K) a, P.π (u.val⁻¹ • a) = χ u • P.π a) (u : K) (z : E.M) :
    (d.cut E l).π (u.val⁻¹ • z) = χ u • (d.cut E l).π z := by
  obtain ⟨a,rfl⟩ := E.q.onto z
  rw [← E.equiv,d.cut_π,d.cut_π,i]

end Box

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.ShiftFreeLevel
section


/-! # Translation permutes the free double quotients at conjugate levels -/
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

variable {F : Type u} [Field F]

namespace FreeOpen
variable {D E L : T.FreeOpen}

def shift (D : T.FreeOpen) (g : T.H) : T.FreeOpen where
  sub := D.sub.comap ((MulAut.conj g)⁻¹).toMonoidHom
  opn := IsOpen.preimage (((Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g)).continuous)
    D.opn
  compact := ((Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g)).isCompact_preimage.mpr
    D.compact
  free y hy a ha := by
    have ht : g⁻¹ * y * g = 1 := by
      apply D.free (g⁻¹ * y * g) hy (T.translate g⁻¹ a)
      rw [← translate_mul,mul_inv_cancel_right,translate_mul,ha]
    exact mul_right_cancel (b:=g) (mul_left_cancel (a:=g⁻¹)
      (by rw [← mul_assoc,ht,one_mul,inv_mul_cancel]))

omit [Field F] in
theorem Fixed.shift {x : A → F} (hx : D.Fixed x) (g : T.H) :
    (D.shift g).Fixed (fun a ↦ x (T.translate g⁻¹ a)) := by
  intro y hy a
  have h := hx (g⁻¹ * y * g) hy (T.translate g⁻¹ a)
  rw [← translate_mul,mul_inv_cancel_right,translate_mul] at h
  exact h

theorem forward (D : T.FreeOpen) (g : T.H) (a : A) :
    (D.shift g).π (T.translate g (D.rep (D.π a))) = (D.shift g).π (T.translate g a) := by
  obtain ⟨t,ht⟩ := D.lift a
  have hy : g * t.val * g⁻¹ ∈ (D.shift g).sub := by
    change g⁻¹ * (g * t.val * g⁻¹) * g ∈ D.sub
    rw [← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]
    exact t.prop
  have he := (D.shift g).same hy (T.translate g (D.rep (D.π a)))
  rw [← translate_mul,inv_mul_cancel_right,translate_mul,ht] at he
  exact he.symm

theorem backward (D : T.FreeOpen) (g : T.H) (a : A) :
    D.π (T.translate g⁻¹ ((D.shift g).rep ((D.shift g).π a))) =
      D.π (T.translate g⁻¹ a) := by
  obtain ⟨t,ht⟩ := (D.shift g).lift a
  have he := D.same (g:=g⁻¹ * t.val * g) t.prop
    (T.translate g⁻¹ ((D.shift g).rep ((D.shift g).π a)))
  rw [← translate_mul,mul_inv_cancel_right,translate_mul,ht] at he
  exact he.symm

def permute (D : T.FreeOpen) (g : T.H) : D.indices ≃ (D.shift g).indices where
  toFun x := (D.shift g).π (T.translate g (D.rep x))
  invFun y := D.π (T.translate g⁻¹ ((D.shift g).rep y))
  left_inv x := by dsimp only; rw [D.backward,← translate_mul,inv_mul_cancel,translate_one,D.at_rep]
  right_inv y := by dsimp only; rw [D.forward,← translate_mul,mul_inv_cancel,translate_one,at_rep]

theorem mean_shift {x : A → F} (hx : D.Fixed x) (g : T.H) :
    (D.shift g).mean (fun a ↦ x (T.translate g⁻¹ a)) = D.mean x := by
  unfold mean
  rw [Fintype.card_congr (D.permute g)]
  congr 1
  symm
  apply Fintype.sum_equiv (D.permute g)
  intro i
  have ht := (hx.shift g).rep (T.translate g (D.rep i))
  rw [← translate_mul,inv_mul_cancel,translate_one] at ht
  exact ht.symm

end FreeOpen
end CompactPoints


end BUFM.Control.Adeles

end
end
