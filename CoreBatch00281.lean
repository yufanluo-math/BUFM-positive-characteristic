import CoreBatch00253
import CoreBatch00277
import CoreBatch00121
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import BUFM.AbsoluteCM
import CoreBatch00118


-- Positive.ProductLevels
section



/-! # Factorization of the compact levels at the auxiliary and ordinary places -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


def GoodFactor (P : Level A X) (G : Type u) [Group G] [MulAction G A] (T : Translates A) :
    Prop :=
  ∃ (B H : Type u) (_ : Group B) (_ : Group H) (_ : MulAction B A) (_ : MulAction H A)
    (U : Subgroup B) (V : Subgroup H) (s : B),
    ProductCosets P U V ∧ Lists U s T ∧ ∀ (g : G) (t : B) (a : A), t • g • a = g • t • a

theorem GoodFactor.outside {T : Translates A} (h : GoodFactor P G T) :
    GoodOutside P G T := by
  obtain ⟨B,H,i,j,k,l,U,V,s,r,c,e⟩ := h
  exact ⟨B,i,k,U,s,r.right,c,e⟩

open TriangularLevel
namespace Grid
variable {C : Grid.{u}} [MulAction C.GroupAt A] {W W' W₀ : C.Shape}


def Factored (W : C.Shape) (R : Representatives A I) (P : Level A X) : Prop :=
  (∃ (H : Type u) (_ : Group H) (_ : MulAction H A) (V : Subgroup H),
    ProductCosets P (allFactors W.K) V) ∧ ∀ i j, GoodFactor P C.GroupAt (R.good i j)

theorem Factored.level (h : Factored W R P) : AtLevel W R P := by
  obtain ⟨⟨H,i,j,V,h₁⟩,h₂⟩ := h
  exact ⟨h₁.right,fun i j ↦ (h₂ i j).outside.good⟩

def Depths (W' : C.Shape) (R : Representatives A I) (P : Level A X) (Q : Level A Y) : Prop :=
  ∃ (W : C.Shape) (H : Type u) (_ : Group H) (_ : MulAction H A) (V : Subgroup H),
    Deeper W W' ∧ ProductCosets P (allFactors W.K) V ∧
    ProductCosets Q (allFactors W'.K) V ∧ ∀ i j, GoodFactor Q C.GroupAt (R.good i j)

theorem Depths.ends (h : Depths W' R P Q) : ∃ W : C.Shape, Endpoints W W' R P Q := by
  obtain ⟨W,H,i,j,V,e,b,f,t⟩ := h
  exact ⟨W,e,b.relative f e.inclusion,f.right,fun i j ↦ (t i j).outside⟩


end Grid

end BUFM.Control.Adeles

end
end


-- Positive.AdelicSupport
section



/-! # Disjoint supports of right translations before passage to the finite levels -/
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

variable {S : Translates A} {s : G}

def Off (e : T.Part G) (S : Translates A) :=
  ∀ i, ∃ v, e.proj v = 1 ∧ ∀ a, S.move i a = T.translate v a

theorem Off.comm (h : Off e S) (i : S.I) (g : G) (a : A) :
    S.move i (g • a) = g • S.move i a := by
  obtain ⟨v,hv,hi⟩ := h i
  rw [hi,hi,e.acts,e.acts]
  exact T.commute (e.other _ _ hv).symm _

theorem Part.Apart.off (h : Part.Apart e f) {W : Subgroup B} {t : B} (a : Lists W t S) :
    Off e S := by
  obtain ⟨J,r,C,rfl⟩ := a
  exact fun i ↦ ⟨_,h ((C.c i).val*t)⁻¹,f.acts _⟩

def SphericalBox (e : T.Part G) (U : Subgroup T.H) (S : Translates A) :=
  ∃ (B : Type u) (_ : Group B) (_ : MulAction B A) (f : T.Part B)
    (W : Subgroup B) (V : Subgroup T.H) (t : B),
    e.Apart f ∧ Box f U W V ∧ Lists W t S

theorem SphericalBox.off (h : SphericalBox e U S) : Off e S := by
  obtain ⟨B,i,j,f,W,V,t,he,_,ht⟩ := h
  exact he.off ht

theorem SphericalBox.good (h : SphericalBox e U S) (l : T.At P U) : GoodFactor P G S := by
  obtain ⟨B,i,j,f,W,V,t,he,hb,ht⟩ := h
  exact ⟨B,T.H,i,T.group,j,T.act,W,V,t,hb.cosets l,ht,he.comm⟩

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.GlobalOrdinaryLevel
section


/-! # The ordinary levels on the compact adelic quotient -/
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

structure OrdinaryLevel (c : T.Part C.GroupAt) (W : C.Shape)
    (R : Representatives A I) (P : Level A X) (U : Subgroup T.H) : Prop where
  level : T.At P U
  primary : ∃ V, Box c U (allFactors W.K) V
  good : ∀ i j, SphericalBox c U (R.good i j)

theorem OrdinaryLevel.factored (h : OrdinaryLevel c W R P U) :
    Grid.Factored W R P := by
  obtain ⟨V,hV⟩ := h.primary
  exact ⟨⟨T.H,T.group,T.act,V,hV.cosets h.level⟩,fun i j ↦ (h.good i j).good h.level⟩

theorem OrdinaryLevel.separate (h : OrdinaryLevel c W R P U) :
    R.Separate C.GroupAt :=
  fun i j ↦ (h.good i j).off.comm

def Raised (c : T.Part C.GroupAt) (W' : C.Shape) (R : Representatives A I)
    (P : Level A X) (Q : Level A Y) (U : Subgroup T.H) :=
  ∃ W : C.Shape, ∃ U₀ V, T.At P U₀ ∧ T.At Q U ∧ Grid.Deeper W W' ∧
    Box c U₀ (allFactors W.K) V ∧ Box c U (allFactors W'.K) V ∧
    ∀ i j, SphericalBox c U (R.good i j)

theorem Raised.depths (h : Raised c W' R P Q U) : Grid.Depths W' R P Q := by
  obtain ⟨W,U₀,V,a,b,w,l,m,k⟩ := h
  exact ⟨W,T.H,T.group,T.act,V,w,l.cosets a,m.cosets b,fun i j ↦ (k i j).good b⟩

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.OutsideTranslate
section




/-! # Normalizers and supports on the partial quotient -/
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

namespace Outside
variable (E : Outside e V)

def move (t : T.H) (z : E.M) := E.q.π (T.translate t (E.q.sectionAt z))

theorem move_eq {t : T.H} (h : t ∈ V.normalizer) (a : A) :
    E.move t (E.q.π a) = E.q.π (T.translate t a) := by
  obtain ⟨v,hv⟩ := (E.away _ _).mp (E.q.at_point (E.q.π a))
  apply (E.away _ _).mpr
  refine ⟨⟨_,(Subgroup.mem_normalizer_iff.mp h _).mp v.prop⟩,?_⟩
  rw [← translate_mul,inv_mul_cancel_right,translate_mul,hv]

theorem comm {t : T.H} (h : t ∈ V.normalizer) (h₀ : e.proj t = 1) (g : G) (a : E.M) :
    E.move t (g • a) = g • E.move t a := by
  obtain ⟨x,rfl⟩ := E.q.onto a
  rw [← E.equiv,E.move_eq h,E.move_eq h,← E.equiv,e.acts,e.acts]
  exact congrArg E.q.π (T.commute (e.other _ _ h₀).symm _)

end Outside

namespace Box
variable (h : Box e U K V) (E : Outside e V)

theorem transfer (l : T.At P U) {Δ : Type u} [CommGroup Δ] [MulAction Δ X]
    {t : T.H} (n : t ∈ V.normalizer) (d : Δ)
    (hd : ∀ a, P.π (T.translate t a) = d • P.π a) (a : E.M) :
    (h.cut E l).π (E.move t a) = d • (h.cut E l).π a := by
  obtain ⟨x,rfl⟩ := E.q.onto a
  rw [E.move_eq n,h.cut_π,h.cut_π,hd]

def separated (l : T.At P U) (r : Off e R.positive)
    (s : ∀ i j, Off e (R.good i j)) : Separated R P (h.cut E l).π G where
  toLocal := E.q.π
  lift g a := g • a
  agrees := h.cut_π E l
  action := E.equiv
  positive g k := r.comm k g
  good g i j k := (s i j).comm k g

end Box

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.OutsideWeightLifts
section



/-! # Independence of supported representatives after imposing the outside level -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {PZ : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}

open Common
variable {U₀ : Subgroup T.H} {Δ F : Type u} [CommGroup Δ] [Field F]
    {χ : U →* Δ} {E : Outside e V}

namespace Outside

structure Lifted (e : T.Part G) (V : Subgroup T.H) (χ : U →* Δ) where
  rep : Δ → U
  section_eq : ∀ d, χ (rep d) = d
  supported : ∀ d, e.proj (rep d).val = 1
  normal : ∀ u : U, u.val ∈ V.normalizer
  trivial : ∀ u : U, χ u = 1 → e.proj u.val = 1 → u.val ∈ V

def lifted (h : Box e U₀ K V) (l : U₀ = kernelGroup χ)
    (hs : ∀ d, ∃ u : U, χ u = d ∧ e.proj u.val = 1) :
    Lifted e V χ where
  rep d := (hs d).choose
  section_eq d := (hs d).choose_spec.1
  supported d := (hs d).choose_spec.2
  normal u := h.outside_normal _ (kerNormal l u)
  trivial u hu he :=
    (h.ker ⟨u.val, l.symm ▸ kernel_mem u hu⟩).mp (Subtype.ext he)

namespace Lifted
variable (D : Lifted e V χ) (E : Outside e V)

include D in
theorem same (x y : U) (hx : e.proj x.val = 1) (hy : e.proj y.val = 1)
    (hh : χ x = χ y) (a : A) :
    E.q.π (T.translate x.val a) = E.q.π (T.translate y.val a) := by
  have hz : (y*x⁻¹).val ∈ V := D.trivial _ (by rw [map_mul,map_inv,hh,mul_inv_cancel])
    (by rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,hx,hy,inv_one,mul_one])
  apply (E.away _ _).mpr
  refine ⟨⟨_,hz⟩,?_⟩
  rw [← translate_mul,Subgroup.coe_mul,Subgroup.coe_inv,inv_mul_cancel_right]

end Lifted

end Outside
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.OutsideWeightAction
section


/-! # The diamond action on functions with level away from the auxiliary places -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {PZ : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}

open Common
variable {U₀ : Subgroup T.H} {Δ F : Type u} [CommGroup Δ] [Field F]
    {χ : U →* Δ} {E : Outside e V}

namespace Outside

namespace Lifted
variable (D : Lifted e V χ) (E : Outside e V)

def action (F : Type u) [Field F] : Δ →* Module.End F (E.M → F) where
  toFun d := pull F (E.move (D.rep d).val)
  map_one' := by
    ext f x
    obtain ⟨y,rfl⟩ := E.q.onto x
    change f (E.move (D.rep 1).val (E.q.π y)) = f (E.q.π y)
    rw [E.move_eq (D.normal _),D.same E (D.rep 1) 1 (D.supported _)
      (by rw [Subgroup.coe_one,map_one]) (by rw [D.section_eq,map_one]),
      Subgroup.coe_one,translate_one]
  map_mul' d d' := by
    ext f x
    obtain ⟨y,rfl⟩ := E.q.onto x
    change f (E.move (D.rep (d*d')).val (E.q.π y)) =
      f (E.move (D.rep d').val (E.move (D.rep d).val (E.q.π y)))
    rw [E.move_eq (D.normal _),E.move_eq (D.normal _),E.move_eq (D.normal _),← translate_mul]
    apply congrArg f
    exact D.same E _ (D.rep d' * D.rep d) (D.supported _)
      (by rw [Subgroup.coe_mul,map_mul,D.supported,D.supported,mul_one])
      (by rw [map_mul,D.section_eq,D.section_eq,D.section_eq,mul_comm]) _

theorem apply_rep (d : Δ) (y : E.M → F) (a : A) :
    D.action E F d y (E.q.π a) = y (E.q.π (T.translate (D.rep d).val a)) :=
  congrArg y (E.move_eq (D.normal _) a)

theorem central (d : Δ) (g : G) (y : E.M → F) (a : E.M) :
    D.action E F d y (g • a) = y (g • E.move (D.rep d).val a) :=
  congrArg y (E.comm (D.normal _) (D.supported d) g a)

end Lifted

end Outside
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.NarrowBox
section



/-! # Refining one set of coordinates in a product of compact levels -/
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


abbrev Part.refineAt (e : T.Part G) (U : Subgroup T.H) (K : Subgroup G) :=
  U ⊓ K.comap e.proj

theorem Box.narrow (h : Box e U K V) (hl : L ≤ K) :
    Box e (e.refineAt U L) L V where
  zero := h.zero
  product x := by
    constructor
    · rintro ⟨hu,hx⟩
      obtain ⟨v,k,rfl⟩ := (h.product _).mp hu
      change e.proj _ ∈ L at hx
      rw [h.applied] at hx
      exact ⟨v,⟨k.val,hx⟩,rfl⟩
    rintro ⟨v,k,rfl⟩
    refine ⟨(h.product _).mpr ⟨v,⟨k.val,hl k.prop⟩,rfl⟩,?_⟩
    change e.proj _ ∈ L
    rw [map_mul,h.zero _ v.prop,one_mul,e.left]
    exact k.prop

theorem Box.refineAway {W : Subgroup B} (h : Box f U W V) (ha : e.Apart f) (K : Subgroup G) :
    Box f (e.refineAt U K) W (e.refineAt V K) where
  zero _ hv := h.zero _ hv.1
  product x := by
    constructor
    · rintro ⟨hu,hx⟩
      obtain ⟨v,k,rfl⟩ := (h.product _).mp hu
      change e.proj _ ∈ K at hx
      rw [map_mul,ha _,mul_one] at hx
      exact ⟨⟨v.val,v.prop,hx⟩,k,rfl⟩
    rintro ⟨v,k,rfl⟩
    refine ⟨(h.product _).mpr ⟨⟨v.val,v.prop.1⟩,k,rfl⟩,?_⟩
    change e.proj _ ∈ K
    rw [map_mul,ha _,mul_one]
    exact v.prop.2

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.NarrowCosets
section


/-! # Compact open refinements and their finite orbit sets -/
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


def Part.OpenAt (e : T.Part G) (K : Subgroup G) :=
  IsOpen ((K.comap e.proj : Subgroup T.H) : Set T.H)

theorem At.from_cosets (U : Subgroup T.H) (ho : IsOpen (U : Set T.H))
    (hc : IsCompact (U : Set T.H)) :
    letI := T.act
    T.At (cosets A U) U := by
  letI := T.act
  refine ⟨ho,hc,?_⟩
  intro x y
  change (cosets A U).π (T.point x) = (cosets A U).π (T.point y) ↔ _
  rw [cosets_by A U]
  apply exists_congr
  intro u
  change T.translate u.val (T.point x) = T.point y ↔ u.val • x = y
  rw [translate_point,T.point.injective.eq_iff]

theorem At.narrow (h : T.At P U) (hk : e.OpenAt K) :
    letI := T.act
    T.At (cosets A (e.refineAt U K)) (e.refineAt U K) :=
  At.from_cosets _ (h.opn.inter hk)
    (h.compact.inter_right ((K.comap e.proj).isClosed_of_isOpen hk))

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.SphericalOutside
section


/-! # Ordinary and spherical factorizations away from a refined factor -/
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


variable {S : Translates A}

def SphericalOutside (e : T.Part G) (c : T.Part C.GroupAt) (U : Subgroup T.H)
    (S : Translates A) :=
  ∃ (B : Type u) (_ : Group B) (_ : MulAction B A) (f : T.Part B)
    (W : Subgroup B) (V : Subgroup T.H) (t : B),
    c.Apart f ∧ e.Apart f ∧ Box f U W V ∧ Lists W t S

theorem SphericalOutside.outside (h : SphericalOutside e c U S) : Off e S := by
  obtain ⟨_,_,_,_,_,_,_,_,hp,_,hs⟩ := h
  exact hp.off hs

theorem SphericalOutside.original (h : SphericalOutside e c U S) : SphericalBox c U S := by
  obtain ⟨B,m,n,f,W,V,t,hp,_,hx,hs⟩ := h
  exact ⟨B,m,n,f,W,V,t,hp,hx,hs⟩

theorem SphericalOutside.narrow (h : SphericalOutside e c U S) (K : Subgroup G) :
    SphericalBox c (e.refineAt U K) S := by
  obtain ⟨B,m,n,f,W,V,t,hp,hq,hx,hs⟩ := h
  exact ⟨B,m,n,f,W,_,t,hp,hx.refineAway hq K,hs⟩

structure SharedLevel (e : T.Part G) (c : T.Part C.GroupAt) (W : C.Shape)
    (R : Representatives A I) (P : Level A X) (U : Subgroup T.H) : Prop where
  level : T.At P U
  primary : ∃ V, Box c U (allFactors W.K) V
  apart : e.Apart c
  good : ∀ i j, SphericalOutside e c U (R.good i j)

theorem SharedLevel.original (h : SharedLevel e c W R P U) : OrdinaryLevel c W R P U :=
  ⟨h.level,h.primary,fun i j ↦ (h.good i j).original⟩

theorem SharedLevel.narrow (h : SharedLevel e c W R P U) (hk : e.OpenAt K) :
    letI := T.act
    OrdinaryLevel c W R (cosets A (e.refineAt U K)) (e.refineAt U K) := by
  obtain ⟨V,hV⟩ := h.primary
  exact ⟨h.level.narrow hk,⟨_,hV.refineAway h.apart K⟩,fun i j ↦ (h.good i j).narrow K⟩

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.PrimeQuotient
section




/-! # Prime order quotients in a finite soluble Galois group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace CyclicTower
variable {G H Y : Type u} [Group G] [Group H] [Group Y]

theorem nontrivial_quotient {N : Subgroup G} [N.Normal] (h : N ≠ ⊤) :
    Nontrivial (G ⧸ N) := by
  obtain ⟨g,hg⟩ := not_forall.mp (mt (N.eq_top_iff').mpr h)
  exact ⟨⟨(QuotientGroup.mk' N) g,1,mt (QuotientGroup.eq_one_iff g).mp hg⟩⟩

theorem simple_quotient {N : Subgroup G} [N.Normal] (h : IsCoatom N) :
    IsSimpleGroup (G ⧸ N) := by
  haveI := nontrivial_quotient h.1
  constructor
  intro D _
  let q := QuotientGroup.mk' N
  have hl : N ≤ D.comap q := (QuotientGroup.ker_mk' N).symm.le.trans (Subgroup.ker_le_comap q D)
  have hi := Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
  rcases hl.eq_or_lt with he|ht
  · left
    apply hi
    exact he.symm.trans (QuotientGroup.ker_mk' N).symm
  right
  apply hi
  exact (h.2 _ ht).trans (Subgroup.comap_top _).symm

theorem prime_quotient (G : Type u) [Group G] [Finite G] [IsSolvable G] [Nontrivial G] :
    ∃ (B : Type u) (_ : CommGroup B), (Nat.card B).Prime ∧
      ∃ q : G →* B, Function.Surjective q := by
  let A := Abelianization G
  haveI : Nontrivial A :=
    nontrivial_quotient (IsSolvable.commutator_lt_top_of_nontrivial G).ne
  obtain ⟨N,hN⟩ := IsCoatomic.exists_coatom (Subgroup A)
  haveI := simple_quotient hN
  have hs : Function.Surjective (Abelianization.of (G := G)) :=
    QuotientGroup.mk'_surjective _
  exact ⟨A ⧸ N,inferInstance,IsSimpleGroup.prime_card,
    (QuotientGroup.mk' N).comp Abelianization.of,(QuotientGroup.mk'_surjective N).comp hs⟩

end CyclicTower
end BUFM.PositiveBG

end
end


-- Positive.PrimeSeries
section


/-! # Chains of subgroups cut out by characters of prime order -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace CyclicTower
variable {G H Y : Type u} [Group G] [Group H] [Group Y]

/-- An intervening trivial step is allowed. -/
inductive Series (G : Type u) [Group G] : Subgroup G → Subgroup G → Prop
  | refl (A : Subgroup G) : Series G A A
  | prime (A : Subgroup G) {B : Type u} [CommGroup B] (hp : (Nat.card B).Prime)
      (q : A →* B) : Series G A (q.ker.map A.subtype)
  | trans {A B D : Subgroup G} : Series G A B → Series G B D → Series G A D

namespace Series
variable {A B D : Subgroup G}

theorem via {P : Type u} [CommGroup P] (hp : (Nat.card P).Prime)
    (j : H →* G) (hj : Function.Injective j) (q : H →* P) :
    Series G j.range (q.ker.map j) := by
  let e := MonoidHom.ofInjective hj
  let f := q.comp e.symm.toMonoidHom
  have he : f.ker.map j.range.subtype = q.ker.map j := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨e.symm t,ht,congrArg Subtype.val (e.apply_symm_apply t)⟩
    rintro ⟨t,ht,rfl⟩
    refine ⟨e t,?_,rfl⟩
    change q (e.symm (e t)) = 1
    rwa [e.symm_apply_apply]
  rw [← he]
  exact .prime _ hp f

theorem pull (h : Series G A B) (j : H →* G) :
    Series H (A.comap j) (B.comap j) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ u v => exact .trans u v
  | @prime U P _ hp q =>
    let e := (j.comp (U.comap j).subtype).codRestrict U (fun t ↦ t.property)
    let f := q.comp e
    have he : f.ker.map (U.comap j).subtype = (q.ker.map U.subtype).comap j := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨e z,hz,rfl⟩
      rintro ⟨z,hz,hx⟩
      have hk : x ∈ U.comap j := (show j x ∈ U from hx ▸ z.property)
      refine ⟨⟨x,hk⟩,?_,rfl⟩
      have hy : e ⟨x,hk⟩ = z := Subtype.ext hx.symm
      change q (e ⟨x,hk⟩) = 1
      rwa [hy]
    rw [← he]
    exact .prime _ hp f

end Series

end CyclicTower
end BUFM.PositiveBG

end
end


-- Positive.SolubleSeries
section


/-! # Resolving an arbitrary soluble step by prime cyclic steps -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace CyclicTower
variable {G H Y : Type u} [Group G] [Group H] [Group Y]

theorem ker_smaller [Finite Y] {B : Type u} [CommGroup B] (hp : (Nat.card B).Prime)
    (q : Y →* B) (hq : Function.Surjective q) : Nat.card q.ker < Nat.card Y := by
  have hi : q.ker.index = Nat.card B := by
    rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hq]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have hm := q.ker.card_eq_card_quotient_mul_card_subgroup
  rw [← Subgroup.index_eq_card,hi] at hm
  rw [hm]
  exact lt_mul_of_one_lt_left Nat.card_pos hp.one_lt

theorem Series.soluble {H Y : Type u} [Group H] [Group Y] [Finite Y] [IsSolvable Y] (j : H →* G) (hj : Function.Injective j)
    (q : H →* Y) : Series G j.range (q.ker.map j) := by
  rcases subsingleton_or_nontrivial Y with ha|ha
  · have he : q.ker.map j = j.range := by
      rw [MonoidHom.range_eq_map]
      congr 1
      exact (q.ker.eq_top_iff').mpr fun x ↦ MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
    rw [he]
    exact .refl _
  obtain ⟨B,hB,hp,u,hu⟩ := prime_quotient Y
  let N := (u.comp q).ker
  let f := (q.comp N.subtype).codRestrict u.ker (fun x ↦ x.property)
  have ht := Series.soluble (j.comp N.subtype) (hj.comp Subtype.val_injective) f
  have he : f.ker.map (j.comp N.subtype) = q.ker.map j := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t.val,MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp ht)),rfl⟩
    rintro ⟨t,ht,rfl⟩
    have hn : t ∈ N := by
      change u (q t) = 1
      rw [MonoidHom.mem_ker.mp ht,map_one]
    exact ⟨⟨t,hn⟩,MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp ht)),rfl⟩
  rw [he,MonoidHom.range_comp,Subgroup.range_subtype] at ht
  exact (Series.via hp j hj (u.comp q)).trans ht
termination_by Nat.card Y
decreasing_by exact ker_smaller hp u hu

end CyclicTower
end BUFM.PositiveBG

end
end


-- Positive.GridDiamonds
section


/-! # Diagonal actions from local units, allowing an old-prime component -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

open RawHecke
variable {H : RawHecke I O (X → O)} {H' : RawHecke I O (Y → O)}
    {R : Representatives A I}

open Matrix

namespace Grid
variable {C : Grid.{u}} [MulAction C.GroupAt A] {Δ : Type u}
    [CommGroup Δ] [MulAction Δ X] {U₀ : J → Translates A}

variable {W W' : C.Shape}

def UnitsAt (C : Grid.{u}) (t : C.GroupAt) :=
  ∀ v, ∃ b : DiagonalForm (t v), ∀ i, b.d i ∈ C.O v ∧ (b.d i)⁻¹ ∈ C.O v

def Diamonds (C : Grid.{u}) [MulAction C.GroupAt A] (R : Representatives A I)
    (P : Level A X) (Δ : Type u) [CommGroup Δ] [MulAction Δ X] : Prop :=
  ∀ d : Δ, ∃ (t : C.GroupAt) (δ : A → A), C.UnitsAt t ∧
    (∀ g : C.GroupAt, ∀ a, δ (g • a) = g • δ a) ∧
    (∀ i j k a, (R.good i j).move k (δ a) = δ ((R.good i j).move k a)) ∧
    ∀ a, P.π (t⁻¹ • δ a) = d • P.π a

theorem UnitsAt.conjugates (W : C.Shape) {t : C.GroupAt} (ht : C.UnitsAt t) :
    t ∈ (allFactors C.N).normalizer ∧ Commute t C.s := by
  choose b u using ht
  refine ⟨Subgroup.mem_normalizer_iff.mpr fun a ↦ ?_,
    funext fun v ↦ ((C.regular v).form.pair (b v)).eq⟩
  change a ∈ Subgroup.pi Set.univ C.N ↔ _ ∈ Subgroup.pi Set.univ C.N
  rw [Subgroup.mem_pi,Subgroup.mem_pi]
  exact forall_congr' fun v ↦ forall_congr' fun _ ↦
    Subgroup.mem_normalizer_iff.mp ((W.atPlace v).triangular.unitsNormalize (b v) (u v)) (a v)

theorem AtLevel.diamonds (h : AtLevel W R P) (d : Lists (allFactors C.N) C.s R.positive)
    (hg : R.Separate C.GroupAt) (hd : C.Diamonds R P Δ) :
    R.Normalized P Δ := by
  refine d.diamonds (h.here.restrict W.step.2.left) ?_ ?_
  · intro x
    obtain ⟨t,δ,ht,hδ,_,ha⟩ := hd x
    exact ⟨t,(ht.conjugates W).1,(ht.conjugates W).2,δ,hδ,ha⟩
  · intro x
    obtain ⟨t,δ,_,_,he,ha⟩ := hd x
    refine ⟨fun a ↦ t⁻¹ • δ a,ha,fun i j k a ↦ ?_⟩
    rw [hg,he]

end Grid

end Adeles


end BUFM.Control

end
end


-- Positive.UnitSupports
section




/-! # Simultaneous lifts of the two sets of diagonal units -/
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

def Remote (T : CompactPoints A) (t : T.H) (S : Translates A) :=
  ∀ i, ∃ v, Commute v t ∧ ∀ a, S.move i a = T.translate v a

theorem Remote.comm {t : T.H} {S : Translates A} (h : T.Remote t S) (i : S.I) (a : A) :
    S.move i (T.translate t a) = T.translate t (S.move i a) := by
  obtain ⟨v,hv,hi⟩ := h i
  rw [hi,hi]
  exact T.commute hv _

structure Lifts (e : T.Part G) (c : T.Part C.GroupAt) (χ : U →* Δ)
    (R : Representatives A I) (P : Level A X) (Q : Level A Y) (D : Level A Z)
    [MulAction Δ X] [MulAction Δ Y] [MulAction Δ Z] : Prop where
  supported : ∀ d, ∃ t : U, χ t = d ∧ e.proj t.val = 1 ∧
    C.UnitsAt (c.proj t.val)⁻¹ ∧ ∀ i j, T.Remote t.val (R.good i j)
  hyp : ∀ (u : U) a, D.π (T.translate u.val a) = χ u • D.π a
  iw : ∀ (u : U), e.proj u.val = 1 → ∀ a, P.π (T.translate u.val a) = χ u • P.π a
  small : ∀ (u : U), e.proj u.val = 1 → ∀ a, Q.π (T.translate u.val a) = χ u • Q.π a

variable (h : Lifts e c χ R P Q D)
include h

theorem Lifts.onto : Function.Surjective χ := fun d ↦
  let ⟨t,ht,_⟩ := h.supported d
  ⟨t,ht⟩

theorem Lifts.diamonds (s : R.Separate C.GroupAt) : C.Diamonds R Q Δ := by
  intro d
  obtain ⟨t,rfl,ht,hc,hg⟩ := h.supported d
  let v := (c.proj t.val)⁻¹
  refine ⟨v,fun a ↦ v • T.translate t.val a,hc,?_,?_,?_⟩
  · intro g a
    have hu : c.proj (c.incl v*t.val) = 1 := by
      rw [map_mul,c.left]
      exact inv_mul_cancel _
    simp only [c.acts,← translate_mul,← mul_assoc]
    rw [(c.other g _ hu).symm.eq,mul_assoc]
  · intro i j k a
    rw [s,(hg i j).comm]
  · intro a
    rw [inv_smul_smul,h.small _ ht]

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.DiamondsCommute
section


/-! # Commutation of all column operators with all weight characters -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000


namespace Adeles
variable {A X Y Z I J O : Type u} [CommRing O]

variable {P : Level A X} {Q : Level A Y} {f : Y → X}
    {T D : Translates A} {x : Module.End O (X → O)} {y : Module.End O (Y → O)}

open RawHecke
variable {H : RawHecke I O (X → O)} {H' : RawHecke I O (Y → O)}
    {R : Representatives A I}

open Matrix

namespace Grid
variable {C : Grid.{u}} [MulAction C.GroupAt A] {Δ : Type u}
    [CommGroup Δ] [MulAction Δ X] {U₀ : J → Translates A}

variable {W W' : C.Shape}

omit [CommRing O] in
theorem column_normal (h : AtLevel W R P) (hu : C.Columns U₀) (hd : C.Diamonds R P Δ)
    (j : J) (d : Δ) : (U₀ j).Normalized P d := by
  obtain ⟨u,t,hL⟩ := hu
  obtain ⟨x,δ,hx,hδ,_,ha⟩ := hd d
  have he : Commute x (u j) := by
    apply funext
    intro v
    obtain ⟨b,_⟩ := hx v
    exact (b.pair (t j v).some.form).eq.symm
  have H : ∀ T, Lists (allFactors C.N) (u j) T → T.Normalized P d := by
    rintro _ ⟨_,_,B,rfl⟩
    exact normalized_translation B (h.here.restrict W.step.2.left)
      ⟨x,(hx.conjugates W).1,he,δ,hδ,ha⟩
  exact H _ (hL j)

theorem column_commutes (h : AtLevel W R P) (hp : Lists (allFactors C.N) C.s R.positive)
    (hu : C.Columns U₀) (hd : C.Diamonds R P Δ) (j : J) (d : Δ) (x : X → O) :
    shift d ((U₀ j).op P x) = (U₀ j).op P (shift d x) := by
  exact ((h.operators hp hu).effective j).formula.commutes_with_shift
    (column_normal h hu hd j d) x

end Grid
end Adeles
end BUFM.Control

end
end


-- Positive.SharedSubgroup
section



/-! # Compact subgroups before the construction of any finite orbit set -/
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


def DeeperSubgroup (c : T.Part C.GroupAt) (W' : C.Shape)
    (R : Representatives A I) (P : Level A X) (U : Subgroup T.H) :=
  IsOpen (U : Set T.H) ∧ IsCompact (U : Set T.H) ∧
  ∃ W : C.Shape, ∃ U₀ V, T.At P U₀ ∧ Grid.Deeper W W' ∧
    Box c U₀ (allFactors W.K) V ∧ Box c U (allFactors W'.K) V ∧
    ∀ i j, SphericalBox c U (R.good i j)

theorem DeeperSubgroup.raised (h : DeeperSubgroup c W' R P U) :
    ∃ X : Type u, ∃ Q : Level A X, Raised c W' R P Q U := by
  obtain ⟨ho,hc,W,U₀,V,hx,hk,hb,hl,he⟩ := h
  letI := T.act
  exact ⟨_,cosets A U,W,U₀,V,hx,At.from_cosets U ho hc,hk,hb,hl,he⟩

structure SharedSubgroup (e : T.Part G) (c : T.Part C.GroupAt) (W : C.Shape)
    (R : Representatives A I) (U : Subgroup T.H) : Prop where
  opn : IsOpen (U : Set T.H)
  compact : IsCompact (U : Set T.H)
  primary : ∃ V, Box c U (allFactors W.K) V
  apart : e.Apart c
  good : ∀ i j, SphericalOutside e c U (R.good i j)

theorem SharedSubgroup.orbits (h : SharedSubgroup e c W R U) :
    ∃ X : Type u, ∃ P : Level A X, SharedLevel e c W R P U := by
  letI := T.act
  exact ⟨_,cosets A U,At.from_cosets U h.opn h.compact,h.primary,h.apart,h.good⟩

theorem SharedSubgroup.narrow (h : SharedSubgroup e c W R U) (hk : e.OpenAt K) :
    ∃ X : Type u, ∃ P : Level A X, OrdinaryLevel c W R P (e.refineAt U K) := by
  obtain ⟨_,_,hl⟩ := h.orbits
  letI := T.act
  exact ⟨_,_,hl.narrow hk⟩

def SupportedUnits {Δ : Type u} [CommGroup Δ] (e : T.Part G) (c : T.Part C.GroupAt)
    (χ : U →* Δ) (R : Representatives A I) :=
  ∀ d, ∃ t : U, χ t = d ∧ e.proj t.val = 1 ∧
    C.UnitsAt (c.proj t.val)⁻¹ ∧ ∀ i j, T.Remote t.val (R.good i j)

end CompactPoints


end BUFM.Control.Adeles

end
end
