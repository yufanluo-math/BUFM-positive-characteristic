import CoreBatch00283
import CoreBatch00277
import CoreBatch00280
import CoreBatch00103
import CoreBatch00281
import CoreBatch00118
import CoreBatch00250
import CoreBatch00278


-- Positive.DiagonalCoordinates
section





/-! # Using the same integral coordinates for both freeness arguments -/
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
open Common IsLocalRing
variable {Δ ι : Type u} [CommGroup Δ] {χ : U →* Δ}
inductive DiagonalCoordinates (T : CompactPoints A) (p u₀ : ℕ) [Fact p.Prime] (ι : Type u)
    [Fintype ι] [LinearOrder ι] {Δ : Type u} [CommGroup Δ]
    {U : Subgroup T.H} (χ : U →* Δ) : Prop
  | diagonal {V J : Type u} [Fintype V] [Fintype J]
    {O : V → Type u} [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)] [∀ i, CharZero (O i)]
    [∀ i, IsDiscreteValuationRing (O i)] [∀ i, Finite (ResidueField (O i))]
    [∀ i, CharP (ResidueField (O i)) p]
    [∀ i, TopologicalSpace (O i)] [∀ i, IsTopologicalRing (O i)] [∀ i, T2Space (O i)]
    [∀ i, CompactSpace (O i)]
    {K : J → Type u} [∀ j, Field (K j)] [∀ j, Finite (K j)]
    {b : ℕ} {d : Deck p u₀ ι Δ O K}
    (C : Coordinates T.Γ χ d b) (hf : threshold d ≤ b)
    (hb : 2 + Fintype.card ι ≤ b) (he : bound p (O d.place) ι ≤ u₀)


variable {p j u₀ : ℕ} [Fact p.Prime] [Fintype ι] [LinearOrder ι]

theorem DiagonalCoordinates.deck [MulAction Δ Y] (c : T.DiagonalCoordinates p u₀ ι χ)
    (a : T.At P U) (b : T.At Q V) (h : V = kernelGroup χ)
    (hs : Function.Surjective χ) (e : ∀ u : U, ∀ z, Q.π (T.translate u.val z) = χ u • Q.π z) :
    CompactDeck T p ι Δ P Q := by
  cases c with
  | diagonal C hf _ he =>
    refine .diagonal C a.compact hs (kernel_at h b) ?_ a.byLevel hf he
    intro u z
    simpa only [via,Function.comp_apply,translate_point] using (e u (T.point z)).symm

open Panel
variable {J : Type u} {L : J → Panel.Place.{u}} [MulAction (ProductGroup L ι) A]
    {q : T.Part (ProductGroup L ι)} {W : Subgroup T.H}

theorem DiagonalCoordinates.panel (c : T.DiagonalCoordinates p u₀ ι χ)
    (b : T.At Q V) (h : V = kernelGroup χ)
    (m : Box q V (hyperspecial L ι) W) (E : Outside q W)
    (f : Nonempty J → ∀ g ∈ T.Γ, q.proj g = 1 → g = 1) :
    Panel.Projection T p j u₀ L ι E.q.π := by
  cases c with
  | @diagonal V' J' _ _ O _ _ _ _ _ _ _ _ _ _ K' _ _ k d C _ hb he =>
    let i := Subgroup.inclusion (included h)
    exact .compact hb he b.compact E.q.onto q.proj m.restrict (fun _ ↦ rfl) f
      (m.projection E) C.localMap C.faithful ((C.atP d.place).comp i)
      (fun x ↦ C.restricts (i x)) (fun x ↦ C.upper d.place (i x))

end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.SummandsAtKernel
section



/-! # Fixed functions on a quotient by a retained congruence subgroup -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset LinearMap
universe u v w
set_option maxHeartbeats 1200000

namespace Pieces
open Jacquet
variable {F M Y I H : Type u} [Field F] [Group H] [MulAction H M]
    {P : Level M Y} {D : Subgroup H} {V : I → Submodule F (M → F)}
    {i j : I} {x : M → F}

open Common
variable {U : Subgroup H} {Δ : Type u} [CommGroup Δ] {χ : U →* Δ}

theorem kernel_quotient (h : Kernel P χ) : P.By (kernelGroup χ) := by
  intro x y
  rw [h]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨⟨g.val,g,hg,rfl⟩,rfl⟩
  · rintro ⟨⟨g,⟨z,hz,rfl⟩⟩,he⟩
    exact ⟨z,hz,he⟩

theorem at_quotient (h : P.By D)
    (hs : ∀ i g x, x ∈ V i → translation M F (g : H) x ∈ V i)
    (hi : iSupIndep V) (ht : ∀ y, pull F P.π y ∈ iSup V) :
    AtLevel P D V := by
  refine ⟨hs,hi,ht,fun g m ↦ ((h m _).mpr ⟨g⁻¹,rfl⟩).symm,?_⟩
  intro i x _ hx
  refine ⟨x ∘ P.sectionAt,?_⟩
  funext a
  obtain ⟨g,hg⟩ := (h _ _).mp (P.at_point (P.π a))
  change x (P.sectionAt (P.π a)) = x a
  have he : x (g.val⁻¹ • a) = x a := congrFun (hx g) a
  have hh : g.val⁻¹ • a = P.sectionAt (P.π a) :=
    inv_smul_eq_iff.mpr hg.symm
  rwa [hh] at he

end Pieces
end BUFM.Control.Adeles

end
end


-- Positive.SmoothPieces
section




/-! # One discrete decomposition of the smooth automorphic functions at infinity type zero -/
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

/-- The summands are on the whole adelic quotient. The exhaustion only
concerns functions invariant under a compact open subgroup. -/
structure SmoothPieces (T : CompactPoints A) (F : Type u) [Field F] where
  index : Type u
  space : index → Submodule F (A → F)
  indep : iSupIndep space
  stable : ∀ i g y, y ∈ space i → pull F (T.translate g) y ∈ space i
  total : ∀ {X : Type u} (P : Level A X) {U : Subgroup T.H}, T.At P U →
    ∀ y, pull F P.π y ∈ iSup space

namespace SmoothPieces
variable (W : SmoothPieces T F)

theorem at_level (l : T.At P U) : letI := T.act
    Pieces.AtLevel P U W.space := by
  letI := T.act
  exact Pieces.at_quotient (fun a b ↦ l.fibre a b)
    (fun i g ↦ W.stable i g⁻¹) W.indep (W.total P l)

theorem complete (l : T.At P U) :
    iSup (Pieces.restricted P W.space) = ⊤ := by
  letI := T.act
  exact (W.at_level l).complete

theorem at_sum {S : Translates A} (h : Off e S) (hm : Matched S P P)
    (i : W.index) {y : X → F} (hy : y ∈ Pieces.restricted P W.space i) :
    S.op P y ∈ Pieces.restricted P W.space i := by
  have he : pull F P.π (S.op P y) = ∑ j, pull F (S.move j) (pull F P.π y) := by
    funext a
    rw [sum_apply]
    exact hm.formula y a
  change pull F P.π (S.op P y) ∈ W.space i
  rw [he]
  refine (W.space i).sum_mem (fun j _ ↦ ?_)
  obtain ⟨v,_,hv⟩ := h j
  rw [funext hv]
  exact W.stable i v _ hy

end SmoothPieces
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.SmoothCount
section




/-! # Counting on the space of smooth functions -/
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

variable {D E : T.FreeOpen} {x y : A → F}

def regularAction (T : CompactPoints A) (F : Type u) [Field F] :
    T.H →* Module.End F (A → F) := letI := T.act; Pieces.translation A F

theorem regular_apply (g : T.H) (x : A → F) (a : A) :
    T.regularAction F g x a = x (T.translate g⁻¹ a) := rfl

def count (T : CompactPoints A) (x : A → F) : F := by
  classical
  exact if h : ∃ D : T.FreeOpen, D.Fixed x then h.choose.mean x else 0

theorem FreeOpen.Fixed.count_eq [CharZero F] (hx : D.Fixed x) :
    T.count x = D.mean x := by
  let h : ∃ E : T.FreeOpen, E.Fixed x := ⟨D,hx⟩
  unfold count
  rw [dif_pos h]
  exact (FreeOpen.mean_refine (D.meet_le' h.choose) h.choose_spec).symm.trans
    (FreeOpen.mean_refine (D.meet_le h.choose) hx)

variable [Nonempty T.FreeOpen]

def locally (T : CompactPoints A) (F : Type u) [Field F] [Nonempty T.FreeOpen] :
    Submodule F (A → F) where
  carrier := {f | ∃ D : T.FreeOpen, D.Fixed f}
  zero_mem' := ⟨Classical.arbitrary _,fun _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨D,hf⟩ ⟨E,hg⟩
    exact ⟨D.meet E,(hf.descend (D.meet_le E)).add (hg.descend (D.meet_le' E))⟩
  smul_mem' := by
    rintro c f ⟨D,hf⟩
    exact ⟨D,hf.smul c⟩

theorem locally_stable (T : CompactPoints A) (F : Type u) [Field F] [Nonempty T.FreeOpen] :
    Jacquet.Preserved (T.regularAction F) (T.locally F) := by
  rintro g x ⟨D,hx⟩
  exact ⟨D.shift g,hx.shift g⟩

theorem locally_mul (hx : x ∈ T.locally F) (hy : y ∈ T.locally F) : x*y ∈ T.locally F := by
  obtain ⟨D,hD⟩ := hx
  obtain ⟨E,hE⟩ := hy
  exact ⟨D.meet E,(hD.descend (D.meet_le E)).mul (hE.descend (D.meet_le' E))⟩

theorem At.locally (h : T.At P U) (z : X → F) : pull F P.π z ∈ T.locally F := by
  let D := Classical.arbitrary T.FreeOpen
  refine ⟨D.small U h.opn,?_⟩
  intro g hg a
  exact congrArg z (((h.fibre a _).mpr ⟨⟨g,hg.2⟩,rfl⟩).symm)

variable [CharZero F]

theorem count_add (hx : x ∈ T.locally F) (hy : y ∈ T.locally F) :
    T.count (x+y) = T.count x + T.count y := by
  obtain ⟨D,hD⟩ := hx
  obtain ⟨E,hE⟩ := hy
  have hu := hD.descend (D.meet_le E)
  have hv := hE.descend (D.meet_le' E)
  rw [(hu.add hv).count_eq,hu.count_eq,hv.count_eq]
  simp only [FreeOpen.mean,Pi.add_apply,sum_add_distrib,mul_add]

theorem count_smul (c : F) (hx : x ∈ T.locally F) :
    T.count (c • x) = c * T.count x := by
  obtain ⟨D,hD⟩ := hx
  rw [(hD.smul c).count_eq,hD.count_eq]
  simp only [FreeOpen.mean,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact mul_left_comm _ _ _

theorem count_translate (g : T.H) (hx : x ∈ T.locally F) :
    T.count (T.regularAction F g x) = T.count x := by
  obtain ⟨D,hD⟩ := hx
  change T.count (fun a ↦ x (T.translate g⁻¹ a)) = _
  rw [(hD.shift g).count_eq, hD.count_eq]
  exact FreeOpen.mean_shift hD g
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.OutsideSummands
section


/-! # Cutting the smooth decomposition by the levels away from a product of places -/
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

namespace SmoothPieces
variable (W : SmoothPieces T F)

variable (E : Outside e V)

abbrev outer := Pieces.restricted E.q W.space

theorem outer_independent : iSupIndep (W.outer E) :=
  (Pieces.family W.indep).independent (Pieces.injective E.q)

theorem outer_stable (i : W.index) (g : G) (x : E.M → F) (hx : x ∈ W.outer E i) :
    Pieces.translation E.M F g x ∈ W.outer E i := by
  have he : pull F E.q.π (Pieces.translation E.M F g x) =
      pull F (T.translate (e.incl g⁻¹)) (pull F E.q.π x) := by
    funext a
    exact congrArg x ((E.equiv g⁻¹ a).symm.trans (congrArg E.q.π (e.acts g⁻¹ a)))
  change pull F _ _ ∈ W.space i
  rw [he]
  exact W.stable _ _ _ hx

theorem level_eq (h : Box e U K V) (l : T.At P U) (i : W.index) :
    Pieces.restricted (h.cut E l) (W.outer E) i = Pieces.restricted P W.space i := by
  ext x
  change pull F E.q.π (pull F (h.cut E l).π x) ∈ W.space i ↔ pull F P.π x ∈ W.space i
  have he : pull F E.q.π (pull F (h.cut E l).π x) = pull F P.π x :=
    funext fun a ↦ congrArg x (h.cut_π E l a)
  rw [he]

theorem outer_total (h : Box e U K V) (l : T.At P U) (x : X → F) :
    pull F (h.cut E l).π x ∈ iSup (W.outer E) := by
  have hl : iSup (Pieces.restricted P W.space) ≤
      (iSup (W.outer E)).comap (pull F (h.cut E l).π) := by
    refine iSup_le fun i ↦ ?_
    rw [← W.level_eq E h l]
    exact Submodule.comap_mono (le_iSup (W.outer E) i)
  rw [W.complete l] at hl
  exact hl Submodule.mem_top

end SmoothPieces
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.FiniteRegularLevels
section



/-! # Admissibility at compact invariant levels of the smooth regular representation -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 140000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}

variable {F : Type u} [Field F]

variable {D E : T.FreeOpen} {x y : A → F}

open Jacquet
variable [Nonempty T.FreeOpen]

abbrev smoothAction (T : CompactPoints A) (F : Type u) [Field F] [Nonempty T.FreeOpen] :=
  (locally_stable T F).subaction

abbrev spaceAt (D : T.FreeOpen) (F : Type u) [Field F] :=
  FixSpace (F:=F) (V:=↥(T.locally F)) ((T.smoothAction F).comp D.sub.subtype)

theorem FreeOpen.Fixed.on_space {v : T.locally F} (hv : D.Fixed v.val) :
    v ∈ spaceAt D F :=
  fun g ↦ Subtype.ext (funext (hv _ (D.sub.inv_mem g.prop)))

theorem fixed_on_level (v : spaceAt D F) : D.Fixed v.val.val := by
  intro g hg a
  have he := congrFun (congrArg Subtype.val (v.prop (⟨g⁻¹,D.sub.inv_mem hg⟩ : D.sub))) a
  change v.val.val (T.translate g⁻¹⁻¹ a) = v.val.val a at he
  rwa [inv_inv] at he

def coordinatesAt (D : T.FreeOpen) (F : Type u) [Field F] :
    spaceAt D F →ₗ[F] (D.indices → F) where
  toFun v i := v.val.val (D.rep i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem admissibleAt (D : T.FreeOpen) (F : Type u) [Field F] :
    FiniteDimensional F (spaceAt D F) := by
  refine FiniteDimensional.of_injective (K:=F) (V:=↥(spaceAt D F)) (V₂:=D.indices → F)
    (coordinatesAt D F) ?_
  intro v w h
  apply Subtype.ext
  apply Subtype.ext
  funext a
  exact ((fixed_on_level v).rep a).symm.trans
    ((congrFun h (D.π a)).trans ((fixed_on_level w).rep a))

theorem smoothAt (D : T.FreeOpen) (F : Type u) [Field F] :
    Smooth ((T.smoothAction F).comp D.sub.subtype) := by
  letI : CompactSpace D.sub := isCompact_iff_compactSpace.mp D.compact
  apply smooth_of_open
  intro v
  obtain ⟨E,hE⟩ := v.prop
  let V : OpenSubgroup T.H := ⟨E.sub,E.opn⟩
  exact ⟨V.comap D.sub.subtype continuous_subtype_val,
    fun g hg ↦ Subtype.ext (funext (hE g.val⁻¹ (E.sub.inv_mem hg)))⟩

theorem admits (T : CompactPoints A) (F : Type u) [Field F] [Nonempty T.FreeOpen] :
    AdmitsLevels (T.smoothAction F) := by
  intro x
  obtain ⟨D,hD⟩ := x.prop
  exact ⟨D.sub,hD.on_space,smoothAt D F,admissibleAt D F⟩
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.TransportedNorm
section


/-! # Definiteness of normalized counting after transport of complex conjugation -/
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

variable {D E : T.FreeOpen} {x y : A → F}

variable (j : ℂ ≃+* F)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2600000

def conjugate : F →+* F :=
  j.toRingHom.comp ((starRingEnd ℂ).comp j.symm.toRingHom)

def product (x y : A → F) : A → F := fun a ↦ x a * conjugate j (y a)

theorem product_square (u : F) :
    u * conjugate j u = j (Complex.normSq (j.symm u)) := by
  rw [← Complex.mul_conj,map_mul,j.apply_symm_apply]
  rfl

theorem FreeOpen.Fixed.product (hx : D.Fixed x) (hy : D.Fixed y) :
    D.Fixed (product j x y) :=
  hx.mul (hy.map (conjugate j))

theorem product_locally [Nonempty T.FreeOpen] (hx : x ∈ T.locally F) (hy : y ∈ T.locally F) :
    product j x y ∈ T.locally F := by
  obtain ⟨D,hD⟩ := hx
  obtain ⟨E,hE⟩ := hy
  exact ⟨D.meet E,FreeOpen.Fixed.product j (hD.descend (D.meet_le E))
    (hE.descend (D.meet_le' E))⟩

theorem count_definite [CharZero F] [Nonempty T.FreeOpen] (hx : x ∈ T.locally F)
    (he : T.count (product j x x) = 0) : x = 0 := by
  obtain ⟨D,h⟩ := hx
  rw [(h.product j h).count_eq,FreeOpen.mean] at he
  have hn : (Fintype.card D.indices : F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hz := (mul_eq_zero.mp he).resolve_left (inv_ne_zero hn)
  let w (i : D.indices) := Complex.normSq (j.symm (x (D.rep i)))
  have hs : ∑ i, w i = 0 := by
    apply Complex.ofReal_injective
    apply j.injective
    rw [Complex.ofReal_zero,map_zero,Complex.ofReal_sum,map_sum]
    simp only [w, ← product_square]
    exact hz
  have ht := (sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ (univ : Finset D.indices)) ↦ show 0 ≤ w i from
      Complex.normSq_nonneg _)).mp hs
  funext a
  apply j.symm.injective
  change j.symm (x a) = j.symm 0
  rw [map_zero,← h.rep a]
  exact Complex.normSq_eq_zero.mp (ht _ (mem_univ _))
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.FullTranslation
section


/-! # The action of a local subgroup on the original automorphic summand -/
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

namespace SmoothPieces
variable (W : SmoothPieces T F)

variable (E : Outside e V)


def representation (i : W.index) (σ : B →* T.H) :
    B →* Module.End F (W.space i) where
  toFun g := ((pull F (T.translate (σ g⁻¹))).comp (W.space i).subtype).codRestrict _
    (fun x ↦ W.stable i _ x.val x.prop)
  map_one' := by
    ext1 x
    apply Subtype.ext
    funext a
    change x.val (T.translate (σ 1⁻¹) a) = x.val a
    rw [inv_one,map_one,T.translate_one]
  map_mul' g h := by
    ext1 x
    apply Subtype.ext
    funext a
    change x.val (T.translate (σ (g*h)⁻¹) a) =
      x.val (T.translate (σ h⁻¹) (T.translate (σ g⁻¹) a))
    rw [mul_inv_rev,map_mul,T.translate_mul]

def fromOuter (i : W.index) : W.outer E i →ₗ[F] W.space i :=
  ((pull F E.q.π).comp (W.outer E i).subtype).codRestrict _ (fun x ↦ x.prop)

theorem fromOuter_injective (i : W.index) : Function.Injective (W.fromOuter E i) :=
  fun _ _ h ↦ Subtype.ext (Pieces.injective E.q (congrArg Subtype.val h))

theorem equivariant (i : W.index) (g : G) (x : W.outer E i) (a : A) :
    Pieces.translation E.M F g x.val (E.q.π a) =
      (W.representation i e.incl g (W.fromOuter E i x)).val a :=
  congrArg x.val ((E.equiv g⁻¹ a).symm.trans (congrArg E.q.π (e.acts g⁻¹ a)))

end SmoothPieces
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.DefiniteInnerProduct
section



/-! # An invariant form for the smooth regular action on a definite quotient -/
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

variable {D E : T.FreeOpen} {x y : A → F}

variable (j : ℂ ≃+* F)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2600000

variable [CharZero F] [Nonempty T.FreeOpen]

def hermitian (T : CompactPoints A) [Nonempty T.FreeOpen] :
    T.locally F →ₗ[F] (T.locally F → F) where
  toFun v w := T.count (product j v.val w.val)
  map_add' v u := by
    funext w
    have he : product j (v+u).val w.val =
        product j v.val w.val + product j u.val w.val := funext (fun a ↦ add_mul _ _ _)
    change T.count (product j (v+u).val w.val) =
      T.count (product j v.val w.val) + T.count (product j u.val w.val)
    rw [he]
    exact count_add (product_locally j v.prop w.prop) (product_locally j u.prop w.prop)
  map_smul' c v := by
    funext w
    have he : product j (c • v).val w.val =
        c • product j v.val w.val := funext (fun a ↦ mul_assoc _ _ _)
    change T.count _ = c * T.count _
    rw [he]
    exact count_smul c (product_locally j v.prop w.prop)

def unitary (T : CompactPoints A) [Nonempty T.FreeOpen] :
    Jacquet.UnitaryForm (T.smoothAction F) where
  c := conjugate j
  b := hermitian j T
  add u v w := by
    have he : product j u.val (v+w).val =
        product j u.val v.val + product j u.val w.val := by
      funext a
      change u.val a * conjugate j (v.val a + w.val a) = _
      rw [map_add,mul_add]
      rfl
    change T.count (product j u.val (v+w).val) = _
    rw [he]
    exact count_add (product_locally j u.prop v.prop) (product_locally j u.prop w.prop)
  scale c u v := by
    have he : product j u.val (c • v).val = conjugate j c • product j u.val v.val := by
      funext a
      change u.val a * conjugate j (c * v.val a) = _
      rw [map_mul,mul_left_comm]
      rfl
    change T.count (product j u.val (c • v).val) = _
    rw [he]
    exact count_smul _ (product_locally j u.prop v.prop)
  definite v hv := Subtype.ext (count_definite j v.prop hv)
  isometry g v w := count_translate g (product_locally j v.prop w.prop)
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.DefiniteDecomposition
section




/-! # Decomposing the weight zero automorphic functions on a definite quotient -/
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

variable {D E : T.FreeOpen} {x y : A → F}

variable (j : ℂ ≃+* F)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2600000

open Jacquet Jacquet.UnitaryForm

structure AutomorphicPart (T : CompactPoints A) (P : Submodule F (A → F)) : Prop where
  simple : SimplePart (T.regularAction F) P
  smooth : ∀ x ∈ P, ∃ D : T.FreeOpen, D.Fixed x

def AutomorphicPart.atPlace {P : Submodule F (A → F)} (h : T.AutomorphicPart P)
    (e : G →* T.H) : G →* Module.End F P :=
  h.simple.2.1.subaction.comp e

omit [MulAction G A] in
theorem AutomorphicPart.representation (W : T.SmoothPieces F) (i : W.index)
    (h : T.AutomorphicPart (W.space i)) (e : G →* T.H) :
    h.atPlace e = W.representation i e := by
  ext g v a
  change v.val (T.translate (e g)⁻¹ a) = v.val (T.translate (e g⁻¹) a)
  rw [map_inv]

include j in
theorem genuine [Nonempty T.FreeOpen] [CharZero F] :
    ∃ W : T.SmoothPieces F, ∀ i, T.AutomorphicPart (W.space i) := by
  obtain ⟨S,hS,ht⟩ := (unitary j T).decompose (admits T F)
  let L := T.locally F
  let Y (i : S) : Submodule F (A → F) := i.val.map L.subtype
  have he : iSup Y = L := by
    rw [sSup_eq_iSup'] at ht
    unfold Y
    rw [← Submodule.map_iSup, ht, Submodule.map_subtype_top]
  have hh (i : S) : T.AutomorphicPart (Y i) := by
    refine ⟨(hS.2 i.val i.prop).embed L.subtype_injective (fun _ _ ↦ rfl),?_⟩
    rintro _ ⟨z,_,rfl⟩
    exact z.prop
  refine ⟨⟨S,Y,embed_independent ((sSupIndep_iff _).mp hS.1) L.subtype_injective,?_,?_⟩,hh⟩
  · intro i g y hy
    have h := (hh i).simple.2.1 g⁻¹ y hy
    change pull F (T.translate g⁻¹⁻¹) y ∈ Y i at h
    rwa [inv_inv] at h
  · intro X P U hv y
    rw [he]
    exact hv.locally y

include j in
theorem At.decomposition [NonarchimedeanGroup T.H] [CharZero F] (h : T.At P U) :
    ∃ W : T.SmoothPieces F, ∀ i, T.AutomorphicPart (W.space i) := by
  haveI := h.freeOpen
  exact genuine j
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.IndividualAutomorphicPart
section



/-! # Admissibility and simplicity of an embedded automorphic representation -/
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

variable {D E : T.FreeOpen} {x y : A → F}

variable (j : ℂ ≃+* F)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2600000

open Jacquet Jacquet.UnitaryForm
namespace AutomorphicPart
variable {M : Submodule F (A → F)} (h : T.AutomorphicPart M)

abbrev whole := h.simple.2.1.subaction

theorem irreducible (D : Submodule F M) (hd : Preserved h.whole D) : D = ⊥ ∨ D = ⊤ := by
  have hs : Preserved (T.regularAction F) (D.map M.subtype) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨h.whole g x,hd g _ hx,rfl⟩
  have hi := Submodule.map_injective_of_injective M.subtype_injective
  rcases h.simple.2.2 _ (Submodule.map_subtype_le M D) hs with he|he
  · left; apply hi; rwa [Submodule.map_bot]
  · right; apply hi; rwa [Submodule.map_subtype_top]

def embed [Nonempty T.FreeOpen] : M →ₗ[F] T.locally F :=
  M.subtype.codRestrict _ (fun x ↦ h.smooth _ x.prop)

theorem embed_injective [Nonempty T.FreeOpen] : Function.Injective h.embed :=
  fun _ _ he ↦ Subtype.ext (congrArg (fun z : T.locally F ↦ z.val) he)

def form [CharZero F] : UnitaryForm h.whole := by
  haveI : Nonempty T.FreeOpen := ⟨(h.smooth 0 M.zero_mem).choose⟩
  exact (unitary j T).induce (MonoidHom.id _) h.embed_injective (fun _ _ ↦ rfl)

theorem levels (ho : IsOpen (U : Set T.H)) : AdmitsBelow h.whole U := by
  haveI : Nonempty T.FreeOpen := ⟨(h.smooth 0 M.zero_mem).choose⟩
  have ha : AdmitsBelow (T.smoothAction F) U := by
    intro x
    obtain ⟨D,hD⟩ := x.prop
    let E := D.small U ho
    have he : E.Fixed x.val := hD.descend (show E.sub ≤ D.sub from inf_le_left)
    exact ⟨E.sub,inf_le_right,he.on_space,smoothAt E F,admissibleAt E F⟩
  exact ha.restrict h.embed_injective (fun _ _ _ ↦ rfl)

theorem contributes (l : T.At P U) (hn : M.comap (pull F P.π) ≠ ⊥) :
    FixSpace (h.whole.comp U.subtype) ≠ ⊥ := by
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp hn
  let y : M := ⟨pull F P.π x,hx⟩
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨y,?_,?_⟩
  · intro u
    apply Subtype.ext
    funext a
    exact congrArg x (((l.fibre a _).mpr ⟨u⁻¹,rfl⟩).symm)
  · intro he
    apply hne
    apply Pieces.injective P
    rw [map_zero]
    exact congrArg Subtype.val he

end AutomorphicPart
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.IndividualAtFactor
section



/-! # Isotypy for a local subgroup acting on a whole automorphic representation -/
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

variable {D E : T.FreeOpen} {x y : A → F}

variable (j : ℂ ≃+* F)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2600000

open Jacquet Jacquet.UnitaryForm
namespace AutomorphicPart
variable {M : Submodule F (A → F)} (h : T.AutomorphicPart M)

include j in
omit [MulAction G A] in
theorem local_summand [CharZero F] (m : Selector T.H G) (l : T.At P U)
    (hm : m.Rectangular U) (hn : M.comap (pull F P.π) ≠ ⊥) :
    ∃ D, ∃ b : SimplePart (h.atPlace m.inl) D,
      Nonempty (Copies b.2.1.subaction (h.atPlace m.inl)) := by
  obtain ⟨D,hD⟩ := m.exists_part (h.form j) hm (h.levels l.opn) (h.contributes l hn)
  exact ⟨D,hD,⟨m.translates h.irreducible hD⟩⟩

end AutomorphicPart

def Part.factorMap (e : T.Part G) : Selector T.H G :=
  ⟨e.incl,e.proj,e.left,e.other⟩

theorem Box.rectangular (b : Box e U K V) {L : Type u} [Group L] (s : Selector G L)
    (hs : s.Rectangular K) : (e.factorMap.comp s).Rectangular U := by
  intro y hy
  obtain ⟨v,k,rfl⟩ := (b.product _).mp hy
  change e.incl (s.inl (s.out (e.proj (v.val * e.incl k.val)))) ∈ U
  rw [map_mul,b.zero _ v.prop,e.left,one_mul]
  exact (b.product _).mpr ⟨1,⟨_,hs k.val k.prop⟩,one_mul _⟩
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.LevelInOneFactor
section




/-! # Embedding a single smooth representation into functions on the common quotient -/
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

variable {D E : T.FreeOpen} {x y : A → F}

variable (j : ℂ ≃+* F)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2600000

open Jacquet Jacquet.UnitaryForm
namespace AutomorphicPart
variable {M : Submodule F (A → F)} (h : T.AutomorphicPart M)

theorem finite_fixed (l : T.At P U) : FiniteDimensional F (FixSpace (h.whole.comp U.subtype)) := by
  haveI := l.finite
  let D := FixSpace (h.whole.comp U.subtype)
  let i : D →ₗ[F] (X → F) := (pull F P.sectionAt).comp (M.subtype.comp D.subtype)
  have he (v : D) (a : A) : i v (P.π a) = v.val.val a := by
    obtain ⟨u,hu⟩ := (l.fibre a (P.sectionAt (P.π a))).mp (P.at_point _).symm
    change v.val.val (P.sectionAt (P.π a)) = _
    rw [← hu]
    have hr := congrFun (congrArg Subtype.val (v.prop u⁻¹)) a
    change v.val.val (T.translate (u⁻¹ : U).val⁻¹ a) = _ at hr
    rwa [Subgroup.coe_inv,inv_inv] at hr
  refine FiniteDimensional.of_injective (K:=F) (V:=↥D) (V₂:=X → F) i ?_
  intro v w hh
  apply Subtype.ext
  apply Subtype.ext
  exact funext fun a ↦ (he v a).symm.trans ((congrFun hh _).trans (he w a))

def opAt (e : T.Part G) : ActionModel (fun g (a : A) ↦ g⁻¹ • a) (h.atPlace e.incl) where
  f := M.subtype
  faithful := M.subtype_injective
  translate g w a := by
    change w.val (T.translate (e.incl g)⁻¹ a) = w.val (g⁻¹ • a)
    rw [e.acts,map_inv]

theorem contains (e : T.Part G) {y : X → F} (hy : y ∈ M.comap (pull F P.π)) :
    ∃ v, (h.opAt e).Over P v y := ⟨⟨_,hy⟩,fun _ ↦ rfl⟩

include j in
omit [MulAction G A] in
theorem factor [CharZero F] (m : Selector T.H G) (l : T.At P U)
    (hm : m.Isolates U K) (hn : M.comap (pull F P.π) ≠ ⊥) :
    ∃ D, ∃ b : SimplePart (h.atPlace m.inl) D,
      FixSpace (b.2.1.subaction.comp K.subtype) ≠ ⊥ ∧
      FiniteDimensional F (FixSpace (b.2.1.subaction.comp K.subtype)) := by
  obtain ⟨D,hD,hE⟩ := hm.exists_supported (h.form j) (h.levels l.opn) (h.contributes l hn)
  exact ⟨D,hD,hm.nonzero h.irreducible hD (h.contributes l hn),
    hm.finite hD hE (h.finite_fixed l)⟩

end AutomorphicPart

theorem Box.isolates (b : Box e U K V) : e.factorMap.Isolates U K := by
  constructor
  · intro g hg
    exact (b.product _).mpr ⟨1,⟨g,hg⟩,one_mul _⟩
  · intro y hy
    obtain ⟨v,k,rfl⟩ := (b.product _).mp hy
    change e.proj _ ∈ K
    rw [map_mul,b.zero _ v.prop,e.left,one_mul]
    exact k.prop

theorem Part.fixed (e : T.Part G) (h : e.factorMap.Isolates U K) (l : T.At P U) :
    P.Fixed K := by
  intro a v
  rw [e.acts]
  exact ((l.fibre a _).mpr ⟨⟨_,h.enter _ (K.inv_mem v.prop)⟩,rfl⟩).symm
end CompactPoints


end BUFM.Control.Adeles

end
end


-- Positive.SingleSelector
section



/-! # Projectors to one split place preserve the retained Iwahori level -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1200000
variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

open Jacquet.Marked


open Adeles
variable [Fintype J] [Fact p.Prime] {D : Frame (L k) ι n}
    {M Y : Type u} [MulAction (ProductGroup L ι) M]
    {Q : Level M Y} (hk : Kernel Q S.χ)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 145000

variable {F W Z : Type u} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {r : localGL L ι k →* Module.End F W}
    {b : (Z → F) →ₗ[F] W} {V : (Y → O) →ₗ[O] (Z → F)}

variable [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    (ha : ∀ u : S.U, ∀ z, Q.π (u.val⁻¹ • z) = S.χ u • Q.π z)
    [Fintype Z] [DecidableEq Z] {T : ℕ → Matrix Z Z F} {U : ι → Matrix Z Z F}

open PrefixMatrices 
variable {G E : Type u} [Group G] {A : E → Type u}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {i : E} {V₀ : ∀ i, (Y → O) →ₗ[O] (A i → F)} {ρ : G →* Matrix ι ι F}
    {φ τ : G}
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000

variable {Z₀ : MarkedSet p J} {H : ResidueMaps Z₀ P L}
    {R : ProductGroup L ι →* Module.End F W}

open Levels
variable {v : Z → F}

variable {W' : Type u} [AddCommGroup W'] [Module F W']
    {R' : ProductGroup L ι →* Module.End F W'}

def single (L : J → Place.{u}) (ι : Type u) [Fintype ι] [LinearOrder ι] (k : J) :
    Selector (ProductGroup L ι) (localGL L ι k) where
  inl := enter L ι k
  out := project L ι k
  left := project_enter
  apart x y hy := by
    change enter L ι k x * y = _
    funext i
    rw [Pi.mul_apply,Pi.mul_apply,enter,MonoidHom.mulSingle_apply]
    by_cases he : i = k
    · subst i
      rw [show y k = 1 from hy,one_mul,mul_one]
    rw [Pi.mulSingle_eq_of_ne he,one_mul,mul_one]

omit [Fact p.Prime] [Fintype J] in
theorem single_rectangular (S : Levels P L ι) (k : J) :
    (single L ι k).Rectangular (kernelGroup S.χ) :=
  fun y hy ↦ Levels.enter_level (S:=S) (k:=k)
    (show project L ι k y ∈ S.localLevel k from ⟨y,hy,rfl⟩)

end BUFM.Control.Panel

end
end
