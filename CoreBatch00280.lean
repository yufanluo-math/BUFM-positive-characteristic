import CoreBatch00252
import CoreBatch00248
import CoreBatch00118


-- Positive.PanelProjection
section



/-! # Recovering arithmetic stabilizers from a compact adelic subgroup -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j u₀ : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Positions Positions.Variety

variable {δ : ∀ k, (L k).Kˣ →* Component p j}

open MulAction IsLocalRing Adeles
variable [Fact p.Prime] {M Y X W Δ : Type u} [MulAction (ProductGroup L ι) M]
    [CommGroup Δ] [MulAction Δ Y] [MulAction Δ X] [MulAction Δ W]
    [MulAction (GroupOf (J × ι) (p^(2*j))) Y]

variable {A : Type u} {T : CompactPoints A} {η : A → M}

/-- A compact level, its projection to the auxiliary factors, and its
integral matrices at one place over the coefficient prime. -/
inductive Projection (T : CompactPoints A) (p j u₀ : ℕ) [Fact p.Prime]
    (L : J → Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι]
    [MulAction (ProductGroup L ι) M] (η : A → M) : Prop
  | compact {R : Type u} [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] [CharP (ResidueField R) p] {b : ℕ}
    (boundDepth : 2 + Fintype.card ι ≤ b)
    (size : bound p R ι ≤ u₀)
    {U : Subgroup T.H} (hu : IsCompact (U : Set T.H)) (ho : Function.Surjective η)
    (aux : T.H →* ProductGroup L ι)
    (atQ : U →* hyperspecial L ι) (res : ∀ g : U, aux g.val = (atQ g).val)
    (separates : Nonempty J → ∀ g ∈ T.Γ, aux g = 1 → g = 1)
    (outside : Factor (via T (⟨η,ho⟩ : Level A M)) atQ)
    {V : Type u} [Group V] (localMap : T.H →* V)
    (faithful : ∀ g ∈ T.Γ, localMap g = 1 → g = 1)
    (s : U →* Matrix ι ι R)
    (restricts : ∀ g : U, s g = 1 → localMap g.val = 1)
    (upper : ∀ g, (reduce p b s g).BlockTriangular id)

theorem Projection.arithmetic (h : Projection T p j u₀ L ι η)
    (depth : ∀ k, p^(3*j+u₀) ∣ Nat.card (L k).K - 1) : ArithmeticAt p j L ι M := by
  cases h with
  | @compact R _ _ _ _ _ _ b h₀ ht U hu ho aux atQ e hs q V _ v hv s w hw =>
    refine .atPrime (R:=R) h₀ (fun k ↦ ?_) ?_
    · exact (pow_dvd_pow p (by omega : 2*j + bound p R ι ≤ 3*j + u₀)).trans (depth k)
    cases isEmpty_or_nonempty J with
    | inl h =>
      haveI : Subsingleton (hyperspecial L ι) := inferInstance
      exact fun z ↦ projects_of_subsingleton z
    | inr h =>
      exact q.project hu
        (faithful_stabilizer aux atQ (hs h) fun g t ↦ by rw [e,t,Subgroup.coe_one])
        (faithful_stabilizer v s hv w) hw

end BUFM.Control.Panel

end
end


-- Positive.AdmissibleForm
section


/-! # Orthogonal projection for a definite form over a characteristic zero field -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}


structure UnitaryForm (r : G →* Module.End F V) where
  c : F →+* F
  b : V →ₗ[F] (V → F)
  add : ∀ x y z, b x (y+z) = b x y + b x z
  scale : ∀ a x y, b x (a • y) = c a * b x y
  definite : ∀ x, b x x = 0 → x = 0
  isometry : ∀ g x y, b (r g x) (r g y) = b x y

def AdmitsLevels (r : G →* Module.End F V) : Prop :=
  ∀ x, ∃ U : Subgroup G, x ∈ FixSpace (r.comp U.subtype) ∧
    Smooth (r.comp U.subtype) ∧ FiniteDimensional F (FixSpace (r.comp U.subtype))

namespace UnitaryForm
variable (B : UnitaryForm r) {D E : Submodule F V} {x y : V}

def orth (D : Submodule F V) : Submodule F V where
  carrier := {x | ∀ y ∈ D, B.b x y = 0}
  zero_mem' y _ := by rw [map_zero]; rfl
  add_mem' hx hy z hz := by rw [map_add,Pi.add_apply,hx z hz,hy z hz,zero_add]
  smul_mem' a x hx y hy := by rw [map_smul,Pi.smul_apply,hx y hy,smul_zero]

def right (x : V) : Submodule F V where
  carrier := {y | B.b x y = 0}
  zero_mem' := by simpa only [zero_smul,map_zero,zero_mul] using B.scale 0 x x
  add_mem' hy hz := by simp only [Set.mem_setOf_eq] at *; rw [B.add,hy,hz,zero_add]
  smul_mem' a y hy := by simp only [Set.mem_setOf_eq] at *; rw [B.scale,hy,mul_zero]

theorem disjoint (D : Submodule F V) : Disjoint D (B.orth D) :=
  Submodule.disjoint_def.mpr fun x hx he ↦ B.definite _ (he x hx)

theorem stable (h : Preserved r D) : Preserved r (B.orth D) := by
  intro g x hx y hy
  have he := B.isometry g x (r g⁻¹ y)
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at he
  exact he.trans (hx _ (h g⁻¹ _ hy))

open Module

theorem project (D : Submodule F V) [FiniteDimensional F D] (v : V) :
    ∃ z ∈ D, v - z ∈ B.orth D := by
  let I := Fin (finrank F D)
  let e : Basis I F D := finBasis F D
  let P : V →ₗ[F] (I → F) := LinearMap.pi fun i ↦
    (LinearMap.proj (e i).val).comp B.b
  have hk (x : V) (hx : P x = 0) : x ∈ B.orth D := by
    have hsub : (⊤ : Submodule F D) ≤ (B.right x).comap D.subtype := by
      rw [← e.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun hx i
    exact fun y hy ↦ hsub (show (⟨y,hy⟩ : D) ∈ (⊤ : Submodule F D) from trivial)
  have hi : Function.Injective (P.comp D.subtype) := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply B.definite
    have ht := hk (x.val-y.val) (by rw [map_sub,sub_eq_zero]; exact he)
    exact ht _ (D.sub_mem x.prop y.prop)
  have hd : finrank F D = finrank F (I → F) := by rw [finrank_pi,Fintype.card_fin]
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi (P v)
  exact ⟨z.val,z.prop,hk _ (by rw [map_sub,sub_eq_zero]; exact hz.symm)⟩

end UnitaryForm

end BUFM.Jacquet

end
end


-- Positive.OrthogonalRestriction
section



/-! # From a projection on compact invariants to an invariant complement -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

namespace Preserved
variable {D : Submodule F V}

def subaction (h : Preserved r D) : G →* Module.End F D where
  toFun g := ((r g).comp D.subtype).codRestrict _ (fun x ↦ h g _ x.prop)
  map_one' := by
    ext x
    change r 1 x.val = x.val
    rw [map_one,Module.End.one_apply]
  map_mul' g h := by
    ext x
    change r (g*h) x.val = r g (r h x.val)
    rw [map_mul,Module.End.mul_apply]

theorem fixed_lift [CharZero F] (h : Preserved r D) (hs : Smooth r) {x : V} (hx : x ∈ D) :
    ∃ z ∈ D ⊓ FixSpace r, x - z ∈ differences r := by
  have he (g : G) (x : D) : D.subtype (h.subaction g x) = r g (D.subtype x) := rfl
  have hsm := smooth_sub hs D.subtype D.subtype_injective he
  obtain ⟨z,hz,hm⟩ := average_mod hsm (⟨x,hx⟩ : D)
  exact ⟨z.val,⟨z.prop,fun g ↦ congrArg Subtype.val (hz g)⟩,
    maps_differences D.subtype he hm⟩

end Preserved

namespace UnitaryForm
variable (B : UnitaryForm r) {D E : Submodule F V} {x y : V}

variable {U : Subgroup G}

theorem killed (hx : x ∈ FixSpace (r.comp U.subtype)) :
    differences (r.comp U.subtype) ≤ B.right x := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,y,rfl⟩
  change B.b x (r g.val y - y) = 0
  have he := B.isometry g.val x y
  rw [show r g.val x = x from hx g] at he
  apply add_right_cancel (b:=B.b x y)
  rw [← B.add,sub_add_cancel,he,zero_add]

theorem at_fixed [CharZero F] (h : Preserved r D) (hs : Smooth (r.comp U.subtype))
    (hx : x ∈ FixSpace (r.comp U.subtype)) (he : x ∈ B.orth (D ⊓ FixSpace (r.comp U.subtype))) :
    x ∈ B.orth D := by
  have hd : Preserved (r.comp U.subtype) D := fun g ↦ h g.val
  intro y hy
  obtain ⟨z,hz,hm⟩ := hd.fixed_lift hs hy
  exact B.right x |>.sub_mem_iff_left (show z ∈ B.right x from he z hz) |>.mp (B.killed hx hm)

theorem complement [CharZero F] (h : Preserved r D) (hs : AdmitsLevels r) :
    IsCompl D (B.orth D) := by
  apply IsCompl.of_eq (B.disjoint D).eq_bot
  apply Submodule.eq_top_iff'.mpr
  intro v
  obtain ⟨U,hv,hu,hf⟩ := hs v
  let W := FixSpace (r.comp U.subtype)
  haveI : FiniteDimensional F (D ⊓ W : Submodule F V) :=
    Submodule.finiteDimensional_of_le (show D ⊓ W ≤ W from inf_le_right)
  obtain ⟨z,⟨hz,ht⟩,ho⟩ := B.project (D ⊓ W) v
  exact Submodule.mem_sup.mpr ⟨z,hz,v-z,B.at_fixed h hu (W.sub_mem hv ht) ho,
    add_sub_cancel _ _⟩

end UnitaryForm

end BUFM.Jacquet

end
end


-- Positive.SimpleSupplement
section


/-! # A simple subrepresentation disjoint from a prescribed proper subspace -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

namespace UnitaryForm
variable (B : UnitaryForm r) {D E : Submodule F V} {x y : V}

def SimplePart (r : G →* Module.End F V) (D : Submodule F V) :=
  D ≠ ⊥ ∧ Preserved r D ∧ ∀ E ≤ D, Preserved r E → E = ⊥ ∨ E = D

theorem avoid (hD : Preserved r D) (hx : x ∉ D) :
    ∃ K : Submodule F V, D ≤ K ∧ Maximal (fun M ↦ Preserved r M ∧ x ∉ M) K := by
  let P := {M | Preserved r M ∧ x ∉ M}
  apply zorn_le_nonempty₀ P _ D ⟨hD,hx⟩
  intro C hC hc a ha
  have he (y : V) := Submodule.mem_sSup_of_directed (z:=y) ⟨a,ha⟩ hc.directedOn
  refine ⟨sSup C, ⟨?_, ?_⟩, fun _ hm ↦ le_sSup hm⟩
  · intro g w hw
    obtain ⟨M,hM,hm⟩ := (he w).mp hw
    exact le_sSup hM ((hC hM).1 g _ hm)
  · intro hw
    obtain ⟨M,hM,hm⟩ := (he x).mp hw
    exact (hC hM).2 hm

theorem falling (K : Submodule F V) (hx : x ∈ K) (h : D ≤ K)
    (he : x ∈ D ⊔ B.orth K) : x ∈ D := by
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp he
  have ha : z ∈ K := (K.add_mem_iff_right (h hu)).mp hx
  rwa [Submodule.disjoint_def.mp (B.disjoint K) z ha hz,add_zero]

variable [CharZero F]

theorem simple_orth (hs : AdmitsLevels r)
    (hM : Maximal (fun D ↦ Preserved r D ∧ x ∉ D) D) :
    SimplePart r (B.orth D) := by
  obtain ⟨⟨hd,hx⟩,hm⟩ := hM
  have ht := (B.complement hd hs).sup_eq_top
  refine ⟨fun he ↦ hx ?_,B.stable hd,?_⟩
  · rw [he,sup_bot_eq] at ht
    rw [ht];trivial
  intro E hE he
  by_cases hz : E = ⊥
  · exact Or.inl hz
  right
  have hv : x ∈ D ⊔ E := by
    by_contra hn
    have hl : E ≤ D := le_sup_right.trans (hm ⟨hd.sup he,hn⟩ le_sup_left)
    exact hz (((B.disjoint D).mono_right hE).symm.eq_bot_of_le hl)
  have hk : x ∉ D ⊔ B.orth (D ⊔ E) := fun a ↦ hx (B.falling _ hv le_sup_left a)
  have hb := hm ⟨hd.sup (B.stable (hd.sup he)),hk⟩ le_sup_left
  have ha : B.orth (D ⊔ E) ≤ D ⊔ E := le_sup_right.trans (hb.trans le_sup_left)
  have htop := (B.complement (hd.sup he) hs).sup_eq_top
  rw [sup_eq_left.mpr ha] at htop
  apply le_antisymm hE
  intro y hy
  obtain ⟨d,hd',v,hv,rfl⟩ := Submodule.mem_sup.mp
    (show y ∈ D ⊔ E by rw [htop];trivial)
  have hdo : d ∈ B.orth D := ((B.orth D).add_mem_iff_left (hE hv)).mp hy
  rwa [Submodule.disjoint_def.mp (B.disjoint D) d hd' hdo,zero_add]

include B in
theorem simple_extension (hs : AdmitsLevels r) (hD : Preserved r D) (hn : D ≠ ⊤) :
    ∃ E, SimplePart r E ∧ Disjoint D E := by
  obtain ⟨x,hx⟩ := not_forall.mp (mt (Submodule.eq_top_iff'.mpr) hn)
  obtain ⟨K,hK,hm⟩ := avoid hD hx
  exact ⟨B.orth K,B.simple_orth hs hm,(B.disjoint K).mono_left hK⟩

end UnitaryForm

end BUFM.Jacquet

end
end


-- Positive.DiscreteDecompositionLemma
section


/-! # The algebraic decomposition of a smooth admissible unitary representation -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

namespace UnitaryForm
variable (B : UnitaryForm r) {D E : Submodule F V} {x y : V}

variable {S : Set (Submodule F V)}

theorem stable_sum (h : ∀ D ∈ S, Preserved r D) : Preserved r (sSup S) := by
  intro g
  have ht : sSup S ≤ (sSup S).comap (r g) := by
    apply sSup_le
    intro D hd v hv
    exact (show D ≤ sSup S from le_sSup hd) (h D hd g v hv)
  exact fun _ hv ↦ ht hv

theorem extend_independent (hi : sSupIndep S) (hd : Disjoint (sSup S) D) :
    sSupIndep (insert D S) := by
  intro E he
  by_cases heq : E = D
  · subst E
    exact hd.symm.mono_right (sSup_le_sSup (by
      intro y hy
      exact (Set.mem_insert_iff.mp hy.1).resolve_left hy.2))
  have hE := (Set.mem_insert_iff.mp he).resolve_left heq
  rw [Set.insert_diff_of_not_mem _ (show D ∉ ({E} : Set _) from Ne.symm heq),
    sSup_insert,sup_comm]
  exact (hi hE).disjoint_sup_right_of_disjoint_sup_left
    (hd.mono_left (sup_le (le_sSup hE) (sSup_le_sSup Set.diff_subset)))

def SimpleFamily (r : G →* Module.End F V) (S : Set (Submodule F V)) : Prop :=
  sSupIndep S ∧ ∀ D ∈ S, SimplePart r D

theorem maximal_family (r : G →* Module.End F V) :
    ∃ S, Maximal (SimpleFamily r) S := by
  apply zorn_subset {S | SimpleFamily r S}
  intro C hC hc
  refine ⟨⋃₀ C,⟨iSupIndep_sUnion_of_directed hc.directedOn (fun _ hs ↦ (hC hs).1),?_⟩,
    fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
  rintro D ⟨s,hs,hD⟩
  exact (hC hs).2 D hD

include B in
theorem decompose [CharZero F] (hs : AdmitsLevels r) :
    ∃ S, SimpleFamily r S ∧ sSup S = ⊤ := by
  obtain ⟨S,hS,hmax⟩ := maximal_family r
  refine ⟨S,hS,?_⟩
  by_contra hne
  have hu := stable_sum (r:=r) (S:=S) fun D hd ↦ (hS.2 D hd).2.1
  obtain ⟨D,hD,hdis⟩ := B.simple_extension hs hu hne
  have he : SimpleFamily r (insert D S) := by
    refine ⟨extend_independent hS.1 hdis,?_⟩
    intro E hE
    rcases Set.mem_insert_iff.mp hE with rfl|h
    · exact hD
    · exact hS.2 E h
  have hd : D ∈ S := hmax he (Set.subset_insert D S) (Set.mem_insert D _)
  exact hD.1 (hdis.symm.eq_bot_of_le (le_sSup hd))

end UnitaryForm

end BUFM.Jacquet

end
end


-- Positive.SimpleEmbedding
section


/-! # Transporting a family of simple submodules along an injective intertwiner -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

namespace UnitaryForm
variable (B : UnitaryForm r) {D E : Submodule F V} {x y : V}

variable {f : V →ₗ[F] W}

theorem SimplePart.embed (h : SimplePart r D) (hi : Function.Injective f)
    (he : ∀ g x, f (r g x) = s g (f x)) : SimplePart s (D.map f) := by
  refine ⟨fun hz ↦ h.1 (Submodule.map_injective_of_injective hi ?_),?_,?_⟩
  · rwa [Submodule.map_bot]
  · rintro g _ ⟨x,hx,rfl⟩
    exact ⟨r g x,h.2.1 g x hx,he g x⟩
  intro E hE hs
  have hc : Preserved r (E.comap f) := by
    intro g x hx
    change f _ ∈ E
    rw [he]
    exact hs g _ hx
  have ht : E.comap f ≤ D := by
    rw [← Submodule.comap_map_eq_of_injective hi D]
    exact Submodule.comap_mono hE
  have hu : E ≤ LinearMap.range f := by
    intro v hv
    obtain ⟨y,_,hh⟩ := hE hv
    exact ⟨y,hh⟩
  have hv := Submodule.map_comap_eq_self hu
  rcases h.2.2 _ ht hc with hz|hz
  · left
    rw [hz,Submodule.map_bot] at hv
    exact hv.symm
  · right
    rw [hz] at hv
    exact hv.symm

theorem embed_independent {I : Type u} {P : I → Submodule F V}
    (hp : iSupIndep P) (hi : Function.Injective f) :
    iSupIndep (fun i ↦ (P i).map f) := by
  rw [iSupIndep_def] at hp ⊢
  intro i
  have hh := congrArg (Submodule.map f) (hp i).eq_bot
  rw [Submodule.map_inf f hi,Submodule.map_bot] at hh
  simp only [Submodule.map_iSup] at hh
  exact disjoint_iff.mpr hh

end UnitaryForm

end BUFM.Jacquet

end
end


-- Positive.DirectSelector
section


/-! # Algebra of the projection to a direct factor -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

open UnitaryForm
variable {H L : Type u} [Group H] [Group L] {R : H →* Module.End F V}
    {S : H →* Module.End F W} {Q : H →* Module.End F Z} {D : Submodule F V}
    {U : Subgroup H}

structure Selector (H G : Type u) [Group H] [Group G] where
  inl : G →* H
  out : H →* G
  left : ∀ g, out (inl g) = g
  apart : ∀ g y, out y = 1 → Commute (inl g) y

namespace Selector
variable (e : Selector H G)

def comp (f : Selector G L) : Selector H L where
  inl := e.inl.comp f.inl
  out := f.out.comp e.out
  left x := by rw [MonoidHom.comp_apply,MonoidHom.comp_apply,e.left,f.left]
  apart x y hy := by
    have ht := f.apart x (e.out y) hy
    have he := e.apart (f.inl x) (y * (e.inl (e.out y))⁻¹)
      (by rw [map_mul,map_inv,e.left,mul_inv_cancel])
    have hm := he.mul_right (ht.map e.inl)
    rw [inv_mul_cancel_right] at hm
    exact hm

def side (y : H) := y * (e.inl (e.out y))⁻¹

abbrev applied := e.inl.comp e.out

theorem unmarked (y : H) : e.out (e.side y) = 1 := by
  rw [side,map_mul,map_inv,e.left,mul_inv_cancel]

theorem factor (y : H) : e.side y * e.inl (e.out y) = y := inv_mul_cancel_right _ _

theorem commute (g : G) (y : H) : Commute (e.inl g) (e.side y) :=
  e.apart _ _ (e.unmarked y)

def Rectangular (U : Subgroup H) := ∀ y ∈ U, e.inl (e.out y) ∈ U

theorem side_mem (h : e.Rectangular U) (y : H) (hy : y ∈ U) : e.side y ∈ U :=
  U.mul_mem hy (U.inv_mem (h y hy))

def elsewhere (U : Subgroup H) := U ⊓ e.out.ker

theorem side_elsewhere (h : e.Rectangular U) (y : H) (hy : y ∈ U) :
    e.side y ∈ e.elsewhere U := ⟨e.side_mem h y hy,e.unmarked y⟩

theorem decompose (y : H) : e.inl (e.out y) * e.side y = y :=
  (e.commute _ y).eq.trans (e.factor y)

end Selector

end BUFM.Jacquet

end
end


-- Positive.TransportAdmissibility
section


/-! # Transport of admissibility along embeddings equivariant on a subgroup -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

open UnitaryForm
variable {H L : Type u} [Group H] [Group L] {R : H →* Module.End F V}
    {S : H →* Module.End F W} {Q : H →* Module.End F Z} {D : Submodule F V}
    {U : Subgroup H}

def AdmitsBelow (R : H →* Module.End F V) (U : Subgroup H) : Prop :=
  ∀ v, ∃ D : Subgroup H, D ≤ U ∧ v ∈ FixSpace (R.comp D.subtype) ∧
    Smooth (R.comp D.subtype) ∧ FiniteDimensional F (FixSpace (R.comp D.subtype))

variable {i : V →ₗ[F] W}

theorem AdmitsBelow.restrict (ha : AdmitsBelow S U) (hi : Function.Injective i)
    (he : ∀ g ∈ U, ∀ v, i (R g v) = S g (i v)) : AdmitsBelow R U := by
  intro v
  obtain ⟨D,hU,hv,hs,hf⟩ := ha (i v)
  let r₁ := R.comp D.subtype
  let s₁ := S.comp D.subtype
  have h (g : D) (v : V) : i (r₁ g v) = s₁ g (i v) := he _ (hU g.prop) _
  refine ⟨D,hU,fun g ↦ hi ((h g v).trans (hv g)),smooth_sub hs i hi h,?_⟩
  let m : FixSpace r₁ →ₗ[F] FixSpace s₁ :=
    (i.comp (FixSpace r₁).subtype).codRestrict _ fun x g ↦ by
      change s₁ g (i x.val) = i x.val
      rw [← h,x.prop g]
  exact FiniteDimensional.of_injective m fun _ _ hz ↦ Subtype.ext (hi (congrArg Subtype.val hz))

theorem AdmitsBelow.levels (ha : AdmitsBelow R U) : AdmitsLevels R := by
  intro v
  obtain ⟨D,_,h⟩ := ha v
  exact ⟨D,h⟩

def UnitaryForm.induce (B : UnitaryForm S) (p : G →* H)
    (hi : Function.Injective i) (he : ∀ g v, i (r g v) = S (p g) (i v)) :
    UnitaryForm r where
  c := B.c
  b :=
    { toFun := fun v w ↦ B.b (i v) (i w)
      map_add' := by intro x y; funext w; rw [map_add,map_add];rfl
      map_smul' := by intro a v; funext w; rw [map_smul,map_smul];rfl }
  add x y z := by change B.b (i x) (i (y+z)) = _;rw [map_add,B.add];rfl
  scale a x y := by change B.b (i x) (i (a • y)) = _;rw [map_smul,B.scale];rfl
  definite x hx := hi ((B.definite (i x) hx).trans (map_zero i).symm)
  isometry g x y := by
    change B.b (i (r g x)) (i (r g y)) = _
    rw [he,he,B.isometry];rfl

end BUFM.Jacquet

end
end


-- Positive.SupportedAction
section


/-! # The action after fixing the compact subgroup at the complementary places -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

open UnitaryForm
variable {H L : Type u} [Group H] [Group L] {R : H →* Module.End F V}
    {S : H →* Module.End F W} {Q : H →* Module.End F Z} {D : Submodule F V}
    {U : Subgroup H}

namespace Selector
variable (e : Selector H G)

def outer (R : H →* Module.End F V) (U : Subgroup H) :=
  FixSpace (R.comp (e.elsewhere U).subtype)

theorem outer_stable (R : H →* Module.End F V) (U : Subgroup H) :
    Preserved (R.comp e.inl) (e.outer R U) := by
  intro g x hx t
  change R t.val (R (e.inl g) x) = R (e.inl g) x
  rw [← Module.End.mul_apply,← map_mul,(e.apart g t.val t.prop.2).eq.symm,
    map_mul,Module.End.mul_apply,show R t.val x = x from hx t]

abbrev inside (R : H →* Module.End F V) (U : Subgroup H) :=
  (e.outer_stable R U).subaction

abbrev reduced (R : H →* Module.End F V) (U : Subgroup H) :=
  (e.inside R U).comp e.out

theorem acts (g : H) (x : e.outer R U) :
    (e.reduced R U g x).val = R (e.inl (e.out g)) x.val := rfl

theorem acts_on_compact (h : e.Rectangular U) (g : H) (hg : g ∈ U)
    (x : e.outer R U) : (e.reduced R U g x).val = R g x.val := by
  have hv : R (e.side g) x.val = x.val := x.prop ⟨_,e.side_elsewhere h g hg⟩
  have he := congrArg (fun z ↦ R (e.inl (e.out g)) z) hv
  change R (e.inl (e.out g)) (R (e.side g) x.val) = _ at he
  rw [← Module.End.mul_apply,← map_mul,e.decompose] at he
  exact he.symm

theorem admissible (h : e.Rectangular U) (ha : AdmitsBelow R U) :
    AdmitsLevels (e.reduced R U) :=
  (ha.restrict (e.outer R U).subtype_injective (e.acts_on_compact h)).levels

def form (U : Subgroup H) (B : UnitaryForm R) : UnitaryForm (e.reduced R U) :=
  B.induce e.applied (e.outer R U).subtype_injective (e.acts (U:=U))

theorem nonzero (hne : FixSpace (R.comp U.subtype) ≠ ⊥) :
    Nontrivial (e.outer R U) := by
  obtain ⟨v,hv,hn⟩ := (Submodule.ne_bot_iff _).mp hne
  apply Submodule.nontrivial_iff_ne_bot.mpr
  exact (Submodule.ne_bot_iff _).mpr ⟨v,fun g ↦ hv ⟨g.val,g.prop.1⟩,hn⟩

end Selector

end BUFM.Jacquet

end
end


-- Positive.SimpleLocalFactor
section


/-! # A simple local subrepresentation of an admissible unitary representation -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

open UnitaryForm
variable {H L : Type u} [Group H] [Group L] {R : H →* Module.End F V}
    {S : H →* Module.End F W} {Q : H →* Module.End F Z} {D : Submodule F V}
    {U : Subgroup H}

namespace Selector
variable (e : Selector H G)

theorem preserved_iff {M : Submodule F (e.outer R U)} :
    Preserved (e.reduced R U) M ↔ Preserved (e.inside R U) M := by
  constructor
  · intro h g v hv
    have hh := h (e.inl g) v hv
    change e.inside R U (e.out (e.inl g)) v ∈ M at hh
    rwa [e.left] at hh
  · exact fun h g ↦ h (e.out g)

theorem unreduced {M : Submodule F (e.outer R U)}
    (h : SimplePart (e.reduced R U) M) :
    SimplePart (R.comp e.inl) (M.map (e.outer R U).subtype) := by
  have hu : SimplePart (e.inside R U) M :=
    ⟨h.1,e.preserved_iff.mp h.2.1,fun D hd hp ↦ h.2.2 D hd (e.preserved_iff.mpr hp)⟩
  exact hu.embed (e.outer R U).subtype_injective (fun _ _ ↦ rfl)

theorem exists_part [CharZero F] (B : UnitaryForm R)
    (h : e.Rectangular U) (ha : AdmitsBelow R U)
    (hne : FixSpace (R.comp U.subtype) ≠ ⊥) :
    ∃ D : Submodule F V, SimplePart (R.comp e.inl) D := by
  haveI := e.nonzero hne
  have h₀ : Preserved (e.reduced R U) ⊥ := by
    intro g x hx
    simp only [Submodule.mem_bot] at *
    rw [hx,map_zero]
  obtain ⟨M,hM,_⟩ := (e.form U B).simple_extension (e.admissible h ha) h₀ bot_ne_top
  exact ⟨_,e.unreduced hM⟩

end Selector

end BUFM.Jacquet

end
end


-- Positive.TranslatedCopies
section



/-! # Complementary translates of a single local constituent span the global representation -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

open UnitaryForm
variable {H L : Type u} [Group H] [Group L] {R : H →* Module.End F V}
    {S : H →* Module.End F W} {Q : H →* Module.End F Z} {D : Submodule F V}
    {U : Subgroup H}

namespace Selector
variable (e : Selector H G)

theorem span_orbits (hi : ∀ M, Preserved R M → M = ⊥ ∨ M = ⊤)
    (hd : D ≠ ⊥) :
    Submodule.span F {x | ∃ g : H, ∃ y : D, R g y.val = x} = ⊤ := by
  let S := {x | ∃ g : H, ∃ y : D, R g y.val = x}
  have hv : Preserved R (Submodule.span F S) := by
    intro g x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,v,rfl⟩ := hx
      exact Submodule.subset_span ⟨g*a,v,by rw [map_mul,Module.End.mul_apply]⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  rcases hi _ hv with h|h
  · obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff D).mp hd
    have ht : x ∈ Submodule.span F S := Submodule.subset_span
      ⟨1,⟨x,hx⟩,by rw [map_one,Module.End.one_apply]⟩
    rw [h,Submodule.mem_bot] at ht
    exact (hne ht).elim
  · exact h

def translates (hi : ∀ M, Preserved R M → M = ⊥ ∨ M = ⊤)
    (hd : SimplePart (R.comp e.inl) D) :
    Copies hd.2.1.subaction (R.comp e.inl) where
  indices := H
  map y := (R (e.side y)).comp D.subtype
  intertwine y g v := by
    change R (e.side y) (R (e.inl g) v.val) = R (e.inl g) (R (e.side y) v.val)
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,(e.commute g y).eq]
  gen := by
    apply top_unique
    rw [← span_orbits hi hd.1]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,y,rfl⟩
    refine Submodule.subset_span ⟨g,hd.2.1.subaction (e.out g) y,?_⟩
    change R (e.side g) (R (e.inl (e.out g)) y.val) = _
    rw [← Module.End.mul_apply,← map_mul,e.factor]

end Selector

end BUFM.Jacquet

end
end


-- Positive.SeparateByCopies
section


/-! # Equivariant maps back to a simple local constituent separate points -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

open UnitaryForm
variable {H L : Type u} [Group H] [Group L] {R : H →* Module.End F V}
    {S : H →* Module.End F W} {Q : H →* Module.End F Z} {D : Submodule F V}
    {U : Subgroup H}

namespace Selector
variable (e : Selector H G)

def retractAt (P : V →ₗ[F] W) (R : H →* Module.End F V) (y : H) :=
  P.comp (R (e.side y))

variable {P : V →ₗ[F] W}
theorem retractAt_map (hp : ∀ g v, P (R (e.inl g) v) = s g (P v))
    (y : H) (g : G) (v : V) :
    e.retractAt P R y (R (e.inl g) v) = s g (e.retractAt P R y v) := by
  change P (R (e.side y) (R (e.inl g) v)) = s g (P (R (e.side y) v))
  rw [← hp,← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,
    (e.commute g y).eq]

theorem separate (hi : ∀ M, Preserved R M → M = ⊥ ∨ M = ⊤)
    (hp : ∀ g v, P (R (e.inl g) v) = s g (P v))
    (hn : ∃ y, P y ≠ 0)
    (v : V) (hv : ∀ y, e.retractAt P R y v = 0) : v = 0 := by
  let K := ⨅ y : H, LinearMap.ker (P.comp (R y))
  have hK (x) : x ∈ K ↔ ∀ y, P (R y x) = 0 := by
    simp only [K,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply]
  have hs : Preserved R K := by
    intro g x hx
    apply (hK _).mpr
    intro y
    rw [← Module.End.mul_apply,← map_mul]
    exact (hK _).mp hx _
  have ht : v ∈ K := by
    apply (hK _).mpr
    intro y
    have he := hp (e.out y) (R (e.side y) v)
    rw [← Module.End.mul_apply,← map_mul,e.decompose,
      show P (R (e.side y) v) = 0 from hv y,map_zero] at he
    exact he
  rcases hi K hs with he|he
  · rwa [he,Submodule.mem_bot] at ht
  · obtain ⟨y,hy⟩ := hn
    have ha := (hK y).mp (by rw [he];trivial) 1
    rw [map_one,Module.End.one_apply] at ha
    exact (hy ha).elim

theorem projections (hi : ∀ M, Preserved R M → M = ⊥ ∨ M = ⊤)
    (hd : SimplePart (R.comp e.inl) D) :
    ∃ f : H → V →ₗ[F] D,
    (∀ i g v, f i (R (e.inl g) v) = hd.2.1.subaction g (f i v)) ∧
    ∀ v, (∀ i, f i v = 0) → v = 0 := by
  have hsimple : ∀ M, Preserved hd.2.1.subaction M → M = ⊥ ∨ M = ⊤ := by
    intro M hm
    have hs : Preserved (R.comp e.inl) (M.map D.subtype) := by
      rintro g _ ⟨x,hx,rfl⟩
      exact ⟨hd.2.1.subaction g x,hm g _ hx,rfl⟩
    have ha := Submodule.map_injective_of_injective D.subtype_injective
    rcases hd.2.2 _ (Submodule.map_subtype_le D M) hs with he|he
    · left; apply ha; rwa [Submodule.map_bot]
    · right; apply ha; rwa [Submodule.map_subtype_top]
  obtain ⟨J,hc,hj⟩ := hd.2.1.supplement (e.translates hi hd) hsimple
  have he (g : G) (v : D) :
      D.subtype (hd.2.1.subaction g v) = (R.comp e.inl) g (D.subtype v) := rfl
  have hh : IsCompl (range D.subtype) J := by rwa [Submodule.range_subtype]
  obtain ⟨p,hp,heq⟩ := Preserved.retract he D.subtype_injective hh hj
  haveI := Submodule.nontrivial_iff_ne_bot.mpr hd.1
  obtain ⟨y,hy⟩ := exists_ne (0 : D)
  exact ⟨e.retractAt p R,e.retractAt_map heq,
    e.separate hi heq ⟨D.subtype y,by rw [hp];exact hy⟩⟩

end Selector

end BUFM.Jacquet

end
end


-- Positive.IsolatedLevel
section


/-! # Control of the fixed space of a constituent at a single place -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

open UnitaryForm
variable {H L : Type u} [Group H] [Group L] {R : H →* Module.End F V}
    {S : H →* Module.End F W} {Q : H →* Module.End F Z} {D : Submodule F V}
    {U : Subgroup H}

namespace Selector
variable (e : Selector H G)

variable {K : Subgroup G}

structure Isolates (e : Selector H G) (U : Subgroup H) (K : Subgroup G) : Prop where
  enter : ∀ g ∈ K, e.inl g ∈ U
  exit : ∀ u ∈ U, e.out u ∈ K

variable {e}

theorem Isolates.rectangle (h : e.Isolates U K) : e.Rectangular U :=
  fun u hu ↦ h.enter _ (h.exit u hu)

theorem Isolates.sub_fixed (h : e.Isolates U K)
    (hd : SimplePart (R.comp e.inl) D) (hle : D ≤ e.outer R U)
    (x : FixSpace (hd.2.1.subaction.comp K.subtype)) :
    x.val.val ∈ FixSpace (R.comp U.subtype) := by
  intro u
  have hs := hle x.val.prop ⟨e.side u.val,e.side_elsewhere h.rectangle u.val u.prop⟩
  have hx : R (e.inl (e.out u.val)) x.val.val = x.val.val :=
    congrArg Subtype.val (x.prop ⟨e.out u.val,h.exit _ u.prop⟩)
  change R u.val x.val.val = x.val.val
  rw [← e.factor u.val,map_mul,Module.End.mul_apply,hx]
  exact hs

theorem Isolates.finite (h : e.Isolates U K)
    (hd : SimplePart (R.comp e.inl) D) (hle : D ≤ e.outer R U)
    (hf : FiniteDimensional F (FixSpace (R.comp U.subtype))) :
    FiniteDimensional F (FixSpace (hd.2.1.subaction.comp K.subtype)) := by
  let P := FixSpace (hd.2.1.subaction.comp K.subtype)
  let Q := FixSpace (R.comp U.subtype)
  let i : P →ₗ[F] Q :=
    (D.subtype.comp P.subtype).codRestrict Q (h.sub_fixed hd hle)
  refine FiniteDimensional.of_injective (K:=F) (V:=↥P) (V₂:=↥Q) i ?_
  exact fun _ _ he ↦ Subtype.ext (Subtype.ext (congrArg (fun z : Q ↦ z.val) he))

theorem Isolates.nonzero (h : e.Isolates U K)
    (hi : ∀ M, Preserved R M → M = ⊥ ∨ M = ⊤)
    (hd : SimplePart (R.comp e.inl) D) (hn : FixSpace (R.comp U.subtype) ≠ ⊥) :
    FixSpace (hd.2.1.subaction.comp K.subtype) ≠ ⊥ := by
  obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).mp hn
  obtain ⟨b,hg,hb⟩ := e.projections hi hd
  obtain ⟨i,hi⟩ := not_forall.mp (mt (hb v) hne)
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨b i v,?_,hi⟩
  intro g
  exact (hg i g.val v).symm.trans (congrArg (b i) (hv ⟨_,h.enter g.val g.prop⟩))

theorem Isolates.exists_supported [CharZero F] (h : e.Isolates U K)
    (B : UnitaryForm R) (ha : AdmitsBelow R U)
    (hne : FixSpace (R.comp U.subtype) ≠ ⊥) :
    ∃ D : Submodule F V, SimplePart (R.comp e.inl) D ∧ D ≤ e.outer R U := by
  haveI := e.nonzero hne
  have h₀ : Preserved (e.reduced R U) ⊥ := by
    intro g x hx
    simp only [Submodule.mem_bot] at *
    rw [hx,map_zero]
  obtain ⟨M,hM,_⟩ := (e.form U B).simple_extension (e.admissible h.rectangle ha) h₀ bot_ne_top
  exact ⟨_,e.unreduced hM,Submodule.map_subtype_le _ _⟩

end Selector

end BUFM.Jacquet

end
end


-- Positive.IsolateOpen
section


/-! # Isolating a smaller open level at a single factor -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {F G V W Z : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F Z}

open UnitaryForm
variable {H L : Type u} [Group H] [Group L] {R : H →* Module.End F V}
    {S : H →* Module.End F W} {Q : H →* Module.End F Z} {D : Submodule F V}
    {U : Subgroup H}

namespace Selector
variable (e : Selector H G)

variable {K K' : Subgroup G} {N : Subgroup L} {e}

theorem Isolates.comp (h : e.Isolates U K) {f : Selector G L} (hf : f.Isolates K N) :
    (e.comp f).Isolates U N :=
  ⟨fun _ hg ↦ h.enter _ (hf.enter _ hg), fun _ hu ↦ hf.exit _ (h.exit _ hu)⟩

theorem Isolates.refine (h : e.Isolates U K) (hs : K' ≤ K) :
    e.Isolates (U ⊓ K'.comap e.out) K' := by
  constructor
  · intro g hg
    refine ⟨h.enter _ (hs hg),?_⟩
    change e.out (e.inl g) ∈ K'
    rw [e.left]
    exact hg
  · intro u hu
    exact hu.2

theorem fixed_below {U' : Subgroup H} (h : U' ≤ U) :
    FixSpace (R.comp U.subtype) ≤ FixSpace (R.comp U'.subtype) :=
  fun _ hx g ↦ hx ⟨g.val,h g.prop⟩

end Selector

end BUFM.Jacquet

end
end
