import CoreBatch00290
import CoreBatch00283
import CoreBatch00293
import CoreBatch00280
import CoreBatch00118
import CoreBatch00256
import CoreBatch00402
import CoreBatch00236
import CoreBatch00244
import CoreBatch00388


-- Positive.PrincipalSubquotients
section





/-! # Irreducible subquotients of normalized induction -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

open Rectangle
variable {V W : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {r : (Matrix ι ι P.F)ˣ →* Module.End F V}
    {s : (Matrix ι ι P.F)ˣ →* Module.End F W} {v : V}
    {φ : Fin n → P.Fˣ →* F}
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 190000


open Isobaric.Chamber

variable [TopologicalSpace P.Fˣ] [TopologicalSpace (GL ι P.F)] [IsTopologicalGroup (GL ι P.F)]
variable {D d hw}

def SubquotientOf (r : GL ι P.F →* Module.End F V) (s : GL ι P.F →* Module.End F W) : Prop :=
  ∃ (U : Submodule F W) (h : Preserved s U) (f : U →ₗ[F] V),
    Function.Surjective f ∧ ∀ g v, f (h.subaction g v) = r g (f v)

theorem PrincipalEmbedding.member (E : D.PrincipalEmbedding d hw r χ) :
    SubquotientOf r (Series.action (D.borelCharacter d hw χ)) := by
  let U := LinearMap.range E.map
  have h : Preserved (Series.action (D.borelCharacter d hw χ)) U := by
    rintro g _ ⟨v,rfl⟩
    exact ⟨r g v,E.equiv g v⟩
  let e := LinearEquiv.ofInjective E.map E.inj
  refine ⟨U,h,e.symm.toLinearMap,e.symm.surjective,?_⟩
  intro g v
  obtain ⟨x,rfl⟩ := e.surjective v
  have he : h.subaction g (e x) = e (r g x) := Subtype.ext (E.equiv g x).symm
  rw [he,LinearEquiv.coe_coe,e.symm_apply_apply,e.symm_apply_apply]

/-- Bernstein and Zelevinsky, Theorem 2.9(a), (i) implies (iii),
restricted to the torus and one irreducible subquotient. -/
def OrderIndependent (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0) : Prop :=
  ∀ (χ : ι → P.Fˣ →* F), (∀ i, IsOpen ((χ i).ker : Set P.Fˣ)) →
    ∀ {V : Type u} [AddCommGroup V] [Module F V] {r : GL ι P.F →* Module.End F V},
    IrreducibleSmooth (P:=P) r → SubquotientOf r (Series.action (D.borelCharacter d hw χ)) →
      ∀ σ : Equiv.Perm ι, SubquotientOf r (Series.action (D.borelCharacter d hw (χ ∘ σ)))

end Frame
end BUFM.Control.Panel

end
end


-- Positive.SphericalInductionInAnyOrder
section


/-! # A spherical occurrence in every order from one principal embedding -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}

namespace Frame
variable (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)

open Rectangle
variable {V W : Type u} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {r : (Matrix ι ι P.F)ˣ →* Module.End F V}
    {s : (Matrix ι ι P.F)ˣ →* Module.End F W} {v : V}
    {φ : Fin n → P.Fˣ →* F}
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 190000


open Isobaric.Chamber

variable [TopologicalSpace P.Fˣ] [TopologicalSpace (GL ι P.F)] [IsTopologicalGroup (GL ι P.F)]
variable {D d hw}

variable {a : Fˣ} {z : ι → F}

omit [TopologicalSpace P.Fˣ] in
theorem SubquotientOf.occurrence (hc : IsCompact (P.hyp ι : Set (GL ι P.F)))
    (hz : ∀ i, z i ≠ 0) (h : SubquotientOf r (Series.action (inducing d a z hz))) :
    Nonempty (PrincipalOccurrence d a z r) := by
  obtain ⟨U,hU,f,hf,he⟩ := h
  refine ⟨{ hz := hz
            V := U
            t := hU.subaction
            smooth := smooth_sub (compact_smooth _ hc) U.subtype U.subtype_injective
              (fun _ _ ↦ rfl)
            realize := (induced (inducing d a z hz)).subtype.comp U.subtype
            faithful := Subtype.val_injective.comp Subtype.val_injective
            left := fun v ↦ v.val.property.1
            translate := fun _ _ _ ↦ rfl
            quotient := f
            onto := hf
            commute := he }⟩

theorem PrincipalEmbedding.all_orders (hc : IsCompact (P.hyp ι : Set (GL ι P.F)))
    (h : D.OrderIndependent d a.ne_zero) (hr : IrreducibleSmooth (P:=P) r)
    (E : D.PrincipalEmbedding d a.ne_zero r χ)
    (hz : ∀ i, z i ≠ 0) (σ : Equiv.Perm ι)
    (he : ∀ i, χ (σ i) = d.unramified (hz i)) :
    Nonempty (PrincipalOccurrence d a z r) := by
  have hu := h χ E.smooth hr E.member σ
  rw [show χ ∘ σ = _ from funext he,D.unramified_inducing] at hu
  exact hu.occurrence hc hz

end Frame
end BUFM.Control.Panel

end
end


-- Extended755.E001
section



/-! # A simple quotient retaining a given nonzero fixed vector -/
noncomputable section
namespace BUFM.Jacquet.SphericalPiece
open Module Matrix Control
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000

variable {F G V : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
  {r : G →* Module.End F V} {x : V} {D : Submodule F V}

def fromVector (r : G →* Module.End F V) (x : V) : Submodule F V :=
  sInf {M | Preserved r M ∧ x ∈ M}

theorem contains (r : G →* Module.End F V) (x : V) : x ∈ fromVector r x :=
  Submodule.mem_sInf.mpr fun _ h ↦ h.2

theorem stable (r : G →* Module.End F V) (x : V) : Preserved r (fromVector r x) := by
  intro g v hv
  exact Submodule.mem_sInf.mpr fun M h ↦ h.1 g v (Submodule.mem_sInf.mp hv M h)

theorem cyclic (r : G →* Module.End F V) (x : V)
    (Y : Submodule F (fromVector r x)) (hy : Preserved (stable r x).subaction Y)
    (hx : (⟨x,contains r x⟩ : fromVector r x) ∈ Y) : Y = ⊤ := by
  have h : fromVector r x ≤ Y.map (fromVector r x).subtype := by
    refine sInf_le (s:={M | Preserved r M ∧ x ∈ M}) ⟨?_,⟨_,hx,rfl⟩⟩
    rintro g _ ⟨v,hv,rfl⟩
    exact ⟨_,hy g v hv,rfl⟩
  apply top_unique
  intro y _
  obtain ⟨z,hz,he⟩ := h y.prop
  exact Subtype.val_injective he ▸ hz

theorem maximal (r : G →* Module.End F V) (hx : x ≠ 0) :
    ∃ D : Submodule F V, Maximal (fun M ↦ Preserved r M ∧ x ∉ M) D := by
  let S := {M | Preserved r M ∧ x ∉ M}
  have h0 : (⊥ : Submodule F V) ∈ S :=
    ⟨fun g v hv ↦ by simp only [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero],
      fun h ↦ hx (by simpa only [Submodule.mem_bot] using h)⟩
  suffices ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ a ∈ C, ∃ b ∈ S, ∀ z ∈ C, z ≤ b by
    obtain ⟨D,_,hD⟩ := zorn_le_nonempty₀ S this ⊥ h0
    exact ⟨D,hD⟩
  intro C hC hc a ha
  have he (y : V) := Submodule.mem_sSup_of_directed (z:=y) ⟨a,ha⟩ hc.directedOn
  refine ⟨sSup C, ⟨?_, ?_⟩, fun _ hm ↦ le_sSup hm⟩
  · intro g v hv
    obtain ⟨M,hM,hm⟩ := (he v).mp hv
    exact le_sSup hM ((hC hM).1 g _ hm)
  · intro hv
    obtain ⟨M,hM,hm⟩ := (he x).mp hv
    exact (hC hM).2 hm

end BUFM.Jacquet.SphericalPiece

end

noncomputable section
namespace BUFM.Jacquet.SphericalPiece
open Module Matrix Control
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000

variable {F G V : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
  {r : G →* Module.End F V} {x : V} {D : Submodule F V}

def onFactor (h : Preserved r D) : G →* Module.End F (V ⧸ D) where
  toFun g := D.mapQ D (r g) (fun v hv ↦ h g v hv)
  map_one' := by
    apply Submodule.quot_hom_ext
    intro v
    change D.mkQ (r 1 v) = D.mkQ v
    rw [map_one]
    rfl
  map_mul' g k := by
    apply Submodule.quot_hom_ext
    intro v
    change D.mkQ (r (g*k) v) = D.mkQ (r g (r k v))
    rw [map_mul]
    rfl

theorem factor_simple
    (hc : ∀ Y : Submodule F V, Preserved r Y → x ∈ Y → Y = ⊤)
    (h : Maximal (fun M ↦ Preserved r M ∧ x ∉ M) D)
    (X : Submodule F (V ⧸ D)) (hX : Preserved (onFactor h.prop.1) X) :
    X = ⊥ ∨ X = ⊤ := by
  let Y := X.comap D.mkQ
  have hY : Preserved r Y := fun g y hy ↦ hX g (D.mkQ y) hy
  by_cases hx : x ∈ Y
  · right
    apply top_unique
    intro v _
    obtain ⟨y,rfl⟩ := D.mkQ_surjective v
    exact show y ∈ Y by rw [hc Y hY hx]; exact Submodule.mem_top
  · left
    have hD : D ≤ Y := by
      intro v hv
      change D.mkQ v ∈ X
      rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero D).mpr hv]
      exact X.zero_mem
    apply bot_unique
    intro v hv
    obtain ⟨y,rfl⟩ := D.mkQ_surjective v
    have hy : y ∈ D := h.2 ⟨hY,hx⟩ hD (show y ∈ Y from hv)
    rw [Submodule.mem_bot,Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero D).mpr hy

end BUFM.Jacquet.SphericalPiece

end

noncomputable section
namespace BUFM.Jacquet.SphericalPiece
open Module Matrix Control
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000

variable {F G V : Type u} [Field F] [Group G] [AddCommGroup V] [Module F V]
  {r : G →* Module.End F V} {x : V} {D : Submodule F V}

theorem spherical_factor {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
    [TopologicalSpace (GL ι P.F)] (a : GL ι P.F →* Module.End F V)
    (hs : ∀ x, ∃ U : OpenSubgroup (GL ι P.F), ∀ g ∈ U, a g x = x)
    (H : Subgroup (GL ι P.F)) (hf : FixSpace (a.comp H.subtype) ≠ ⊥) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module F W)
      (t : GL ι P.F →* Module.End F W),
      Panel.Frame.IrreducibleSmooth (P:=P) t ∧ Panel.Frame.SubquotientOf t a ∧
        FixSpace (t.comp H.subtype) ≠ ⊥ := by
  obtain ⟨x,hx,h0⟩ := (Submodule.ne_bot_iff _).mp hf
  let y : fromVector a x := ⟨x,contains a x⟩
  have hy : y ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  obtain ⟨D,hm⟩ := maximal (stable a x).subaction hy
  let t := onFactor hm.prop.1
  have hn : D.mkQ y ≠ 0 := fun h ↦ hm.prop.2 ((Submodule.Quotient.mk_eq_zero D).mp h)
  refine ⟨_,inferInstance,inferInstance,t,⟨⟨⟨_,_,hn⟩⟩,?_,factor_simple (cyclic a x) hm⟩,
    ⟨_,stable a x,D.mkQ,D.mkQ_surjective,fun _ _ ↦ rfl⟩,?_⟩
  · intro w
    obtain ⟨z,rfl⟩ := D.mkQ_surjective w
    obtain ⟨U,hU⟩ := hs z.val
    exact ⟨U,fun g hg ↦ congrArg D.mkQ
      (show (stable a x).subaction g z = z from Subtype.ext (hU g hg))⟩
  · refine (Submodule.ne_bot_iff _).mpr ⟨_,?_,hn⟩
    intro k
    exact congrArg D.mkQ
      (show (stable a x).subaction k.val y = y from Subtype.ext (hx k))

end BUFM.Jacquet.SphericalPiece

end
end


-- Extended755.E002
section




/-! # A spherical factor of the normalized unramified principal series -/
noncomputable section
namespace BUFM.Jacquet.SphericalPiece
open Module Matrix Control
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000

open Series Topology Filter
variable {F G : Type u} [Field F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B H : Subgroup G} {η : B →* F}

theorem action_smooth (η : B →* F) (x : induced η) :
    ∃ U : OpenSubgroup G, ∀ g ∈ U, action η g x = x := by
  let S : Subgroup G := {
    carrier := {g | action η g x = x}
    one_mem' := by change action η 1 x = x; rw [map_one]; rfl
    mul_mem' := by
      intro a b ha hb
      change action η a x = x at ha
      change action η b x = x at hb
      change action η (a*b) x = x
      rw [map_mul, Module.End.mul_apply,hb,ha]
    inv_mem' := by
      intro g hg
      change action η g x = x at hg
      change action η g⁻¹ x = x
      calc
        _ = action η g⁻¹ (action η g x) := congrArg _ hg.symm
        _ = x := by rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl }
  have ho : IsOpen (S : Set G) := by
    apply S.isOpen_of_mem_nhds (g:=1)
    exact Filter.mem_of_superset x.prop.2 fun g hg ↦
      show action η g x = x from Subtype.ext (funext hg)
  exact ⟨⟨S,ho⟩,fun _ h ↦ h⟩

end BUFM.Jacquet.SphericalPiece

end

noncomputable section
namespace BUFM.Jacquet.SphericalPiece
open Module Matrix Control
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000

open Series Topology Filter
variable {F G : Type u} [Field F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B H : Subgroup G} {η : B →* F}

theorem spherical_section (η : B →* F) (ho : IsOpen (H : Set G))
    (h : FactorsThrough B H) (hu : ∀ b : B, b.val ∈ H → η b = 1) :
    FixSpace ((action η).comp H.subtype) ≠ ⊥ := by
  have h₀ := h
  choose b k hk using h₀
  let f : G → F := fun g ↦ η (b g)
  have rule (a : B) (u : H) : f (a.val * u.val) = η a := by
    let g := a.val * u.val
    have hmem : (a⁻¹ * b g).val ∈ H := by
      have he : a.val⁻¹ * (b g).val = u.val * (k g).val⁻¹ := by
        apply mul_right_cancel (b:=(k g).val)
        rw [mul_assoc,mul_assoc,inv_mul_cancel,mul_one, ← hk g]
        exact inv_mul_cancel_left a.val u.val
      rw [Subgroup.coe_mul,Subgroup.coe_inv,he]
      exact H.mul_mem u.prop (H.inv_mem (k g).prop)
    have he := hu _ hmem
    change η (b g) = η a
    calc
      _ = η (a * (a⁻¹ * b g)) := by rw [mul_inv_cancel_left]
      _ = η a := by rw [map_mul,he,mul_one]
  have hf : LeftRule η f := by
    intro a g
    obtain ⟨c,u,rfl⟩ := h g
    rw [← mul_assoc,rule c u,← Subgroup.coe_mul,rule,map_mul]
  have hr : RightRule H f := by
    intro u g
    obtain ⟨c,v,rfl⟩ := h g
    rw [mul_assoc,← Subgroup.coe_mul,rule,rule]
  have hm : locallyFixed f := by
    filter_upwards [ho.mem_nhds H.one_mem] with t ht
    exact hr ⟨t,ht⟩
  let x : induced η := ⟨f,hf,hm⟩
  refine (Submodule.ne_bot_iff _).mpr ⟨x,fun u ↦ Subtype.ext (funext (hr u)),?_⟩
  have he := rule 1 1
  rw [map_one] at he
  intro hx
  exact one_ne_zero (he.symm.trans (congrArg (fun z : induced η ↦ z.val _) hx))

end BUFM.Jacquet.SphericalPiece

end

noncomputable section
namespace BUFM.Jacquet.SphericalPiece
open Module Matrix Control
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000

open Series Topology Filter
variable {F G : Type u} [Field F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B H : Subgroup G} {η : B →* F}

theorem in_principal {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
    [TopologicalSpace (GL ι P.F)] [IsTopologicalGroup (GL ι P.F)]
    {n : ℕ} {w : F} (D : Panel.Frame P ι n) (d : P.Valuation) (hw : w ≠ 0)
    (ho : IsOpen (P.hyp ι : Set (GL ι P.F))) (χ : ι → P.Fˣ →* F)
    (hu : ∀ i t, d.order t = 0 → χ i t = 1) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module F W)
      (t : GL ι P.F →* Module.End F W),
      Panel.Frame.IrreducibleSmooth (P:=P) t ∧
        Panel.Frame.SubquotientOf t (action (D.borelCharacter d hw χ)) ∧
        FixSpace (t.comp (P.hyp ι).subtype) ≠ ⊥ := by
  apply spherical_factor _ (action_smooth _)
  apply spherical_section _ ho (Isobaric.Chamber.iwasawa d ι)
  intro b hb
  apply D.borel_integral d hw hu
  refine ⟨b.prop,fun i ↦ ⟨Panel.Place.hyp_entry hb i i,?_⟩⟩
  change ((P.diagonalMap ι b i).val)⁻¹ ∈ P.O
  rw [← Units.val_inv_eq_inv_val,← Pi.inv_apply,← map_inv]
  exact Panel.Place.hyp_entry ((P.hyp ι).inv_mem hb) i i

end BUFM.Jacquet.SphericalPiece

end
end


-- Positive.SmoothInductionCoefficients
section



/-! # Transport of smooth induction and semilinear quotients -/
noncomputable section
namespace BUFM.Jacquet.FieldChange
open Module UnitaryForm
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {E F G H V W : Type u} [Field E] [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module F W]
    {r : G →* Module.End E V} {s : G →* Module.End F W} {j : E ≃+* F}
    {e : V ≃ₛₗ[(j : E →+* F)] W} {P : Submodule E V} {Q : Submodule F W}

open Series Filter

def quotient (e : V ≃ₛₗ[(j : E →+* F)] W) (h : P.map e = Q) :
    (V ⧸ P) ≃ₛₗ[(j : E →+* F)] (W ⧸ Q) :=
  LinearEquiv.ofBijective (P.mapQ Q e.toLinearMap (Submodule.map_le_iff_le_comap.mp h.le)) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z
      obtain ⟨x,rfl⟩ := P.mkQ_surjective z
      change (Submodule.Quotient.mk (e x) : W ⧸ Q) = 0 →
        (Submodule.Quotient.mk x : V ⧸ P) = 0
      rw [Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero,← h]
      exact (in_image e P x).mpr
    · intro z
      obtain ⟨y,rfl⟩ := Q.mkQ_surjective z
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨P.mkQ x,rfl⟩)

variable [TopologicalSpace G] [IsTopologicalGroup G]
    {B : Subgroup G} {τ : B →* E} {χ : B →* F}

omit [IsTopologicalGroup G] in
theorem induced_mem (h : ∀ b, j (τ b) = χ b) (x : G → E) :
    x ∈ induced τ ↔ values j G x ∈ induced χ := by
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · intro b g
      change j (x (b.val*g)) = χ b * j (x g)
      rw [hl b,map_mul,h]
    · filter_upwards [hr] with u hu using fun g ↦ congrArg j (hu g)
  · rintro ⟨hl,hr⟩
    constructor
    · intro b g
      apply j.injective
      rw [map_mul,h]
      exact hl b g
    · filter_upwards [hr] with u hu using fun g ↦ j.injective (hu g)

omit [IsTopologicalGroup G] in
def translate (h : ∀ b, j (τ b) = χ b) :
    induced τ ≃ₛₗ[(j : E →+* F)] induced χ :=
  restrict (values j G) (induced_mem h)

theorem induce (h : ∀ b, j (τ b) = χ b) :
    Intertwines (translate h) (action τ) (action χ) :=
  fun _ _ ↦ Subtype.ext rfl

end BUFM.Jacquet.FieldChange

end
end


-- Positive.PrincipalInductionFieldChange
section



/-! # Base change of normalized Borel induction with the prescribed square root -/
noncomputable section
namespace BUFM.Jacquet.FieldChange
open Module UnitaryForm
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {E F G H V W : Type u} [Field E] [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module F W]
    {r : G →* Module.End E V} {s : G →* Module.End F W} {j : E ≃+* F}
    {e : V ≃ₛₗ[(j : E →+* F)] W} {P : Submodule E V} {Q : Submodule F W}

open Matrix Control Control.Panel
variable {A : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}
    {D : Frame A ι n} {d : A.Valuation} {t : E} {w : F} {ht : t ≠ 0} {hw : w ≠ 0}
    {χ : ι → A.Fˣ →* E} {ψ : ι → A.Fˣ →* F}
    [TopologicalSpace A.Fˣ] [TopologicalSpace (GL ι A.F)] [IsTopologicalGroup (GL ι A.F)]
    {a : GL ι A.F →* Module.End E V} {b : GL ι A.F →* Module.End F W}

omit [TopologicalSpace A.Fˣ] [IsTopologicalGroup (GL ι A.F)] in
theorem Intertwines.irreducible (h : Intertwines e a b)
    (ha : Frame.IrreducibleSmooth (P:=A) a) : Frame.IrreducibleSmooth (P:=A) b := by
  haveI := ha.nonzero
  refine ⟨e.injective.nontrivial,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨U,hu⟩ := ha.smooth x
    exact ⟨U,fun g hg ↦ (h g x).symm.trans (congrArg e (hu g hg))⟩
  intro X hx
  have hi : Preserved a (X.comap e) := by
    intro g t ht
    rw [Submodule.mem_comap,h g]
    exact hx g _ ht
  rcases ha.simple _ hi with h'|h'
  · left
    rw [← Submodule.map_comap_eq_of_surjective e.surjective X,h',Submodule.map_bot]
  · right
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (show x ∈ X.comap e by rw [h']; trivial)

omit [Fintype ι] [LinearOrder ι] [TopologicalSpace (GL ι A.F)] [IsTopologicalGroup (GL ι A.F)] in
theorem smooth_char (hc : ∀ i x, j (χ i x) = ψ i x)
    (h : ∀ i, IsOpen ((χ i).ker : Set A.Fˣ)) : ∀ i, IsOpen ((ψ i).ker : Set A.Fˣ) := by
  intro i
  have he : (χ i).ker = (ψ i).ker := by
    ext x
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← hc,← map_one j,j.injective.eq_iff]
  rw [← he]
  exact h i

omit [TopologicalSpace A.Fˣ] [TopologicalSpace (GL ι A.F)] [IsTopologicalGroup (GL ι A.F)] in
theorem borel (D : Frame A ι n) (d : A.Valuation) (ht : t ≠ 0) (hw : w ≠ 0)
    (hr : j t = w) (hc : ∀ i x, j (χ i x) = ψ i x) :
    ∀ g, j (D.borelCharacter d ht χ g) = D.borelCharacter d hw ψ g := by
  intro g
  let z := A.diagonalMap ι g
  change j ((∏ i, t^(-Torus.exponent (D.e i) * d.order (z i))) * ∏ i, χ i (z i)) =
    (∏ i, w^(-Torus.exponent (D.e i) * d.order (z i))) * ∏ i, ψ i (z i)
  simp only [map_mul,map_prod,map_zpow₀,hr,hc]

theorem Intertwines.principal (h : Intertwines e a b) (hw : w ≠ 0)
    (hr : j t = w) (hc : ∀ i x, j (χ i x) = ψ i x)
    (u : D.PrincipalEmbedding d ht a χ) :
    Nonempty (D.PrincipalEmbedding d hw b ψ) := by
  have H := borel D d ht hw hr hc
  let f := translate H
  let m : W →ₗ[F] Series.induced (D.borelCharacter d hw ψ) :=
    f.toLinearMap.comp (u.map.comp e.symm.toLinearMap)
  refine ⟨smooth_char hc u.smooth,m,f.injective.comp (u.inj.comp e.symm.injective),?_⟩
  intro g x
  change f (u.map (e.symm (b g x))) =
    Series.action (D.borelCharacter d hw ψ) g (f (u.map (e.symm x)))
  rw [h.inverse g,u.equiv]
  exact induce H g _

end BUFM.Jacquet.FieldChange

end
end


-- Positive.TransportingTheJacquetQuotient
section



/-! # Restriction of coefficients, coinvariants and the normalizer action -/
noncomputable section
namespace BUFM.Jacquet.FieldChange
open Module UnitaryForm
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {E F G H V W : Type u} [Field E] [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module F W]
    {r : G →* Module.End E V} {s : G →* Module.End F W} {j : E ≃+* F}
    {e : V ≃ₛₗ[(j : E →+* F)] W} {P : Submodule E V} {Q : Submodule F W}

theorem realize (j : E ≃+* F) (s : G →* Module.End F W) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module E V)
      (r : G →* Module.End E V) (d : V ≃ₛₗ[(j : E →+* F)] W), Intertwines d r s := by
  letI := Module.compHom W (j : E →+* F)
  let r : G →* Module.End E W := {
    toFun g := {
      toFun x := s g x
      map_add' x y := map_add (s g) x y
      map_smul' c x := (s g).map_smul (j c) x }
    map_one' := LinearMap.ext fun x ↦ by change s 1 x = x; rw [map_one,Module.End.one_apply]
    map_mul' g h := LinearMap.ext fun x ↦ by
      change s (g * h) x = s g (s h x)
      rw [map_mul,Module.End.mul_apply] }
  let d : W ≃ₛₗ[(j : E →+* F)] W := {
    toFun := id
    invFun := id
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  exact ⟨W,inferInstance,inferInstance,r,d,fun _ _ ↦ rfl⟩

theorem Intertwines.differences_eq (h : Intertwines e r s) (U : Subgroup G) :
    (coinvKer r U).map e = coinvKer s U := by
  unfold coinvKer differences
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨g,x,rfl⟩,rfl⟩
    exact ⟨g,e x,(map_sub e _ _).trans (congrArg (fun z ↦ z - e x) (h g.val x))⟩
  · rintro ⟨g,z,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective z
    exact ⟨_,⟨g,x,rfl⟩,(map_sub e _ _).trans (congrArg (fun t ↦ t - e x) (h g.val x))⟩

def Intertwines.coinv (h : Intertwines e r s) (U : Subgroup G) :
    (V ⧸ coinvKer r U) ≃ₛₗ[(j : E →+* F)] (W ⧸ coinvKer s U) :=
  quotient e (h.differences_eq U)

theorem Intertwines.normalizer (h : Intertwines e r s) (U : Subgroup G) (g : G)
    (hg : g ∈ U.normalizer) (x : V ⧸ coinvKer r U) :
    h.coinv U (Torus.action r U g hg x) = Torus.action s U g hg (h.coinv U x) := by
  obtain ⟨y,rfl⟩ := (coinvKer r U).mkQ_surjective x
  exact congrArg (Torus.image s U) (h g y)

end BUFM.Jacquet.FieldChange

end
end


-- Positive.NormalizedTorusAcrossFields
section



/-! # Transporting the normalized torus action and each layer of the geometric lemma -/
noncomputable section
namespace BUFM.Jacquet.FieldChange
open Module UnitaryForm
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {E F G H V W : Type u} [Field E] [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module F W]
    {r : G →* Module.End E V} {s : G →* Module.End F W} {j : E ≃+* F}
    {e : V ≃ₛₗ[(j : E →+* F)] W} {P : Submodule E V} {Q : Submodule F W}

open Matrix Control Control.Panel
variable {A : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}
    {D : Frame A ι n} {d : A.Valuation} {t : E} {w : F} {ht : t ≠ 0} {hw : w ≠ 0}
    {χ : ι → A.Fˣ →* E} {ψ : ι → A.Fˣ →* F}
    {a : GL ι A.F →* Module.End E V} {b : GL ι A.F →* Module.End F W}

theorem Intertwines.normalized (h : Intertwines e a b)
    (D : Frame A ι n) (d : A.Valuation) (ht : t ≠ 0) (hw : w ≠ 0) (hr : j t = w)
    (z : ι → A.Fˣ) (x : D.quotient a) :
    h.coinv D.H (D.normalizedJacquet d ht a z x) =
      D.normalizedJacquet d hw b z (h.coinv D.H x) := by
  have hf : j (D.halfModulus d ht z) = D.halfModulus d hw z := by
    change j (∏ i, t^(-Torus.exponent (D.e i) * d.order (z i))) =
      ∏ i, w^(-Torus.exponent (D.e i) * d.order (z i))
    simp only [map_prod,map_zpow₀,hr]
  rw [Frame.normalizedJacquet,Frame.normalizedJacquet,LinearMap.smul_apply,LinearMap.smul_apply,
    map_smulₛₗ,h.normalizer]
  exact congrArg (fun c : F ↦ c • Torus.action b D.H _ (D.full_norm z) (h.coinv D.H x))
    ((map_inv₀ j _).trans (congrArg Inv.inv hf))

def Intertwines.filtration (h : Intertwines e a b) (hw : w ≠ 0) (hr : j t = w)
    (hc : ∀ i x, j (χ i x) = ψ i x) (u : D.TorusFiltration d ht a χ) :
    D.TorusFiltration d hw b ψ where
  space i := (u.space i).map (h.coinv D.H)
  length := u.length
  perm := u.perm
  unique := u.unique
  zero := by rw [u.zero,Submodule.map_bot]
  top := by
    rw [u.top]
    apply top_unique
    intro z _
    obtain ⟨x,rfl⟩ := (h.coinv D.H).surjective z
    exact ⟨x,Submodule.mem_top,rfl⟩
  quotient i hi z y hy := by
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
    refine ⟨_,u.quotient i hi z x hx,?_⟩
    have hd : j (diagonalCharacter χ (u.perm i) z) = diagonalCharacter ψ (u.perm i) z := by
      change j (∏ k, χ (u.perm i k) (z k)) = ∏ k, ψ (u.perm i k) (z k)
      simp only [map_prod,hc]
    rw [map_sub,h.normalized D d ht hw hr,map_smulₛₗ]
    exact congrArg (fun c : F ↦ D.normalizedJacquet d hw b z (h.coinv D.H x) -
      c • h.coinv D.H x) hd

end BUFM.Jacquet.FieldChange

end
end


-- Positive.GeometricLemmaFieldChange
section


/-! # The full torus filtration over any isomorphic coefficient field -/
noncomputable section
namespace BUFM.Jacquet.FieldChange
open Module UnitaryForm
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {E F G H V W : Type u} [Field E] [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module F W]
    {r : G →* Module.End E V} {s : G →* Module.End F W} {j : E ≃+* F}
    {e : V ≃ₛₗ[(j : E →+* F)] W} {P : Submodule E V} {Q : Submodule F W}

open Matrix Control Control.Panel
variable {A : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}
    {D : Frame A ι n} {d : A.Valuation} {t : E} {w : F} {ht : t ≠ 0} {hw : w ≠ 0}
    {χ : ι → A.Fˣ →* E} {ψ : ι → A.Fˣ →* F}
    {a : GL ι A.F →* Module.End E V} {b : GL ι A.F →* Module.End F W}

variable [TopologicalSpace A.Fˣ] [TopologicalSpace (GL ι A.F)] [IsTopologicalGroup (GL ι A.F)]

theorem geometric (hw : w ≠ 0) (hr : j t = w) (h : D.GeometricalLemma d ht) :
    D.GeometricalLemma d hw := by
  intro ψ hc
  let χ (i : ι) := j.symm.toMonoidHom.comp (ψ i)
  have hc' : ∀ i x, j (χ i x) = ψ i x := fun i x ↦ j.apply_symm_apply _
  have hχ := smooth_char (χ:=ψ) (ψ:=χ) (j:=j.symm) (fun _ _ ↦ rfl) hc
  obtain ⟨u⟩ := h χ hχ
  exact ⟨(induce (borel D d ht hw hr hc')).filtration hw hr hc' u⟩

end BUFM.Jacquet.FieldChange

end
end


-- Positive.SubquotientsAcrossFields
section



/-! # Transport of subquotients and order independence for normalized induction -/
noncomputable section
namespace BUFM.Jacquet.FieldChange
open Module UnitaryForm
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {E F G H V W : Type u} [Field E] [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module F W]
    {r : G →* Module.End E V} {s : G →* Module.End F W} {j : E ≃+* F}
    {e : V ≃ₛₗ[(j : E →+* F)] W} {P : Submodule E V} {Q : Submodule F W}

open Matrix Control Control.Panel
variable {A : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}
    {D : Frame A ι n} {d : A.Valuation} {t : E} {w : F} {ht : t ≠ 0} {hw : w ≠ 0}
    {χ : ι → A.Fˣ →* E} {ψ : ι → A.Fˣ →* F}
    {a : GL ι A.F →* Module.End E V} {b : GL ι A.F →* Module.End F W}

variable {X Y : Type u} [AddCommGroup X] [Module E X] [AddCommGroup Y] [Module F Y]
    {R : GL ι A.F →* Module.End E X} {S : GL ι A.F →* Module.End F Y}
    {f : X ≃ₛₗ[(j : E →+* F)] Y}

theorem Intertwines.subquotient (h : Intertwines e a b) (h' : Intertwines f R S)
    (h₀ : Frame.SubquotientOf a R) : Frame.SubquotientOf b S := by
  obtain ⟨U,hu,p,hp,he⟩ := h₀
  have hv : Preserved S (U.map f) := by
    intro g y hy
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨_,hu g x hx,h' g x⟩
  let T := restrict f (in_image f U)
  have hT : Intertwines T hu.subaction hv.subaction := h'.sub hu hv (in_image f U)
  let m : U.map f →ₗ[F] W := e.toLinearMap.comp (p.comp T.symm.toLinearMap)
  refine ⟨U.map f,hv,m,e.surjective.comp (hp.comp T.symm.surjective),?_⟩
  intro g x
  change e (p (T.symm (hv.subaction g x))) = b g (e (p (T.symm x)))
  rw [hT.inverse g,he,h g]

variable [TopologicalSpace A.Fˣ] [TopologicalSpace (GL ι A.F)] [IsTopologicalGroup (GL ι A.F)]

theorem order_independent (hw : w ≠ 0) (hr : j t = w) (h : D.OrderIndependent d ht) :
    D.OrderIndependent d hw := by
  intro ψ hc W _ _ s hs hq σ
  obtain ⟨V,_,_,r,e,he⟩ := realize j s
  let χ (i : ι) := j.symm.toMonoidHom.comp (ψ i)
  have hc' : ∀ i x, j (χ i x) = ψ i x := fun i x ↦ j.apply_symm_apply _
  have ht' := induce (borel D d ht hw hr hc')
  have hq' := he.inverse.subquotient ht'.inverse hq
  have hχ := smooth_char (χ:=ψ) (ψ:=χ) (j:=j.symm) (fun _ _ ↦ rfl) hc
  have hm := h χ hχ (he.inverse.irreducible hs) hq' σ
  exact he.subquotient (induce (borel D d ht hw hr (χ:=χ ∘ σ) (ψ:=ψ ∘ σ)
    (fun i ↦ hc' (σ i)))) hm

end BUFM.Jacquet.FieldChange

end
end


-- Positive.SteinbergAcrossFields
section



/-! # Transport of the full smooth Steinberg quotient and its twists -/
noncomputable section
namespace BUFM.Jacquet.FieldChange
open Module UnitaryForm
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {E F G H V W : Type u} [Field E] [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module F W]
    {r : G →* Module.End E V} {s : G →* Module.End F W} {j : E ≃+* F}
    {e : V ≃ₛₗ[(j : E →+* F)] W} {P : Submodule E V} {Q : Submodule F W}

open Series Rect Matrix Control.Steinberg
variable [TopologicalSpace G] [IsTopologicalGroup G]

def full (j : E ≃+* F) (C : Subgroup G) : flags C E ≃ₛₗ[(j : E →+* F)] flags C F :=
  translate (τ := 1) (χ := 1) (fun _ ↦ map_one j)

omit [IsTopologicalGroup G] in
theorem forget_image (j : E ≃+* F) (C : Subgroup G) (T : Set G) :
    (forget C T E).map (full j C) = forget C T F := by
  unfold forget
  rw [Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨x,⟨b,hb,ht⟩,rfl⟩
    exact ⟨b,hb,fun g ↦ congrArg j (ht g)⟩
  · rintro ⟨b,hb,ht⟩
    obtain ⟨x,rfl⟩ := (full j C).surjective f
    exact ⟨x,⟨b,hb,fun g ↦ j.injective (ht g)⟩,rfl⟩

def steinberg (j : E ≃+* F) (C : Subgroup G) (T : Set G) :
    special C T E ≃ₛₗ[(j : E →+* F)] special C T F :=
  quotient (full j C) (forget_image j C T)

theorem twist (C : Subgroup G) (T : Set G) {χ : G →* E} {ψ : G →* F}
    (h : ∀ g, j (χ g) = ψ g) :
    Intertwines (steinberg j C T) (Rect.twisted C T χ) (Rect.twisted C T ψ) := by
  intro g x
  obtain ⟨y,rfl⟩ := (forget C T E).mkQ_surjective x
  change (forget C T F).mkQ (full j C (Rect.shift C χ g y)) =
    (forget C T F).mkQ (Rect.shift C ψ g (full j C y))
  refine congrArg _ (Subtype.ext (funext fun t ↦ ?_))
  change j (χ g * y.val (t*g)) = ψ g * j (y.val (t*g))
  rw [map_mul,h]

variable {ι K : Type u} [Fintype ι] [LinearOrder ι] [Field K]
    [TopologicalSpace (GL ι K)] [IsTopologicalGroup (GL ι K)] {O : Subring K}
    {a : GL ι K →* Module.End E V} {b : GL ι K →* Module.End F W}

theorem Intertwines.special (h : Intertwines e a b) (h₀ : IsSteinberg O a) :
    IsSteinberg O b := by
  obtain ⟨χ,hu,d,hd⟩ := h₀
  let ψ : Kˣ →* F := j.toMonoidHom.comp χ
  let C := lower ι K
  let T := steps ι K
  let D := steinberg j C T
  refine ⟨ψ,fun u h₁ h₂ ↦ (congrArg j (hu u h₁ h₂)).trans (map_one j),
    D.symm.trans (d.trans e),?_⟩
  have ht := twist (j:=j) C T (χ := χ.comp GeneralLinearGroup.det)
    (ψ := ψ.comp GeneralLinearGroup.det) (fun _ ↦ rfl)
  intro g x
  change e (d (D.symm (Rect.twisted C T (ψ.comp GeneralLinearGroup.det) g x))) =
    b g (e (d (D.symm x)))
  rw [← h g,← hd]
  exact congrArg (fun y ↦ e (d y)) (ht.inverse g x)

end BUFM.Jacquet.FieldChange

end
end


-- Extended755.E007
section



/-! # Change of complex coordinates for the spherical assertion -/
noncomputable section
namespace BUFM.Jacquet.FieldChange
open Module UnitaryForm
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {E F G H V W : Type u} [Field E] [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module F W]
    {r : G →* Module.End E V} {s : G →* Module.End F W} {j : E ≃+* F}
    {e : V ≃ₛₗ[(j : E →+* F)] W} {P : Submodule E V} {Q : Submodule F W}

open Matrix Control Control.Panel
variable {A : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}
    {D : Frame A ι n} {d : A.Valuation} {t : E} {w : F} {ht : t ≠ 0} {hw : w ≠ 0}
    {χ : ι → A.Fˣ →* E} {ψ : ι → A.Fˣ →* F}
    {a : GL ι A.F →* Module.End E V} {b : GL ι A.F →* Module.End F W}

variable {X Y : Type u} [AddCommGroup X] [Module E X] [AddCommGroup Y] [Module F Y]
    {R : GL ι A.F →* Module.End E X} {S : GL ι A.F →* Module.End F Y}
    {f : X ≃ₛₗ[(j : E →+* F)] Y}

variable [TopologicalSpace A.Fˣ] [TopologicalSpace (GL ι A.F)] [IsTopologicalGroup (GL ι A.F)]

def sphericalOrder (D : Frame A ι n) (d : A.Valuation) (hw : w ≠ 0) : Prop :=
  ∀ (χ : ι → A.Fˣ →* F), (∀ i, IsOpen ((χ i).ker : Set A.Fˣ)) →
    ∀ {V : Type u} [AddCommGroup V] [Module F V] {a : GL ι A.F →* Module.End F V},
    Frame.IrreducibleSmooth (P:=A) a →
    Frame.SubquotientOf a (Series.action (D.borelCharacter d hw χ)) →
    FixSpace (a.comp (A.hyp ι).subtype) ≠ ⊥ →
    (∀ i x, d.order x = 0 → χ i x = 1) →
    ∀ σ : Equiv.Perm ι, Frame.SubquotientOf a (Series.action (D.borelCharacter d hw (χ ∘ σ)))

end BUFM.Jacquet.FieldChange

end

noncomputable section
namespace BUFM.Jacquet.FieldChange
open Module UnitaryForm
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] RingHomInvPair.of_ringEquiv
variable {E F G H V W : Type u} [Field E] [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module F W]
    {r : G →* Module.End E V} {s : G →* Module.End F W} {j : E ≃+* F}
    {e : V ≃ₛₗ[(j : E →+* F)] W} {P : Submodule E V} {Q : Submodule F W}

open Matrix Control Control.Panel
variable {A : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}
    {D : Frame A ι n} {d : A.Valuation} {t : E} {w : F} {ht : t ≠ 0} {hw : w ≠ 0}
    {χ : ι → A.Fˣ →* E} {ψ : ι → A.Fˣ →* F}
    {a : GL ι A.F →* Module.End E V} {b : GL ι A.F →* Module.End F W}

variable {X Y : Type u} [AddCommGroup X] [Module E X] [AddCommGroup Y] [Module F Y]
    {R : GL ι A.F →* Module.End E X} {S : GL ι A.F →* Module.End F Y}
    {f : X ≃ₛₗ[(j : E →+* F)] Y}

variable [TopologicalSpace A.Fˣ] [TopologicalSpace (GL ι A.F)] [IsTopologicalGroup (GL ι A.F)]

theorem spherical_order_change (hw : w ≠ 0) (hr : j t = w) (h : sphericalOrder D d ht) :
    sphericalOrder D d hw := by
  intro ψ hc W _ _ s hs hq hf hu σ
  obtain ⟨V,_,_,r,e,he⟩ := realize j s
  let χ (i : ι) := j.symm.toMonoidHom.comp (ψ i)
  have hc' : ∀ i x, j (χ i x) = ψ i x := fun i x ↦ j.apply_symm_apply _
  have ht' := induce (borel D d ht hw hr hc')
  have hq' := he.inverse.subquotient ht'.inverse hq
  have hχ := smooth_char (χ:=ψ) (ψ:=χ) (j:=j.symm) (fun _ _ ↦ rfl) hc
  have hχu (i : ι) (x : A.Fˣ) (hx : d.order x = 0) : χ i x = 1 := by
    apply j.injective
    rw [hc',hu _ _ hx,map_one]
  have hm := h χ hχ (he.inverse.irreducible hs) hq' ((he.inverse.comp (A.hyp ι).subtype).fixed hf) hχu σ
  exact he.subquotient (induce (borel D d ht hw hr (χ:=χ ∘ σ) (ψ:=ψ ∘ σ)
    (fun i ↦ hc' (σ i)))) hm

end BUFM.Jacquet.FieldChange

end
end
