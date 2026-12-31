import CoreBatch00350
import CoreBatch00402
import CoreBatch00178
import CoreBatch00229
import CoreBatch00241
import CoreBatch00248
import CoreBatch00109
import CoreBatch00414
import CoreBatch00255
import CoreBatch00259


-- Positive.TheValueAtAnActualRealConjugation
section


/-! # Specialization to a lift of real conjugation -/
noncomputable section
namespace BUFM.CompactSupport.AtReal
open Primes Primes.NormSymbol Segment
universe u
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 290000
open scoped Classical

variable {G M : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {A : Action G M} {c : G}
variable {K : Type u} [Field K] {l : G →* GK K}

variable [CharZero K] {σ : K →+* ℂ} {g : GK K} (h : RealLift σ g)

omit [CharZero K] in
theorem discrete_real : DiscreteTopology h.subgroup := by
  haveI : T2Space (GK K) := inferInstanceAs (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  infer_instance

def brauer : Invariant h.subgroup.subtype :=
  letI := discrete_real h
  traceAtTwo (real_generator h) h.subgroup.subtype

theorem brauer_injective : Function.Injective (brauer h) := by
  letI := discrete_real h
  exact traceAtTwo_injective (real_generator h)

theorem brauer_unique (f : Invariant h.subgroup.subtype) (hf : Function.Injective f) :
    f = brauer h := by
  letI := discrete_real h
  exact traceAtTwo_unique (real_generator h) f hf

end BUFM.CompactSupport.AtReal

end
end


-- Positive.IntertwiningCompactQuotients
section


/-! # Change of adelic group on compact quotients and free open subgroups -/
noncomputable section
namespace BUFM.Control.Adeles.CompactPoints
open Jacquet Jacquet.UnitaryForm Jacquet.FieldChange
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
attribute [local instance] RingHomInvPair.of_ringEquiv

variable {A B F G : Type u} [Field F] [Group G]
    {P : CompactPoints A} {Q : CompactPoints B}

structure Match (P : CompactPoints A) (Q : CompactPoints B) where
  e : P.H ≃ₜ* Q.H
  pts : A ≃ B
  action : ∀ g a, pts (P.translate g a) = Q.translate (e g) (pts a)

namespace Match
variable (m : Match P Q)

def ofSubgroup (e : P.H ≃ₜ* Q.H) (h : ∀ x, e x ∈ Q.Γ ↔ x ∈ P.Γ) : Match P Q := by
  let d : (P.H ⧸ P.Γ) ≃ (Q.H ⧸ Q.Γ) := Quotient.congr e.toMulEquiv.toEquiv
    (fun x y ↦ by
      rw [QuotientGroup.leftRel_apply,QuotientGroup.leftRel_apply]
      simpa using (h (x⁻¹ * y)).symm)
  have hd (g : P.H) (a : P.H ⧸ P.Γ) : d (g • a) = e g • d a := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
    exact congrArg (QuotientGroup.mk (s:=Q.Γ)) (map_mul e g x)
  refine ⟨e,P.point.symm.trans (d.trans Q.point),fun g a ↦ ?_⟩
  simp only [Equiv.trans_apply, translate, Equiv.symm_apply_apply, hd]

def reverse : Match Q P where
  e := m.e.symm
  pts := m.pts.symm
  action g a := by
    apply m.pts.injective
    rw [m.action,m.pts.apply_symm_apply,m.pts.apply_symm_apply,m.e.apply_symm_apply]

def push (U : P.FreeOpen) : Q.FreeOpen where
  sub := U.sub.map m.e.toMonoidHom
  opn := m.e.toHomeomorph.isOpenMap _ U.opn
  compact := U.compact.image m.e.continuous
  free := by
    rintro _ ⟨g,hg,rfl⟩ b hb
    obtain ⟨a,rfl⟩ := m.pts.surjective b
    exact (congrArg m.e (U.free g hg a (m.pts.injective
      ((m.action g a).trans hb)))).trans (map_one m.e)

end Match
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.AutomorphicSubspacesUnderIsomorphism
section


/-! # Equivalence of irreducible smooth subspaces of the regular representations -/
noncomputable section
namespace BUFM.Control.Adeles.CompactPoints
open Jacquet Jacquet.UnitaryForm Jacquet.FieldChange
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
attribute [local instance] RingHomInvPair.of_ringEquiv

variable {A B F G : Type u} [Field F] [Group G]
    {P : CompactPoints A} {Q : CompactPoints B}

namespace Match
variable (m : Match P Q) {Y : Submodule F (A → F)} {Z : Submodule F (B → F)}

def move (F : Type u) [Field F] : (A → F) ≃ₛₗ[((RingEquiv.refl F) : F →+* F)] (B → F) where
  toFun f := f ∘ m.pts.symm
  invFun f := f ∘ m.pts
  left_inv f := funext fun a ↦ congrArg f (m.pts.symm_apply_apply a)
  right_inv f := funext fun b ↦ congrArg f (m.pts.apply_symm_apply b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem regular_equiv (F : Type u) [Field F] :
    Intertwines (m.move F) (P.regularAction F) ((Q.regularAction F).comp m.e.toMonoidHom) := by
  intro g x
  funext b
  change x (P.translate g⁻¹ (m.pts.symm b)) = x (m.pts.symm (Q.translate (m.e g)⁻¹ b))
  apply congrArg x
  apply m.pts.injective
  rw [m.action,map_inv,m.pts.apply_symm_apply,m.pts.apply_symm_apply]

theorem on_space (a : P.AutomorphicPart Y) (h : ∀ x, x ∈ Y ↔ m.move F x ∈ Z) :
    Q.AutomorphicPart Z := by
  have t := (m.regular_equiv F).simple a.simple h
  refine ⟨⟨t.1,?_,?_⟩,?_⟩
  · intro g
    obtain ⟨x,rfl⟩ := m.e.surjective g
    exact t.2.1 x
  · exact fun E hE hE' ↦ t.2.2 E hE (fun g ↦ hE' (m.e g))
  · intro y hy
    obtain ⟨x,rfl⟩ := (m.move F).surjective y
    obtain ⟨D,hD⟩ := a.smooth x ((h x).mpr hy)
    refine ⟨m.push D,?_⟩
    rintro _ ⟨g,hg,rfl⟩ b
    obtain ⟨i,rfl⟩ := m.pts.surjective b
    change x (m.pts.symm (Q.translate (m.e g) (m.pts i))) = x (m.pts.symm (m.pts i))
    rw [← m.action,m.pts.symm_apply_apply,m.pts.symm_apply_apply,hD g hg i]

theorem on_factor (a : P.AutomorphicPart Y) (b : Q.AutomorphicPart Z)
    (h : ∀ x, x ∈ Y ↔ m.move F x ∈ Z) {i : G →* P.H} {k : G →* Q.H}
    (he : ∀ g, m.e (i g) = k g) :
    Intertwines (restrict (m.move F) h) (a.atPlace i) (b.atPlace k) := by
  intro g x
  apply Subtype.ext
  change m.move F (P.regularAction F (i g) x.val) =
    Q.regularAction F (k g) (m.move F x.val)
  rw [← he g]
  exact m.regular_equiv F (i g) x.val

theorem back (h : ∀ x, x ∈ Y ↔ m.move F x ∈ Z) :
    ∀ y, y ∈ Z ↔ m.reverse.move F y ∈ Y := by
  intro y
  rw [h]
  have eq : m.move F (m.reverse.move F y) = y :=
    funext fun t ↦ congrArg y (m.pts.apply_symm_apply t)
  rw [eq]

end Match
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.SphericalVectorsUnderIsomorphism
section


/-! # Fixed vectors for corresponding local compact groups -/
noncomputable section
namespace BUFM.Control.Adeles.CompactPoints
open Jacquet Jacquet.UnitaryForm Jacquet.FieldChange
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
attribute [local instance] RingHomInvPair.of_ringEquiv

variable {A B F G : Type u} [Field F] [Group G]
    {P : CompactPoints A} {Q : CompactPoints B}

namespace Match
variable (m : Match P Q) {Y : Submodule F (A → F)} {Z : Submodule F (B → F)}

theorem fixed_iff {R : Type u} [Group R] (a : P.AutomorphicPart Y) (b : Q.AutomorphicPart Z)
    (h : ∀ x, x ∈ Y ↔ m.move F x ∈ Z) {i : G →* P.H} {k : R →* Q.H}
    (d : G ≃* R) (he : ∀ g, m.e (i g) = k (d g)) :
    FixSpace (a.atPlace i) ≠ ⊥ ↔ FixSpace (b.atPlace k) ≠ ⊥ := by
  have t := m.on_factor a b h (i:=i) (k:=k.comp d.toMonoidHom) he
  have hf : FixSpace (b.atPlace (k.comp d.toMonoidHom)) = FixSpace (b.atPlace k) := by
    ext x
    constructor
    · intro h₀ r
      obtain ⟨g,rfl⟩ := d.surjective r
      exact h₀ g
    · exact fun h₀ g ↦ h₀ (d g)
  rw [← hf]
  exact ⟨t.fixed,t.inverse.fixed⟩

end Match
end BUFM.Control.Adeles.CompactPoints

end
end


-- Positive.TheSimpleReflectionAtTrivialDiamondLevel
section


/-! # The simple reflection with trivial diagonal quotient -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

open RootBlock
variable {p j : ℕ} [Fact p.Prime]
    {R k D₀ : Type u} [CommRing R] [Field k] [Fintype k] [Group D₀]
    {δ : kˣ →* D₀} {pair : D₀ → D₀ → D} {S : Common χ s (Option kˣ)}

namespace SimpleCoordinates
variable (H : SimpleCoordinates R S δ pair)

include H in
omit [Fact p.Prime] [Fintype k] in
theorem relation_at_zero [Subsingleton D₀] :
    S.Reflection (fun y ↦ pair (δ y)⁻¹ (δ y)) := by
  refine ⟨?_,H.base,fun y ↦ ⟨_,_,H.trivial _,fun i ↦ H.upper_commute i _,H.element y,?_⟩⟩
  · simpa only [map_mul,H.swap_eq,map_one] using congrArg H.incl (RootBlock.square (R := R))
  rw [map_mul,H.trivial,mul_one,H.switch,H.read]
  congr 1 <;> exact Subsingleton.elim _ _

end SimpleCoordinates
end BUFM.Control

end
end


-- Positive.TheQuadraticIdentityWithTrivialDiagonalQuotient
section



/-! # The quadratic identity at the full Iwahori subgroup -/
noncomputable section
namespace BUFM.Control
open Module LinearMap MulAction
universe u v w
set_option maxHeartbeats 1200000

variable {G D I J K : Type u} [Group G] [CommGroup D] [Fintype I] [Fintype J] [Fintype K]
    {U : Subgroup G} {χ : U →* D} {s t : G}
    {Y M O : Type u} [MulAction G M] [MulAction D Y] [CommRing O]
    {π : M → Y} {A B C : Module.End O (Y → O)}

open Iwahori Diagonal
variable {W : Type u} [Group W] {L : Length W} {p j : ℕ}
    {w : W →* G} {t₀ : W → Module.End O (Y → O)}

theorem RootData.trivial_diagonal {R : Type u} [Ring R]
    (inc : R →+* Module.End O (Y → O)) (x : R)
    (hp : Function.Surjective π) (hc : Function.Surjective χ)
    (ha : ∀ e : U, ∀ m, π (e.val⁻¹ • m) = χ e • π m)
    (b : D → R) (hb : ∀ d, inc (b d) = shift d)
    (h : RootData p 0 χ π s (inc x)) :
    Quadratic.{u,u,u} p 0 inc x := by
  cases h with
  | @coord R₀ k D₀ _ _ _ _ _ _ δ pair S H hd hq onto h' =>
    haveI : Subsingleton D₀ := (Nat.card_eq_one_iff_unique.mp (by simpa using hd)).1
    refine ⟨kˣ,D₀,inferInstance,inferInstance,inferInstance,inferInstance,δ,Nat.card k,
      fun t ↦ b (pair t⁻¹ t),onto,Nat.card_units k,hd,hq,Nat.card_pos,?_⟩
    simp only [hb]
    have hf : Fintype.card (Option kˣ) = Nat.card k := by
      rw [Fintype.card_option,← Nat.card_eq_fintype_card,Nat.card_units]
      exact Nat.sub_add_cancel (Nat.card_pos (α := k))
    rw [← hf]
    exact Common.quadratic hp hc ha h' H.relation_at_zero

end BUFM.Control

end
end


-- Positive.InjectivityOfMonomialOperatorsOnIwahoriInvariants
section



/-! # Every monomial Hecke operator is injective at full Iwahori level -/
noncomputable section
namespace BUFM.Control
open Matrix Module Iwahori Diagonal
universe u v w
set_option maxHeartbeats 1200000

variable {F V Y W G D I : Type u} [Field F] [AddCommGroup V] [Module F V]
    [Group W] [Group G] [CommGroup D] {N : Subgroup G} {χ : N →* D}
    {L : Length W} {T : W → Module.End F V} {p j : ℕ}

theorem IwahoriAction.injective_at_zero [CharZero F] [MulAction D Y]
    {M : Type u} [MulAction G M] {π : M → Y} {m : W →* G}
    {a : W → Module.End F (Y → F)} (A : IwahoriAction χ π m L a)
    (h : ∀ z ∈ L.simple, RootData p 0 χ π (m z) (a z)) (w : W) :
    Function.Injective (a w) := by
  apply regular_braid A.braid _ w
  intro z hz
  exact regular_left (a z) (RootData.trivial_diagonal (p:=p) (O:=F)
    (RingHom.id (Module.End F (Y → F))) (a z) A.onto A.quotient A.action
    (fun d ↦ shift d) (fun _ ↦ rfl) (h z hz))


end BUFM.Control

end
end


-- Positive.IwahoriDoubleCosetsOnAnArbitraryRepresentation
section



/-! # Specialization to double cosets on the fixed vectors of any representation -/
noncomputable section
namespace BUFM.Control
open Module Iwahori Diagonal Adeles
universe u v w
set_option maxHeartbeats 1200000

variable {F V Y W G D I : Type u} [Field F] [AddCommGroup V] [Module F V]
    [Group W] [Group G] [CommGroup D] {N : Subgroup G} {χ : N →* D}
    {L : Length W} {T : W → Module.End F V} {p j : ℕ}

open Iwahori.Alcove Common Jacquet
variable {J ι : Type u} [Fintype J] [DecidableEq J] [Fintype ι] [LinearOrder ι]
    {D₀ : N →* GroupOf (J × ι) (p^(2*0))} {m : (J → Element ι) →* G}
    {P : Parameters J F p 0} {r : G →* Module.End F V} {v : V}
    [CharZero F] {X : J → Element ι}

theorem Panel.Atlas.regular_at_zero [Fintype I] (A : Atlas P D₀ m)
    (R : OrdinaryReps (kernelGroup D₀) (m X) I)
    (h : FixedKernel D₀ r v) (hv : positiveSum r R v = 0) : v = 0 := by
  let Q := cosets G D₀.ker
  have hk : Kernel Q D₀ := Kernel.of_by (cosets_by G D₀.ker)
  obtain ⟨d,hd⟩ := inverse_action hk A.onto
  have hi := (A.action hk hd).injective_at_zero (A.coordinates hk hd).roots X
  exact kernel_test hk ((A.action hk hd).reps X) hi R h hv

end BUFM.Control

end
end


-- Positive.InjectiveUpperTranslationsAtFullIwahoriLevel
section



/-! # Injectivity of every elementary translation on Iwahori invariants -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 2400000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p 0} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

variable [Fintype J] [Fact p.Prime] {F W B : Type u}
    [Field F] [CharZero F] [AddCommGroup W] [Module F W] [AddCommGroup B] [Module F B]
    {r : localGL L ι k →* Module.End F W} {b : B →ₗ[F] W}

namespace Levels


theorem translation_at_zero (S : Levels P L ι)
    (small : TriangularLevel (L k).O N N) (large : FullUpper H)
    (h : Shape e (L k).π s) (hl : 0 < l) (hu : l ≤ n)
    (R : OrdinaryReps N (s l) I) {v : W}
    (hf : S.FixedAt k r v) (hz : positiveSum r R v = 0) : v = 0 := by
  obtain ⟨C,hC⟩ := S.repsAt small large h hl hu R
  apply (S.over F).atlas.regular_at_zero C hf
  simpa only [positiveSum,LinearMap.sum_apply,hC,MonoidHom.comp_apply,project_enter] using hz

end Levels
end BUFM.Control.Panel

end
end


-- Positive.TheRegularTranslationPreservesNonzeroIwahoriVectors
section





/-! # A regular dominant translation preserves nonzero Iwahori invariants -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 2400000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p 0} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

variable [Fintype J] [Fact p.Prime] {F W B : Type u}
    [Field F] [CharZero F] [AddCommGroup W] [Module F W] [AddCommGroup B] [Module F B]
    {r : localGL L ι k →* Module.End F W} {b : B →ₗ[F] W}

namespace Levels


open Retained

theorem regular_translation (S : Levels P L ι) (D : Frame (L k) ι n) :
    Stable D.N r (fun x ↦ x ≠ 0 ∧ S.FixedAt k r x) (regularElement D.t n) := by
  apply Stable.of_prefixes
  intro l hl hu
  obtain ⟨R,_⟩ := (D.lists l).pos hl
  refine ⟨(D.shape.contracts_index (L k).residueDigits D.small (L k).integral
    (L k).nonzero hl hu R).1,_,inferInstance,R,?_⟩
  rintro x ⟨hx,hf⟩
  refine ⟨fun h ↦ hx (S.translation_at_zero D.small D.large D.shape hl hu R hf h),?_⟩
  obtain ⟨C,hC⟩ := S.repsAt D.small D.large D.shape hl hu R
  have ha := Retained.stays_fixed C hf
  simpa only [positiveSum,LinearMap.sum_apply,hC,MonoidHom.comp_apply,project_enter] using ha

end Levels
end BUFM.Control.Panel

end
end


-- Positive.TheUpperJacquetProjectionOnAllIwahoriInvariants
section


/-! # The upper Jacquet projection does not kill a nonzero fixed vector -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 2400000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p 0} {L : J → Place.{u}}


open Finset Jacquet Common Rectangle
variable {n l : ℕ} {e : ι ≃o Fin n} {k : J}

variable {S : Levels P L ι} [DecidableEq J]

variable {N H : Subgroup (localGL L ι k)} {s : ℕ → localGL L ι k}
    {I : Type u} [Fintype I]

variable [Fintype J] [Fact p.Prime] {F W B : Type u}
    [Field F] [CharZero F] [AddCommGroup W] [Module F W] [AddCommGroup B] [Module F B]
    {r : localGL L ι k →* Module.End F W} {b : B →ₗ[F] W}

namespace Levels


theorem not_in_kernel (S : Levels P L ι) (D : Frame (L k) ι n)
    (hr : Smooth (r.comp D.N.subtype)) {x : W} (hx : x ≠ 0) (hf : S.FixedAt k r x) :
    x ∉ coinvKer r D.H := by
  have he := D.shape.exhausts D.small (H:=D.H) (fun a ↦ (D.large a).mp)
    (L k).integral (L k).nonzero D.clear
  exact (S.regular_translation (r:=r) D).survives he hr
    (fun _ hu ↦ ⟨hu.1,fixed_upper hu.2 D.small⟩) ⟨hx,hf⟩

end Levels
end BUFM.Control.Panel

end
end


-- Positive.OnePlaceWithFullIwahoriLevel
section



/-! # One local field with the full Iwahori subgroup -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Module Iwahori Iwahori.Alcove Diagonal Patch Jacquet
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 270000
variable {ι F W : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CharZero F]
    [AddCommGroup W] [Module F W] {A : Place.{u}} {n : ℕ}
    {r : GL ι A.F →* Module.End F W}

namespace FullLevel

def params (A : Place.{u}) : Parameters (ULift.{u} Unit) (ULift.{u} ℤ) 2 0 where
  q := fun _ ↦ Fintype.card A.K
  pos := fun _ ↦ Fintype.card_pos
  deep := fun _ ↦ by simp
  twist := fun _ ↦ 1

def level (A : Place.{u}) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    Levels (params A) (fun _ ↦ A) ι where
  card := fun _ ↦ rfl
  δ := fun _ ↦ 1
  onto := by
    intro _ z
    haveI : Subsingleton (Component 2 0) := (Nat.card_eq_one_iff_unique.mp (by
      simp [Component,Nat.card_eq_fintype_card,ZMod.card])).1
    exact ⟨1,Subsingleton.elim _ _⟩
  U := iw (fun _ ↦ A) ι
  membership := iw_entry
  χ := 1
  read := fun _ _ _ _ _ ↦ rfl

end FullLevel
end BUFM.Control.Panel

end
end


-- Positive.RestrictionOfSmoothnessToIntegralUnipotents
section




/-! # Restriction from the maximal compact subgroup to integral upper unipotents -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Module Iwahori Iwahori.Alcove Diagonal Patch Jacquet
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 270000
variable {ι F W : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CharZero F]
    [AddCommGroup W] [Module F W] {A : Place.{u}} {n : ℕ}
    {r : GL ι A.F →* Module.End F W}

namespace FullLevel

omit [CharZero F] in
theorem upper_integral (D : Frame A ι n) : D.N ≤ A.hyp ι := by
  intro g hg
  let t : ULift.{u} Unit := ⟨()⟩
  obtain ⟨a,_,he⟩ := enter_upper (k:=t) (level A ι) D.small ⟨g,hg⟩
  have ho := (level A ι).entries a t
  change A.ordinary (project (fun _ ↦ A) ι t ((level A ι).U.subtype a)) at ho
  rw [he,project_enter] at ho
  exact Place.include_ordinary ho

omit [CharZero F] in
theorem smooth_upper [TopologicalSpace (GL ι A.F)] [IsTopologicalGroup (GL ι A.F)]
    (D : Frame A ι n) (hc : IsCompact (A.hyp ι : Set (GL ι A.F)))
    (h : Frame.IrreducibleSmooth (P:=A) r) :
    Smooth (r.comp D.N.subtype) := by
  intro x
  obtain ⟨S,hS,hx⟩ := h.on_compact _ hc x
  let f := Subgroup.inclusion (upper_integral D)
  refine ⟨S.comap f,⟨?_⟩,fun a ha ↦ hx (f a) ha⟩
  rw [Subgroup.index_comap]
  exact fun he ↦ hS.1 (Subgroup.index_eq_zero_of_relindex_eq_zero he)

end FullLevel
end BUFM.Control.Panel

end
end


-- Positive.IwahoriInvariantsGiveNonzeroUpperCoinvariants
section


/-! # Nonzero upper coinvariants for an Iwahori-spherical representation -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Module Iwahori Iwahori.Alcove Diagonal Patch Jacquet
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 270000
variable {ι F W : Type u} [Fintype ι] [LinearOrder ι] [Field F] [CharZero F]
    [AddCommGroup W] [Module F W] {A : Place.{u}} {n : ℕ}
    {r : GL ι A.F →* Module.End F W}

namespace FullLevel

def HasVector (r : GL ι A.F →* Module.End F W) :=
  ∃ x, x ≠ 0 ∧ ∀ g, A.ordinary g → r g x = x

theorem coinvariants [TopologicalSpace (GL ι A.F)] [IsTopologicalGroup (GL ι A.F)]
    (D : Frame A ι n) (hc : IsCompact (A.hyp ι : Set (GL ι A.F)))
    (h : Frame.IrreducibleSmooth (P:=A) r) (hf : HasVector (A:=A) r) :
    Nontrivial (D.quotient r) := by
  obtain ⟨v,hv,hf⟩ := hf
  let t : ULift.{u} Unit := ⟨()⟩
  have hh : (level A ι).FixedAt t r v := by
    intro a _
    exact hf _ ((level A ι).entries a t)
  have hm := (level A ι).not_in_kernel (k:=t) D (smooth_upper D hc h) hv hh
  exact ⟨Torus.image r D.H v,0,fun he ↦ hm ((Submodule.Quotient.mk_eq_zero _).mp he)⟩

end FullLevel
end BUFM.Control.Panel

end
end


-- Positive.TheDiagonalUnitsInTheFullIwahori
section



/-! # The diagonal units inside the Iwahori subgroup -/
noncomputable section
namespace BUFM.Control.Panel.Frame
open Matrix Module Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {P : Place.{u}} {ι F V : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n : ℕ} [AddCommGroup V] [Module F V]
    (D : Frame P ι n) (r : (Matrix ι ι P.F)ˣ →* Module.End F V)

namespace Spherical
variable (d : P.Valuation)

def units (P : Place.{u}) (ι : Type u) :=
  (MonoidHom.mk' (fun u : ι → P.Oˣ ↦ (fun i ↦ P.unitEmbed (u i)) : (ι → P.Oˣ) → (ι → P.Fˣ))
    (by intro x y;funext i;exact map_mul P.unitEmbed (x i) (y i))).range

theorem units_ordinary {t : ι → P.Fˣ} (ht : t ∈ units P ι) :
    P.ordinary (P.fullTorus ι t) := by
  obtain ⟨u,rfl⟩ := ht
  constructor
  · intro i
    rw [Place.torus_matrix,diagonal_apply_eq]
    exact ⟨u i,rfl⟩
  intro i j
  rw [Place.torus_matrix]
  by_cases he : i = j
  · subst j
    rw [diagonal_apply_eq]
    refine ⟨(u i).val,?_⟩
    rw [Iwahori.Alcove.depth,if_neg (lt_irrefl i),zpow_zero,one_mul]
    rfl
  rw [diagonal_apply_ne _ he]
  exact P.layer_zero _

omit [Fintype ι] in
theorem single_unit {x : P.Fˣ} (hx : d.order x = 0) (i : ι) :
    Pi.mulSingle i x ∈ units P ι := by
  obtain ⟨u,rfl⟩ := d.preimage hx
  refine ⟨Pi.mulSingle i u,?_⟩
  funext j
  change P.unitEmbed (Pi.mulSingle (f:=fun _ : ι ↦ P.Oˣ) i u j) = _
  by_cases he : j = i
  · subst j
    simp
  simp only [Pi.mulSingle_eq_of_ne he,map_one]

end Spherical
end BUFM.Control.Panel.Frame

end
end


-- Positive.SmoothnessOnTheUnitTorusAfterTakingCoinvariants
section


/-! # Smoothness under the diagonal units on the upper Jacquet module -/
noncomputable section
namespace BUFM.Control.Panel.Frame
open Matrix Module Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {P : Place.{u}} {ι F V : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n : ℕ} [AddCommGroup V] [Module F V]
    (D : Frame P ι n) (r : (Matrix ι ι P.F)ˣ →* Module.End F V)

namespace Spherical
variable (d : P.Valuation)
variable [TopologicalSpace (Matrix ι ι P.F)ˣ] [IsTopologicalGroup (Matrix ι ι P.F)ˣ]
    {r} (h : IrreducibleSmooth (P:=P) r)


def diagToCompact (P : Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι] :
    units P ι →* P.hyp ι :=
  ((P.fullTorus ι).comp (units P ι).subtype).codRestrict _
    (fun t ↦ Place.include_ordinary (units_ordinary t.property))

include h in
theorem smooth_units (hc : IsCompact (P.hyp ι : Set (GL ι P.F))) :
    Smooth ((D.torusAction r).comp (units P ι).subtype) := by
  intro x
  obtain ⟨v,rfl⟩ := (coinvKer r D.H).mkQ_surjective x
  obtain ⟨S,hS,hv⟩ := h.on_compact _ hc v
  refine ⟨S.comap (diagToCompact P ι),⟨?_⟩,?_⟩
  · rw [Subgroup.index_comap]
    exact fun he ↦ hS.1 (Subgroup.index_eq_zero_of_relindex_eq_zero he)
  intro t ht
  exact congrArg (Torus.image r D.H) (hv (diagToCompact P ι t) ht)

end Spherical
end BUFM.Control.Panel.Frame

end
end
