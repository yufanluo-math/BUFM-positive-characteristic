import Thm13Potential
import CoreBatch10687


-- RationalControl
section


/-! Arithmetic covers and flag quotients under a global bound on p-primary torsion. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 370000
set_option maxRecDepth 8500
noncomputable section
namespace BUFM.Control
open Adeles Matrix MulAction IsLocalRing
universe u v w
/-- A bound on the p-primary torsion. No bound on the order of the group is needed. -/
def TorsionBound (p b : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ x : G, (∃ n : ℕ, x^(p^n) = 1) → x^(p^b) = 1

variable {H G : Type u} [Group H] [Group G] {Γ U : Subgroup H} {p b : ℕ}

theorem TorsionBound.restrict (h : TorsionBound p b H) (f : G →* H)
    (hf : Function.Injective f) : TorsionBound p b G := by
  rintro x ⟨n,hn⟩
  apply hf
  rw [map_pow,map_one]
  exact h _ ⟨n, by rw [← map_pow,hn,map_one]⟩

theorem TorsionBound.stab (h : TorsionBound p b Γ) (x : H ⧸ Γ) :
    TorsionBound p b (stabilizer U x) := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  let t : stabilizer U (QuotientGroup.mk (s:=Γ) a) →* H :=
    ((MulAut.conj a⁻¹).toMonoidHom.comp U.subtype).comp (stabilizer _ _).subtype
  have ht : ∀ g, t g ∈ Γ := by
    intro g
    simpa only [t,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,Subgroup.subtype_apply,
      MulAut.conj_apply,inv_inv] using rational_element a g
  apply h.restrict (t.codRestrict Γ ht)
  intro g g' he
  have he' : t g = t g' := congrArg Subtype.val he
  exact Subtype.ext (Subtype.ext ((MulAut.conj a⁻¹).injective he'))

end BUFM.Control
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 370000
set_option maxRecDepth 8500
noncomputable section
namespace BUFM.Control
open Adeles Matrix MulAction IsLocalRing
universe u v w
namespace Deck
variable {p b u₀ : ℕ} [Fact p.Prime] {ι V J D X : Type u} [Fintype ι] [LinearOrder ι]
    [Fintype V] [Fintype J] [CommGroup D] [MulAction D X]
    {O : V → Type u} [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)] [∀ i, CharZero (O i)]
    [∀ i, IsDiscreteValuationRing (O i)] [∀ i, Finite (ResidueField (O i))]
    [∀ i, CharP (ResidueField (O i)) p]
    [∀ i, TopologicalSpace (O i)] [∀ i, IsTopologicalRing (O i)] [∀ i, T2Space (O i)]
    [∀ i, CompactSpace (O i)]
    {K : J → Type u} [∀ j, Field (K j)] [∀ j, Finite (K j)]


variable {d : Deck p u₀ ι D O K} {G : Type u} [Group G] [Finite G]
omit [∀ i, IsTopologicalRing (O i)] [∀ i, T2Space (O i)] [∀ i, CompactSpace (O i)] in
theorem Records.byTorsion {δ : G →* D} (R : Records d b δ) (hf : d.Fine b)
    (he : TorsionBound p u₀ G) (hp : IsPGroup p D) (g : G) : δ g = 1 := by
  refine stable_kill δ hp (fun x hx ↦ ?_) g
  have hu := he x hx
  rw [R.read]
  have ha : (∏ i, ∏ a, d.pad i a (R.atP i x a a)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun a _ ↦ hf i a _
      (close_diagonal (R.upper i) x hu a)
  rw [ha,one_mul]
  refine Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun a _ ↦ ?_
  exact away_kill (d.away j a) (d.quotient j a) (d.depth j) (by rw [← map_pow,hu,map_one])

end Deck
namespace Adeles
variable {H : Type u} [Group H] {Γ U : Subgroup H}

open Matrix
variable {p b u₀ : ℕ} {ι V J D X Y : Type u} [Fintype ι] [LinearOrder ι]
    [Fintype V] [Fintype J] [CommGroup D] [MulAction D Y]
    {O : V → Type u} [∀ i, CommRing (O i)] [∀ i, TopologicalSpace (O i)]
    {K : J → Type u} [∀ j, Field (K j)]
    {d : Deck p u₀ ι D O K} {χ : U →* D} {Q : Level (H ⧸ Γ) Y}

variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [DiscreteTopology Γ]

variable [Fact p.Prime] [∀ i, IsDomain (O i)] [∀ i, CharZero (O i)]
    [∀ i, IsDiscreteValuationRing (O i)] [∀ i, Finite (ResidueField (O i))]
    [∀ i, CharP (ResidueField (O i)) p] [∀ j, Finite (K j)]

variable {Δ : Type u} [CommGroup Δ] [MulAction Δ X] [MulAction Δ Y] {P : Level (H ⧸ Γ) X}

theorem Coordinates.byTorsion (C : Coordinates Γ χ d b) (hu : IsCompact (U : Set H))
    (hs : Function.Surjective χ) (k : Kernel Q χ) (e : Realizes Q χ)
    (h : P.By U) (hp : Parallel P Q U Δ)
    (hf : d.Fine b) (he : TorsionBound p u₀ Γ) (hg : IsPGroup p D) :
    ∃ R : Cover Δ D X Y, P.Compatible Q R.π :=
  by
  refine Kernel.cover h k e hs ?_ hp
  let B := C.deck hu hs k e
  intro x z z' heq
  change z • x = z' • x at heq
  apply inv_mul_eq_one.mp
  have hz : (z⁻¹ * z') • x = x := by rw [MulAction.mul_smul, ← heq, inv_smul_smul]
  generalize z⁻¹ * z' = i at hz ⊢
  obtain ⟨a,rfl⟩ := B.points x
  obtain ⟨r,rfl⟩ := B.onto i
  obtain ⟨w,hw,hfix⟩ := B.kernel a (r • a) (by rw [B.action,hz])
  have ha : w⁻¹*r ∈ MulAction.stabilizer U a :=
    mem_stabilizer_iff.mpr (by rw [MulAction.mul_smul,← hfix,inv_smul_smul])
  haveI := B.fin a
  have he' := (B.entries a).byTorsion hf (he.stab a) hg ⟨_,ha⟩
  change B.χ (w⁻¹*r) = 1 at he'
  rwa [map_mul,map_inv,hw,inv_one,one_mul] at he'
end Adeles

end BUFM.Control
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 370000
set_option maxRecDepth 8500
noncomputable section
namespace BUFM.Control
open Adeles Matrix MulAction IsLocalRing
universe u v w
section
variable {Δ H A X Y Z W O : Type u} [CommGroup Δ] [Group H] [MulAction H A] [MulAction H Z]
  [MulAction Δ X] [MulAction Δ Y] [Fintype Z] [DecidableEq W] [CommRing O]
  {rel : Z → Z → W}
namespace FlagQuotient
variable (Q : FlagQuotient Δ H A X Y Z)

def BoundedFlags (p : ℕ) [Fact p.Prime] (Q : FlagQuotient Δ H A X Y Z) : Prop :=
  Q.fibres.FixedFlags p

omit [Fintype Z] in
theorem BoundedFlags.fixed_flags {p : ℕ} [Fact p.Prime] (h : Q.BoundedFlags p) : Q.fibres.FixedFlags p := h

end FlagQuotient
end



namespace Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch

set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Positions Positions.Variety

variable {δ : ∀ k, (L k).Kˣ →* Component p j}

open MulAction IsLocalRing Adeles
variable [Fact p.Prime] {M Y X W Δ : Type u} [MulAction (ProductGroup L ι) M]
    [CommGroup Δ] [MulAction Δ Y] [MulAction Δ X] [MulAction Δ W]
    [MulAction (GroupOf (J × ι) (p^(2*j))) Y]

inductive BoundedAt (p j : ℕ) [Fact p.Prime] (L : J → Place.{u}) (ι M : Type u)
    [LinearOrder ι] [Fintype ι] [MulAction (ProductGroup L ι) M] : Prop
  | atPrime {R : Type u} [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] [CharP (ResidueField R) p] {b : ℕ}
    (boundDepth : 2 + Fintype.card ι ≤ b)
    {e : ℕ} (size : ∀ k, p^(2*j+e) ∣ Nat.card (L k).K - 1)
    (projection : ∀ z : M, Finite (stabilizer (hyperspecial L ι) z) ∧
      TorsionBound p e (stabilizer (hyperspecial L ι) z) ∧
      ∃ s : stabilizer (hyperspecial L ι) z →* Matrix ι ι R,
        Function.Injective s ∧ ∀ g, (reduce p b s g).BlockTriangular id)

theorem BoundedAt.atDepth (h : BoundedAt p j L ι M)
    (Q : FlagQuotient Δ (hyperspecial L ι) M W X (Flags L ι)) : Q.BoundedFlags p := by
  cases h with
  | @atPrime R _ _ _ _ _ _ b hb e hq hp =>
    intro x
    obtain ⟨ht,htor,s,hi,hu⟩ := hp (Q.lift x)
    let G := stabilizer (hyperspecial L ι) (Q.lift x)
    let r := fun k ↦ (residue L ι k).comp G.subtype
    let A : FlagAction r (Flags L ι) := Variety.restrict _
    let H : Sylow p G := Classical.choice inferInstance
    have hk : ∀ k, p^e ∣ Nat.card (L k).K-1 :=
      fun k ↦ (pow_dvd_pow p (Nat.le_add_left _ _)).trans (hq k)
    obtain ⟨z,hz⟩ := A.fixed H (stabilizer_abelian hi hu hb) htor hk
    exact ⟨G,_,ht,_,H,z,hz,fun v w h ↦ (Q.by_stabilizer x v w).mp h⟩
end Panel

end BUFM.Control
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 370000
set_option maxRecDepth 8500
noncomputable section
namespace BUFM.Control
open Adeles Matrix MulAction IsLocalRing
universe u v w
namespace Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch

set_option maxHeartbeats 240000

variable {J ι O : Type u} [Fintype ι] [LinearOrder ι] [CommRing O] {p j : ℕ}
    {P : Parameters J O p j} {L : J → Place.{u}}


open Positions Positions.Variety

variable {δ : ∀ k, (L k).Kˣ →* Component p j}

open MulAction IsLocalRing Adeles
variable [Fact p.Prime] {M Y X W Δ : Type u} [MulAction (ProductGroup L ι) M]
    [CommGroup Δ] [MulAction Δ Y] [MulAction Δ X] [MulAction Δ W]
    [MulAction (GroupOf (J × ι) (p^(2*j))) Y]

theorem BoundedAt.kills (h : BoundedAt p j L ι M)
    (δ : ∀ k, (L k).Kˣ →* Component p j)
    (z : M) (g : iw L ι) (hg : g • z = z) :
    retained δ ι g = 1 := by
  cases h with
  | @atPrime R _ _ _ _ _ _ b hb e₀ hq hp =>
    obtain ⟨hT,htor,s,hi,_⟩ := hp z
    let H := stabilizer (iw L ι) z
    let c : H →* GroupOf (J × ι) (p^(2*j)) := (retained δ ι).comp H.subtype
    haveI : Finite H := Finite.of_injective _ (subStabilizer_inj z)
    have hd : IsPGroup p (GroupOf (J × ι) (p^(2*j))) :=
      fun d ↦ ⟨2*j,Coefficients.pow_group d⟩
    refine stable_kill c hd ?_ ⟨g,mem_stabilizer_iff.mpr hg⟩
    intro v hv
    have e := htor.restrict (subStabilizer z) (subStabilizer_inj z) v hv
    funext t
    obtain ⟨k,i⟩ := t
    let d := (diagonalUnit L k i).comp H.subtype
    exact component_kill (δ k) (hq k) (x:=d v) (by rw [← map_pow,e,map_one])

end Panel

namespace Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch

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
inductive BoundedProjection (T : CompactPoints A) (p j u₀ : ℕ) [Fact p.Prime]
    (L : J → Place.{u}) (ι : Type u) [LinearOrder ι] [Fintype ι]
    [MulAction (ProductGroup L ι) M] (η : A → M) : Prop
  | compact {R : Type u} [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] [CharP (ResidueField R) p] {b : ℕ}
    (boundDepth : 2 + Fintype.card ι ≤ b)
    (size : TorsionBound p u₀ T.Γ)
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

theorem BoundedProjection.arithmetic (h : BoundedProjection T p j u₀ L ι η)
    (depth : ∀ k, p^(3*j+u₀) ∣ Nat.card (L k).K - 1) : BoundedAt p j L ι M := by
  cases h with
  | @compact R _ _ _ _ _ _ b h₀ ht U hu ho aux atQ e hs q V _ v hv s w hw =>
    refine .atPrime (R:=R) (e:=u₀) h₀ (fun k ↦ ?_) ?_
    · exact (pow_dvd_pow p (by omega : 2*j + u₀ ≤ 3*j + u₀)).trans (depth k)
    cases isEmpty_or_nonempty J with
    | inl h =>
      haveI : Subsingleton (hyperspecial L ι) := inferInstance
      intro z
      exact ⟨inferInstance,fun _ _ ↦ Subsingleton.elim _ _,(projects_of_subsingleton z).2⟩
    | inr h =>
      intro z
      have inj := faithful_stabilizer aux atQ (hs h) fun g t ↦ by rw [e,t,Subgroup.coe_one]
      obtain ⟨fin,hproj⟩ := q.project hu inj (faithful_stabilizer v s hv w) hw z
      refine ⟨fin,?_,hproj⟩
      obtain ⟨a,rfl⟩ := (via T (⟨η,ho⟩ : Level A M)).onto z
      let f := (q.equivalence a (inj a)).symm
      exact (ht.stab a).restrict f.toMonoidHom f.injective

end Panel

end BUFM.Control
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 370000
set_option maxRecDepth 8500
noncomputable section
namespace BUFM.Control
open Adeles Matrix MulAction IsLocalRing
universe u v w
namespace Adeles
section
open MulAction IsLocalRing

set_option maxHeartbeats 440000


variable {A X Y Z : Type u}

variable {T : CompactPoints A} {p b u₀ : ℕ} {ι V J D : Type u}
    [Fintype ι] [LinearOrder ι] [Fintype V] [Fintype J] [CommGroup D]
    {O : V → Type u} [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)]
    [∀ i, IsDiscreteValuationRing (O i)] [∀ i, CharP (ResidueField (O i)) p]
    [∀ i, TopologicalSpace (O i)] [∀ i, IsTopologicalRing (O i)] [∀ i, T2Space (O i)]
    [∀ i, CompactSpace (O i)]
    {K : J → Type u} [∀ j, Field (K j)] {d : Deck p u₀ ι D O K}

variable [Fact p.Prime] [MulAction D Y] {P : Level A X} {Q : Level A Y}

inductive BoundedDeck (T : CompactPoints A) (p : ℕ) [Fact p.Prime] (ι D : Type u)
    [Fintype ι] [LinearOrder ι] [CommGroup D] [MulAction D Y]
    (P : Level A X) (Q : Level A Y) : Prop
  | diagonal {V J : Type u} [Fintype V] [Fintype J]
    {O : V → Type u} [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)] [∀ i, CharZero (O i)]
    [∀ i, IsDiscreteValuationRing (O i)] [∀ i, Finite (ResidueField (O i))]
    [∀ i, CharP (ResidueField (O i)) p]
    [∀ i, TopologicalSpace (O i)] [∀ i, IsTopologicalRing (O i)] [∀ i, T2Space (O i)]
    [∀ i, CompactSpace (O i)]
    {K : J → Type u} [∀ j, Field (K j)] [∀ j, Finite (K j)]
    {U : Subgroup T.H} {χ : U →* D} {u₀ b : ℕ} {d : Deck p u₀ ι D O K}
    (C : Coordinates T.Γ χ d b) (hu : IsCompact (U : Set T.H))
    (hs : Function.Surjective χ) (k : Kernel (via T Q) χ) (e : Realizes (via T Q) χ)
    (h : (via T P).By U) (hf : threshold d ≤ b) (he : TorsionBound p u₀ T.Γ)

theorem BoundedDeck.cover (h : BoundedDeck T p ι D P Q) (hg : IsPGroup p D) :
    ∃ C : Cover PUnit.{u+1} D X Y, P.Compatible Q C.π := by
  cases h with
  | diagonal C hu hs k e h hf he =>
    obtain ⟨B,hB⟩ := C.byTorsion hu hs k e h (trivial_parallel (Δ:=PUnit.{u+1}) _ _)
      (fine_of_depth hf) he hg
    exact ⟨B,via_compatible T hB⟩


end
open Module Finset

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
inductive BoundedCoordinates (T : CompactPoints A) (p u₀ : ℕ) [Fact p.Prime] (ι : Type u)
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
    (hb : 2 + Fintype.card ι ≤ b) (he : TorsionBound p u₀ T.Γ)


variable {p j u₀ : ℕ} [Fact p.Prime] [Fintype ι] [LinearOrder ι]

theorem BoundedCoordinates.deck [MulAction Δ Y] (c : T.BoundedCoordinates p u₀ ι χ)
    (a : T.At P U) (b : T.At Q V) (h : V = kernelGroup χ)
    (hs : Function.Surjective χ) (e : ∀ u : U, ∀ z, Q.π (T.translate u.val z) = χ u • Q.π z) :
    BoundedDeck T p ι Δ P Q := by
  cases c with
  | diagonal C hf _ he =>
    refine .diagonal C a.compact hs (kernel_at h b) ?_ a.byLevel hf he
    intro u z
    simpa only [via,Function.comp_apply,translate_point] using (e u (T.point z)).symm

open Panel
variable {J : Type u} {L : J → Panel.Place.{u}} [MulAction (ProductGroup L ι) A]
    {q : T.Part (ProductGroup L ι)} {W : Subgroup T.H}

theorem BoundedCoordinates.panel (c : T.BoundedCoordinates p u₀ ι χ)
    (b : T.At Q V) (h : V = kernelGroup χ)
    (m : Box q V (hyperspecial L ι) W) (E : Outside q W)
    (f : Nonempty J → ∀ g ∈ T.Γ, q.proj g = 1 → g = 1) :
    Panel.BoundedProjection T p j u₀ L ι E.q.π := by
  cases c with
  | @diagonal V' J' _ _ O _ _ _ _ _ _ _ _ _ _ K' _ _ k d C _ hb he =>
    let i := Subgroup.inclusion (included h)
    exact .compact hb he b.compact E.q.onto q.proj m.restrict (fun _ ↦ rfl) f
      (m.projection E) C.localMap C.faithful ((C.atP d.place).comp i)
      (fun x ↦ C.restricts (i x)) (fun x ↦ C.upper d.place (i x))

end CompactPoints



end Adeles

end BUFM.Control
end







end


-- RationalBase
section


/-! Selection of the deep primary levels with global torsion control. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 370000
set_option maxRecDepth 8500
noncomputable section
namespace BUFM.Control
open Adeles Matrix MulAction IsLocalRing
universe u v w
open Module Primes Reduction PositiveBG DescentPrime
/-- A uniform exponent condition on every quadratic extension of the base. -/
def RationalCap (K ι : Type u) [Field K] [Fintype ι] [DecidableEq ι] (p b : ℕ) : Prop :=
  2 ≤ b ∧ ∀ (L : Type u) [Field L] [NumberField L] [Algebra K L],
    finrank K L = 2 → TorsionBound p b (GL ι L)
    
open BUFM.FrameFull.BUFM.PositiveBG.PlaceRing.Definite
theorem RationalCap.standard {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {J : FieldView K L} {T : Type u} {S : Set (Place K)} {ℓ p b : ℕ}
    {E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic} (B : BorelTheorem E)
    (C : Catalogue S T) [Fintype T] (A : Admissible J S ℓ)
    (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] (h : RationalCap K ι p b) :
    TorsionBound p b (BUFM.FrameFull.BUFM.PositiveBG.PlaceRing.Definite.standard B C A ι).model.Γ := by
  letI := PositiveBG.PlaceRing.Definite.galois A
  let D := canonical E C A ι
  obtain ⟨v,_⟩ := FieldView.place_over K 2
  have hi : Function.Injective D.diagonal := by
    intro x y hxy
    exact (D v).M.inj (congrArg (D.bundle.ev v) hxy)
  let e := (MonoidHom.ofInjective hi).symm
  exact ((h.2 L A.degree).restrict _ (Subgroup.subtype_injective _)).restrict e.toMonoidHom e.injective

end BUFM.Control
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/-! # Local conditions for using an ordinary level on a definite unitary group -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {j : ℂ ≃+* F}

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing Control.Cover
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {s₀ : GK K →* Point e ψ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k}
    {A₁ X₁ : Type u} {A : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {N : Marking L p ρ C hS A} [DecidableEq N.J]
    {R₀ : Representatives A₁ (FixedPlace N)} {P₁ : Adeles.Level A₁ X₁}
    {T₀ : CompactPoints A₁} {C₀ : Grid.{u}} [MulAction C₀.GroupAt A₁] {u₀ : ℕ}
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 300000

open DescentPrime Reduction
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] {J : FieldView K K'}
    {u : Auxiliary ρ S p} {D' : Definite J (Fintype.card ι)}
    {B : cmGroup ρ → Matrix ι ι D₀.D}
    {W₀ : C₀.Shape} {U₀ V : Subgroup T₀.H} {c₀ : T₀.Part C₀.GroupAt}

open SinglePlace
variable {A₀ : Spectra.{u}} {Φ : WeilSpectrum A₀}

namespace DefiniteCatalogue

structure GlobalReady (S₀ : X.Directions) (τ₀ : X.WeightIndex → D₀.Dˣ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) : Prop where
  degree : ∀ i : X.t, (X.ord i).D = Sites.degree (L.primes i).val
  bound : Control.RationalCap K ι p b₀
  roots : ∀ i : X.t, ∀ g ∈ decomp (L.w i),
    PadicInt.toZModPow 2 (Primes.cyclotomic K p g) = 1
  depth : ∀ i : X.s, 2 * (X.V i).h ≤ b₀
  shifted : ∀ i : X.t, ∀ x : L.oldGroup i, (D₁ i).ξ x = θ x.val
  inverse : ∀ i : X.t, ∀ z : inertia (L.w i), (D₁ i).ε z = inverseWeight κ (L.w i) z

end DefiniteCatalogue

end BUFM.Primes.Marking.Ambient.Projection
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/-! # The common depth bound on the action of the compact level -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Adeles
namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ}
namespace DeepAxes
variable (h : DeepAxes D₁ a r t)

open UpperPoints
variable (ht : ∀ v, 0 < t v)

variable {j b : ℕ} [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {C : Panel.Characters hj.params W}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 5200000

open CompactPoints

structure GlobalRange (h : DeepAxes D₁ a r t)
    (C : Panel.Characters hj.params W) (v₀ : X.t) : Prop where
  over : ∀ v : X.t, Primes.below (L.primes v).val = p
  small : 2 ≤ b₀
  large : ∃ b, required D₁ a r C v₀ over ≤ b ∧ 2 + Fintype.card ι ≤ b ∧
    ∀ v : X.t, ram (L.primes v).val * b ≤ t v

variable {A : Type u} {T₀ : CompactPoints A} {U : Subgroup T₀.H}
    (c : T₀.H →* (primary X).GroupAt) (o : T₀.H →* Panel.ProductGroup W ι)
    (hc : ∀ g ∈ U, c g ∈ allFactors (lower X ht).K)
    (ho : ∀ g ∈ U, o g ∈ Panel.iw W ι)
    {v₀ : X.t}

theorem GlobalRange.test (hr : h.GlobalRange C v₀)
    (hf : TorsionBound p b₀ T₀.Γ ∧ ∀ g ∈ T₀.Γ, c g v₀ = 1 → g = 1) :
    T₀.BoundedCoordinates p b₀ ι (h.totalAction ht c o hc ho C) := by
  haveI : ∀ v : X.t, CharP (ResidueField (localRing X v)) p := fun v ↦ residue_char _ (hr.over v)
  obtain ⟨b,hb,hn,hu⟩ := hr.large
  exact .diagonal (h.coordinates ht c o hc ho C v₀ hr.over hu hf.2) hb hn hf.1

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/-! # Choosing the ordinary depth after the finite characters are fixed -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Adeles
namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open BUFM.PositiveBG BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.OrdinaryGroup Filter
variable [NumberField K] {D₁ : ∀ k, UnitScalars S₀ θ k} {a : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ}
namespace DeepAxes
variable (h : DeepAxes D₁ a r t)

open UpperPoints
variable (ht : ∀ v, 0 < t v)

variable {j b : ℕ} [DecidableEq X.s]
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {C : Panel.Characters hj.params W}
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 5200000

theorem select_adelic (D₁ : ∀ k, UnitScalars S₀ θ k) (a : ℕ) (r : LocalUnits X)
    (C : Panel.Characters hj.params W) (v₀ : X.t) (start : X.t → ℕ)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hb : Control.RationalCap K ι p b₀) :
    ∃ t : X.t → ℕ, (∀ v, 0 < t v) ∧ (∀ v, start v ≤ t v) ∧
      ∃ h : DeepAxes D₁ a r t, h.GlobalRange C v₀ := by
  obtain ⟨l,hl⟩ := UnitScalars.sufficiently_deep D₁ a r
  let b := max (required D₁ a r C v₀ hp) (2 + Fintype.card ι)
  let t (v : X.t) := max (max (start v) l) (ram (L.primes v).val * b) + 1
  refine ⟨t,fun _ ↦ Nat.succ_pos _,fun v ↦ ?_,hl t (fun v ↦ ?_),hp,?_,b,
    le_max_left _ _,le_max_right _ _,fun v ↦ ?_⟩
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_succ _))
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_succ _))
  · exact hb.1
  exact (le_max_right _ _).trans (Nat.le_succ _)

end DeepAxes

end UnitScalars
end BUFM.Primes.Marking.Ambient.Projection
end




/-! # One nested sequence of admissible depths for the whole ordinary tower -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 520000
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

open Catalogue.FullSpace
variable {j : ℕ} [DecidableEq X.s] {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}

/-- Choices at level i can satisfy an arbitrary prior lower bound.
This also yields a sequence going to infinity at every primary place. -/
theorem select_joint (D₁ : ∀ k, UnitScalars S₀ θ k) (r : LocalUnits X)
    (C : Panel.Characters hj.params W) (v₀ : X.t) (start : ℕ → X.t → ℕ)
    (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (hb : Control.RationalCap K ι p b₀) :
    ∃ t : ℕ → X.t → ℕ, (∀ i v, 0 < t i v) ∧
      (∀ i v, start i v ≤ t i v) ∧ (∀ i v, i ≤ t i v) ∧
      (∀ i v, t i v ≤ t (i+1) v) ∧ ∃ h : ∀ i, DeepAxes D₁ i r (t i),
        ∀ i, (h i).GlobalRange C v₀ := by
  let req (i : ℕ) (l : X.t → ℕ) (v : X.t) := max (max i (start i v)) (l v)
  let step (i : ℕ) (l : X.t → ℕ) :=
    Classical.choose (select_adelic D₁ i r C v₀ (req i l) hp hb)
  have spec (i : ℕ) (l : X.t → ℕ) :
      (∀ v, 0 < step i l v) ∧ (∀ v, req i l v ≤ step i l v) ∧
        ∃ h : DeepAxes D₁ i r (step i l), h.GlobalRange C v₀ :=
    Classical.choose_spec (select_adelic D₁ i r C v₀ (req i l) hp hb)
  let source : ℕ → X.t → ℕ := Nat.rec (fun _ ↦ 0) step
  let t (i : ℕ) := step i (source i)
  refine ⟨t,fun i ↦ (spec i _).1,?_,?_,?_,
    fun i ↦ Classical.choose (spec i (source i)).2.2,
    fun i ↦ Classical.choose_spec (spec i (source i)).2.2⟩
  · exact fun i v ↦ (le_max_right _ _).trans
      ((le_max_left _ _).trans ((spec i (source i)).2.1 v))
  · exact fun i v ↦ (le_max_left _ _).trans
      ((le_max_left _ _).trans ((spec i (source i)).2.1 v))
  exact fun i v ↦ (le_max_right _ _).trans ((spec (i+1) (source (i+1))).2.1 v)

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/-! # Cofinal refinement after choosing the auxiliary places -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {w : Full X.WeightIndex Ω₀ D₀.D p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {a j : ℕ} {r : LocalUnits X}
    {t : X.t → ℕ} (h : DeepAxes D₁ a r t) (ht : ∀ v, 0 < t v)
    [DecidableEq X.s] {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {B₁ : Panel.ResidueMaps (OldDepth.sites X) hj.params W}
    {A : Type u} {hv : ContainsP V₀ p} {V₁ : X.t × Fin (Fintype.card ι) → Translates A}
open scoped Classical
set_option maxHeartbeats 10300000
set_option synthInstance.maxHeartbeats 370000

attribute [local instance] gridAct productAct


open Cover Iwahori.Alcove
variable {Y₀ J : Type u} [Fintype J] [DecidableEq J] {l : ℕ}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {Z₁ : Panel.MarkedSet p J} {P₁ : Iwahori.Alcove.Parameters J D₀.D p l}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
variable (B : ThreeParts q c₀ o w₀ (Panel.hyperspecial W₁ ι) (Panel.iw W ι) U₀ R₀ P₀)
set_option maxHeartbeats 16500000

variable {F₁ : Panel.ResidueMaps Z₁ P₁ W₁} {At : J → cmGroup ρ → cmGroup ρ → Prop}
    {deep : ∀ k, p^(3*l+b₀) ∣ P₁.q k - 1}

open PositiveBG.OrdinaryGroup
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}

structure BoundedBase (X : FullSpace L p b₀ ι D₀.D) {W : X.s → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    (c₀ : T₀.Part (primary X).GroupAt) (o : T₀.Part (Panel.ProductGroup W ι))
    (v₀ : X.t) : Prop where
  over : ∀ v : X.t, Primes.below (L.primes v).val = p
  bound : Control.RationalCap K ι p b₀
  faithful : TorsionBound p b₀ T₀.Γ ∧ ∀ g ∈ T₀.Γ, c₀.proj g v₀ = 1 → g = 1
  primary : NearPrimary c₀
  away : EntryTopology o

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/-! # The distinguished finite place and the old depth in the empty case -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Catalogue Primes.Catalogue.FullSpace Control Reduction
variable {ι R T K : Type u} [Field K] [NumberField K] {S : Set (Place K)} {L : Catalogue S T}
    [Fintype ι] [DecidableEq ι] [Fintype T] [CommRing R]
    {p b l j : ℕ} [Fact p.Prime] {X : FullSpace L p b ι R}
open scoped Classical
namespace LocalParameters
variable (a : LocalParameters L p b l ι R) (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u})

theorem bounded_old [Nonempty ι] (hs : ContainsP S p)
    (hb : Control.RationalCap K ι p b)
    (hh : ∀ k : (BUFM.FrameFull.BUFM.PositiveBG.LocalParameters.space a E).s, 2 * ((BUFM.FrameFull.BUFM.PositiveBG.LocalParameters.space a E).V k).h ≤ b) :
    ∃ j : ℕ, OldDepth (BUFM.FrameFull.BUFM.PositiveBG.LocalParameters.space a E) j := by
  cases isEmpty_or_nonempty (↑(BUFM.FrameFull.BUFM.PositiveBG.LocalParameters.space a E).s) with
  | inr h =>
    exact ⟨l,BUFM.FrameFull.BUFM.Primes.Catalogue.FullSpace.prepared_old a E (hh h.some)⟩
  | inl h =>
    exact ⟨1,Nat.one_pos,by simpa using hb.1,
      fun k ↦ isEmptyElim k⟩

end LocalParameters
end BUFM.PositiveBG
end





end


-- ControlPass
section



/-! Reconstruct a finite list of declarations with specified checked replacements. -/

open Lean
namespace ControlPass
universe u
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536

abbrev Map := Std.HashMap Name Name

open BUFM.Control BUFM.Control.Adeles
open BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes

def onPoints {A : Type u} (T : CompactPoints A) (p b : ℕ) : Prop :=
  TorsionBound p b T.Γ

/-! `∀ g ∈ Γ, c.proj g v₀ = 1 → g = 1` is strengthened by
    adjoining a bound on p-primary torsion in Γ. -/
def changeFaithful? (e : Expr) : Option Expr := do
  let .forallE _ H (.forallE _ m (.forallE _ eq _ _) _) _ := e | none
  guard <| H.isAppOfArity ``CompactPoints.H 2 && m.isAppOfArity ``Membership.mem 5 &&
    (m.getAppArgs[3]!).isAppOf ``CompactPoints.Γ && eq.isAppOfArity ``Eq 3
  let lhs := eq.getAppArgs[1]!
  guard <| lhs.isAppOfArity ``DFunLike.coe 7
  let proj := lhs.getAppArgs[4]!
  guard <| proj.isAppOfArity ``CompactPoints.Part.proj 6
  let q ← proj.find? (·.isAppOfArity ``primary 15)
  let a := q.getAppArgs
  let cap := mkApp4 (mkConst ``onPoints H.getAppFn.constLevels!) H.getAppArgs[0]! H.getAppArgs[1]!
    (a[8]!.lowerLooseBVars 2 2) (a[12]!.lowerLooseBVars 2 2)
  return mkApp2 (mkConst ``And) cap e

def changeDegree? (e : Expr) : Option Expr := do
  guard <| e.isAppOfArity ``Exists 2
  let .lam _ _ a _ := e.getAppArgs[1]! | none
  guard <| a.isAppOfArity ``And 2
  let le := a.appArg!
  guard <| le.isAppOfArity ``LE.le 4 && le.getAppArgs[2]!.isAppOf ``sizeBound
  let .forallE _ ty _ _ := a.getAppArgs[0]! | none
  let u ← ty.find? (·.isAppOfArity ``BUFM.Primes.Catalogue.FullSpace.t 14)
  let b := u.getAppArgs
  let args := #[b[0]!,b[8]!,b[1]!,b[10]!,b[11]!,b[5]!,b[6]!]
  return mkAppN (mkConst ``RationalCap u.getAppFn.constLevels!) (args.map (·.lowerLooseBVars 2 2))

def adjust (h : Map) (e : Expr) : Expr :=
  DworkPass.sub h <| e.replace fun e => changeFaithful? e <|> changeDegree? e

def rewriteDecl (env : Environment) (dst : Name → Name) (h : Map) (c : ConstantInfo) :
    CoreM (Declaration × Map) := do
  let n := c.name
  let name := dst n
  let mut h := h.insert n name
  if let .inductInfo v := c then
    unless v.all == [n] do throwError "mutual inductive {n}"
    for k in v.ctors do h := h.insert k (dst k)
    h := h.insert (n ++ `rec) (name ++ `rec)
  let type := adjust h c.type
  let names := fun (l : List Name) ↦ l.map fun k ↦ (h[k]?).getD k
  let d ← match c with
    | .thmInfo v => pure (.thmDecl {v with name, type, value := adjust h v.value, all := names v.all} : Declaration)
    | .defnInfo v => pure (.defnDecl {v with name, type, value := adjust h v.value, all := names v.all})
    | .inductInfo v => do
      let ctors ← v.ctors.mapM fun k => do
        let a ← DworkPass.getC env k
        pure ({name := dst k, type := adjust h a.type} : Constructor)
      let info : InductiveType := {name, type, ctors}
      pure (.inductDecl v.levelParams v.numParams [info] false)
    | _ => throwError "unexpected kind {n}"
  return (d,h)

def build (dst : Name → Name) (fix : Array (Name × Name)) (todo : Array Name) :
    CoreM Map := do
  let env ← getEnv
  let mut h : Map := {}
  for (u,v) in fix do
    let _ ← DworkPass.getC env u
    let _ ← DworkPass.getC env v
    h := h.insert u v
  let mut pending : Array Name := #[]
  let mut count := 0
  for k in todo do
    if h.contains k then continue
    let c ← DworkPass.getC env k
    if c matches .ctorInfo _ | .recInfo _ then
      pending := pending.push k
      continue
    let (d,h') ← rewriteDecl env dst h c
    if d.hasSorry then throwError "incomplete term {k}"
    try
      addDecl d
    catch err =>
      throwError "failure at index {count} on {k}\n{err.toMessageData}"
    let v ← DworkPass.getC (← getEnv) (dst k)
    unless v.type == adjust h' c.type && v.levelParams == c.levelParams do
      throwError "type mismatch for {v.name}"
    h := h'
    count := count+1
  for k in pending do
    unless h.contains k do throwError "orphan {k}"
  logInfo m!"Checked {count} declarations, using {fix.size} replacements"
  return h
end ControlPass

end


-- UniformExponent
section


/-! A field-independent torsion exponent via cyclotomic values and the Galois action on roots. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Control Polynomial Primes PadicInt

theorem short_of_dvd {G : Type u} [Monoid G] {x : G} (hx : x ^ (p^(b+1)) = 1)
    (hn : x ^ (p^b) ≠ 1) : orderOf x = p^(b+1) := by
  obtain ⟨j,hj,hord⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (orderOf_dvd_of_pow_eq_one hx)
  by_cases h : j ≤ b
  · exact (hn (orderOf_dvd_iff_pow_eq_one.mp (hord ▸ pow_dvd_pow p h))).elim
  rw [hord,show j = b+1 by omega]

theorem fixed_drop (σ : GK K) (hc : ¬(p : ℤ_[p])^(b+1) ∣ cyclotomic K p σ - 1)
    (x : AlgebraicClosure K) (h : actOn σ x = x) (hp : x^(p^(b+1)) = 1) :
    x^(p^b) = 1 := by
  by_contra hn
  have prim : IsPrimitiveRoot x (p^(b+1)) := by
    rw [← short_of_dvd hp hn]
    exact IsPrimitiveRoot.orderOf _
  let q : ZMod (p^(b+1)) := toZModPow (b+1) (cyclotomic K p σ)
  have he : actOn σ x = x^q.val :=
    CyclotomicCharacter.spec p (MulSemiringAction.toRingAut (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (AlgebraicClosure K) (actOn σ)) x hp
  have ht : 1 < p^(b+1) := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero _)
  have hx := prim.pow_inj (ZMod.val_lt q) ht (he.symm.trans (h.trans (pow_one _).symm))
  apply hc
  rw [← Ideal.mem_span_singleton,← ker_toZModPow,RingHom.mem_ker,map_sub,map_one,sub_eq_zero]
  exact (ZMod.natCast_zmod_val q).symm.trans (by rw [hx,Nat.cast_one])

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Control Polynomial Primes PadicInt

theorem fixes_roots (f : K[X]) (hf : f ≠ 0) (hdeg : f.natDegree ≤ m)
    (σ : GK K) (x : AlgebraicClosure K) (hx : aeval x f = 0) :
    actOn (σ^(m.factorial)) x = x := by
  let U := f.rootSet (AlgebraicClosure K)
  have ht : Fintype.card U ≤ m := by
    unfold U
    rw [← Nat.card_eq_fintype_card,rootSet_def,Nat.card_eq_fintype_card]
    refine (Fintype.card_coe _).le.trans ((Multiset.toFinset_card_le _).trans ?_)
    apply (card_roots' _).trans
    rwa [natDegree_map]
  have stable (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (y : U) : g y.val ∈ U := by
    rw [mem_rootSet_of_ne hf,aeval_algHom_apply,(mem_rootSet_of_ne hf).mp y.prop,map_zero]
  let a : GK K →* Equiv.Perm U := {
    toFun g := {
      toFun y := ⟨_,stable (actOn g) y⟩
      invFun y := ⟨_,stable (actOn g).symm y⟩
      left_inv y := Subtype.ext ((actOn g).symm_apply_apply y.val)
      right_inv y := Subtype.ext ((actOn g).apply_symm_apply y.val) }
    map_one' := Equiv.ext fun _ ↦ rfl
    map_mul' _ _ := Equiv.ext fun _ ↦ rfl }
  have he : a (σ^m.factorial) = 1 := by
    rw [map_pow]
    apply orderOf_dvd_iff_pow_eq_one.mp
    apply (orderOf_dvd_of_pow_eq_one (pow_card_eq_one (x:=a σ))).trans
    rw [Fintype.card_perm]
    exact Nat.factorial_dvd_factorial ht
  exact congrArg (fun e : Equiv.Perm U ↦ (e ⟨x,(mem_rootSet_of_ne hf).mpr hx⟩).val) he

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Control Polynomial Primes PadicInt

theorem matrix_drop (σ : GK K)
    (hc : ¬ (p : ℤ_[p])^(b+1) ∣ cyclotomic K p (σ^(Fintype.card ι).factorial) - 1)
    (g : Matrix ι ι K) (hg : g^(p^(b+1)) = 1) : g^(p^b) = 1 := by
  let f := minpoly K g
  have hn : f ≠ 0 := minpoly.ne_zero g.isIntegral
  have hm : f.Monic := minpoly.monic g.isIntegral
  have hd : f.natDegree ≤ Fintype.card ι :=
    (natDegree_le_of_dvd (minpoly.dvd K g g.aeval_self_charpoly) g.charpoly_monic.ne_zero).trans
       g.charpoly_natDegree_eq_dim.le
  have hdiv : f ∣ X^(p^(b+1)) - C (1 : K) := minpoly.dvd K g (by simp [hg])
  have hp := (Fact.out : p.Prime).pos
  have sep : f.Separable :=
    (separable_X_pow_sub_C (n:=p^(b+1)) (1 : K) (by exact_mod_cast (pow_ne_zero (b+1) hp.ne')) one_ne_zero).of_dvd hdiv
  let i := algebraMap K (AlgebraicClosure K)
  have hx : f ∣ X^(p^b) - C (1 : K) := by
    apply (Polynomial.map_dvd_map i i.injective hm).mp
    apply (IsAlgClosed.splits (f.map i)).dvd_of_roots_le_roots (Polynomial.map_ne_zero hn)
    apply (Multiset.le_iff_subset (nodup_roots sep.map)).mpr
    intro x hx
    have hf := (mem_aroots (p:=f) (a:=x)).mp hx |>.2
    have hg' : x^(p^(b+1)) = 1 := by
      obtain ⟨l,hl⟩ := hdiv
      have eq : aeval x (X^(p^(b+1)) - C (1 : K)) = 0 := by rw [hl,map_mul,hf,zero_mul]
      simpa [sub_eq_zero] using eq
    have he := fixed_drop (σ^(Fintype.card ι).factorial) hc x
      (fixes_roots f hn hd σ x hf) hg'
    exact (mem_aroots (p:=X^(p^b) - C (1 : K)) (a:=x)).mpr
      ⟨X_pow_sub_C_ne_zero (by positivity) _,by simp [he]⟩
  simpa [sub_eq_zero] using (minpoly.dvd_iff.mp hx)

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Control Polynomial Primes PadicInt

theorem group_bound (σ : GK K)
    (hc : ¬ (p : ℤ_[p])^(b+1) ∣ cyclotomic K p (σ^(Fintype.card ι).factorial) - 1) :
    TorsionBound p b (GL ι K) := by
  rintro g ⟨n,hn⟩
  suffices H : ∀ i, ∀ y : GL ι K, y^(p^i) = 1 → y^(p^b) = 1 from H _ g hn
  intro i
  induction i with
  | zero =>
    intro y hy
    rw [pow_zero,pow_one] at hy
    rw [hy,one_pow]
  | succ i ih =>
    intro y hy
    rw [pow_succ',pow_mul] at hy
    have hs := ih (y^p) hy
    rw [← pow_mul,← pow_succ'] at hs
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    exact matrix_drop σ hc y.val (by rw [← Units.val_pow_eq_pow_val,hs,Units.val_one])

theorem quadratic_bound (hb : 2 ≤ b)
    (σ : GK K) (hc : ¬ (p : ℤ_[p])^(b+1) ∣
      cyclotomic K p σ ^ (2*(Fintype.card ι).factorial) - 1) :
    RationalCap K ι p b := by
  refine ⟨hb,?_⟩
  intro E _ _ _ hd
  letI : Algebra.IsQuadraticExtension K E := ⟨hd⟩
  letI : IsGalois K E := inferInstance
  let V := FieldView.choose K E
  haveI := Completions.normal_range V
  obtain ⟨y,hy⟩ := V.emb.range.pow_index_mem σ
  rw [V.index,hd] at hy
  apply group_bound y
  have e : cyclotomic E p y = cyclotomic K p σ ^ 2 :=
    (congrArg Units.val (V.cyclotomic p y)).symm.trans
      ((congrArg (cyclotomic K p) hy).trans (map_pow _ _ _))
  rw [map_pow,e,← pow_mul]
  exact hc

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Control Polynomial Primes PadicInt

/-- The power witness can be chosen before the extension and before the
    common depth. The final field need only retain that cyclotomic value. -/
theorem reserve_power (K : Type u) [Field K] [NumberField K]
    (p n : ℕ) [Fact p.Prime] (h : Chebotarev K) :
    ∃ (σ : GK K) (b₀ : ℕ), ∀ b ≥ b₀, 2 ≤ b ∧
      ¬ (p : ℤ_[p])^(b+1) ∣ cyclotomic K p σ ^ (2*n.factorial) - 1 := by
  obtain ⟨z,_,hz,_⟩ := h.at_element (1 : GK K →* ULift.{u} Unit)
    (IsLocallyConstant.const _) 1 Set.finite_empty (Set.finite_singleton p)
  have hn : cyclotomic K p z.φ ^ (2*n.factorial) ≠ 1 := by
    rw [show cyclotomic K p z.φ = (Primes.norm z.v : ℤ_[p]) from frobenius_law K p z hz]
    have hn := norm_ne_one z.v
    have hp : (Primes.norm z.v)^(2*n.factorial) ≠ 1 :=
      fun e ↦ hn ((Nat.pow_eq_one.mp e).resolve_right (by have := n.factorial_pos; omega))
    exact_mod_cast hp
  let y := cyclotomic K p z.φ ^ (2*n.factorial) - 1
  refine ⟨z.φ,max 2 y.valuation,fun b hb ↦ ⟨le_trans (le_max_left _ _) hb,?_⟩⟩
  have hle := (le_max_right 2 y.valuation).trans hb
  change ¬ (p : ℤ_[p])^(b+1) ∣ y
  rw [Induction.dvd_valuation (show y ≠ 0 from sub_ne_zero.mpr hn)]
  omega

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open Control Polynomial Primes PadicInt

/-- A depth valid uniformly over fields whose cyclotomic image contains
    the initial one. In particular the quadratic CM extension is unrestricted. -/
theorem duration (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] (h : Chebotarev K) :
    ∃ b₀, ∀ b ≥ b₀, ∀ (L : Type u) [Field L] [NumberField L],
      (∀ σ : GK K, ∃ τ : GK L, cyclotomic L p τ = cyclotomic K p σ) →
      RationalCap L ι p b := by
  obtain ⟨σ,b₀,he⟩ := reserve_power K p (Fintype.card ι) h
  refine ⟨b₀,?_⟩
  intro b hb L _ _ hl
  obtain ⟨τ,ht⟩ := hl σ
  exact quadratic_bound (he b hb).1 τ (by rw [ht]; exact (he b hb).2)

end AfterPotential
end BUFM.PositiveBG
end




end


-- CofinalInertia
section


/-! Arbitrary finite base extension for attached Satake data. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8500
noncomputable section
open scoped Classical NumberField
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction Primes Ordinary TameGeometry
open Primes.Catalogue Primes.Catalogue.FullSpace Completions RationalSet
open SectionTen Flags PairedModel
universe u v w
namespace AfterPotential
variable {ι ω T K L A : Type u} [Field K] [Field L] [Field A] [NumberField K] [NumberField L] [NumberField A]
    [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] [Fintype T]
    {p b h q m : ℕ} [Fact p.Prime] {d : Set ℕ}

open SinglePlace.NormalBaseChange TraceCriterion SingleBlock
open BUFM.Isobaric.FrobeniusAction
variable {G H E α : Type u} [Group G] [Group H] [Field E] [CharZero E]
    [Fintype α] [LinearOrder α]

/-- Restriction of a completely reducible representation to a subgroup
of finite index. We average a complement projection from the normal core. -/
theorem finite_restriction {r : G →* GL α E} (f : H →* G) [f.range.FiniteIndex]
    (hs : Semisimple r.range) : Semisimple (r.comp f).range := by
  intro U hu
  let R := linearAction r
  let D := f.range.normalCore
  have hu' : Clifford.Stable R f.range U := by
    rintro _ ⟨h,rfl⟩
    exact hu _ ⟨h,rfl⟩
  have hs' : Clifford.Stable R D U :=
    fun g hg ↦ hu' g (f.range.normalCore_le hg)
  obtain ⟨W,hw,h⟩ := complement_ss (r:=r) hs hs'
  let P := project h
  have hc (g : G) (hg : g ∈ D) : Commute (R g) P := by
    apply LinearMap.ext
    intro x
    have he := project_right h (hw g hg _ (remaining h x))
    rw [map_sub,map_sub,project_left h (hs' _ hg _ (projected h x))] at he
    exact (sub_eq_zero.mp he).symm
  have hf : (Isobaric.FrobeniusAction.orbit (R.comp f) P).Finite := by
    apply (Set.finite_range (fun t : G ⧸ D ↦ act R t.out P)).subset
    rintro _ ⟨g,rfl⟩
    let t : G ⧸ D := ↑(f g)
    refine ⟨t,?_⟩
    have hk : t.out⁻¹ * f g ∈ D := QuotientGroup.eq.mp (QuotientGroup.out_eq' t)
    have hact : act (R.comp f) g P = act R (f g) P := by
      simp only [Isobaric.FrobeniusAction.act,MonoidHom.comp_apply,map_inv]
    change act R t.out P = act (R.comp f) g P
    rw [hact]
    conv_rhs => rw [← mul_inv_cancel_left t.out (f g),mul_act,fixed (hc _ hk)]
  letI := hf.fintype
  have hv : TraceCriterion.Stable (R.comp f) U := fun g ↦ hu' _ ⟨g,rfl⟩
  have hp : LinearMap.IsProj U P := ⟨projected h,fun x hx ↦ project_left h hx⟩
  refine ⟨LinearMap.ker (average (R.comp f) P),?_,(average_projects hv hp).isCompl⟩
  rintro _ ⟨g,rfl⟩ x hx
  rw [LinearMap.mem_ker] at hx
  change average (R.comp f) P ((R.comp f) g x) = 0
  rw [average_equivariant g,hx,map_zero]

end AfterPotential
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/-! # A nonzero additive tame coordinate stays nonzero in a finite Galois extension -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 145000

variable {G : Type u} [Group G] {α β : G →* GL (Fin n) ℂ} {τ σ : G →* Multiplicative ℂ}
    {χ : G →* ℂˣ}

open Coefficient Dwork.Correction
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} {V : Curves.Valuation.{u} p} {c : Coefficient.Comparison V.D}
    {P U T : GL ι (Closure V.D)}

variable {K N : Type u} [Field K] [Field N] [Algebra N K] {Z : FieldView N K}
    {w : RootIdeal K} {a : RootIdeal N}
    {s : GK N →* GL ι (Closure V.D)} {r : GK K →* GL ι (Closure V.D)}
    {f : inertia w →* inertia a} {μ : inertia a →* GL (Fin (Fintype.card ι)) ℂ}
    {ν : inertia w →* GL (Fin (Fintype.card ι)) ℂ}
    {X₀ Y₀ : Square (Fintype.card ι)}


variable [NumberField N] [NumberField K]

theorem cofinal_power (Z : FieldView N K) (y : inertia (Z.pullPrime w)) :
    ∃ m : ℕ, 0 < m ∧ ∃ x, inertiaMap Z w x = y ^ m := by
  haveI := Z.finite
  haveI : Z.emb.range.FiniteIndex := ⟨Nat.card_pos.ne'⟩
  let m := Z.emb.range.normalCore.index
  obtain ⟨x,hx⟩ := Z.emb.range.normalCore_le (Z.emb.range.normalCore.pow_index_mem y.val)
  have hi : InertiaAt (Z.pullPrime w) (Z.emb x) := by
    rw [hx]
    exact (y ^ m).property
  rw [Z.inert,Z.transfer_back] at hi
  exact ⟨m,Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := Z.emb.range.normalCore)),⟨x,hi⟩,Subtype.ext hx⟩

theorem cofinal_tame (Z : FieldView N K) {l : inertia (Z.pullPrime w) →* Multiplicative ℂ}
    (hl : l ≠ 1) : l.comp (inertiaMap Z w) ≠ 1 := by
  intro he
  apply hl
  apply MonoidHom.ext
  intro y
  obtain ⟨m,hm,x,hx⟩ := cofinal_power Z y
  have hh : l (inertiaMap Z w x) = 1 := DFunLike.congr_fun he x
  have hz := congrArg Multiplicative.toAdd hh
  rw [hx,map_pow,toAdd_pow,nsmul_eq_mul,toAdd_one] at hz
  exact Multiplicative.toAdd.injective ((mul_eq_zero.mp hz).resolve_left
    (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0))
end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/-! # Restriction of the finite and nilpotent parts under a finite change of base -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open SingleBlock Primes
namespace SinglePlace.BaseChange.LocalComparison
open ScalarTransport
namespace Uniqueness
variable {n i j d k : ℕ} {X Y : Square n} {B : GL (Fin n) ℂ}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 145000

variable {G : Type u} [Group G] {α β : G →* GL (Fin n) ℂ} {τ σ : G →* Multiplicative ℂ}
    {χ : G →* ℂˣ}

open Coefficient Dwork.Correction
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} {V : Curves.Valuation.{u} p} {c : Coefficient.Comparison V.D}
    {P U T : GL ι (Closure V.D)}

variable {K N : Type u} [Field K] [Field N] [Algebra N K] {Z : FieldView N K}
    {w : RootIdeal K} {a : RootIdeal N}
    {s : GK N →* GL ι (Closure V.D)} {r : GK K →* GL ι (Closure V.D)}
    {f : inertia w →* inertia a} {μ : inertia a →* GL (Fin (Fintype.card ι)) ℂ}
    {ν : inertia w →* GL (Fin (Fintype.card ι)) ℂ}
    {X₀ Y₀ : Square (Fintype.card ι)}

variable [NumberField N] [NumberField K]
    {μ₀ : inertia (Z.pullPrime w) →* GL (Fin (Fintype.card ι)) ℂ}


theorem cofinal_local (A : InertiaFormula c s μ₀ X₀)
    (D : InertiaFormula c r ν Y₀) (hμ : IsLocallyConstant μ₀) (hν : IsLocallyConstant ν)
    (hX : IsNilpotent X₀) (hY : IsNilpotent Y₀) (he : ∀ g, P * s (Z.emb g) * P⁻¹ = r g) :
    (∃ b : GL (Fin (Fintype.card ι)) ℂ, ∀ g, ν g = b * μ₀ (inertiaMap Z w g) * b⁻¹) ∧
      Satake.Transport X₀ Y₀ := by
  let B := D.basis * change c P * A.basis⁻¹
  have hh : Coincide B (μ₀.comp (inertiaMap Z w)) ν
      (A.tame.comp (inertiaMap Z w)) D.tame X₀ Y₀ 1 := by
    refine change_bases (F:=fun g ↦ transported c (s (Z.emb g.val)))
      (D:=fun g ↦ transported c (r g.val)) (fun g ↦ A.comparison (inertiaMap Z w g)) D.comparison ?_
    intro g
    dsimp only
    rw [← he,raw_conjugate,MonoidHom.one_apply,Units.val_one,one_smul]
  haveI := compact_inertia w
  haveI := compact_inertia (Z.pullPrime w)
  have h₁ : TorsionOn (μ₀.comp (inertiaMap Z w)) := fun g ↦ finite_order hμ _
  have h₂ : TorsionOn ν := finite_order hν
  have h₃ : ∀ g, IsOfFinOrder ((1 : inertia w →* ℂˣ) g) := fun _ ↦
    isOfFinOrder_iff_pow_eq_one.mpr ⟨1,one_pos,pow_one _⟩
  refine ⟨⟨B,fun g ↦ Units.ext ?_⟩,
    monodromy hh h₁ h₂ h₃ hX hY (cofinal_tame Z A.nontrivial) D.nontrivial⟩
  have h := finite_part hh h₁ h₂ h₃ hX hY g
  rw [MonoidHom.one_apply,Units.val_one,one_smul] at h
  exact h
end Uniqueness
end SinglePlace.BaseChange.LocalComparison
end BUFM.PositiveBG
end

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/-! # Identification of the restricted realization by Chebotarev and traces -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 2800000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 2800000
set_option maxHeartbeats 2800000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

open Form.Normalized
variable {W : Weil R} {i : Closure V.D ≃+* Ω}


namespace FromGood
open Uniqueness
variable {S : Satake.Data K (Fintype.card ι)} {W' : Weil S}
    {q : GK K →* GL ι (Closure V.D)}

open Dwork.Correction
variable {R' : Satake.Data N (Fintype.card ι)} {U' : Weil R'}
    {r' : GK N →* GL ι (Closure V.D)} {η : GK N →* ℂˣ}


omit [Fact p.Prime] in
theorem cofinal_conjugate (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (C : Chebotarev K)
    (Z : FieldView N K) (h : Realization W c t) (h' : Realization W' c q)
    (he : R.transfer S) :
    ∃ B : GL ι (Closure V.D), ∀ g, B * t (Z.emb g) * B⁻¹ = q g := by
  haveI := Z.finite
  haveI : Z.emb.range.FiniteIndex := ⟨Nat.card_pos.ne'⟩
  letI := Valued.mk' c.A.valuation
  obtain ⟨D,hD,hG⟩ := BUFM.FrameFull.BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Common.FromGood.restricted E Z h h' he
  have hs : Semisimple (t.comp Z.emb).range :=
    AfterPotential.finite_restriction (r:=t) Z.emb h.semi
  have ht : Continuous fun g ↦ ((t.comp Z.emb) g).val.trace :=
    h.continuous.matrix_trace.comp Z.continuous
  have heq := dense_equality (f:=fun g ↦ ((t.comp Z.emb) g).val.trace)
    (g:=fun g ↦ (q g).val.trace) C ht h'.continuous.matrix_trace hD hG
  exact TraceCriterion.conjugate (ρ:=t.comp Z.emb) (τ:=q) hs h'.semi heq
theorem cofinal_at_place (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (C : Chebotarev K) (Z : FieldView N K)
    (a : AttachedAll R) (b : AttachedAll S) (h : R.transfer S)
    (v : Place K) (w : RootIdeal K) (hw : Above w v) :
    (∃ B : GL (Fin (Fintype.card ι)) ℂ, ∀ g : inertia w,
      S.finitePart.act v w hw g = B *
        R.finitePart.act _ _ (Z.above_below hw) (inertiaMap Z w g) * B⁻¹) ∧
      Satake.Transport (R.monodromy (Reduction.below N v)) (S.monodromy v) := by
  obtain ⟨p,hp,hv,V,hV⟩ := auxiliary.{u} (Primes.below v)
  haveI := hp
  haveI := hV
  obtain ⟨c⟩ := comparison_exists V.D
  obtain ⟨W,ha⟩ := a
  obtain ⟨W',hb⟩ := b
  obtain ⟨t,ht⟩ := ha V c
  obtain ⟨r,hr⟩ := hb V c
  have hv' : Primes.below (Reduction.below N v) ≠ p := by
    rw [below_ne,FieldView.residue_below,← below_ne]
    exact hv
  obtain ⟨B,hB⟩ := cofinal_conjugate E C Z ht hr h
  obtain ⟨F⟩ := (BUFM.FrameFull.BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Common.Realization.galois E ht).inertial _ hv' _ (Z.above_below hw)
  obtain ⟨D⟩ := (BUFM.FrameFull.BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Common.Realization.galois E hr).inertial _ hv _ hw
  exact cofinal_local (Z:=Z) F D (R.finitePart.lc _ _ _) (S.finitePart.lc _ _ _)
    ⟨_,W.nil _⟩ ⟨_,W'.nil _⟩ hB
theorem cofinal_restriction (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u}) (C : Chebotarev K)
    (Z : FieldView N K) (a : AttachedAll R) (b : AttachedAll S) (h : R.transfer S) :
    Satake.Data.Restriction Z R S := by
  refine ⟨h,fun v w hw ↦ (cofinal_at_place E C Z a b h v w hw).1,?_⟩
  intro v
  obtain ⟨w,hw⟩ := prime_above v
  exact (cofinal_at_place E C Z a b h v w hw).2

end FromGood
end Common
end LocalComparison
end BaseChange
end SinglePlace
end BUFM.PositiveBG
end



end
