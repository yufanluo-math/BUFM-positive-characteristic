import CoreBatch00359
import CoreBatch00357
import CoreBatch00366
import CoreBatch00348
import CoreBatch00341
import BUFM.ContinuousDifferential
import CoreBatch00331
import CoreBatch00340


-- Positive.SeparatedPoitouTate
section




/-! # The right end of Poitou–Tate and compact cup duality as separate inputs -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {I : Invariants K} {R : Infinity K}

inductive Site (R : Infinity K) : Place K ⊕ R.W → Subgroup (GK K) → Prop
  | finite (v : Place K) (w : RootIdeal K) (h : Above w v) : Site R (.inl v) (decomp w)
  | real (i : R.W) : Site R (.inr i) (R.lift i).subgroup

theorem site_of_at {a : Place K ⊕ R.W} {J : Subgroup (GK K)} {φ : Invariant J.subtype}
    (h : I.At R a J φ) : Site R a J := by
  cases h with
  | finite v w h => exact Site.finite v w h
  | real i => exact Site.real i

def sum_invariants [Fintype U] (d : U → Subgroup (GK K)) (φ : ∀ i, Invariant (d i).subtype)
    (hπ : Continuous π) (he : ∀ g, e (π g) = cyclotomic K p g) (b : ℕ) :
    LTwo (Tate K e b) (collection d hπ) →+ CompactSupport.Circle :=
  localSum (S:=collection d hπ) (T:=Tate K e b) (i:=fun i ↦ (d i).subtype)
    (fun _ ↦ on_roots (fun g ↦ he g.val)) φ

/-- Exactness at the local second cohomology groups for roots of unity. -/
def RightEnd (I : Invariants K) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)) (φ : ∀ i, Invariant (d i).subtype),
      (∀ i, Invariants.At I R (f i) (d i) (φ i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]), FiniteLevels e → ∀ he : ∀ g, e (π g) = cyclotomic K p g,
      ∀ b, 0 < b →
        (sum_invariants d φ q.quotient.continuous he b).ker =
          (locTwo (Tate K e b) (collection d q.quotient.continuous)).range

/-- Each compact cup pairing admits a scalar duality. No comparison with the
local invariants or with the other scalar map enters this hypothesis. -/
def CompactCups (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)), (∀ i, Site R (f i) (d i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]) (he : FiniteLevels e), (∀ g, e (π g) = cyclotomic K p g) →
      ∀ b, 0 < b →
      ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M),
        ∀ ha : IsLocallyConstant A, (∀ x, p^b • x = (0 : M)) →
        let X := HCThree (Tate K e b) (collection d q.quotient.continuous)
        (∃ r : X →+ CompactSupport.Circle,
          Function.Bijective (dualCup (trace_of_map r) ha (scale_lc (he b)))) ∧
        (∃ s : X →+ CompactSupport.Circle, Function.Bijective (dualThree (trace_of_map s) A))

end BUFM.Primes.Catalogue

end
end


-- Positive.CommonTraceFromExactness
section




/-! # One compact trace for every finite module from independent duality theorems -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {I : Invariants K} {R : Infinity K}

theorem common_trace (h : HilbertClass K) (l : LocalGeneration K)
    (r : RealLocalization K p) (he : RightEnd I p) (cu : CompactCups K p) :
    CompactDuality I p := by
  intro S hs hp R U _ f hf d φ hd G _ _ _ _ π q e hl hc b hb
  let Ω := collection d q.quotient.continuous
  let T := Tate K e b
  haveI := finite_mu K p b
  have hT : IsLocallyConstant T := scale_lc (hl b)
  have hi : DegreeThreeInjective T Ω :=
    degree_three_collection r hs hp q (all_real hf hd) hb hT
      (fun x ↦ Subtype.ext x.property)
  have hk := he S hs hp R f hf d φ hd π q e hl hc b hb
  obtain ⟨t,ht,htv⟩ := trace_of_sum hT hi _ hk
  have hμ (j : U) : NormSymbol.Compatible (T.comp (Ω.i j)) (d j).subtype :=
    on_roots (fun g ↦ hc g.val)
  refine ⟨t,NormSymbol.induces (S:=Ω) (t:=t) (i:=fun j ↦ (d j).subtype) hμ φ htv,?_⟩
  intro M _ _ A ha hm
  obtain ⟨⟨z,hz⟩,⟨y,hy⟩⟩ := cu S hs hp R f hf d (fun j ↦ site_of_at (hd j))
    π q e hl hc b hb M A ha hm
  letI : Finite (M →+ Mu K p b) :=
    Finite.of_injective (fun f : M →+ Mu K p b ↦ (f : M → Mu K p b)) DFunLike.coe_injective
  letI := h_one_finite h l hs q (dual_lc ha hT)
  exact ht.duality ⟨_,hz⟩ ⟨_,hy⟩

end BUFM.Primes.Catalogue

end
end


-- Positive.CompactCupDirection
section


/-! # Turning the compact support duality map around on finite groups -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {I : Invariants K} {R : Infinity K}
namespace CompactFirst

variable [AddCommGroup U]

def transpose (f : M →+ U →+ CompactSupport.Circle) : U →+ M →+ CompactSupport.Circle where
  toFun x := (evaluate x).comp f
  map_zero' := AddMonoidHom.ext fun y ↦ (f y).map_zero
  map_add' x y := AddMonoidHom.ext fun a ↦ (f a).map_add x y

/-- When the second group is finite, the isomorphism provided by
compact support duality implies the isomorphism in the other direction. -/
theorem of_transpose [Finite M] (f : M →+ U →+ CompactSupport.Circle)
    (h : Function.Bijective (transpose f)) : Function.Bijective f := by
  have h₁ : Function.Injective f := by
    intro a b hab
    apply detects
    ext χ
    obtain ⟨x,rfl⟩ := h.2 χ
    exact DFunLike.congr_fun hab x
  obtain ⟨g,hg⟩ := circle_bound (AlgebraicClosure ℚ) M
  letI := Finite.of_injective g hg
  letI := Finite.of_injective _ h.1
  obtain ⟨l,hl⟩ := circle_bound (AlgebraicClosure ℚ) U
  letI := Finite.of_injective l hl
  have e : Nat.card M = Nat.card (U →+ CompactSupport.Circle) := by
    rw [dual_order U,← dual_order M]
    exact (Nat.card_congr (Equiv.ofBijective _ h)).symm
  exact (Nat.bijective_iff_injective_and_card f).mpr ⟨h₁,e⟩
end CompactFirst
end BUFM.Primes.Catalogue

end
end


-- Positive.CompactCupCoefficients
section


/-! # The bounded character group for the two global dualities -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {I : Invariants K} {R : Infinity K}
namespace CompactFirst

abbrev Target (p b : ℕ) := Tors p b CompactSupport.Circle

def forget (p b : ℕ) (M : Type u) [AddCommGroup M] :
    (M →+ Target p b) →+ (M →+ CompactSupport.Circle) where
  toFun f := (Target p b).subtype.comp f
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fact p.Prime] in
theorem forget_bijective (h : ∀ x : M, p^b • x = 0) : Function.Bijective (forget p b M) := by
  constructor
  · intro f g hf
    exact AddMonoidHom.ext fun x ↦ Subtype.ext (DFunLike.congr_fun hf x)
  intro f
  refine ⟨f.codRestrict (Target p b) (fun x ↦ ?_),rfl⟩
  change p^b • f x = 0
  rw [← map_nsmul,h,map_zero]

omit [Fact p.Prime] [NumberField K] in
theorem dual_killed (x : M →+ Mu K p b) : p^b • x = 0 := by
  apply AddMonoidHom.ext
  intro m
  rw [AddMonoidHom.nsmul_apply]
  exact Subtype.ext (show p^b • (x m).val = 0 from (x m).property)

omit [NumberField K] in
theorem one_killed (x : Segment.HOne (dual A (Tate K e b))) : p^b • x = 0 := by
  obtain ⟨y,rfl⟩ := onto _ _ x
  rw [← map_nsmul]
  refine (congrArg (qOne _) ?_).trans (map_zero _)
  apply Subtype.ext
  funext g
  exact dual_killed (y.val g)

omit [NumberField K] [TopologicalSpace G] in
theorem invariants_killed (x : invariants (dual A (Tate K e b))) : p^b • x = 0 :=
  Subtype.ext (dual_killed x.val)
end CompactFirst
end BUFM.Primes.Catalogue

end
end


-- Positive.CompactCupsWithOneTrace
section


/-! # The finite coefficient cases of compact support duality -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {I : Invariants K} {R : Infinity K}
namespace CompactFirst

variable {Ω : Places G U} {D : Action G (Mu K p b)}
variable [IsTopologicalGroup G]

/-- The cup product is written on cochains, with the compact factor
first. Use the same degree-three functional for both pairings. -/
structure Perfect (Ω : Places G U) (ha : IsLocallyConstant A) (hd : IsLocallyConstant D) where
  tr : HCThree D Ω →+ Target p b
  two : HcTwo A Ω ≃+ (Segment.HOne (dual A D) →+ Target p b)
  three : HCThree A Ω ≃+ (invariants (dual A D) →+ Target p b)
  at_two : ∀ (x : compactCycles A Ω) (y : cocycles (dual A D)),
    two (qc A Ω x) (qOne (dual A D) y) =
      tr (qThree D Ω ⟨cup A D Ω x.val y.val,compact_product ha hd x.property y.property⟩)
  at_three : ∀ (x : thirdCycles A Ω) (y : invariants (dual A D)),
    three (qThree A Ω x) y = tr (qThree D Ω ⟨pushThree y.val x.val,pushThree_cycle y x.property⟩)

variable {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}

def Perfect.extend (H : Perfect Ω ha hd) :=
  trace_of_map ((Target p b).subtype.comp H.tr)

omit [NumberField K] [Fact p.Prime] in
theorem Perfect.second (H : Perfect Ω ha hd) :
    transpose (dualCup H.extend ha hd) =
      (forget p b _).comp H.two.toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := onto _ _ x
  apply AddMonoidHom.ext
  intro y
  obtain ⟨y,rfl⟩ := onto _ _ y
  change dualCup H.extend ha hd (qOne (dual A D) y) (qc A Ω x) =
    (H.two (qc A Ω x) (qOne (dual A D) y)).val
  rw [dualCup_apply,H.at_two]
  rfl

omit [NumberField K] [Fact p.Prime] in
theorem Perfect.third (H : Perfect Ω ha hd) :
    dualThree H.extend A = (forget p b _).comp H.three.toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := onto _ _ x
  apply AddMonoidHom.ext
  intro y
  change dualThree H.extend A (qThree A Ω x) y = (H.three (qThree A Ω x) y).val
  rw [three_on_cycles,H.at_three]
  rfl
end CompactFirst
end BUFM.Primes.Catalogue

end
end


-- Positive.CompactDualityOnFiniteModules
section


/-! # Cohomological duality with the compact factor first -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {I : Invariants K} {R : Infinity K}
namespace CompactFirst

/-- Lim12, Theorem 4.2.6 on finite modules, in degrees two and
three. The trace takes values in the p^b-torsion of the character
group. The archimedean terms are real Tate cochains. In degrees two
and three of the cone only their nonnegative part occurs. -/
def Duality (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)), (∀ i, Site R (f i) (d i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]) (he : FiniteLevels e), (∀ g, e (π g) = cyclotomic K p g) →
      ∀ b, 0 < b →
      ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M),
        ∀ ha : IsLocallyConstant A, (∀ x, p^b • x = (0 : M)) →
        Nonempty (Perfect (collection d q.quotient.continuous) ha
          (A:=A) (D:=Tate K e b) (scale_lc (he b)))

theorem Duality.cups (H : Duality K p) (h : HilbertClass K) (l : LocalGeneration K) :
    CompactCups K p := by
  intro S hs hp R U _ f hf d hd G _ _ _ _ π q e hl hc b hb M _ _ A ha hm
  obtain ⟨Y⟩ := H S hs hp R f hf d hd π q e hl hc b hb M A ha hm
  haveI := finite_mu K p b
  letI : Finite (M →+ Mu K p b) :=
    Finite.of_injective (fun f : M →+ Mu K p b ↦ (f : M → Mu K p b)) DFunLike.coe_injective
  have hT : IsLocallyConstant (Tate K e b) := scale_lc (hl b)
  letI := h_one_finite h l hs q (dual_lc ha hT)
  let r := (Target p b).subtype.comp Y.tr
  refine ⟨⟨r,of_transpose _ ?_⟩,⟨r,?_⟩⟩
  · rw [show trace_of_map r = Y.extend from rfl,Y.second]
    exact (forget_bijective (p:=p) (b:=b) (M:=Segment.HOne (dual A (Tate K e b)))
      (one_killed (K:=K) (A:=A) (e:=e) (b:=b))).comp Y.two.bijective
  · rw [show trace_of_map r = Y.extend from rfl,Y.third]
    exact (forget_bijective (p:=p) (b:=b) (M:=↥(invariants (dual A (Tate K e b))))
      (invariants_killed (K:=K) (A:=A) (e:=e) (b:=b))).comp Y.three.bijective
end CompactFirst
end BUFM.Primes.Catalogue

end
end


-- Positive.CompactCupHomotopy
section


/-! # Exchanging the compact and global factors in degrees two and one -/
noncomputable section
namespace BUFM.CompactSupport.Segment.Lim
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
variable {G V M W : Type u} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
    {y : G → M →+ W} {a : Cochain S M}

/-- The compact factor is second. Here the local coordinate is in the
convention with positive restriction in the cone differential. -/
def rightCup (A : Action G M) (S : Places G V) (y : G → M →+ W) (a : Cochain S M) :
    Third S W :=
  (fun g h k ↦ y g (A g (a.1 h k)),
   fun v g h ↦ -y (S.i v g) (A (S.i v g) (a.2 v h)))

def primitive (y : G → M →+ W) (f : G → G → M) (g h : G) := y (g*h) (f g h)

theorem derivation (hy : Z₁ (dual A D) y) (g h : G) (x : M) :
    D g (y h x) = y (g*h) (A g x) - y g (A g x) := by
  rw [hy.rule,AddMonoidHom.add_apply,dual_eval,add_sub_cancel_left]

theorem global_identity (ha : Cycle A S a) (hy : Z₁ (dual A D) y) (g h k : G) :
    cup₂ A D a.1 y g h k - y g (A g (a.1 h k)) =
      d₂ D (primitive y a.1) g h k := by
  have e := congrArg (y (g*h*k)) (ha.closed g h k)
  simp only [d₂,map_sub,map_add,map_zero] at e
  have z : dual A D (g*h) (y k) (a.1 g h) =
      y (g*h*k) (a.1 g h) - y (g*h) (a.1 g h) := by
    rw [hy.rule (g*h) k,AddMonoidHom.add_apply,add_sub_cancel_left]
  rw [cup₂,z,d₂,primitive,primitive,primitive,primitive,derivation hy,← mul_assoc]
  linear_combination (norm := abel) -e

theorem local_identity (ha : Cycle A S a) (hy : Z₁ (dual A D) y)
    (v : V) (g h : S.D v) :
    dual A D (S.i v g) (y (S.i v h)) (a.2 v g) -
      (-y (S.i v g) (A (S.i v g) (a.2 v h))) =
      primitive y a.1 (S.i v g) (S.i v h) -
        d₁ (D.comp (S.i v)) (fun t ↦ y (S.i v t) (a.2 v t)) g h := by
  rw [primitive,← ha.compatible,d₁,d₁,MonoidHom.comp_apply,MonoidHom.comp_apply,
    map_mul,derivation hy,map_sub,map_add,hy.rule,AddMonoidHom.add_apply]
  abel

end BUFM.CompactSupport.Segment.Lim

end
end


-- Positive.CupInterchangeOnCohomology
section



/-! # The homotopy has locally constant components -/
noncomputable section
namespace BUFM.CompactSupport.Segment.Lim
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
variable {G V M W : Type u} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
    {y : G → M →+ W} {a : Cochain S M}

variable [IsTopologicalGroup G]

theorem exchange (ha : Cycle A S a) (hy : Z₁ (dual A D) y) :
    cup A D S a y - rightCup A S y a ∈ thirdBounds D S := by
  refine ⟨primitive y a.1,?_,fun v g ↦ y (S.i v g) (a.2 v g),?_,?_⟩
  · exact ((hy.1.comp_continuous (continuous_fst.mul continuous_snd)).prodMk
      ha.global_lc).comp (fun z ↦ z.1 z.2)
  · intro v
    exact ((hy.1.comp_continuous (S.cont v)).prodMk (ha.local_lc v)).comp
      (fun z ↦ z.1 z.2)
  · exact Prod.ext (funext fun g ↦ funext fun h ↦ funext (global_identity ha hy g h))
      (funext fun v ↦ funext fun g ↦ funext (local_identity ha hy v g))

theorem right_cycle (hA : IsLocallyConstant A) (hD : IsLocallyConstant D)
    (ha : Cycle A S a) (hy : Z₁ (dual A D) y) :
    rightCup A S y a ∈ thirdCycles D S := by
  obtain ⟨f,hf,z,hz,h⟩ := exchange ha hy
  have h₁ : cup A D S a y ∈ thirdCycles D S := compact_product hA hD ha hy
  have h₂ : cup A D S a y - rightCup A S y a ∈ thirdCycles D S :=
    h.symm ▸ (show dCompact D S f z ∈ thirdCycles D S from compact_third hD hf hz)
  simpa using (thirdCycles D S).sub_mem h₁ h₂

theorem same_class (hA : IsLocallyConstant A) (hD : IsLocallyConstant D)
    (ha : Cycle A S a) (hy : Z₁ (dual A D) y) :
    qThree D S ⟨cup A D S a y,compact_product hA hD ha hy⟩ =
      qThree D S ⟨rightCup A S y a,right_cycle hA hD ha hy⟩ :=
  (same_iff _ _).mpr (exchange ha hy)

end BUFM.CompactSupport.Segment.Lim

end
end


-- Positive.ShiftedConeDifferentials
section



/-! # The shifted mapping cone with negative restriction as in Lim, Definition 4.2.1 -/
noncomputable section
namespace BUFM.CompactSupport.Segment.Lim
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
variable {G V M W : Type u} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
    {y : G → M →+ W} {a : Cochain S M}

def deltaOne (A : Action G M) (S : Places G V) (f : G → M) (z : V → M) : Cochain S M :=
  (d₁ A f,fun v g ↦ -f (S.i v g) - d₀ (A.comp (S.i v)) (z v) g)

def deltaTwo (A : Action G M) (S : Places G V) (f : G → G → M) (z : LocalOne S M) :
    Third S M :=
  (d₂ A f,fun v g h ↦ -f (S.i v g) (S.i v h) - d₁ (A.comp (S.i v)) (z v) g h)

theorem in_degree_one (f : G → M) (z : V → M) :
    sign _ _ (deltaOne A S f z) = boundary A S f (-z) := by
  refine Prod.ext rfl ?_
  funext v g
  change -(-f (S.i v g) - d₀ (A.comp (S.i v)) (z v) g) =
    f (S.i v g) - d₀ (A.comp (S.i v)) (-z v) g
  rw [d₀,d₀,map_neg]
  abel

theorem in_degree_two (f : G → G → M) (z : LocalOne S M) :
    sign _ _ (deltaTwo A S f z) = dCompact A S f (-z) := by
  refine Prod.ext rfl ?_
  funext v g h
  change -(-f (S.i v g) (S.i v h) - d₁ (A.comp (S.i v)) (z v) g h) =
    f (S.i v g) (S.i v h) - d₁ (A.comp (S.i v)) (-z v) g h
  simp only [d₁,Pi.neg_apply,map_neg]
  abel

theorem second_boundaries :
    a ∈ changed (boundaries A S) ↔
    ∃ f, IsLocallyConstant f ∧ ∃ z, a = deltaOne A S f z := by
  constructor
  · rintro ⟨f,hf,z,h⟩
    refine ⟨f,hf,-z,(sign _ _).injective ?_⟩
    rw [in_degree_one,neg_neg]
    exact h
  · rintro ⟨f,hf,z,rfl⟩
    exact ⟨f,hf,-z,in_degree_one _ _⟩

theorem third_boundaries {t : Third S M} :
    t ∈ changed (thirdBounds A S) ↔
    ∃ f, LC₂ f ∧ ∃ z : LocalOne S M, (∀ v, IsLocallyConstant (z v)) ∧
      t = deltaTwo A S f z := by
  constructor
  · rintro ⟨f,hf,z,hz,h⟩
    refine ⟨f,hf,-z,fun v ↦ (hz v).neg,(sign _ _).injective ?_⟩
    rw [in_degree_two,neg_neg]
    exact h
  · rintro ⟨f,hf,z,hz,rfl⟩
    exact ⟨f,hf,-z,fun v ↦ (hz v).neg,in_degree_two _ _⟩

end BUFM.CompactSupport.Segment.Lim

end
end


-- Positive.ShiftedConeClasses
section


/-! # Continuous cycles in the two degrees of the compact duality pairing -/
noncomputable section
namespace BUFM.CompactSupport.Segment.Lim
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
variable {G V M W : Type u} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
    {y : G → M →+ W} {a : Cochain S M}

abbrev two (A : Action G M) (S : Places G V) :=
  inCoordinates (boundaries A S) (compactCycles A S)
abbrev three (A : Action G M) (S : Places G V) :=
  inCoordinates (thirdBounds A S) (thirdCycles A S)

theorem second_cycles :
    a ∈ changed (compactCycles A S) ↔
    LC₂ a.1 ∧ (∀ v, IsLocallyConstant (a.2 v)) ∧ deltaTwo A S a.1 a.2 = 0 := by
  constructor
  · intro h
    change Cycle A S (a.1,-a.2) at h
    refine ⟨h.global_lc,fun v ↦ ?_,Prod.ext
      (funext fun g ↦ funext fun k ↦ funext (h.closed g k)) ?_⟩
    · simpa only [Pi.neg_apply,neg_neg] using (h.local_lc v).neg
    funext v g k
    have e := h.compatible v g k
    change -a.1 (S.i v g) (S.i v k) - d₁ (A.comp (S.i v)) (a.2 v) g k = 0
    simp only [d₁,Pi.neg_apply,map_neg] at e ⊢
    rw [← e]
    abel
  · rintro ⟨hf,hz,he⟩
    refine ⟨hf,fun v ↦ (hz v).neg,fun g k l ↦ ?_,fun v g k ↦ ?_⟩
    · exact congrArg (fun x : Third S M ↦ x.1 g k l) he
    have e := congrArg (fun x : Third S M ↦ x.2 v g k) he
    change -a.1 (S.i v g) (S.i v k) - d₁ (A.comp (S.i v)) (a.2 v) g k = 0 at e
    change d₁ (A.comp (S.i v)) (-a.2 v) g k = a.1 (S.i v g) (S.i v k)
    apply neg_injective
    rw [sub_eq_zero.mp e]
    simp only [d₁,Pi.neg_apply,map_neg]
    abel

theorem third_cycles {t : Third S M} :
    t ∈ changed (thirdCycles A S) ↔ LC₃ t.1 ∧ (∀ v, LC₂ (t.2 v)) ∧
      (∀ g h k l, d₃ A t.1 g h k l = 0) ∧ ∀ v g h k,
        -t.1 (S.i v g) (S.i v h) (S.i v k) - d₂ (A.comp (S.i v)) (t.2 v) g h k = 0 := by
  constructor
  · intro h
    change ThirdCycle A S (t.1,-t.2) at h
    refine ⟨h.global_lc,fun v ↦ ?_,h.closed,fun v g j k ↦ ?_⟩
    · have hz : IsLocallyConstant (-Function.uncurry (t.2 v)) := h.local_lc v
      simpa using hz.neg
    have e := h.compatible v g j k
    simp only [d₂,Pi.neg_apply,map_neg] at e ⊢
    rw [← e]
    abel
  · rintro ⟨hf,hz,he,hl⟩
    refine ⟨hf,fun v ↦ (hz v).neg,he,fun v g j k ↦ ?_⟩
    change d₂ (A.comp (S.i v)) (-t.2 v) g j k = t.1 (S.i v g) (S.i v j) (S.i v k)
    apply neg_injective
    rw [sub_eq_zero.mp (hl v g j k)]
    simp only [d₂,Pi.neg_apply,map_neg]
    abel

end BUFM.CompactSupport.Segment.Lim

end
end


-- Positive.CupWithCompactSecond
section


/-! # Cup products in the coordinates of the shifted cone -/
noncomputable section
namespace BUFM.CompactSupport.Segment.Lim
open CompactSupport CompactSupport.Segment
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
variable {G V M W : Type u} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}
    {y : G → M →+ W} {a : Cochain S M}

variable [IsTopologicalGroup G] (hA : IsLocallyConstant A) (hD : IsLocallyConstant D)

abbrev clsTwo (A : Action G M) (S : Places G V) :=
  cl (changed (boundaries A S)) (changed (compactCycles A S))
abbrev clsThree (A : Action G M) (S : Places G V) :=
  cl (changed (thirdBounds A S)) (changed (thirdCycles A S))

/-- The first cochain has degree one. Its degree accounts for the minus
sign in the local part. -/
def cupOne (x : changed (compactCycles A S)) (z : cocycles (dual A D)) :
    changed (thirdCycles D S) :=
  reverse _ ⟨rightCup A S z.val (forward _ x).val,
    right_cycle hA hD (forward _ x).property z.property⟩

def cupZero (x : changed (thirdCycles A S)) (z : invariants (dual A D)) :
    changed (thirdCycles D S) :=
  reverse _ ⟨pushThree z.val (forward _ x).val,pushThree_cycle z (forward _ x).property⟩

theorem cup_one_formula (x : changed (compactCycles A S)) (z : cocycles (dual A D)) :
    (cupOne hA hD x z).val =
    (fun g h k ↦ z.val g (A g (x.val.1 h k)),
     fun v g h ↦ -z.val (S.i v g) (A (S.i v g) (x.val.2 v h))) := by
  refine Prod.ext rfl ?_
  funext v g h
  change -(-z.val (S.i v g) (A (S.i v g) (-x.val.2 v h))) = _
  rw [neg_neg,map_neg,map_neg]

omit [IsTopologicalGroup G] in
theorem cup_zero_formula (x : changed (thirdCycles A S)) (z : invariants (dual A D)) :
    (cupZero x z).val = pushThree z.val x.val := by
  refine Prod.ext rfl ?_
  funext v g h
  change -z.val (-x.val.2 v g h) = _
  rw [map_neg,neg_neg]
  rfl

theorem compare_one (x : compactCycles A S) (z : cocycles (dual A D)) :
    identify (thirdBounds D S) (thirdCycles D S)
      (clsThree D S (cupOne hA hD (reverse _ x) z)) =
    qThree D S ⟨cup A D S x.val z.val,compact_product hA hD x.property z.property⟩ := by
  rw [identify_apply,same_class hA hD x.property z.property]
  unfold cupOne
  rw [forward_reverse]
  congr 1
  apply Subtype.ext
  change rightCup A S z.val (forward _ (reverse _ x)).val = _
  rw [forward_reverse]

omit [IsTopologicalGroup G] in
theorem compare_zero (x : thirdCycles A S) (z : invariants (dual A D)) :
    identify (thirdBounds D S) (thirdCycles D S) (clsThree D S (cupZero (reverse _ x) z)) =
    qThree D S ⟨pushThree z.val x.val,pushThree_cycle z x.property⟩ := by
  rw [identify_apply]
  unfold cupZero
  rw [forward_reverse]
  congr 1
  apply Subtype.ext
  change pushThree z.val (forward _ (reverse _ x)).val = _
  rw [forward_reverse]

end BUFM.CompactSupport.Segment.Lim

end
end


-- Positive.PrimaryTorsionInCompactDuality
section


/-! # Reduction of the p-primary trace to bounded torsion -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {Ω : Places G U} {D : Action G (Mu K p b)}

namespace CompactSecond
open CompactFirst

/-- The p-primary subgroup of the discrete group of rational classes. -/
abbrev primary (p : ℕ) [Fact p.Prime] :=
  AddCommGroup.primaryComponent CompactSupport.Circle p

def boundedCharacters (h : ∀ m : M, p^b • m = 0) :
    (M →+ primary p) ≃+ (M →+ Target p b) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun f : M →+ primary p ↦
      ((primary p).subtype.comp f).codRestrict (Target p b) (fun x ↦ by
        change p^b • (f x).val = 0
        rw [← AddSubgroup.coe_nsmul,← map_nsmul,h,map_zero]
        rfl)) (fun _ _ ↦ rfl))
    (by
      constructor
      · exact fun _ _ he ↦ AddMonoidHom.ext fun x ↦ Subtype.ext
          (congrArg (fun z : Target p b ↦ z.val) (DFunLike.congr_fun he x))
      intro f
      refine ⟨((Target p b).subtype.comp f).codRestrict (primary p) (fun x ↦ ?_),rfl⟩
      exact exists_addOrderOf_eq_prime_pow_iff.mpr ⟨b,(f x).property⟩)

omit [Fact p.Prime] [NumberField K] in
theorem third_killed (x : HCThree D Ω) : p^b • x = 0 := by
  obtain ⟨y,rfl⟩ := onto _ _ x
  rw [← map_nsmul]
  refine (congrArg (qThree _ _) ?_).trans (map_zero _)
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · funext g h k
    let t := y.val.1 g h k
    exact Subtype.ext (show p^b • t.val = 0 from t.property)
  · funext v g h
    let t := y.val.2 v g h
    exact Subtype.ext (show p^b • t.val = 0 from t.property)

end CompactSecond
end BUFM.Primes.Catalogue

end
end


-- Positive.LimMiddleArrow
section


/-! # The middle morphism in Lim, Theorem 4.2.6, in degrees two and three -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {Ω : Places G U} {D : Action G (Mu K p b)}

namespace CompactSecond
open CompactFirst

variable [IsTopologicalGroup G] {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}

/-- The compact cochains are the second factor. In degree two the
interchange sign of the factors, of degrees one and two, is positive.
In degree three the global factor has degree zero. -/
structure Middle (Ω : Places G U) (ha : IsLocallyConstant A) (hd : IsLocallyConstant D) where
  trace : Lim.three D Ω →+ primary p
  atTwo : Lim.two A Ω ≃+ (Segment.HOne (dual A D) →+ primary p)
  atThree : Lim.three A Ω ≃+ (invariants (dual A D) →+ primary p)
  one : ∀ x (y : cocycles (dual A D)),
    atTwo (Lim.clsTwo A Ω x) (qOne (dual A D) y) =
      trace (Lim.clsThree D Ω (Lim.cupOne ha hd x y))
  zero : ∀ x (y : invariants (dual A D)),
    atThree (Lim.clsThree A Ω x) y =
      trace (Lim.clsThree D Ω (Lim.cupZero x y))

def Middle.bounded (H : Middle Ω ha hd) : CompactFirst.Perfect Ω ha hd where
  tr := boundedCharacters (third_killed (D:=D) (Ω:=Ω))
    (H.trace.comp (Lim.identify _ _).symm.toAddMonoidHom)
  two := ((Lim.identify _ _).symm.trans H.atTwo).trans
    (boundedCharacters (by
      intro x
      obtain ⟨y,rfl⟩ := onto _ _ x
      rw [← map_nsmul]
      refine (congrArg (qOne _) ?_).trans (map_zero _)
      apply Subtype.ext
      funext g
      exact dual_killed (y.val g)))
  three := ((Lim.identify _ _).symm.trans H.atThree).trans
    (boundedCharacters fun x ↦ Subtype.ext (dual_killed x.val))
  at_two x y := by
    apply Subtype.ext
    change (H.atTwo ((Lim.identify _ _).symm (qc A Ω x)) (qOne (dual A D) y)).val =
      (H.trace ((Lim.identify _ _).symm (qThree D Ω
      ⟨cup A D Ω x.val y.val,compact_product ha hd x.property y.property⟩))).val
    rw [Lim.inverse_apply,H.one,← Lim.compare_one ha hd x y,AddEquiv.symm_apply_apply]
  at_three x y := by
    apply Subtype.ext
    change (H.atThree ((Lim.identify _ _).symm (qThree A Ω x)) y).val =
      (H.trace ((Lim.identify _ _).symm (qThree D Ω
      ⟨pushThree y.val x.val,pushThree_cycle y x.property⟩))).val
    rw [Lim.inverse_apply,H.zero,← Lim.compare_zero x y,AddEquiv.symm_apply_apply]

end CompactSecond
end BUFM.Primes.Catalogue

end
end


-- Positive.ShiftedConeDuality
section


/-! # Compact support duality with the published signs and order of factors -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {Ω : Places G U} {D : Action G (Mu K p b)}

namespace CompactSecond
open CompactFirst

/-- Finite coefficients in the shifted cone of restriction, with Tate
cochains at real places. Only the trace composite on finite roots of
unity is required. The homotopy and change of signs are proved below
the input. -/
def Shifted (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)), (∀ i, Site R (f i) (d i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]) (he : FiniteLevels e), (∀ g, e (π g) = cyclotomic K p g) →
      ∀ b, 0 < b →
      ∀ (M : Type u) [AddCommGroup M] [Finite M] (A : Action G M),
        ∀ ha : IsLocallyConstant A, (∀ x, p^b • x = (0 : M)) →
        Nonempty (Middle (collection d q.quotient.continuous) ha
          (A:=A) (D:=Tate K e b) (scale_lc (he b)))

theorem Shifted.compact (H : Shifted K p) : CompactFirst.Duality K p := by
  intro S hs hp R U _ f hf d hd G _ _ _ _ π q e hl hc b hb M _ _ A ha hm
  obtain ⟨Y⟩ := H S hs hp R f hf d hd π q e hl hc b hb M A ha hm
  exact ⟨Y.bounded⟩

end CompactSecond
end BUFM.Primes.Catalogue

end
end


-- Positive.TheInvariantIdentityInTheTateDual
section




/-! # The invariant identity and the action on a full group of roots of unity -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 320000
variable {G K M U : Type u} [Group G] [TopologicalSpace G] [Field K] [NumberField K]
    {S : Set (Place K)} {π : GK K →* G}
    {p b : ℕ} [Fact p.Prime] {e : G →* ℤ_[p]} [AddCommGroup M] {A : Action G M}
    {I : Invariants K} {R : Infinity K}

namespace FinalArrow

omit [TopologicalSpace G] in
theorem id_fixed (A : Action G M) :
    AddMonoidHom.id M ∈ invariants (dual A A) := by
  rw [mem_invariants]
  intro g
  apply AddMonoidHom.ext
  intro x
  have he := dual_eval A A g (AddMonoidHom.id M) (A g⁻¹ x)
  have h : A g (A g⁻¹ x) = x := by
    change (A g * A g⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  rw [h,AddMonoidHom.id_apply,h] at he
  exact he

def identityAt (A : Action G M) : invariants (dual A A) :=
  ⟨AddMonoidHom.id M,id_fixed A⟩

theorem scalar_of_cyclic [IsAddCyclic M] (f : M →+ M) :
    ∃ a : ℤ, ∀ x : M, f x = a • x := by
  obtain ⟨u,hu⟩ := IsAddCyclic.exists_generator (α:=M)
  obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp (hu (f u))
  refine ⟨a,fun x ↦ ?_⟩
  obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hu x)
  rw [map_zsmul,← ha,zsmul_comm]

theorem scalar_on_roots (f : Mu K p b →+ Mu K p b) :
    ∃ a : ℤ, ∀ x : Mu K p b, f x = a • x := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p^b)
  let E := NormSymbol.identify hζ
  haveI : IsAddCyclic (Mu K p b) := isAddCyclic_of_surjective E E.surjective
  exact scalar_of_cyclic f

end FinalArrow
end BUFM.Primes.Catalogue

end
end
