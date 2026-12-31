import CoreBatch10750
import CoreBatch00693
import CoreBatch00487
import CoreBatch00513
import CoreBatch00340
import CoreBatch00756


-- LastTrace
section


/-! # The trace on the third compact group from the exact last arrow -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 380000
namespace CompactSecond.FiniteRing
open CompactFirst
open scoped Classical
namespace Detection

open PositiveBG.PlaceRing.DirectArtin
variable {p b : ℕ} [Fact p.Prime]
variable {G U K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field K] [NumberField K] {Ω : Places G U} {D : Action G (Mu K p b)}

omit [NumberField K] [IsTopologicalGroup G] [Fact p.Prime] in
theorem injective_trace (t : ClassTrace D Ω) (ht : DetectsThree t) :
    ∃ r : HCThree D Ω →+ CompactSupport.Circle, Function.Injective r := by
  let r := (qThree D Ω).liftOfSurjective (onto _ _) ⟨t.inv,fun _ h ↦ kills_three t h⟩
  have e (a : thirdCycles D Ω) : r (qThree D Ω a) = t.inv a := by simp [r]
  refine ⟨r,?_⟩
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a,rfl⟩ := (show Function.Surjective (qThree D Ω) from onto _ _) z
  exact ht a ((e a).symm.trans hz)

variable {J : Invariants K} {R : Infinity K} {f : U → Place K ⊕ R.W}
    {d : U → Subgroup (GK K)} {S : Set (Place K)} {π : GK K →* G}
    {e : G →* ℤ_[p]}

theorem from_last [T2Space G] [Fintype U] (hR : RealLocalization K p)
    (hJ : RightEnd J p) (hs : S.Finite) (hp : ContainsP S p)
    (hf : Invariants.Enumeration S R f) (hd : ∀ i, Site R (f i) (d i))
    (q : Restricted S π) (hl : FiniteLevels e) (hc : ∀ g, e (π g) = cyclotomic K p g)
    (hb : 0 < b) :
    ∃ r : HCThree (Tate K e b) (collection d q.quotient.continuous) →+ CompactSupport.Circle,
      Function.Injective r := by
  have chooseAt (x : Place K ⊕ R.W) (H : Subgroup (GK K)) (h : Site R x H) :
      ∃ φ, J.At R x H φ := by
    cases h with
    | finite v w he => exact ⟨_,.finite v w he⟩
    | real i => exact ⟨_,.real i⟩
  choose φ hφ using fun i ↦ chooseAt _ _ (hd i)
  let Ω := collection d q.quotient.continuous
  let T := Tate K e b
  haveI := finite_mu K p b
  have hT : IsLocallyConstant T := scale_lc (hl b)
  have hi : DegreeThreeInjective T Ω :=
    degree_three_collection hR hs hp q (all_real hf hφ) hb hT
      (fun x ↦ Subtype.ext x.property)
  have hk := hJ S hs hp R f hf d φ hφ π q e hl hc b hb
  obtain ⟨t,ht,_⟩ := trace_of_sum hT hi _ hk
  exact injective_trace t ht

end Detection
end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end

end


-- DetectingCups
section



/-! # Nondegeneracy of the two finite products suffices -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
namespace CompactSecond.FiniteRing
open CompactFirst
variable {p b : ℕ} [Fact p.Prime]
variable {G M U K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [Field K] {A : Action G M} {D : Action G (Mu K p b)}
    {Ω : Places G U} {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}
variable [NumberField K] {e : G →* ℤ_[p]}
open Infinite Detection
open PositiveBG.PlaceRing.DirectArtin

def DetectionAt (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)), (∀ i, Site R (f i) (d i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]), FiniteLevels e → ∀ _hc : ∀ g, e (π g) = cyclotomic K p g,
      let Ω := collection d q.quotient.continuous
      ∀ b : ℕ, 0 < b → ∀ (M : Type u) [AddCommGroup M] [Finite M] [Module (ZMod (p^b)) M]
        (A : Action G M) (ha : IsLocallyConstant A) (ht : IsLocallyConstant (Tate K e b)),
          tests Ω ha ht



theorem DetectionAt.rings (h : DetectionAt K p) (hc : HilbertClass K) (l : LocalGeneration K)
    (hR : RealLocalization K p) {J : Invariants K} (he : RightEnd J p) :
    EachRing K p := by
  intro S hs hp R U _ f hf d hd G _ _ _ _ π q e hl hε Ω b hb
  obtain ⟨r,hr⟩ := from_last hR he hs hp hf hd q hl hε hb
  refine ⟨ringTrace r,?_⟩
  intro M _ _ _ A ha ht
  haveI := finite_mu K p b
  letI : Finite (M →+ Mu K p b) :=
    Finite.of_injective (fun f : M →+ Mu K p b ↦ (f : M → Mu K p b)) DFunLike.coe_injective
  letI := h_one_finite hc l hs q (dual_lc ha ht)
  exact adjoints hr (h S hs hp R f hf d hd π q e hl hε b hb M A ha ht)

end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end

end


-- JrRecAdjoints
section



/-! # From the compact-first linear duality isomorphisms to the two tests

No common trace is presumed even for different coefficients at the same
level. The passage to an injective, common trace is separate.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000


open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
namespace CompactDual
variable {p b : ℕ} [Fact p.Prime]

/-- A compact-first adjoint into the *linear* dual of ordinary cohomology.
The pairing is evaluated on cochain representatives. -/
def HasDual {X Y Z α β : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (p b : ℕ) [Fact p.Prime] [Module (ZMod (p^b)) Y]
    (a : α → X) (c : β → Y) (v : α → β → Z) : Prop :=
  ∃ t : Z →+ ZMod (p^b), ∃ f : X ≃+ Module.Dual (ZMod (p^b)) Y,
    ∀ x y, linearCharacters (X:=Y) (p^b) (f (a x)) (c y) = t (v x y)

def Evaluates {X Y Z α β : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (hy : ∀ y : Y, p^b • y = 0)
    (a : α → X) (c : β → Y) (v : α → β → Z) : Prop :=
  letI : Module (ZMod (p^b)) Y := AddCommGroup.zmodModule hy
  HasDual p b a c v

theorem kernels {X Y Z α β : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    {hy : ∀ y : Y, p^b • y = 0}
    {a : α → X} {c : β → Y} {v : α → β → Z}
    (hs : Function.Surjective a) (ht : Function.Surjective c)
    (h : Evaluates hy a c v) : Both a c v := by
  letI : Module (ZMod (p^b)) Y := AddCommGroup.zmodModule hy
  obtain ⟨t,f,hf⟩ := h
  constructor
  · intro x hx
    apply (f.trans (linearCharacters (X:=Y) (p^b))).injective
    rw [map_zero]
    ext u
    obtain ⟨y,rfl⟩ := ht u
    change linearCharacters (X:=Y) (p^b) (f (a x)) (c y) = 0
    rw [hf,hx,map_zero]
  · intro y hy₀
    by_contra hz
    obtain ⟨χ,hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hz
    let d : Y →+ ZMod (p^b) := (identify (p:=p) (b:=b) hy).symm χ
    obtain ⟨r,hr⟩ := (f.trans (linearCharacters (X:=Y) (p^b))).surjective d
    change linearCharacters (X:=Y) (p^b) (f r) = d at hr
    obtain ⟨x,rfl⟩ := hs r
    have he : d (c y) = 0 := by
      rw [← hr,
        hf,hy₀,map_zero]
    apply hχ
    exact ((identify_value hy χ (c y)).symm.trans (congrArg (fraction _) he)).trans (map_zero _)

/-- Lim–Sharifi, Theorem 4.5.1, first horizontal arrow at degrees
two and three for the finite coefficient ring. -/
def At (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)), (∀ i, Site R (f i) (d i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]), FiniteLevels e → ∀ _hc : ∀ g, e (π g) = cyclotomic K p g,
      let Ω := collection d q.quotient.continuous
      ∀ b : ℕ, 0 < b → ∀ (M : Type u) [AddCommGroup M] [Finite M] [Module (ZMod (p^b)) M]
        (A : Action G M) (ha : IsLocallyConstant A) (ht : IsLocallyConstant (Tate K e b)),
        let D := Tate K e b
        Evaluates (killed_one (A:=A) (D:=D)) (Lim.clsTwo A Ω) (qOne (dual A D))
          (fun x y ↦ Lim.clsThree D Ω (first ha ht x y)) ∧
        Evaluates (killed_zero (A:=A) (D:=D)) (Lim.clsThree A Ω)
          (id : invariants (dual A D) → _) (fun x y ↦ Lim.clsThree D Ω (Lim.cupZero x y))

theorem detects {K : Type u} [Field K] [NumberField K] (h : At K p) : DetectionAt K p := by
  intro S hs hp R U _ f hf d hd G _ _ _ _ π q e hl he Ω b hb M _ _ _ A ha ht
  obtain ⟨h₂,h₃⟩ := h S hs hp R f hf d hd π q e hl he b hb M A ha ht
  exact ⟨kernels (onto _ _) (onto _ _) h₂, kernels (onto _ _) Function.surjective_id h₃⟩

end CompactDual
end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.detects

end


-- JrRecLimRestriction
section


/-! Cohomology of the dual of a complex killed by a prime power.  The
complex may be infinite as a set and its terms need not be free.  We write
Hom over the cyclic coefficient ring using additive maps. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

variable {p b : ℕ} [Fact p.Prime]
variable {W X U C Y : Type u} [AddCommGroup W] [AddCommGroup X]
  [AddCommGroup U] [AddCommGroup C] [AddCommGroup Y]

theorem extendAcross (hx : ∀ x : X, p ^ b • x = 0) (j : C →+ X)
    (hj : Function.Injective j) (f : C →+ ZMod (p^b)) :
    ∃ g : X →+ ZMod (p^b), ∀ c, g (j c) = f c := by
  obtain ⟨χ,hχ⟩ :=
    (Module.Baer.of_divisible CompactSupport.Circle).extension_property_addMonoidHom
      j hj ((fraction (p^b)).comp f)
  exact ⟨(identify hx).symm χ,fun c ↦ fraction_injective _
    ((identify_value hx χ (j c)).trans (DFunLike.congr_fun hχ c))⟩

/-- In degree 3-n of Hom(C,R)[-3] the differential has sign (-1)^n. -/
def pre (p b : ℕ) (d : X →+ U) (neg : Bool) :
    (U →+ ZMod (p^b)) →+ (X →+ ZMod (p^b)) :=
  AddMonoidHom.mk' (fun f ↦ if neg then -(f.comp d) else f.comp d) (by
    intro f g
    ext x
    cases neg <;> simp [add_comm])

omit [Fact p.Prime] in
theorem ker_pre (d : W →+ X) (neg : Bool) (f : X →+ ZMod (p^b)) :
    f ∈ (pre p b d neg).ker ↔ ∀ w, f (d w) = 0 := by
  have h : f.comp d = 0 ↔ ∀ w, f (d w) = 0 :=
    ⟨fun e w ↦ DFunLike.congr_fun e w, fun h ↦ AddMonoidHom.ext h⟩
  cases neg <;> simp [AddMonoidHom.mem_ker,pre,h]

omit [Fact p.Prime] in
theorem range_pre (d : X →+ U) (neg : Bool) (f : X →+ ZMod (p^b)) :
    f ∈ (pre p b d neg).range ↔ ∃ g : U →+ ZMod (p^b), f = g.comp d := by
  constructor
  · rintro ⟨g,rfl⟩
    cases neg
    · exact ⟨g,rfl⟩
    exact ⟨-g,rfl⟩
  rintro ⟨g,rfl⟩
  cases neg
  · exact ⟨g,rfl⟩
  exact ⟨-g,by ext x; simp [pre]⟩

theorem range_iff (hu : ∀ u : U, p ^ b • u = 0)
    (d : X →+ U) (neg : Bool) (f : X →+ ZMod (p^b)) :
    f ∈ (pre p b d neg).range ↔ ∀ x, d x = 0 → f x = 0 := by
  rw [range_pre]
  constructor
  · rintro ⟨g,rfl⟩ x hx
    simp [hx]
  intro hf
  let q := d.rangeRestrict
  have hq := AddMonoidHom.rangeRestrict_surjective d
  have hk : q.ker ≤ f.ker := fun x e ↦ hf x (congrArg Subtype.val (show q x = 0 from e))
  let h := q.liftOfSurjective hq ⟨f,hk⟩
  obtain ⟨g,hg⟩ := extendAcross hu d.range.subtype Subtype.val_injective h
  refine ⟨g, AddMonoidHom.ext fun x ↦ ?_⟩
  exact (show h (q x) = f x by simp [h]).symm.trans (hg (q x)).symm

/-- Present cycles as C and their classes as Y. -/
structure Identifies (a : W →+ X) (d : X →+ U) (j : C →+ X) (q : C →+ Y) : Prop where
  complex : ∀ w, d (a w) = 0
  inj : Function.Injective j
  ontoQ : Function.Surjective q
  cycles : ∀ x, d x = 0 ↔ ∃ c, j c = x
  boundaries : ∀ c, q c = 0 ↔ ∃ w, a w = j c

variable {a : W →+ X} {d : X →+ U} {j : C →+ X} {q : C →+ Y}
variable (h : Identifies a d j q) (neg : Bool)

def restriction : (pre p b a neg).ker →+ (Y →+ ZMod (p^b)) :=
  AddMonoidHom.mk' (fun f ↦ q.liftOfSurjective h.ontoQ
    ⟨f.val.comp j, by
      intro c hc
      obtain ⟨w,hw⟩ := (h.boundaries c).mp hc
      change f.val (j c) = 0
      rw [← hw]
      exact (ker_pre a neg _).mp f.property w⟩) (by
      intro f g
      ext y
      obtain ⟨c,rfl⟩ := h.ontoQ y
      simp)

omit [Fact p.Prime] in
theorem restrict_apply (f : (pre p b a neg).ker) (c : C) :
    restriction h neg f (q c) = f.val (j c) := by simp [restriction]


abbrev HomClasses (p b : ℕ) (a : W →+ X) (d : X →+ U) (neg : Bool) :=
  coho (pre p b d (!neg)).range (pre p b a neg).ker

abbrev HomClass (p b : ℕ) (a : W →+ X) (d : X →+ U) (neg : Bool) :=
  cl (pre p b d (!neg)).range (pre p b a neg).ker

omit [Fact p.Prime] in
theorem exact_killed (f : (pre p b a neg).ker)
    (hf : HomClass p b a d neg f = 0) : restriction h neg f = 0 := by
  obtain ⟨g,hg⟩ := (range_pre d (!neg) _).mp ((zero_iff f).mp hf)
  ext y
  obtain ⟨c,rfl⟩ := h.ontoQ y
  rw [restrict_apply, hg, AddMonoidHom.comp_apply,
    (h.cycles (j c)).mpr ⟨c,rfl⟩, map_zero]
  rfl

def descend : HomClasses p b a d neg →+ (Y →+ ZMod (p^b)) :=
  descent (HomClass p b a d neg) (onto _ _) (restriction h neg) (exact_killed h neg)

omit [Fact p.Prime] in
theorem descend_apply (f : (pre p b a neg).ker) (c : C) :
    descend h neg (HomClass p b a d neg f) (q c) = f.val (j c) := by
  rw [descend,descent_apply,restrict_apply]

/-- Universal coefficients by extension to cochains and extension from boundaries. -/
def universal (hx : ∀ x : X, p ^ b • x = 0) (hu : ∀ u : U, p ^ b • u = 0) :
    HomClasses p b a d neg ≃+ (Y →+ ZMod (p^b)) :=
  AddEquiv.ofBijective (descend h neg) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx'
      obtain ⟨f,rfl⟩ := onto _ _ x
      apply (zero_iff _).mpr
      apply (range_iff hu _ _ _).mpr
      intro x hdx
      obtain ⟨c,rfl⟩ := (h.cycles x).mp hdx
      rw [←descend_apply h neg f c]
      exact DFunLike.congr_fun hx' _
    intro φ
    obtain ⟨g,hg⟩ := extendAcross hx j h.inj (φ.comp q)
    have hg' : g ∈ (pre p b a neg).ker := by
      apply (ker_pre _ _ _).mpr
      intro w
      have he : ∃ c, j c = a w := by
        -- Boundaries are cycles by the ordinary complex law.
        exact (h.cycles (a w)).mp (h.complex w)
      obtain ⟨c,hc⟩ := he
      rw [←hc,hg,AddMonoidHom.comp_apply,(h.boundaries c).mpr ⟨w,hc.symm⟩,map_zero]
    refine ⟨HomClass p b a d neg ⟨g,hg'⟩,?_⟩
    ext y
    obtain ⟨c,rfl⟩ := h.ontoQ y
    rw [descend_apply]
    exact hg c)

theorem universal_apply (hx : ∀ x : X, p ^ b • x = 0) (hu : ∀ u : U, p ^ b • u = 0)
    (f : (pre p b a neg).ker) (c : C) :
    universal h neg hx hu (HomClass p b a d neg f) (q c) = f.val (j c) :=
  descend_apply h neg f c

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.universal

end


-- JrRecLimOrdinary
section



/-! Ordinary continuous bar cochains in degrees 0, 1 and 2, with
coefficient transport through an additive isomorphism. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

variable {G T N : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup T] [AddCommGroup N] {A : Action G N}

def transport (e : T ≃+ N) (A : Action G N) : Action G T where
  toFun g := e.symm.toAddMonoidHom.comp ((A g).comp e.toAddMonoidHom)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    change e.symm (A 1 (e x)) = x
    rw [map_one,AddMonoid.End.one_apply,e.symm_apply_apply]
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    change e.symm (A (g*h) (e x)) = e.symm (A g (e (e.symm (A h (e x)))))
    rw [CompactSupport.act_mul,e.apply_symm_apply]

omit [IsTopologicalGroup G] in
theorem transport_lc (e : T ≃+ N) (hA : IsLocallyConstant A) :
    IsLocallyConstant (transport e A) :=
  hA.comp fun f ↦ e.symm.toAddMonoidHom.comp (f.comp e.toAddMonoidHom)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem transport_apply (e : T ≃+ N) (A : Action G N) (g : G) (x : T) :
    e (transport e A g x) = A g (e x) := e.apply_symm_apply _

open CharacterComplex

def j₀ (e : T ≃+ N) (A : Action G N) : invariants A →+ T :=
  e.symm.toAddMonoidHom.comp (invariants A).subtype

def j₁ (e : T ≃+ N) (A : Action G N) : cocycles A →+ one G T :=
  AddMonoidHom.mk' (fun y : cocycles A ↦ (⟨fun g ↦ e.symm (y.val g), y.property.1.comp e.symm⟩ : one G T)) (by
    intro f g
    exact Subtype.ext (funext fun x ↦ map_add e.symm (f.val x) (g.val x)))

omit [IsTopologicalGroup G] in
theorem transported₀ (e : T ≃+ N) (hA : IsLocallyConstant A) (x : T) (g : G) :
    e ((zeroDiff (transport_lc e hA) x).val g) = d₀ A (e x) g := by
  change e (transport e A g x - x) = _
  rw [map_sub,transport_apply]
  rfl

theorem transported₁ (e : T ≃+ N) (hA : IsLocallyConstant A) (x : one G T)
    (g h : G) : e ((oneDiff (transport_lc e hA) x).val g h) = d₁ A (e ∘ x.val) g h := by
  change e (x.val g + transport e A g (x.val h) - x.val (g*h)) = _
  rw [map_sub,map_add,transport_apply]
  rfl

omit [IsTopologicalGroup G] in
theorem zero_classes (e : T ≃+ N) (hA : IsLocallyConstant A) :
    Identifies (0 : T →+ T) (zeroDiff (transport_lc e hA))
      (j₀ e A) (AddMonoidHom.id _) := by
  have hi : Function.Injective (j₀ e A) := fun _ _ h ↦ Subtype.ext (e.symm.injective h)
  refine ⟨fun w ↦ map_zero _,hi, Function.surjective_id,?_,?_⟩
  · intro x
    constructor
    · intro hx
      have hm : e x ∈ invariants A := by
        change d₀ A (e x) = 0
        funext g
        rw [← transported₀ e hA x, hx]
        exact map_zero e
      exact ⟨⟨e x,hm⟩,e.symm_apply_apply x⟩
    rintro ⟨c,rfl⟩
    apply Subtype.ext
    funext g
    apply e.injective
    rw [transported₀ e hA]
    change _ = e 0
    rw [map_zero]
    change d₀ A (e (e.symm c.val)) g = _
    rw [e.apply_symm_apply]
    exact congrFun (show d₀ A c.val = 0 from c.property) g
  intro c
  change c = 0 ↔ ∃ _ : T, 0 = j₀ e A c
  constructor
  · rintro rfl
    exact ⟨0,(map_zero _).symm⟩
  exact fun ⟨_,h⟩ ↦ hi (h.symm.trans (map_zero _).symm)

theorem one_classes (e : T ≃+ N) (hA : IsLocallyConstant A) :
    Identifies (zeroDiff (transport_lc e hA)) (oneDiff (transport_lc e hA))
      (j₁ e A) (qOne A) := by
  constructor
  · intro w
    exact Subtype.ext (funext fun g ↦ funext fun k ↦ d₁_d₀ _ w g k)
  · intro x y h
    exact Subtype.ext (funext fun g ↦ e.symm.injective (congrFun (congrArg Subtype.val h) g))
  · exact onto _ _
  · intro x
    constructor
    · intro hx
      have hm : e ∘ x.val ∈ cocycles A := by
        refine ⟨(show IsLocallyConstant x.val from x.property).comp e,?_⟩
        intro g k
        rw [← transported₁ e hA x,hx]
        exact map_zero _
      exact ⟨⟨e ∘ x.val,hm⟩,Subtype.ext (funext fun g ↦ e.symm_apply_apply (x.val g))⟩
    rintro ⟨c,rfl⟩
    have he : e ∘ (j₁ e A c).val = c.val := funext fun g ↦ e.apply_symm_apply (c.val g)
    apply Subtype.ext
    funext g k
    apply e.injective
    rw [transported₁ e hA,he]
    change _ = e 0
    rw [map_zero]
    exact c.property.2 g k
  intro c
  rw [qOne,zero_iff]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨e.symm w,Subtype.ext (funext fun g ↦ e.injective ?_)⟩
    rw [transported₀ e hA,e.apply_symm_apply]
    exact (congrFun hw g).trans (e.apply_symm_apply _).symm
  rintro ⟨w,hw⟩
  refine ⟨e w,?_⟩
  funext g
  change d₀ A (e w) g = c.val g
  rw [← transported₀ e hA w,hw]
  exact e.apply_symm_apply (c.val g)

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.one_classes

end


-- JrRecLimCone
section



/-! Cone(res)[-1] in the range entering the first two compact duality
isomorphisms.  Its first local term here is exactly degree zero. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

variable {G M V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] {A : Action G M}
open CharacterComplex

abbrev term₁ (G V M : Type u) [TopologicalSpace G] [AddCommGroup M] :=
  (one G M) × (V → M)

def term₂ (Ω : Places G V) (M : Type u) [AddCommGroup M] : AddSubgroup (Cochain Ω M) where
  carrier := {a | LC₂ a.1 ∧ ∀ v, IsLocallyConstant (a.2 v)}
  zero_mem' := ⟨IsLocallyConstant.const _,fun _ ↦ IsLocallyConstant.const _⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,fun v ↦ (hf.2 v).add (hg.2 v)⟩
  neg_mem' hf := ⟨hf.1.neg,fun v ↦ (hf.2 v).neg⟩

/-- Incoming map at compact degree two. At real places the incoming
Tate norm has source in degree -1 and does not enter this map. -/
def δ₁ (Ω : Places G V) (ha : IsLocallyConstant A) :
    term₁ G V M →+ term₂ Ω M :=
  AddMonoidHom.mk' (fun x : term₁ G V M ↦ (⟨Lim.deltaOne A Ω x.1.val x.2,
    d_one_lc ha x.1.property,fun v ↦
      ((show IsLocallyConstant x.1.val from x.1.property).comp_continuous (Ω.cont v)).neg.sub
        ((ha.comp_continuous (Ω.cont v)).comp fun a ↦ a (x.2 v) - x.2 v)⟩ : term₂ Ω M)) (by
    intro x y
    apply Subtype.ext
    change Lim.deltaOne A Ω (x.1.val + y.1.val) (x.2+y.2) =
      Lim.deltaOne A Ω x.1.val x.2 + Lim.deltaOne A Ω y.1.val y.2
    apply Prod.ext
    · funext g h
      simp only [Lim.deltaOne,Prod.fst_add,Pi.add_apply,d₁,map_add]
      abel
    funext v g
    simp only [Lim.deltaOne,Prod.snd_add,Pi.add_apply,d₀,map_add]
    abel)

def δ₂ (Ω : Places G V) (ha : IsLocallyConstant A) :
    term₂ Ω M →+ thirdTerm Ω M :=
  AddMonoidHom.mk' (fun x : term₂ Ω M ↦ (⟨Lim.deltaTwo A Ω x.val.1 x.val.2,
    d_two_lc ha x.property.1,fun v ↦
      (x.property.1.comp_continuous (((Ω.cont v).comp continuous_fst).prodMk
        ((Ω.cont v).comp continuous_snd))).neg.sub
        (d_one_lc (D := A.comp (Ω.i v)) (ha.comp_continuous (Ω.cont v)) (x.property.2 v))⟩ :
        thirdTerm Ω M)) (by
    intro x y
    apply Subtype.ext
    change Lim.deltaTwo A Ω (x.val.1 + y.val.1) (x.val.2+y.val.2) =
      Lim.deltaTwo A Ω x.val.1 x.val.2 + Lim.deltaTwo A Ω y.val.1 y.val.2
    apply Prod.ext
    · funext g h k
      simp only [Lim.deltaTwo,Prod.fst_add,Pi.add_apply,d₂,map_add]
      abel
    funext v g h
    simp only [Lim.deltaTwo,Prod.snd_add,Pi.add_apply,d₁,map_add]
    abel)

/-- Embedding the fourth term into all functions does not change this kernel. -/
def δ₃ (Ω : Places G V) (A : Action G M) :
    thirdTerm Ω M →+ (G → G → G → G → M) × (∀ v, Ω.D v → Ω.D v → Ω.D v → M) :=
  AddMonoidHom.mk' (fun x : thirdTerm Ω M ↦
    (d₃ A x.val.1,fun v g h k ↦
      -x.val.1 (Ω.i v g) (Ω.i v h) (Ω.i v k) -
        d₂ (A.comp (Ω.i v)) (x.val.2 v) g h k)) (by
    intro x y
    apply Prod.ext
    · funext g h k l
      simp only [AddSubgroup.coe_add,Prod.fst_add,Pi.add_apply,d₃,map_add]
      abel
    funext v g h k
    simp only [AddSubgroup.coe_add,Prod.fst_add,Prod.snd_add,Pi.add_apply,d₂,map_add]
    abel)

def insert₂ (Ω : Places G V) (A : Action G M) :
    Lim.changed (compactCycles A Ω) →+ term₂ Ω M :=
  (Lim.changed (compactCycles A Ω)).subtype.codRestrict _ fun x ↦
    ⟨(Lim.second_cycles.mp x.property).1,(Lim.second_cycles.mp x.property).2.1⟩

def insert₃ (Ω : Places G V) (A : Action G M) :
    Lim.changed (thirdCycles A Ω) →+ thirdTerm Ω M :=
  AddMonoidHom.mk' CharacterComplex.actual fun _ _ ↦ rfl

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.δ₃

end


-- JrRecLimCompact
section


/-! Comparing cohomology computed from the compact support cone with
the classes used by the arithmetic argument. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 490000
namespace Bar


section Comparison
variable {W X U C Y : Type u} [AddCommGroup W] [AddCommGroup X]
  [AddCommGroup U] [AddCommGroup C] [AddCommGroup Y]
variable {a : W →+ X} {d : X →+ U} {j : C →+ X} {q : C →+ Y}
variable (h : Identifies a d j q)

def included : C →+ d.ker :=
  j.codRestrict _ fun c ↦ (h.cycles (j c)).mpr ⟨c,rfl⟩

def compare : Y →+ coho a.range d.ker :=
  descent q h.ontoQ ((cl _ _).comp (included h)) fun c hc ↦
    (zero_iff _).mpr ((h.boundaries c).mp hc)

theorem compare_on (c : C) : compare h (q c) = cl _ _ (included h c) := by
  rw [compare,descent_apply]
  rfl

def comparison : Y ≃+ coho a.range d.ker :=
  AddEquiv.ofBijective (compare h) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      obtain ⟨c,rfl⟩ := h.ontoQ y
      rw [compare_on,zero_iff] at hy
      exact (h.boundaries c).mpr hy
    intro x
    obtain ⟨x,rfl⟩ := onto _ _ x
    obtain ⟨c,hc⟩ := (h.cycles x.val).mp x.property
    exact ⟨q c,(compare_on h c).trans (congrArg (cl _ _) (Subtype.ext hc))⟩)

theorem comparison_on (c : C) : comparison h (q c) = cl _ _ (included h c) :=
  compare_on h c
end Comparison

variable {G M V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] {A : Action G M}
open CharacterComplex

theorem two_compact (Ω : Places G V) (ha : IsLocallyConstant A) :
    Identifies (δ₁ Ω ha) (δ₂ Ω ha) (insert₂ Ω A) (Lim.clsTwo A Ω) := by
  constructor
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · funext g h k
      exact d₂_d₁ A x.1.val g h k
    funext v g h
    change -d₁ A x.1.val (Ω.i v g) (Ω.i v h) -
      d₁ (A.comp (Ω.i v))
        (fun r ↦ -x.1.val (Ω.i v r) - d₀ (A.comp (Ω.i v)) (x.2 v) r) g h = 0
    have he := d₁_d₀ (A.comp (Ω.i v)) (x.2 v) g h
    simp only [d₁,MonoidHom.comp_apply,map_neg,map_sub,map_mul (Ω.i v)] at he ⊢
    rw [← he]
    abel
  · exact fun _ _ e ↦ Subtype.ext (congrArg (fun a : term₂ Ω M ↦ a.val) e)
  · exact onto _ _
  · intro x
    constructor
    · intro hx
      have hx' : x.val ∈ Lim.changed (compactCycles A Ω) :=
        Lim.second_cycles.mpr ⟨x.property.1,x.property.2,congrArg Subtype.val hx⟩
      exact ⟨⟨x.val,hx'⟩,rfl⟩
    rintro ⟨c,rfl⟩
    exact Subtype.ext (Lim.second_cycles.mp c.property).2.2
  intro c
  rw [Lim.clsTwo,zero_iff,Lim.second_boundaries]
  constructor
  · rintro ⟨f,hf,z,hz⟩
    exact ⟨(⟨f,hf⟩,z),Subtype.ext hz.symm⟩
  rintro ⟨w,hw⟩
  exact ⟨w.1.val,w.1.property,w.2,congrArg Subtype.val hw.symm⟩

theorem three_compact (Ω : Places G V) (ha : IsLocallyConstant A) :
    Identifies (δ₂ Ω ha) (δ₃ Ω A) (insert₃ Ω A) (Lim.clsThree A Ω) := by
  constructor
  · intro x
    apply Prod.ext
    · funext g h k l
      exact d₃_d₂ A x.val.1 g h k l
    funext v g h k
    change -d₂ A x.val.1 (Ω.i v g) (Ω.i v h) (Ω.i v k) -
      d₂ (A.comp (Ω.i v)) (fun r s ↦ -x.val.1 (Ω.i v r) (Ω.i v s) -
        d₁ (A.comp (Ω.i v)) (x.val.2 v) r s) g h k = 0
    have he := d₂_d₁ (A.comp (Ω.i v)) (x.val.2 v) g h k
    simp only [d₂,MonoidHom.comp_apply,map_neg,map_sub,map_mul (Ω.i v)] at he ⊢
    rw [←he]
    abel
  · exact fun _ _ e ↦ Subtype.ext (congrArg (fun a : thirdTerm Ω M ↦ a.val) e)
  · exact onto _ _
  · intro x
    constructor
    · intro hx
      have hx' : x.val ∈ Lim.changed (thirdCycles A Ω) :=
        Lim.third_cycles.mpr ⟨x.property.1,x.property.2,
          fun g h k l ↦ congrArg (fun y ↦ y.1 g h k l) hx,
          fun v g h k ↦ congrArg (fun y ↦ y.2 v g h k) hx⟩
      exact ⟨⟨x.val,hx'⟩,rfl⟩
    rintro ⟨c,rfl⟩
    have h := (Lim.third_cycles.mp c.property).2.2
    exact Prod.ext (funext fun g ↦ funext fun k ↦ funext fun t ↦ funext (h.1 g k t))
      (funext fun v ↦ funext fun g ↦ funext fun k ↦ funext (h.2 v g k))
  intro c
  rw [Lim.clsThree,zero_iff,Lim.third_boundaries]
  constructor
  · rintro ⟨f,hf,z,hz,he⟩
    exact ⟨⟨(f,z),hf,hz⟩,Subtype.ext he.symm⟩
  rintro ⟨w,hw⟩
  exact ⟨w.val.1,w.property.1,w.val.2,w.property.2,congrArg Subtype.val hw.symm⟩

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.two_compact
#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.three_compact

end


-- JrRecLimProduct
section


/-! Products on the actual cochain groups of the shifted cone. The
compact argument is first. There is no local Koszul sign in this order. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

variable {G M V T N : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
  {A : Action G M} {D : Action G N} {Ω : Places G V}
  (e : T ≃+ (M →+ N)) (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)
open CharacterComplex

def product21 (x : term₂ Ω M) (y : one G T) : thirdTerm Ω N := by
  let f := e ∘ y.val
  have hf : IsLocallyConstant f := (show IsLocallyConstant y.val from y.property).comp e
  refine ⟨(fun g h k ↦ dual A D (g*h) (f k) (x.val.1 g h),
    fun v g h ↦ dual A D (Ω.i v g) (f (Ω.i v h)) (x.val.2 v g)),?_,?_⟩
  · have h₁ : Continuous (fun z : G × G × G ↦ z.1) := continuous_fst
    have h₂ : Continuous (fun z : G × G × G ↦ z.2.1) := continuous_snd.fst
    have h₃ : Continuous (fun z : G × G × G ↦ z.2.2) := continuous_snd.snd
    exact (((dual_lc ha hd).comp_continuous (h₁.mul h₂)).comp₂
      (hf.comp_continuous h₃) (fun t z ↦ t z)).comp₂
        (x.property.1.comp_continuous (h₁.prodMk h₂)) (fun t z ↦ t z)
  intro v
  have hx := ((dual_lc ha hd).comp_continuous (Ω.cont v)).comp₂
    (x.property.2 v) (fun t z ↦ (t,z))
  exact (hx.comp_continuous continuous_fst).comp₂
    ((hf.comp_continuous (Ω.cont v)).comp_continuous continuous_snd)
    (fun z m ↦ z.1 m z.2)

def product30 (x : thirdTerm Ω M) (y : T) : thirdTerm Ω N := by
  refine ⟨(fun g h k ↦ dual A D (g*h*k) (e y) (x.val.1 g h k),
    fun v g h ↦ dual A D (Ω.i v g * Ω.i v h) (e y) (x.val.2 v g h)),?_,?_⟩
  · have h₁ : Continuous (fun z : G × G × G ↦ z.1) := continuous_fst
    have h₂ : Continuous (fun z : G × G × G ↦ z.2.1) := continuous_snd.fst
    have h₃ : Continuous (fun z : G × G × G ↦ z.2.2) := continuous_snd.snd
    exact ((dual_lc ha hd).comp_continuous ((h₁.mul h₂).mul h₃)).comp₂
      x.property.1 (fun t z ↦ t (e y) z)
  intro v
  exact ((dual_lc ha hd).comp_continuous
    (((Ω.cont v).comp continuous_fst).mul ((Ω.cont v).comp continuous_snd))).comp₂
    (x.property.2 v) (fun t z ↦ t (e y) z)

def product20 (x : term₂ Ω M) (y : T) : term₂ Ω N := by
  refine ⟨(onTwo A D (e y) x.val.1, fun v g ↦ dual A D (Ω.i v g) (e y) (x.val.2 v g)),
    onTwo_lc (dual_lc ha hd) _ x.property.1,?_⟩
  intro v
  exact ((dual_lc ha hd).comp_continuous (Ω.cont v)).comp₂
    (x.property.2 v) fun t z ↦ t (e y) z

variable {R : Type} [AddCommGroup R] (τ : thirdTerm Ω N →+ R)

def adjoint₂ : term₂ Ω M →+ (one G T →+ R) :=
  AddMonoidHom.mk' (fun x : term₂ Ω M ↦
    AddMonoidHom.mk' (fun y : one G T ↦ τ (product21 e ha hd x y)) (by
      intro y z
      rw [← map_add]
      apply congrArg τ
      apply Subtype.ext
      apply Prod.ext
      · funext g h k
        simp only [product21,Function.comp_apply,AddSubgroup.coe_add,Prod.fst_add,
          Pi.add_apply,map_add,AddMonoidHom.add_apply]
      funext v g h
      simp only [product21,Function.comp_apply,AddSubgroup.coe_add,Prod.snd_add,
        Pi.add_apply,map_add,AddMonoidHom.add_apply])) (by
      intro x y
      apply AddMonoidHom.ext
      intro z
      change τ (product21 e ha hd (x+y) z) = τ (product21 e ha hd x z) + τ (product21 e ha hd y z)
      rw [← map_add]
      apply congrArg τ
      apply Subtype.ext
      apply Prod.ext
      · funext g h k
        exact map_add _ _ _
      funext v g h
      exact map_add _ _ _)

def adjoint₃ : thirdTerm Ω M →+ (T →+ R) :=
  AddMonoidHom.mk' (fun x : thirdTerm Ω M ↦
    AddMonoidHom.mk' (fun y : T ↦ τ (product30 e ha hd x y)) (by
      intro y z
      rw [← map_add]
      apply congrArg τ
      apply Subtype.ext
      apply Prod.ext
      · funext g h k
        simp only [product30,AddSubgroup.coe_add,Prod.fst_add,
          Pi.add_apply,map_add,AddMonoidHom.add_apply]
      funext v g h
      simp only [product30,AddSubgroup.coe_add,Prod.snd_add,
        Pi.add_apply,map_add,AddMonoidHom.add_apply])) (by
      intro x y
      apply AddMonoidHom.ext
      intro z
      change τ (product30 e ha hd (x+y) z) = τ (product30 e ha hd x z) + τ (product30 e ha hd y z)
      rw [← map_add]
      apply congrArg τ
      apply Subtype.ext
      apply Prod.ext
      · funext g h k
        exact map_add _ _ _
      funext v g h
      exact map_add _ _ _)

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.adjoint₂
#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.adjoint₃

end


-- JrRecLimDifferential
section


/-! Cochain differential identities with a compact first argument.
They hold before imposing the cycle condition and with real places present. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

variable {G M V T N : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
  {A : Action G M} {D : Action G N} {Ω : Places G V}
  (e : T ≃+ (M →+ N)) (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)
open CharacterComplex

def product11 (Ω : Places G V) (x : term₁ G V M) (y : one G T) : term₂ Ω N := by
  have hy : IsLocallyConstant (e ∘ y.val) :=
    (show IsLocallyConstant y.val from y.property).comp e
  refine ⟨(cup₁ A D x.1.val (e ∘ y.val), fun v g ↦ e (y.val (Ω.i v g)) (x.2 v)),
    cup₁_lc (dual_lc ha hd) hy x.1.property, ?_⟩
  exact fun v ↦ (hy.comp_continuous (Ω.cont v)).comp fun f ↦ f (x.2 v)

def product12 (Ω : Places G V) (x : term₁ G V M) (y : two G T) : thirdTerm Ω N := by
  have hx : IsLocallyConstant x.1.val := x.1.property
  have hy : LC₂ y.val := y.property
  refine ⟨(fun g h k ↦ dual A D g (e (y.val h k)) (x.1.val g),
    fun v g h ↦ e (y.val (Ω.i v g) (Ω.i v h)) (x.2 v)),?_,?_⟩
  · exact (((dual_lc ha hd).comp₂ hx (fun a z ↦ (a,z))).comp_continuous continuous_fst).comp₂
      (hy.comp_continuous continuous_snd) fun z t ↦ z.1 (e t) z.2
  intro v
  exact (hy.comp_continuous (((Ω.cont v).comp continuous_fst).prodMk
    ((Ω.cont v).comp continuous_snd))).comp fun t ↦ e t (x.2 v)

theorem leibniz₁ (Ω : Places G V) (x : term₁ G V M) (y : one G T) :
    δ₂ Ω hd (product11 e ha hd Ω x y) = product21 e ha hd (δ₁ Ω ha x) y -
      product12 e ha hd Ω x (oneDiff (transport_lc e (dual_lc ha hd)) y) := by
  apply Subtype.ext
  apply Prod.ext
  · funext g h k
    change d₂ D (cup₁ A D x.1.val (e ∘ y.val)) g h k =
      dual A D (g*h) (e (y.val k)) (d₁ A x.1.val g h) -
        dual A D g (e ((oneDiff (transport_lc e (dual_lc ha hd)) y).val h k)) (x.1.val g)
    rw [transported₁ e (dual_lc ha hd)]
    simp only [d₂,cup₁,d₁,Function.comp_apply,map_add,map_sub,AddMonoidHom.add_apply,
      AddMonoidHom.sub_apply, CompactSupport.act_mul (dual A D) g h,dual_eval]
    abel
  funext v g h
  change -cup₁ A D x.1.val (e ∘ y.val) (Ω.i v g) (Ω.i v h) -
    d₁ (D.comp (Ω.i v)) (fun a ↦ e (y.val (Ω.i v a)) (x.2 v)) g h =
    dual A D (Ω.i v g) (e (y.val (Ω.i v h)))
      (-x.1.val (Ω.i v g) - d₀ (A.comp (Ω.i v)) (x.2 v) g) -
    e ((oneDiff (transport_lc e (dual_lc ha hd)) y).val (Ω.i v g) (Ω.i v h)) (x.2 v)
  rw [transported₁ e (dual_lc ha hd)]
  simp only [cup₁,d₁,d₀,Function.comp_apply,MonoidHom.comp_apply,map_sub,map_neg,
    AddMonoidHom.add_apply,AddMonoidHom.sub_apply,dual_eval,map_mul (Ω.i v)]
  abel

theorem leibniz₂ (x : term₂ Ω M) (y : T) :
    δ₂ Ω hd (product20 e ha hd x y) = product30 e ha hd (δ₂ Ω ha x) y +
      product21 e ha hd x (zeroDiff (transport_lc e (dual_lc ha hd)) y) := by
  apply Subtype.ext
  apply Prod.ext
  · funext g h k
    change d₂ D (onTwo A D (e y) x.val.1) g h k =
      dual A D (g*h*k) (e y) (d₂ A x.val.1 g h k) +
        dual A D (g*h) (e ((zeroDiff (transport_lc e (dual_lc ha hd)) y).val k)) (x.val.1 g h)
    rw [transported₀ e (dual_lc ha hd)]
    simp only [d₂,onTwo,d₀,map_sub,map_add,AddMonoidHom.sub_apply,mul_assoc,
      ←CompactSupport.act_mul (dual A D) (g*h) k,CompactSupport.act_mul (dual A D) g (h*k),
      dual_eval]
    abel
  funext v g h
  change -onTwo A D (e y) x.val.1 (Ω.i v g) (Ω.i v h) -
    d₁ (D.comp (Ω.i v)) (fun a ↦ dual A D (Ω.i v a) (e y) (x.val.2 v a)) g h =
    dual A D (Ω.i v g * Ω.i v h) (e y)
      (-x.val.1 (Ω.i v g) (Ω.i v h) - d₁ (A.comp (Ω.i v)) (x.val.2 v) g h) +
    dual A D (Ω.i v g) (e ((zeroDiff (transport_lc e (dual_lc ha hd)) y).val (Ω.i v h)))
      (x.val.2 v g)
  rw [transported₀ e (dual_lc ha hd)]
  simp only [onTwo,d₁,d₀,MonoidHom.comp_apply,map_sub,map_add,map_neg,
    AddMonoidHom.sub_apply,map_mul (Ω.i v),CompactSupport.act_mul (dual A D) (Ω.i v g) (Ω.i v h),
    dual_eval]
  abel

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.leibniz₁
#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.leibniz₂

end


-- JrRecLimAdjunction
section


/-! Adjoint cochain map to Hom(C,R)[-3]. The comparison with linear
duals of ordinary cohomology will use a separate universal coefficient argument. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 490000
namespace Bar


section Map
variable {W X U V Y Z : Type u} [AddCommGroup W] [AddCommGroup X] [AddCommGroup U]
  [AddCommGroup V] [AddCommGroup Y] [AddCommGroup Z]
  {a : W →+ X} {d : X →+ U} {a' : V →+ Y} {d' : Y →+ Z}
  (f : X →+ Y)
  (hf : ∀ x, d x = 0 → d' (f x) = 0) (hg : ∀ w, f (a w) ∈ a'.range)

def onCycles : d.ker →+ d'.ker :=
  (f.comp d.ker.subtype).codRestrict _ fun x ↦ hf x.val x.property

def induced : coho a.range d.ker →+ coho a'.range d'.ker :=
  descent (cl _ _) (onto _ _) ((cl _ _).comp (onCycles f hf))
    (by
      intro x hx
      apply (zero_iff _).mpr
      obtain ⟨w,hw⟩ := (zero_iff _).mp hx
      change f x.val ∈ a'.range
      rw [←hw]
      exact hg w)

theorem induced_on (x : d.ker) : induced f hf hg (cl _ _ x) = cl _ _ (onCycles f hf x) := by
  rw [induced,descent_apply]
  rfl
end Map

variable {G M V T N : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
  {A : Action G M} {D : Action G N} {Ω : Places G V}
  (e : T ≃+ (M →+ N)) (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)
open CharacterComplex
variable {p b : ℕ} (τ : thirdTerm Ω N →+ ZMod (p^b))

def adjoint₁ (x : term₁ G V M) : two G T →+ ZMod (p^b) :=
  AddMonoidHom.mk' (fun y : two G T ↦ τ (product12 e ha hd Ω x y)) (by
    intro y z
    rw [← map_add]
    apply congrArg τ
    apply Subtype.ext
    apply Prod.ext
    · funext g h k
      simp only [product12,AddSubgroup.coe_add,Prod.fst_add,Pi.add_apply,
        map_add,AddMonoidHom.add_apply]
    funext v g h
    simp only [product12,AddSubgroup.coe_add,Prod.snd_add,Pi.add_apply,
      map_add,AddMonoidHom.add_apply])

variable (hτ : ∀ x, τ (δ₂ Ω hd x) = 0)

include hτ in
theorem chain₁ (x : term₁ G V M) :
    adjoint₂ e ha hd τ (δ₁ Ω ha x) =
      pre p b (oneDiff (transport_lc e (dual_lc ha hd))) false (adjoint₁ e ha hd τ x) := by
  apply AddMonoidHom.ext
  intro y
  have h := hτ (product11 e ha hd Ω x y)
  rw [leibniz₁,map_sub,sub_eq_zero] at h
  exact h

include hτ in
theorem chain₂ (x : term₂ Ω M) :
    adjoint₃ e ha hd τ (δ₂ Ω ha x) =
      pre p b (zeroDiff (transport_lc e (dual_lc ha hd))) true (adjoint₂ e ha hd τ x) := by
  apply AddMonoidHom.ext
  intro y
  have h := hτ (product20 e ha hd x y)
  rw [leibniz₂,map_add,add_eq_zero_iff_eq_neg] at h
  exact h

include hτ in
theorem closed₂ (x : term₂ Ω M) (hx : δ₂ Ω ha x = 0) :
    pre p b (zeroDiff (transport_lc e (dual_lc ha hd))) true (adjoint₂ e ha hd τ x) = 0 := by
  rw [← chain₂ e ha hd τ hτ x,hx,map_zero]

include hτ in
theorem boundary₂ (x : term₁ G V M) :
    adjoint₂ e ha hd τ (δ₁ Ω ha x) ∈
      (pre p b (oneDiff (transport_lc e (dual_lc ha hd))) (!true)).range :=
  ⟨adjoint₁ e ha hd τ x,(chain₁ e ha hd τ hτ x).symm⟩

theorem closed₃ (x : thirdTerm Ω M) (_hx : δ₃ Ω A x = 0) :
    pre p b (0 : T →+ T) false (adjoint₃ e ha hd τ x) = 0 := by
  apply AddMonoidHom.ext
  exact fun _ ↦ map_zero (adjoint₃ e ha hd τ x)

include hτ in
theorem boundary₃ (x : term₂ Ω M) :
    adjoint₃ e ha hd τ (δ₂ Ω ha x) ∈
      (pre p b (zeroDiff (transport_lc e (dual_lc ha hd))) (!false)).range :=
  ⟨adjoint₂ e ha hd τ x,(chain₂ e ha hd τ hτ x).symm⟩

abbrev H₂ (Ω : Places G V) (ha : IsLocallyConstant A) :=
  coho (δ₁ Ω ha).range (δ₂ Ω ha).ker
abbrev H₃ (Ω : Places G V) (ha : IsLocallyConstant A) :=
  coho (δ₂ Ω ha).range (δ₃ Ω A).ker
abbrev class₂ (Ω : Places G V) (ha : IsLocallyConstant A) :=
  cl (δ₁ Ω ha).range (δ₂ Ω ha).ker
abbrev class₃ (Ω : Places G V) (ha : IsLocallyConstant A) :=
  cl (δ₂ Ω ha).range (δ₃ Ω A).ker

def middle₂ : H₂ Ω ha →+
    HomClasses p b (zeroDiff (transport_lc e (dual_lc ha hd)))
      (oneDiff (transport_lc e (dual_lc ha hd))) true :=
  induced _ (closed₂ e ha hd τ hτ) (boundary₂ e ha hd τ hτ)

def middle₃ : H₃ Ω ha →+
    HomClasses p b (0 : T →+ T) (zeroDiff (transport_lc e (dual_lc ha hd))) false :=
  induced _ (closed₃ e ha hd τ) (boundary₃ e ha hd τ hτ)

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.middle₂
#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.middle₃

end


-- JrRecLimTrace
section


/-! Cochain realizations of a trace on H³, and finite coefficient modules. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

open CharacterComplex

section Trace
variable {G V N : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup N] {D : Action G N} {Ω : Places G V}
  {p b : ℕ} [Fact p.Prime] [Module (ZMod (p^b)) N]
  {hd : IsLocallyConstant D}
  (t : H₃ Ω hd →+ ZMod (p^b))

omit [IsTopologicalGroup G] [Fact p.Prime] in
theorem killed₃ (p b : ℕ) [Module (ZMod (p^b)) N] (x : thirdTerm Ω N) :
    p^b • x = 0 := by
  apply Subtype.ext
  apply Prod.ext
  · funext g h k
    exact annihilated p b (x.val.1 g h k)
  funext v g h
  exact annihilated p b (x.val.2 v g h)

theorem exists_trace : ∃ τ : thirdTerm Ω N →+ ZMod (p^b),
    ∀ x : (δ₃ Ω D).ker, τ x.val = t (class₃ Ω hd x) :=
  extendAcross (killed₃ p b) (δ₃ Ω D).ker.subtype Subtype.val_injective
    (t.comp (class₃ Ω hd))

def liftTrace : thirdTerm Ω N →+ ZMod (p^b) := (exists_trace t).choose

theorem liftTrace_on (x : (δ₃ Ω D).ker) :
    liftTrace t x.val = t (class₃ Ω hd x) := (exists_trace t).choose_spec x

theorem annihilates (x : term₂ Ω N) : liftTrace t (δ₂ Ω hd x) = 0 := by
  let y : (δ₃ Ω D).ker := ⟨δ₂ Ω hd x, (three_compact Ω hd).complex x⟩
  exact (liftTrace_on t y).trans
    ((congrArg t ((zero_iff y).mpr ⟨x,rfl⟩)).trans (map_zero t))

/-- The same top cohomology trace gives chain-homotopic maps to R[-3]. -/
theorem homotopy (σ : thirdTerm Ω N →+ ZMod (p^b))
    (hσ : ∀ x : (δ₃ Ω D).ker, σ x.val = t (class₃ Ω hd x)) :
    ∃ g : ((G → G → G → G → N) × (∀ v, Ω.D v → Ω.D v → Ω.D v → N)) →+ ZMod (p^b),
      liftTrace t - σ = g.comp (δ₃ Ω D) := by
  apply (range_pre (δ₃ Ω D) false _).mp
  apply (range_iff (annihilated p b) _ _ _).mpr
  intro x hx
  exact sub_eq_zero.mpr ((liftTrace_on t ⟨x,hx⟩).trans (hσ ⟨x,hx⟩).symm)
end Trace

variable {G V K M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field K] [CharZero K] {p b : ℕ} [Fact p.Prime]
    [AddCommGroup M] [Module (ZMod (p^b)) M]
    {A : Action G M} {D : Action G (Mu K p b)} {Ω : Places G V}
    (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)
open CharacterComplex

abbrev TensorDual (K M : Type u) [Field K] [AddCommGroup M]
    (p b : ℕ) [Fact p.Prime] [Module (ZMod (p^b)) M] :=
  Module.Dual (ZMod (p^b)) M ⊗[ZMod (p^b)] Mu K p b

/- The action on the coefficient module used by the ordinary complex
is exactly the diagonal action on the tensor product. -/
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem diagonal (g : G) (x : TensorDual K M p b) :
    transport Twist.canonical (dual A D) g x = Twist.diagonal A D g x := by
  apply Twist.canonical.injective
  exact (transport_apply Twist.canonical (dual A D) g x).trans
    (Twist.equivariant A D g x).symm

omit [Group G] [IsTopologicalGroup G] [CharZero K] in
theorem killed₁ (x : one G (TensorDual K M p b)) : p^b • x = 0 := by
  exact Subtype.ext (funext fun g ↦ annihilated p b (x.val g))

omit [Group G] [IsTopologicalGroup G] [CharZero K] in
theorem killed₂ (x : two G (TensorDual K M p b)) : p^b • x = 0 := by
  exact Subtype.ext (funext fun g ↦ funext fun h ↦ annihilated p b (x.val g h))

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.homotopy
#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.diagonal

end


-- JrRecLimRealize
section


/-! Explicit evaluation formula for a cochain adjunction that induces
an isomorphism on cohomology. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal.CompactDual
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 490000
namespace Bar

variable {W X U C Y W' X' U' C' Y' : Type u}
  [AddCommGroup W] [AddCommGroup X] [AddCommGroup U] [AddCommGroup C] [AddCommGroup Y]
  [AddCommGroup W'] [AddCommGroup X'] [AddCommGroup U'] [AddCommGroup C'] [AddCommGroup Y']
  {a : W →+ X} {d : X →+ U} {j : C →+ X} {q : C →+ Y}
  {a' : W' →+ X'} {d' : X' →+ U'} {j' : C' →+ X'} {q' : C' →+ Y'}
  {p b : ℕ} [Fact p.Prime] (neg : Bool)
  (h : Identifies a d j q) (k : Identifies a' d' j' q')
  (hx : ∀ x : X', p^b • x = 0) (hu : ∀ z : U', p^b • z = 0)
  {F : X →+ (X' →+ ZMod (p^b))}
  {hf : ∀ x, d x = 0 → pre p b a' neg (F x) = 0}
  {hg : ∀ w, F (a w) ∈ (pre p b d' (!neg)).range}

include h k hx hu in
theorem realize [Module (ZMod (p^b)) Y'] (hv : Function.Bijective (induced F hf hg)) :
    ∃ f : Y ≃+ Module.Dual (ZMod (p^b)) Y',
      ∀ c c', linearCharacters (X:=Y') (p^b) (f (q c)) (q' c') = F (j c) (j' c') := by
  let u := universal k neg hx hu
  let m := AddEquiv.ofBijective (induced F hf hg) hv
  let l := linearCharacters (X:=Y') (p^b)
  refine ⟨(((comparison h).trans m).trans u).trans l.symm,?_⟩
  intro c c'
  change l (l.symm (u (induced F hf hg (comparison h (q c))))) (q' c') = _
  rw [l.apply_symm_apply,comparison_on,induced_on]
  exact universal_apply k neg hx hu _ c'

end Bar
end BUFM.PositiveBG.Journal.CompactDual
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.Bar.realize

end


-- JrRecEnd
section



/-! # High-degree injectivity via two descriptions of compact degree three

The last map of Poitou–Tate and the adjunction of Lim–Sharifi need no
compatibility here. Only the quotient order and one duality are used.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000


open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite

namespace CompactDual
variable {p b : ℕ} [Fact p.Prime] {G U K M : Type u}
    [Group G] [TopologicalSpace G] [Field K] [AddCommGroup M]
    {A : Action G M} {D : Action G (Mu K p b)} {Ω : Places G U}

/-- A last surjection with the same kernel and codomain size suffices. -/
theorem surj {L H Y : Type u} [AddCommGroup L] [AddCommGroup H] [AddCommGroup Y]
    [Finite H] (f : L →+ H) (t : L →+ Y) (he : f.ker = t.ker)
    (hs : Function.Surjective t) (e : H ≃+ Y) : Function.Surjective f := by
  let a := QuotientAddGroup.quotientKerEquivOfSurjective t hs
  let b := QuotientAddGroup.quotientKerEquivRange f
  have h : Nonempty ((L ⧸ t.ker) ≃+ f.range) := by rw [←he]; exact ⟨b⟩
  let r := e.trans (a.symm.trans h.some)
  have hi : Function.Injective (fun x ↦ (r x).val) := Subtype.val_injective.comp r.injective
  intro x
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective hi x
  exact (show x ∈ f.range from hz ▸ (r z).property)

theorem high (hs : Function.Surjective (connectTwo A Ω)) : DegreeThreeInjective A Ω := by
  intro c hc h₃ h
  choose z hz he using h
  let t : thirdCycles A Ω := ⟨(c,z),hc,hz,h₃,he⟩
  obtain ⟨x,hx⟩ := hs (qThree A Ω t)
  obtain ⟨x,rfl⟩ := localTwo_onto _ _ x
  rw [connectTwo_apply] at hx
  have eq : qThree A Ω (t - includeTwo A Ω x) = 0 := by rw [map_sub,hx,sub_self]
  obtain ⟨f,hf,_,_,hb⟩ := (zero_iff _).mp eq
  exact ⟨f,hf,(congrArg Prod.fst hb).symm.trans (sub_zero c)⟩

theorem high_of_adjunction [Finite M] [Finite (Mu K p b)]
    (h : Evaluates (killed_zero (A:=A) (D:=D)) (Lim.clsThree A Ω)
      (id : invariants (dual A D) → _) (fun x y ↦ Lim.clsThree D Ω (Lim.cupZero x y)))
    (t : LTwo A Ω →+ (invariants (dual A D) →+ CompactSupport.Circle))
    (he : Function.Exact (locTwo A Ω) t) (hs : Function.Surjective t) :
    DegreeThreeInjective A Ω := by
  let Y := ↥(invariants (dual A D))
  letI : Module (ZMod (p^b)) Y := AddCommGroup.zmodModule (killed_zero (A:=A) (D:=D))
  obtain ⟨_,e,_⟩ := h
  let u₁ : Lim.three A Ω ≃+ (Y →+ ZMod (p^b)) := e.trans (linearCharacters (X:=Y) (p^b))
  let u₂ : (Y →+ ZMod (p^b)) ≃+ (Y →+ CompactSupport.Circle) :=
    identify (killed_zero (A:=A) (D:=D))
  let r : HCThree A Ω ≃+ (Y →+ CompactSupport.Circle) :=
    (Lim.identify (thirdBounds A Ω) (thirdCycles A Ω)).symm.trans (u₁.trans u₂)
  letI : Finite (M →+ Mu K p b) :=
    Finite.of_injective (fun f : M →+ Mu K p b ↦ (f : M → Mu K p b)) DFunLike.coe_injective
  letI : Finite Y := Subtype.finite
  letI : Finite (Y →+ CompactSupport.Circle) := Nat.finite_of_card_ne_zero
    ((dual_order Y).trans_ne Nat.card_pos.ne')
  letI : Finite (HCThree A Ω) := Finite.of_injective r r.injective
  rw [AddMonoidHom.exact_iff] at he
  exact high (surj _ t ((local_two_exact A Ω).trans he.symm) hs r)

end CompactDual
end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.CompactDual.high_of_adjunction

end


-- JrRecEulerDual
section



/-! # The archimedean factors of the equivariant Euler characteristic -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 430000


open Sites NumberField
namespace Liu
variable {p b : ℕ} [Fact p.Prime]
variable {K M : Type u} [Field K] [CharZero K] [AddCommGroup M]

abbrev Dual (K : Type u) [Field K] (p b : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M] :=
  M →+ Mu K p b

theorem dual_card (K : Type u) [Field K] [CharZero K] [Finite M] (hm : ∀ x : M, p^b • x = 0) :
    Nat.card (Dual K p b M) = Nat.card M := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p^b)
  let e := NormSymbol.identify hζ
  let f : Dual K p b M ≃ (M →+ ZMod (p^b)) := {
    toFun χ := e.symm.toAddMonoidHom.comp χ
    invFun χ := e.toAddMonoidHom.comp χ
    left_inv χ := AddMonoidHom.ext fun x ↦ e.apply_symm_apply (χ x)
    right_inv χ := AddMonoidHom.ext fun x ↦ e.symm_apply_apply (χ x) }
  exact (Nat.card_congr f).trans ((Nat.card_congr
    (CompactSecond.FiniteRing.Detection.identify hm).toEquiv).trans (dual_order M))

/-- Complex conjugation on roots acts by inversion. Thus the fixed
characters are the anti-invariant characters on the original module. -/
def fixed (K : Type u) [Field K] (p b : ℕ) [Fact p.Prime] (T : AddMonoid.End M) :
    AddSubgroup (Dual K p b M) where
  carrier := {χ | ∀ x, χ (T x) = -χ x}
  zero_mem' := fun _ ↦ neg_zero.symm
  add_mem' := by
    intro χ ψ hχ hψ x
    rw [AddMonoidHom.add_apply,AddMonoidHom.add_apply,hχ x,hψ x,neg_add]
  neg_mem' := by
    intro χ hχ x
    rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,hχ x]

def minus (T : AddMonoid.End M) : AddMonoid.End M := 1 - T

theorem minus_apply (T : AddMonoid.End M) (x : M) : minus T x = x - T x := rfl

/-- The norm on the Tate dual at a real place. -/
def dualNorm (K : Type u) [Field K] (p b : ℕ) [Fact p.Prime] (T : AddMonoid.End M)
    (ht : ∀ x, T (T x) = x) : Dual K p b M →+ fixed K p b T where
  toFun χ := ⟨χ.comp (minus T), fun x ↦ by
    change χ (minus T (T x)) = -χ (minus T x)
    rw [minus_apply,ht,minus_apply,←map_neg,neg_sub]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [CharZero K] in
theorem ker_card (T : AddMonoid.End M) (ht : ∀ x, T (T x) = x) :
    Nat.card (dualNorm K p b T ht).ker = Nat.card (Dual K p b (M ⧸ (minus T).range)) := by
  let J := (minus T).range
  let u : Dual K p b (M ⧸ J) → (dualNorm K p b T ht).ker :=
    fun χ ↦ ⟨χ.comp (QuotientAddGroup.mk' J),by
      apply AddMonoidHom.mem_ker.mpr
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro x
      change χ (QuotientAddGroup.mk' J (minus T x)) = 0
      exact (congrArg χ ((QuotientAddGroup.eq_zero_iff _).mpr
        (show minus T x ∈ J from ⟨x,rfl⟩))).trans (map_zero χ)⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective u ?_)
  constructor
  · intro χ ψ h
    apply AddMonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective J x
    exact DFunLike.congr_fun (congrArg Subtype.val h) x
  · rintro ⟨χ,hχ⟩
    have he : J ≤ χ.ker := by
      rintro _ ⟨x,rfl⟩
      exact DFunLike.congr_fun (congrArg Subtype.val (AddMonoidHom.mem_ker.mp hχ)) x
    exact ⟨QuotientAddGroup.lift J χ he,rfl⟩

theorem norm_card (K : Type u) [Field K] [CharZero K] [Finite M] (hm : ∀ x : M, p^b • x = 0)
    (T : AddMonoid.End M) (ht : ∀ x, T (T x) = x) :
    Nat.card (dualNorm K p b T ht).range * Nat.card (minus T).ker = Nat.card M := by
  have hq : ∀ x : M ⧸ (minus T).range, p^b • x = 0 := by
    intro x
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (minus T).range x
    rw [←map_nsmul,hm,map_zero]
  have hc : Nat.card (M ⧸ (minus T).range) = Nat.card (minus T).ker := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=(minus T).range))
    rw [← (minus T).range.card_eq_card_quotient_mul_card_addSubgroup,
      mul_comm _ (Nat.card (minus T).range),← card_hom (minus T)]
  have he := card_hom (dualNorm K p b T ht)
  rw [ker_card,dual_card _ hq,hc,dual_card _ hm] at he
  exact he.symm

end Liu
end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.Liu.norm_card

end
