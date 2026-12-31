import Lean
import Verify
import CoreBatch10894






/-! # Independent finite covers, their canonical transitions and comparison at single Frobenius elements -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 130000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

/-- A cover at one precision. Its labelling only tests the action at zero and on
the specified geometric loops. It contains no law of addition or map to another level. -/
structure Sample (P : PointedLine L m) (c : I → P.pr.ker) (B : I → Matrix W W ℤ)
    (R : GK L → Matrix W W ℤ_[p]) (a : ℕ) where
  V : Type u
  [ring : CommRing V]
  [alg : Algebra (OpenLine.Base (OK L) m p) V]
  [finite : Module.Finite (OpenLine.Base (OK L) m p) V]
  [flat : Module.Flat (OpenLine.Base (OK L) m p) V]
  [etale : Algebra.Etale (OpenLine.Base (OK L) m p) V]
  j : (W → ZMod (p^a)) ≃ (fibre (chosen L m)).obj (GroundLine.changeBase p (chosen L m) V)
  zero : ∀ g v, P.identify (P.sections.zero g) • j v =
    j ((toZModPow a).mapMatrix (R g) *ᵥ v)
  circle : ∀ i v, P.identify (c i).val • j v =
    j ((Int.castRingHom (ZMod (p^a))).mapMatrix (B i) *ᵥ v)

attribute [instance] Sample.ring Sample.alg Sample.finite Sample.flat Sample.etale

abbrev Sample.Y (X : Sample P c B R a) := GroundLine.changeBase p (chosen L m) X.V

def AtEach (P : PointedLine L m) (c : I → P.pr.ker) (B : I → Matrix W W ℤ)
    (R : GK L → Matrix W W ℤ_[p]) : Prop :=
  ∀ a : ℕ, 0 < a → Nonempty (Sample P c B R a)

theorem AtEach.section (h : AtEach P c B R) (a : ℕ) :
    ∃ r : GK L →* Matrix W W (ZMod (p^a)), IsLocallyConstant r ∧
      ∀ g, r g = (toZModPow a).mapMatrix (R g) := by
  by_cases ha : 0 < a
  · obtain ⟨Y⟩ := h a ha
    let u := (permutations P Y.j).comp P.sections.zero
    have hz (g v) : u g v = (toZModPow a).mapMatrix (R g) *ᵥ v :=
      Y.j.injective ((permutations_apply _ _ _).trans (Y.zero g v))
    have hk (g v) : u g v = Recovered.columns (u g) *ᵥ v := by
      rw [Recovered.columns_of_matrix (hz g),hz]
    let r : GK L →* Matrix W W (ZMod (p^a)) := {
      toFun g := Recovered.columns (u g)
      map_one' := Recovered.columns_of_matrix (fun x ↦ by rw [map_one,one_mulVec]; rfl)
      map_mul' g k := Recovered.columns_of_matrix (fun x ↦ by
        rw [map_mul,Equiv.Perm.mul_apply,hk k,hk g,mulVec_mulVec]) }
    exact ⟨r, ((permutations_lc Y.j).comp_continuous P.sections.cont).comp Recovered.columns,
      fun g ↦ Recovered.columns_of_matrix (hz g)⟩
  · obtain rfl : a = 0 := Nat.eq_zero_of_not_pos ha
    haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact ⟨1,IsLocallyConstant.const _,fun _ ↦ Subsingleton.elim _ _⟩

def AtEach.fermat (h : AtEach P c B R) : FiniteMonodromy (GK L) W p where
  r n := (h.section n).choose
  lc n i j := (h.section n).choose_spec.1.comp (fun M ↦ M i j)
  compat a b hab g i j := by
    rw [(h.section b).choose_spec.2,(h.section a).choose_spec.2]
    exact cast_toZModPow a b hab (R g i j)

theorem AtEach.action (h : AtEach P c B R) (g : GK L) : h.fermat.action g = R g := by
  apply FiniteMonodromy.ext_integral
  intro n
  rw [h.fermat.reduce]
  exact (h.section n).choose_spec.2 g

theorem Sample.level (Z : Sample P c B R a) (h : AtEach P c B R) (hc : generates c) :
    ∃ A : Level P.sections.zero c B h.fermat a,
      ∀ g v, P.identify g • Z.j v = Z.j (A.r g *ᵥ v) := by
  obtain ⟨A,hA⟩ := Recovered.level (A:=h.fermat) (B:=B) (permutations P Z.j)
      (permutations_lc Z.j) P.sections.proj hc
      (fun g v ↦ Z.j.injective (by
        rw [permutations_apply,Z.zero]
        exact congrArg (fun M ↦ Z.j (M *ᵥ v)) ((h.section a).choose_spec.2 g).symm))
      (fun i v ↦ Z.j.injective ((permutations_apply Z.j _ _).trans (Z.circle i v)))
  exact ⟨A,fun g v ↦ (permutations_apply Z.j g v).symm.trans (congrArg Z.j (hA g v))⟩

theorem Sample.same (Z Z' : Sample P c B R a) (h : AtEach P c B R) (hc : generates c)
    (g : P.Γ) :
    permutations P Z.j g = permutations P Z'.j g := by
  obtain ⟨A,hA⟩ := Z.level h hc
  obtain ⟨A',hA'⟩ := Z'.level h hc
  obtain rfl := (unique_level P.sections.proj hc).elim A' A
  ext v : 1
  exact (Z.j.injective ((permutations_apply Z.j g v).trans (hA g v))).trans
    (Z'.j.injective ((permutations_apply Z'.j g v).trans (hA' g v))).symm

/-- The fibre functor is full on equivariant maps, including the ones
between distinct coefficient levels. -/
theorem descend (P : PointedLine L m) {Y Z : CoverOn (chosen L m)}
    (f : (fibre (chosen L m)).obj Y → (fibre (chosen L m)).obj Z)
    (e : ∀ g x, f (P.identify g • x) = P.identify g • f x) :
    ∃ t : Y ⟶ Z, ∀ x, (fibre (chosen L m)).map t x = f x := by
  let H := GenericSets.affine_sites L m
  letI := H.category
  letI : FiberFunctor (fibre (chosen L m)) := H.geometric
  obtain ⟨t,ht⟩ := (graph (fibre (chosen L m)) f).mp (by
    intro σ
    obtain ⟨g,rfl⟩ := P.identify.surjective σ
    exact e g)
  exact ⟨t,fun x ↦ (ht x).symm⟩

theorem Sample.plus (Y : Sample P c B R a) (h : AtEach P c B R) (hc : generates c) :
    ∃ t : productCover Y.Y Y.Y ⟶ Y.Y,
      ∀ x y, (fibre (chosen L m)).map t (paired (Y.j x) (Y.j y)) = Y.j (x+y) := by
  let f := fibre (chosen L m)
  let F : f.obj (productCover Y.Y Y.Y) → f.obj Y.Y :=
    fun z ↦ Y.j (Y.j.symm (f.map (first Y.Y Y.Y) z) + Y.j.symm (f.map (second Y.Y Y.Y) z))
  have he (x y) : F (paired (Y.j x) (Y.j y)) = Y.j (x+y) := by
    simp only [F,f,pair_first,pair_second,Equiv.symm_apply_apply]
  obtain ⟨A,hA⟩ := Y.level h hc
  obtain ⟨t,ht⟩ := descend P F (by
    intro g z
    obtain ⟨x,hx⟩ := Y.j.surjective (f.map (first Y.Y Y.Y) z)
    obtain ⟨y,hy⟩ := Y.j.surjective (f.map (second Y.Y Y.Y) z)
    have hz : z = paired (Y.j x) (Y.j y) := by
      apply pair_ext
      · rw [pair_first,hx]
      rw [pair_second,hy]
    rw [hz,paired_smul,hA,hA,he,he,hA,mulVec_add])
  exact ⟨t,fun x y ↦ (ht _).trans (he x y)⟩

/-- All coefficient maps follow from the labelled actions. This includes
the comparison of two separately chosen covers at the same precision. -/
theorem Sample.reduction (Y : Sample P c B R a) (Z : Sample P c B R b)
    (h : AtEach P c B R) (hc : generates c) (hab : a ≤ b) :
    ∃ t : Z.Y ⟶ Y.Y, ∀ x, (fibre (chosen L m)).map t (Z.j x) =
      Y.j (fun i ↦ ZMod.castHom (pow_dvd_pow p hab) _ (x i)) := by
  let f := ZMod.castHom (pow_dvd_pow p hab) (ZMod (p^a))
  let u := fun z ↦ Y.j (f ∘ Z.j.symm z)
  have eu x : u (Z.j x) = Y.j (f ∘ x) := by simp only [u,Equiv.symm_apply_apply]
  obtain ⟨A,hA⟩ := Y.level h hc
  obtain ⟨D,hD⟩ := Z.level h hc
  have e := (unique_level P.sections.proj hc).elim (D.reduce hab) A
  have hk g : f.mapMatrix (D.r g) = A.r g := congrArg (fun T ↦ T.r g) e
  obtain ⟨t,ht⟩ := descend P u (by
    intro g z
    obtain ⟨x,rfl⟩ := Z.j.surjective z
    rw [hD,eu,eu,hA,← hk]
    apply congrArg Y.j
    exact funext (f.map_mulVec _ _))
  exact ⟨t,fun x ↦ (ht _).trans (eu x)⟩

def Sample.additive (Y : Sample P c B R a) (h : AtEach P c B R) (hc : generates c) :
    AdditiveFibre (chosen L m) p a W where
  Y := Y.Y
  j := Y.j
  sum := (Y.plus h hc).choose
  adds := (Y.plus h hc).choose_spec

def AtEach.system (h : AtEach P c B R) (hc : generates c) : AdditiveTower P p W where
  level a ha := (h a ha).some.additive h hc
  step a ha := (h a ha).some.reduction (h (a+1) (Nat.succ_pos a)).some h hc (Nat.le_succ a)

theorem AtEach.ground (h : AtEach P c B R) (hc : generates c) :
    (h.system hc).tower.overGround := by
  intro a ha
  let Y := (h a ha).some
  exact ⟨Y.V,Y.ring,Y.alg,Y.finite,Y.flat,Y.etale,⟨Iso.refl _⟩⟩

theorem AtEach.circles (h : AtEach P c B R) (hc : generates c) :
    (h.system hc).tower.actsOnCircles c B :=
  fun a ha ↦ (h a ha).some.circle

theorem AtEach.realize (h : AtEach P c B R) (hc : generates c) (g : GK L) :
    (h.system hc).tower.fermat.action g = R g := by
  apply FiniteMonodromy.ext_integral
  intro a
  rw [FiniteMonodromy.reduce]
  by_cases ha : 0 < a
  · let F := (h.system hc).tower
    let Z := (h a ha).some
    change F.matrices a g = _
    rw [F.positive ha]
    let T := F.atLevel a ha
    have he (v) : T.perm g v = (toZModPow a).mapMatrix (R g) *ᵥ v :=
      Z.j.injective ((permutations_apply _ _ _).trans (Z.zero g v))
    exact (Recovered.columns_of_matrix (T.apply g)).symm.trans (Recovered.columns_of_matrix he)
  obtain rfl : a = 0 := Nat.eq_zero_of_not_pos ha
  haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _

theorem AtEach.rational (h : AtEach P c B R) (hc : generates c) (g : GK L) :
    (h.system hc).tower.fermat.rationalAction g = (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (R g) :=
  congrArg _ (h.realize hc g)

def Sample.map (Y : Sample P c B R a) (Z : Sample P c B R b)
    (h : AtEach P c B R) (hc : generates c) (hab : a ≤ b) : Z.Y ⟶ Y.Y :=
  (Y.reduction Z h hc hab).choose

theorem Sample.map_point (Y : Sample P c B R a) (Z : Sample P c B R b)
    (h : AtEach P c B R) (hc : generates c) (hab : a ≤ b) (x) :
    (fibre (chosen L m)).map (Y.map Z h hc hab) (Z.j x) =
      Y.j (fun i ↦ ZMod.castHom (pow_dvd_pow p hab) _ (x i)) :=
  (Y.reduction Z h hc hab).choose_spec x

theorem Sample.test (Z : Sample P c B R a) {Y : CoverOn (chosen L m)}
    {f g : Z.Y ⟶ Y} (e : ∀ x,
      (fibre (chosen L m)).map f (Z.j x) = (fibre (chosen L m)).map g (Z.j x)) : f = g := by
  let H := GenericSets.affine_sites L m
  letI := H.category
  letI : FiberFunctor (fibre (chosen L m)) := H.geometric
  apply (fibre (chosen L m)).map_injective
  ext x : 1
  obtain ⟨x,rfl⟩ := Z.j.surjective x
  exact e x

theorem Sample.id (Y : Sample P c B R a) (h : AtEach P c B R) (hc : generates c) :
    Y.map Y h hc le_rfl = 𝟙 Y.Y := by
  apply Y.test
  intro x
  rw [Y.map_point,CategoryTheory.Functor.map_id]
  have he : ZMod.castHom (pow_dvd_pow p (le_refl a)) (ZMod (p^a)) = RingHom.id _ :=
    Subsingleton.elim _ _
  rw [he]
  rfl

theorem Sample.compose {d : ℕ} (Y : Sample P c B R a) (Z : Sample P c B R b)
    (T : Sample P c B R d) (h : AtEach P c B R) (hc : generates c)
    (hab : a ≤ b) (hbd : b ≤ d) :
    Z.map T h hc hbd ≫ Y.map Z h hc hab = Y.map T h hc (hab.trans hbd) := by
  apply T.test
  intro x
  rw [CategoryTheory.Functor.map_comp,FintypeCat.comp_apply,Z.map_point,Y.map_point,Y.map_point]
  have he : (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p^a))).comp
      (ZMod.castHom (pow_dvd_pow p hbd) (ZMod (p^b))) =
      ZMod.castHom (pow_dvd_pow p (hab.trans hbd)) _ := Subsingleton.elim _ _
  exact congrArg Y.j (funext fun i ↦ DFunLike.congr_fun he (x i))

def Sample.iso (Y Z : Sample P c B R a) (h : AtEach P c B R) (hc : generates c) :
    Y.Y ≅ Z.Y where
  hom := Z.map Y h hc le_rfl
  inv := Y.map Z h hc le_rfl
  hom_inv_id := (Y.compose Z Y h hc le_rfl le_rfl).trans (Y.id h hc)
  inv_hom_id := (Z.compose Y Z h hc le_rfl le_rfl).trans (Z.id h hc)

omit [NumberField L] in
/-- Two integral actions with the same geometric restriction agree everywhere
once they agree on the splitting. -/
theorem determined {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {π : Γ →* GK L} (s : GK L →* Γ) (hs : ∀ k, π (s k) = k)
    {f g : Γ →* Matrix W W ℤ_[p]}
    (hf : ∀ i j, Continuous fun t ↦ f t i j) (hg : ∀ i j, Continuous fun t ↦ g t i j)
    (hz : ∀ k, f (s k) = g (s k)) {D : Set Γ} (hd : (π.ker : Set Γ) ⊆ closure D)
    (hd' : Set.EqOn f g D) : f = g := by
  apply MonoidHom.ext
  intro x
  obtain ⟨a,ha⟩ := factor_section s hs x
  have he : f a.val = g a.val := by
    ext i j
    exact (isClosed_eq (hf i j) (hg i j)).closure_subset_iff.mpr
      (fun t ht ↦ congrArg (fun X : Matrix W W ℤ_[p] ↦ X i j) (hd' ht)) (hd a.property)
  rw [ha,map_mul,map_mul,hz,he]

theorem loopClosure (hc : generates c) :
    (P.pr.ker : Set P.Γ) ⊆ closure (P.pr.ker.subtype '' (Set.range (Subgroup.closure (Set.range c)).subtype)) := by
  intro g hg
  let k : P.pr.ker := ⟨g,hg⟩
  exact image_closure_subset_closure_image continuous_subtype_val
    ⟨k,hc k,rfl⟩

omit [NumberField L] in
theorem same_finite {F G : FiniteMonodromy (GK L) W p}
    (e : ∀ g, F.action g = G.action g) : F = G := by
  have he : F.r = G.r := by
    funext n
    apply MonoidHom.ext
    intro g
    rw [← F.reduce,← G.reduce,e]
  cases F
  cases G
  congr

/-- A matrix can be tested independently at every precision. The cover and
the labelling used to test it may depend on the element and the precision. -/
def Reads (P : PointedLine L m) (c : I → P.pr.ker) (B : I → Matrix W W ℤ)
    (R : GK L → Matrix W W ℤ_[p]) (g : P.Γ) (D : Matrix W W ℤ_[p]) : Prop :=
  ∀ a : ℕ, 0 < a → ∃ Y : Sample P c B R a, ∀ v,
    P.identify g • Y.j v = Y.j ((toZModPow a).mapMatrix D *ᵥ v)

theorem AtEach.point (h : AtEach P c B R) (hc : generates c)
    {F : FiniteMonodromy (GK L) W p} (e : ∀ k, F.action k = R k)
    (X : Levels P.sections.zero c B F) (g : P.Γ) (n : ℕ) (Y : Sample P c B R n) (v) :
    P.identify g • Y.j v = Y.j ((X.fibre n).r g *ᵥ v) := by
  obtain rfl := same_finite (F:=h.fermat) (G:=F) (fun k ↦ (h.action k).trans (e k).symm)
  obtain ⟨T,hT⟩ := Y.level h hc
  obtain rfl := (unique_level P.sections.proj hc).elim T (X.fibre n)
  exact hT g v

theorem AtEach.reads_iff (h : AtEach P c B R) (hc : generates c)
    {F : FiniteMonodromy (GK L) W p} (e : ∀ k, F.action k = R k)
    (X : Levels P.sections.zero c B F) (g : P.Γ) (D : Matrix W W ℤ_[p]) :
    Reads P c B R g D ↔ (X.assemble P.sections.proj hc).action g = D := by
  have hval n (Y : Sample P c B R n) (v) :
      P.identify g • Y.j v =
        Y.j ((toZModPow n).mapMatrix ((X.assemble P.sections.proj hc).action g) *ᵥ v) := by
    rw [FiniteMonodromy.reduce]
    exact h.point hc e X g n Y v
  constructor
  · intro hD
    apply FiniteMonodromy.ext_integral
    intro n
    by_cases hn : 0 < n
    · obtain ⟨Y,hY⟩ := hD n hn
      ext i j
      have ee := Y.j.injective ((hval n Y (Pi.single j 1)).symm.trans (hY (Pi.single j 1)))
      rw [mulVec_single_one,mulVec_single_one] at ee
      exact congrFun ee i
    obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  rintro rfl n hn
  exact ⟨(h n hn).some,hval n _⟩

theorem AtEach.test (h : AtEach P c B R) (hc : generates c)
    {F : FiniteMonodromy (GK L) W p} (e : ∀ k, F.action k = R k)
    (X : Levels P.sections.zero c B F) (g : P.Γ) (f : Matrix W W ℤ_[p] → Prop) :
    (∃ D, Reads P c B R g D ∧ f D) ↔ f ((X.assemble P.sections.proj hc).action g) := by
  simp only [h.reads_iff hc e X,exists_eq_left']

end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open LinePaths.GeometricLine.Base CategoryTheory
open Specialization.RadicalCover.Generic.Splitting
variable [NumberField K] {P : PointedLine K m} {U₀ : Circles C P.pr}
    {F : FermatCoefficients C p} {a : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

theorem PrimeAction.of_section {X Y : PrimeAction U₀.loops p} (hd : U₀.Geometric)
    (e : ∀ k, X.s (P.sections.zero k) = Y.s (P.sections.zero k)) :
    X = Y := by
  have es : X.s = Y.s := by
    refine determined P.sections.zero P.sections.proj X.continuous Y.continuous e
      (loopClosure hd.dense) ?_
    have eh : Set.EqOn (X.s.comp P.pr.ker.subtype) (Y.s.comp P.pr.ker.subtype)
        (Set.range U₀.etale) := by
      rintro _ ⟨i,rfl⟩
      change X.s (U₀.etale i).val = Y.s (U₀.etale i).val
      rw [← U₀.etale_at,X.pull,Y.pull]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact MonoidHom.eqOn_closure eh i.property
  cases X
  cases Y
  congr

theorem Circles.Geometric.zero (h : U₀.Geometric) (X : U₀.Extensions P.sections F) (g : GK K) :
    (h.prime X).integral.action.s (P.sections.zero g) = F.A.action g := by
  apply FiniteMonodromy.ext_integral
  intro n
  change (PadicInt.toZModPow n).mapMatrix ((h.prime X).T.action (P.sections.zero g)) = _
  rw [FiniteMonodromy.reduce,FiniteMonodromy.reduce]
  exact (X.fibre n).zero g

structure EvenSamples (P : PointedLine K m) (U : Circles C P.pr) (p : ℕ) [Fact p.Prime] where
  r : GK K → Matrix C.W C.W ℤ_[p]
  covers : AtEach P U.etale (fun i ↦ (U.betti i).val) r
  reversal : ∀ g, (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g) *
      (Int.castRingHom _).mapMatrix C.J = (Int.castRingHom _).mapMatrix C.J *
      (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g)
  natural : ∀ g (d b : diagonals m (AlgebraicClosure K)), Coordinates g d b →
    (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g) * (Int.castRingHom _).mapMatrix (C.a d) =
      (Int.castRingHom _).mapMatrix (C.a b) * (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g)
  pairing : ∀ g, ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g))ᵀ *
      (Int.castRingHom _).mapMatrix C.Q.val * (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g) =
    (algebraMap ℤ_[p] ℚ_[p]) (((epsilon K p g) ^ ((2:ℤ)-m)).val) •
      (Int.castRingHom ℚ_[p]).mapMatrix C.Q.val

def EvenSamples.fromLevels (X : EvenSamples P U₀ p) (hd : U₀.Geometric) :
    EvenCovariant P U₀ p where
  toAdditiveTower := X.covers.system hd.dense
  integral := X.covers.ground hd.dense
  circles := X.covers.circles hd.dense
  reversal g := by rw [X.covers.rational]; exact X.reversal g
  diagonal g z b h := by rw [X.covers.rational]; exact X.natural g z b h
  cup g := by rw [X.covers.rational]; exact X.pairing g

def EvenSamples.test (X : EvenSamples P U₀ p) (f : PrimeAction U₀.loops p → Prop) : Prop :=
  ∃ T, (∀ g, T.s (P.sections.zero g) = X.r g) ∧ f T

def EvenSamples.action (X : EvenSamples P U₀ p) (h : U₀.Geometric) : PrimeAction U₀.loops p :=
  (h.prime ((X.fromLevels h).full.system h)).integral.action

theorem EvenSamples.action_zero (X : EvenSamples P U₀ p) (h : U₀.Geometric) (g : GK K) :
    (X.action h).s (P.sections.zero g) = X.r g :=
  (h.zero ((X.fromLevels h).full.system h) g).trans (X.covers.realize h.dense g)

theorem EvenSamples.test_iff (X : EvenSamples P U₀ p) (h : U₀.Geometric)
    (f : PrimeAction U₀.loops p → Prop) :
    X.test f ↔ f (X.action h) := by
  refine ⟨?_,fun hf ↦ ⟨_,X.action_zero h,hf⟩⟩
  rintro ⟨T,hT,hf⟩
  have e : T = X.action h := PrimeAction.of_section h
    (fun k ↦ (hT k).trans (X.action_zero h k).symm)
  exact e ▸ hf

theorem EvenSamples.one (X : EvenSamples P U₀ p) (h : U₀.Geometric)
    (g : P.Γ) (f : Matrix C.W C.W ℤ_[p] → Prop) :
    (∃ A, Reads P U₀.etale (fun i ↦ (U₀.betti i).val) X.r g A ∧ f A) ↔ f ((X.action h).s g) :=
  X.covers.test h.dense (F:=(X.fromLevels h).full.fermatData.A)
    (X.covers.realize h.dense) ((X.fromLevels h).full.system h) g f

attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PrimeAction

def EvenSamples.byFrobenius (X : EvenSamples P U₀ p) (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          ∃ D, Reads P U₀.etale (fun i ↦ (U₀.betti i).val) X.r
              (P.sections.path Y x hx z.φ⁻¹) D ∧
          Nonempty (Hypersurface.Geometric.EtaleTrace m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix D)
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))

theorem EvenSamples.traces (X : EvenSamples P U₀ p) (h : U₀.Geometric)
    (hω : IsPrimitiveRoot ω m) (ht : X.byFrobenius hω) :
    (X.action h).etaleTrace P.sections hω := by
  intro L _ _ _ Y hl x hx z hp a
  have h₀ := ht Y hl x hx z hp a
  rw [X.one h] at h₀
  exact h₀

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

omit [NumberField N] [Algebra L N] [NumberField L] in
theorem IntegralStalk.of_section {X : Betti A e hz} {T U : IntegralStalk X δ p}
    (P : LinePaths pr D.m) (e : ∀ k, T.s (P.zero k) = U.s (P.zero k)) : T = U := by
  have es : T.s = U.s := by
    refine determined P.zero P.proj T.continuous U.continuous e A.dense ?_
    rintro _ ⟨t,rfl⟩
    rw [T.pull,U.pull]
  cases T
  cases U
  congr

omit [NumberField L] [NumberField N] [DecidableEq ι] in
theorem FermatFibre.of_action {X Y : FermatFibre O Q p}
    (h : ∀ g, X.A.action g = Y.A.action g) : X = Y := by
  have es : X.A = Y.A := same_finite h
  cases X
  cases Y
  congr

structure OddSamples (C : PointedLine L D.m) (S : RootLoops C.pr D.m)
    (O : Operators e hz) (Q : FieldView L N) (p : ℕ) [Fact p.Prime] where
  r : GK L → Matrix O.W O.W ℤ_[p]
  covers : AtEach C S.circles O.circleMatrix r
  natural : ∀ g (z b : Slots (labels D e) → rootsOfUnity D.m N),
    (∀ i, actOn g (Q.subfield (z i).val.val) = Q.subfield (b i).val.val) →
    (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g) * (Int.castRingHom _).mapMatrix (O.a z) =
      (Int.castRingHom _).mapMatrix (O.a b) * (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g)
  pairing : ∀ g, ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g))ᵀ *
      (Int.castRingHom _).mapMatrix O.J.val * (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g) =
    (algebraMap ℤ_[p] ℚ_[p]) (((epsilon L p g) ^ ((2:ℤ)-D.m)).val) •
      (Int.castRingHom ℚ_[p]).mapMatrix O.J.val

def OddSamples.fromLevels (X : OddSamples C S O Q p) : OddCovariant C S O Q p where
  toAdditiveTower := X.covers.system S.dense
  integral := X.covers.ground S.dense
  circles := X.covers.circles S.dense
  diagonal g z b h := by rw [X.covers.rational]; exact X.natural g z b h
  cup g := by rw [X.covers.rational]; exact X.pairing g

/-- The comparison may use a new stalk for every test. It need only agree
on the section at zero in the prescribed Betti basis. -/
def OddSamples.test (X : OddSamples C S O Q p) (d : finrank L N = 2)
    (f : CircleComparison O S (quadraticSign Q d) p → Prop) : Prop :=
  ∃ T, (∀ g, T.s (C.sections.zero g) = X.r g) ∧ f T

def OddSamples.action (X : OddSamples C S O Q p) (h : O.OneTurn)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) :
    CircleComparison O S (quadraticSign Q d) p :=
  (h.comparison X.fromLevels.full.covers.levels).compared hr hn d

theorem OddSamples.action_zero (X : OddSamples C S O Q p) (h : O.OneTurn)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (g : GK L) :
    (X.action h hr hn d).s (C.sections.zero g) = X.r g :=
  (X.fromLevels.full.fermatFibre.section_at_zero X.fromLevels.full.covers.levels h g).trans
    (X.covers.realize S.dense g)

theorem OddSamples.test_iff (X : OddSamples C S O Q p) (h : O.OneTurn)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (f : CircleComparison O S (quadraticSign Q d) p → Prop) :
    X.test d f ↔ f (X.action h hr hn d) := by
  refine ⟨?_,fun hf ↦ ⟨_,X.action_zero h hr hn d,hf⟩⟩
  rintro ⟨T,hT,hf⟩
  have e : T.stalk = (X.action h hr hn d).stalk :=
    IntegralStalk.of_section C.sections (fun g ↦ (hT g).trans (X.action_zero h hr hn d g).symm)
  have he : T.s = (X.action h hr hn d).s := congrArg IntegralStalk.s e
  have he' : T = X.action h hr hn d := by
    generalize X.action h hr hn d = U at *
    cases T
    cases U
    congr
  exact he' ▸ hf

open Hypersurface
attribute [local instance] Middle.fullResidue
def OddSamples.etaleIntersection (F : OddSamples C S O Q p) (g : GK L)
    {v : Place N} (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  exact Nonempty (Geometric.EtaleTrace D.m (Primes.norm v)
    (0 : AlgebraicClosure (residueAt v))
    (Hypersurface.diagonal (m:=D.m) (I:=Slots (labels D e)))
    ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (F.r g))
    (fun z ↦ (Int.castRingHom ℚ_[p]).mapMatrix
      (O.a (matchRoots (PositiveBG.Orientation.tag_primitive hz hv) (anchor_primitive hz) ∘ z))))

def OddSamples.etaleFermat (F : OddSamples C S O Q p) : Prop :=
  ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m,
    F.etaleIntersection (Q.emb z.φ⁻¹) hv

theorem OddSamples.fermat {X : OddSamples C S O Q p} (h : X.etaleFermat) :
    X.fromLevels.full.fermatFibre.etaleFermat := by
  intro z hp hm
  have hz := h z hp hm
  have he (g : GK L) : X.fromLevels.full.fermatFibre.A.action g = X.r g :=
    X.covers.realize S.dense g
  unfold FermatFibre.etaleIntersection
  rw [he]
  exact hz

theorem OddSamples.one (X : OddSamples C S O Q p)
    (h : O.OneTurn) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (g : C.Γ) (f : Matrix O.W O.W ℤ_[p] → Prop) :
    (∃ A, Reads C S.circles O.circleMatrix X.r g A ∧ f A) ↔ f ((X.action h hr hn d).s g) :=
  X.covers.test S.dense (F:=X.fromLevels.full.fermatFibre.A)
    (X.covers.realize S.dense) X.fromLevels.full.covers.levels g f

open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

def Operators.movingAt (O : Operators e hz) {β t : K} {v : Place K}
    (hb : IsPrimitiveRoot β D.m) (r : ReductionAt v t D.m) (A : Matrix O.W O.W ℤ_[p]) :
    Prop := by
  haveI := res_max v
  exact Nonempty (Geometric.EtaleTrace D.m (Primes.norm v) r.geometric
    (fun z : Diagonal.symmetry (labels D e) _ ↦ Hypersurface.diagonal z.val)
    ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix A)
    (fun z ↦ (Int.castRingHom ℚ_[p]).mapMatrix
      (O.a (matchRoots (PositiveBG.Orientation.tag_primitive hb r.good)
        (anchor_primitive hz) ∘ z.val))))

def OddSamples.byFrobenius (X : OddSamples C S O Q p) (hn : Nonreal N)
    (d : finrank L N = 2) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt C.sections Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      ∀ z : Frobenius K, z.v ∉ atPrime K p →
        ∀ r : ReductionAt z.v (algebraMap H K t) D.m,
          ∃ A, Reads C S.circles O.circleMatrix X.r (J.inside z.φ⁻¹) A ∧
            O.movingAt ht' r A

theorem OddSamples.traces (X : OddSamples C S O Q p)
    (h : O.OneTurn) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (ht : X.byFrobenius hn d) :
    (X.action h hr hn d).stalk.etaleSections hn C.sections := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs t hx
  dsimp only
  intro z hp r
  have h₀ := ht w Q' hH hK hs t hx z hp r
  rw [X.one h hr hn d] at h₀
  exact h₀

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 17000000

def OddSamples.periods (X : OddSamples C S O Q p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
    (hn : Nonreal N) (d : finrank L N = 2) (Y : Ground.Projective.Relative (labels D e) N) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt C.sections Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        X.test d fun U ↦ U.stalk.fibreHodge J Y ht' (liftCompletion (standardCp p)) s) ∧
      (X.test d fun U ↦ U.stalk.smoothFibres J R₀.cris (algebraMap H K t)) ∧
        ∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
          {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        X.test d fun U ↦ U.stalk.oneLabel J R₀ H₀ h₀ P₀ κ hx Y.coordinates ht'

theorem OddSamples.bundle (X : OddSamples C S O Q p) (h : O.OneTurn)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    {Y : Ground.Projective.Relative (labels D e) N}
    (b : X.periods R₀ H₀ h₀ P₀ hn d Y) :
    (X.action h hr hn d).stalk.oneBundle R₀ H₀ h₀ P₀ hn C.sections Y := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hr' hdeg hs t ht
  obtain ⟨hY,hF,hG⟩ := b w Q' hr' hdeg hs t ht
  exact ⟨fun s ↦ (X.test_iff h hr hn d _).mp (hY s), (X.test_iff h hr hn d _).mp hF,
    fun κ _ hx ↦ (X.test_iff h hr hn d _).mp (hG κ hx)⟩

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open LinePaths.GeometricLine.Base CategoryTheory
open Specialization.RadicalCover.Generic.Splitting
variable [NumberField K] {P : PointedLine K m} {U₀ : Circles C P.pr}
    {F : FermatCoefficients C p} {a : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Untwisted PrimeAction Induction LocalParameter DirectArtin

def EvenSamples.periods (X : EvenSamples P U₀ p)
    (D : ReciprocitySystem.{u}) (M : Rational.Models)
    (hω : IsPrimitiveRoot ω m) (n : ℕ) :
    Prop :=
  m ∣ p-1 →
    let V := (fixedLattice.{u} p).valn
    haveI := (fixedLattice.{u} p).char
    let κ := (fixedLattice.{u} p).identify
    let j := fieldChoice p K
    let A := (C.stalk (world V)).projector hω (Betti.chosenAt j hω) n
    ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x^m ≠ 1),
    (X.test fun T ↦ T.pole P.sections Y x hx κ.toRingHom A n) ∧
    (∀ v : atPrime L p, (atField v.val x)^m ≠ 1 →
      ∀ a : O v.val, atField v.val x = into (O v.val) a → IsUnit (a^m-1) →
      X.test fun T ↦ T.atCompletion P.sections Y x hx M v) ∧
    (∀ v : PointAt L p, (atField v.v x)^m ≠ 1 →
      ∀ a : O v.v, atField v.v x = into (O v.v) a → a ∈ IsLocalRing.maximalIdeal (O v.v) →
      X.test fun T ↦ T.ordinaryWeightZero P.sections Y x hx D κ.toRingHom A n v)

theorem EvenSamples.bundle (X : EvenSamples P U₀ p) (h : U₀.Geometric)
    {D : ReciprocitySystem.{u}} {M : Rational.Models} {hω : IsPrimitiveRoot ω m} {n : ℕ}
    (t : X.periods D M hω n) :
    (X.action h).completedComparison D M P.sections hω n := by
  haveI := (fixedLattice.{u} p).char
  intro hp
  dsimp only
  intro L _ _ _ Y hr x hx
  obtain ⟨hu,hs,hg⟩ := t hp Y hr x hx
  exact ⟨(X.test_iff h _).mp hu,
    fun v hv a ha hm ↦ (X.test_iff h _).mp (hs v hv a ha hm),
    fun v hv a ha hm ↦ (X.test_iff h _).mp (hg v hv a ha hm)⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

inductive EvenIndependent (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K) (U : Circles Y.betti (s₀.line K m).pr)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hd : Circles.NodalPresentation (Y.ranked hω) U)
    (s : Circles.full_prime_images hω (Y.ranked hω) (Fintype.card ι) U)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ T : EvenSamples (s₀.line K m) U p,
        T.byFrobenius hω ∧ T.periods P M hω (Fintype.card ι))

theorem EvenIndependent.restrict (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    EvenIndependent P s₀ M m K ι ht dim ho he →
    EvenEtale P s₀ M m K ι ht dim ho he := by
  rintro ⟨Y,U,hω,hd,h,H⟩
  refine .sheaves Y U hω hd h ?_
  intro p fp hp hm
  obtain ⟨X,hX,hP⟩ := H p hp hm
  have hG := (hd.deck hω ho).geometric ho
  exact ⟨X.fromLevels hG,X.traces hG hω hX,X.bundle hG hP⟩

def EvenFromSamples (s₀ : AllPoints.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenIndependent Q.family.inertiaSystem s₀ M m K ι ht dim ho he

theorem EvenFromSamples.restrict {s₀ : AllPoints.{u}} {M : Rational.Models}
    (e : EvenFromSamples s₀ M) :
    EvenFixedCharts s₀ M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenIndependent.restrict _ _ _ _ _ _ _ _ _ _ hQ.2⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

inductive OddIndependent (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (R : RootLoops (s₀.line L D.m).pr D.m) (Y : OnProjective e N) (hb : (Y.ops hz).boundaryInvariants)
    (hp : (Y.ops hz).LocalVariation)
    (hi : oneBasedCircuit Q d (s₀.line L D.m) R)
    (atTwo : ∃ F : OddSamples (s₀.line L D.m) R (Y.ops hz) Q 2, F.etaleFermat ∧
      F.byFrobenius hn d)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ F : OddSamples (s₀.line L D.m) R (Y.ops hz) Q ℓ, F.etaleFermat ∧
          F.byFrobenius hn d ∧ F.periods R₀ H₀ h₀ P₀ hn d D₀)

theorem OddIndependent.restrict (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddIndependent R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
      OddEtale R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro ⟨R,Y,hb,hp,hi,h₂,H⟩
  refine .sheaves R Y hb hp hi ?_ ?_
  · obtain ⟨F,hf,hs⟩ := h₂
    exact ⟨F.fromLevels,OddSamples.fermat hf,F.traces hp.turn hr hn d hs⟩
  · obtain ⟨C,hC,b,h₁⟩ := H
    refine ⟨C,hC,b,?_⟩
    dsimp only
    intro ℓ fp hℓ hdim hsplit
    obtain ⟨F,hf,hs,hw⟩ := h₁ ℓ hℓ hdim hsplit
    exact ⟨F.fromLevels,OddSamples.fermat hf,F.traces hp.turn hr hn d hs,
      OddSamples.bundle _ _ _ _ F hp.turn hr hn d hw⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
def OddFromSamples (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddIndependent F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e

theorem OddFromSamples.specialize {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromSamples T H) : OddFixedCharts T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddIndependent.restrict _ _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
end
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CharacterTensor (Published.withFiniteData d.theorems.fields Λ.flags W).core)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.theorems.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.theorems.fields Λ.flags W).core.oneDefiniteSpectrum)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromSamples (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.theorems.fields Λ.flags W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenFromSamples.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_independent_covers : Boston.Inertial.{u,u} :=
  torsion_from_etale_fixed_points d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e.restrict M

theorem away_from_independent_covers : Boston.FiniteImage.{u,u} :=
  away_from_etale_fixed_points d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e.restrict M

theorem statements_from_independent_covers : Boston.FullResults.{u} :=
  statements_from_etale_fixed_points d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e.restrict M

theorem witt_from_independent_covers : Deformation.FullWittCorollary.{u} :=
  witt_from_etale_fixed_points d Λ W E₁ L T U iC m₁ B P hs hf hx
    hΦ hP hL
    hr
    A S T₀ ⟨g.1,g.2.specialize⟩ c' a₀ r e.restrict M

end BUFM.PositiveBG

end

