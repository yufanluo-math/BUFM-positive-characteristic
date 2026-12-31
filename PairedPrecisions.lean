import Lean
import Verify
import SplitTraces






/-! # Integral comparison from pairs of finite precisions -/

noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent.TwistedTrace
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal Control.Adeles.Pieces
open SinglePlace.Middle PadicInt Primes Reduction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical Topology
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 380000
variable {W G F : Type u} [Fintype W] [DecidableEq W] [CommGroup G] [Fintype G] [Field F]
    {r : G →* Matrix W W ℤ} {p a b : ℕ} [Fact p.Prime]

abbrev truncation (p : ℕ) [Fact p.Prime] (a : ℕ) :
    Matrix W W ℤ_[p] →+* Matrix W W (ZMod (p^a)) := (toZModPow a).mapMatrix

theorem reduce_trans (hab : a ≤ b) (M : Matrix W W ℤ_[p]) :
    (ZMod.castHom (pow_dvd_pow p hab) _).mapMatrix (truncation p b M) =
      truncation p a M := by
  ext i j
  exact cast_toZModPow a b hab (M i j)

theorem reduce_eq (hab : a ≤ b) {M N : Matrix W W ℤ_[p]}
    (h : truncation p b M = truncation p b N) :
    truncation p a M = truncation p a N := by
  rw [← reduce_trans hab,← reduce_trans hab N,h]

theorem finite_digits (a : ℕ) : IsLocallyConstant (truncation (W:=W) p a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro M
  have h : ∀ᶠ N in 𝓝 M, ∀ i j, toZModPow a (N i j) = toZModPow a (M i j) := by
    simp only [Filter.eventually_all]
    exact fun i j ↦ (IsLocallyConstant.iff_eventually_eq _).mp
      ((CharacterPair.digits a).comp_continuous (continuous_apply_apply i j)) M
  filter_upwards [h] with N hN
  exact Matrix.ext hN

def blind (r : G →* Matrix W W ℤ) (b : ℕ) (X : Matrix W W ℤ_[p]) : Prop :=
  ∀ t : G, let A := (Int.castRingHom ℤ_[p]).mapMatrix (r t)
           truncation p b (X * A) = truncation p b (A * X) ∧ toZModPow b (X * A).trace = 0

omit [Fintype G] in
theorem blind.lower {X : Matrix W W ℤ_[p]} (h : blind r b X) (hab : a ≤ b) : blind r a X := by
  intro t
  refine ⟨reduce_eq hab (h t).1,?_⟩
  rw [← cast_toZModPow a b hab,(h t).2,ZMod.cast_zero]

omit [Fintype G] in
theorem blind.closed (r : G →* Matrix W W ℤ) (b : ℕ) :
    IsClosed {X : Matrix W W ℤ_[p] | blind r b X} := by
  simp only [blind,Set.setOf_forall]
  apply isClosed_iInter
  intro t
  let A := (Int.castRingHom ℤ_[p]).mapMatrix (r t)
  have hl : IsLocallyConstant fun X : Matrix W W ℤ_[p] ↦
      (truncation p b (X * A) = truncation p b (A * X) ∧ toZModPow b (X * A).trace = 0) := by
    have he (X : Matrix W W ℤ_[p]) : toZModPow b (X * A).trace = (truncation p b (X * A)).trace := by
      simp only [Matrix.trace,map_sum]; rfl
    simp_rw [he,map_mul]
    exact (finite_digits b).comp (fun T ↦ T * truncation p b A = truncation p b A * T ∧
      (T * truncation p b A).trace = 0)
  simpa only [eq_iff_iff,iff_true] using hl.isClosed_fiber True
variable {I : Type v} [Fintype I] [DecidableEq I] {d : I → G →* Fˣ}

theorem blind.zero [CharZero F] [IsAlgClosed F]
    (h : Multiplicities (linear (bettiAt F r)) d) (hd : Function.Injective d)
    {X : Matrix W W ℤ_[p]} (hx : ∀ b, blind r b X) : X = 0 := by
  refine separate h hd _ _ ?_ ?_ ?_
  · intro g
    rw [Matrix.zero_mul,Matrix.trace_zero]
    exact ext_of_toZModPow.mp fun b ↦ (hx b g).2.trans (map_zero _).symm
  · intro g
    exact FiniteMonodromy.ext_integral fun b ↦ (hx b g).1
  · intro g
    exact Commute.zero_left _

/-- There is a single precision for all the split Frobenius elements.
No invertibility condition on the group order enters the argument. -/
theorem precision [CharZero F] [IsAlgClosed F]
    (h : Multiplicities (linear (bettiAt F r)) d) (hd : Function.Injective d)
    (p : ℕ) [Fact p.Prime] (a : ℕ) :
    ∃ b : ℕ, a ≤ b ∧ ∀ X : Matrix W W ℤ_[p], blind r b X → truncation p a X = 0 := by
  letI := Crystalline.Rational.OverUnramified.Descent.compact_integers p
  letI : CompactSpace (Matrix W W ℤ_[p]) := inferInstanceAs (CompactSpace (W → W → ℤ_[p]))
  let Z (b : ℕ) := {X : Matrix W W ℤ_[p] | blind r b X ∧ truncation p a X ≠ 0}
  have cl (b : ℕ) : IsClosed (Z b) := (blind.closed r b).inter
    ((finite_digits a).isClopen_fiber 0).isOpen.isClosed_compl
  by_contra! bad
  have hn (b : ℕ) : (Z b).Nonempty := by
    obtain ⟨X,hX,hn⟩ := bad (max a b) (le_max_left a b)
    exact ⟨X,hX.lower (le_max_right _ _),hn⟩
  obtain ⟨X,hX⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    Z (fun i _ hx ↦ ⟨hx.1.lower (Nat.le_succ i),hx.2⟩) hn (cl 0).isCompact cl
  have he := Set.mem_iInter.mp hX
  have e : X = 0 := blind.zero h hd (fun b ↦ (he b).1)
  exact (he 0).2 (by rw [e,map_zero])
variable {L : Type u} [Field L] [NumberField L]

/-- Only finite observations on the section. The comparison at the real
place and the traces of the diagonal twists are integral. -/
structure Observations (L : Type u) [Field L] [NumberField L]
    (G W : Type u) where
  U : Set (GK L)
  opened : IsOpen U
  τ : GK L
  cover : ∀ g, g ∈ U ∨ τ⁻¹ * g ∈ U
  exceptional : Set (Place L)
  finite : exceptional.Finite
  betti : Matrix W W ℤ
  values : Frobenius L → G → ℤ

def Observations.fits (D : Observations L G W) (r : G →* Matrix W W ℤ)
    (a : ℕ) (x : GK L → Matrix W W ℤ_[p]) : Prop :=
  truncation p a (x D.τ) = truncation p a ((Int.castRingHom ℤ_[p]).mapMatrix D.betti) ∧
    ∀ z : Frobenius L, z.v ∉ D.exceptional → z.φ⁻¹ ∈ D.U → ∀ t : G,
      let A := (Int.castRingHom ℤ_[p]).mapMatrix (r t)
      truncation p a (x z.φ⁻¹ * A) = truncation p a (A * x z.φ⁻¹) ∧
        toZModPow a (x z.φ⁻¹ * A).trace = toZModPow a ((D.values z t : ℤ) : ℤ_[p])

variable {D : Observations L G W} {x y : GK L → Matrix W W ℤ_[p]}

omit [Fintype G] in
theorem Observations.fits.lower (h : D.fits r b x) (hab : a ≤ b) : D.fits r a x := by
  refine ⟨reduce_eq hab h.1,?_⟩
  intro z hz hg t
  refine ⟨reduce_eq hab (h.2 z hz hg t).1,?_⟩
  rw [← cast_toZModPow a b hab,← cast_toZModPow a b hab (D.values z t : ℤ_[p]),
    (h.2 z hz hg t).2]

omit [Fintype G] in
theorem Observations.fits.difference (h : D.fits r b x) (k : D.fits r b y)
    {z : Frobenius L} (hz : z.v ∉ D.exceptional) (hg : z.φ⁻¹ ∈ D.U) :
    blind r b (x z.φ⁻¹ - y z.φ⁻¹) := by
  intro t
  obtain ⟨h₁,h₂⟩ := h.2 z hz hg t
  obtain ⟨k₁,k₂⟩ := k.2 z hz hg t
  dsimp only at *
  rw [Matrix.sub_mul,Matrix.mul_sub,map_sub,map_sub,h₁,k₁,Matrix.trace_sub,map_sub,h₂,k₂,sub_self]
  exact ⟨rfl,rfl⟩
end BUFM.PositiveBG.RealCohomology.Descent.TwistedTrace
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent.TwistedTrace
open Matrix Module Finset Dwork.Fermat Dwork.DualPair.Integral.Diagonal Control.Adeles.Pieces
open SinglePlace.Middle PadicInt Primes Reduction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical Topology
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 380000
variable {W G F : Type u} [Fintype W] [DecidableEq W] [CommGroup G] [Fintype G] [Field F]
    {r : G →* Matrix W W ℤ} {p a b : ℕ} [Fact p.Prime]
variable {L : Type u} [Field L] [NumberField L]
    {D : Observations L G W} {x y : GK L → Matrix W W ℤ_[p]}
    {I : Type v} [Fintype I] [DecidableEq I] {d : I → G →* Fˣ}

/-- A lift of the entries only describes an action up to precision b. -/
structure Response (D : Observations L G W) (r : G →* Matrix W W ℤ)
    (b : ℕ) (x : GK L → Matrix W W ℤ_[p]) : Prop where
  agrees : D.fits r b x
  lc : IsLocallyConstant (fun g ↦ truncation p b (x g))
  mul : ∀ s t, truncation p b (x (s*t)) = truncation p b (x s) * truncation p b (x t)

omit [Fintype G] in
theorem Response.lower (h : Response D r b x) (hab : a ≤ b) : Response D r a x := by
  let f : Matrix W W (ZMod (p^b)) →+* Matrix W W (ZMod (p^a)) :=
    (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p^a))).mapMatrix
  refine ⟨h.agrees.lower hab,?_,?_⟩
  · have e : (fun g ↦ truncation p a (x g)) = (fun g ↦ f (truncation p b (x g))) :=
      funext fun g ↦ (reduce_trans hab _).symm
    rw [e]
    exact h.lc.comp f
  · intro s t
    simp only [← reduce_trans hab, h.mul, map_mul]

def Precise (r : G →* Matrix W W ℤ) (p : ℕ) [Fact p.Prime] (a b : ℕ) :=
  a ≤ b ∧ ∀ X : Matrix W W ℤ_[p], blind r b X → truncation p a X = 0

omit [Fintype G] in
theorem Precise.determine (E : Chebotarev L) (hr : Precise r p a b)
    (h : Response D r b x) (k : Response D r b y) (g : GK L) :
    truncation p a (x g) = truncation p a (y g) := by
  have u := h.lower hr.1
  have v := k.lower hr.1
  have eq : ∀ t ∈ D.U, truncation p a (x t) = truncation p a (y t) := by
    intro t ht
    let V := {s | truncation p a (x s) = truncation p a (x t)}
    let W' := {s | truncation p a (y s) = truncation p a (y t)}
    have op : IsOpen (D.U ∩ V ∩ W') :=
      (D.opened.inter (u.lc.isOpen_fiber _)).inter (v.lc.isOpen_fiber _)
    obtain ⟨z,hz,⟨hu,hx⟩,hy⟩ := E.geometric D.finite op ⟨t,⟨ht,rfl⟩,rfl⟩
    have hz' := hr.2 _ (h.agrees.difference k.agrees hz hu)
    rw [map_sub,sub_eq_zero] at hz'
    exact (Eq.symm hx).trans (hz'.trans hy)
  have he := u.agrees.1.trans v.agrees.1.symm
  rcases D.cover g with hg|hg
  · exact eq g hg
  have hi : truncation p a (x (D.τ * (D.τ⁻¹ * g))) =
      truncation p a (y (D.τ * (D.τ⁻¹ * g))) := by rw [u.mul,v.mul,he,eq _ hg]
  rwa [mul_inv_cancel_left] at hi
open SinglePlace.BaseChange.LocalComparison.WD

/-- Simultaneous lifts at two finite precisions suffice. There is no
compatibility requirement between the choices for different pairs. -/
theorem recover [CharZero F] [IsAlgClosed F] (E : Chebotarev L)
    (h : Multiplicities (linear (bettiAt F r)) d) (hd : Function.Injective d)
    {Q : ℕ → (GK L → Matrix W W ℤ_[p]) → Prop}
    (hq : ∀ a b : ℕ, a ≤ b → 0 < b →
      ∃ x : GK L → Matrix W W ℤ_[p], Response D r b x ∧ Q a x) :
    ∃ R : GK L → Matrix W W ℤ_[p], ∀ a : ℕ, ∃ x, Q a x ∧
      ∀ g, truncation p a (R g) = truncation p a (x g) := by
  have hp (a : ℕ) : ∃ b, Precise r p a b ∧ 0 < b := by
    obtain ⟨b,hab,hb⟩ := precision h hd p a
    exact ⟨b+1,⟨Nat.le.step hab,fun X hX ↦ hb X (hX.lower (Nat.le_succ b))⟩,Nat.succ_pos _⟩
  choose b hb pos using hp
  choose X hX hQ using fun a ↦ hq a (b a) (hb a).1 (pos a)
  have stable {a w : ℕ} (hw : b a ≤ w)
      {y : GK L → Matrix W W ℤ_[p]} (hy : Response D r w y) (g : GK L) :
      truncation p a (X a g) = truncation p a (y g) :=
    (hb a).determine E (hX a) (hy.lower hw) g
  have comp (a e : ℕ) (hae : a ≤ e) (g : GK L) :
      truncation p a (X e g) = truncation p a (X a g) := by
    obtain ⟨y,hy,-⟩ := hq a (max (b a) (b e)) ((hb a).1.trans (le_max_left _ _))
      ((pos a).trans_le (le_max_left _ _))
    exact (reduce_eq hae (stable (le_max_right _ _) hy g)).trans
      (stable (le_max_left _ _) hy g).symm
  have lift (g : GK L) (i j : W) :
      ∃ x : ℤ_[p], ∀ n, toZModPow n x = truncation p n (X n g) i j := by
    refine TameCoordinate.padic_value _ ?_
    intro a e hae
    exact congrArg (fun T : Matrix W W (ZMod (p^a)) ↦ T i j)
      ((reduce_trans hae (X e g)).trans (comp a e hae g))
  exact ⟨fun g ↦ Matrix.of (fun i j ↦ (lift g i j).choose),
    fun a ↦ ⟨X a,hQ a,fun g ↦ Matrix.ext (fun i j ↦ (lift g i j).choose_spec a)⟩⟩
def Observations.realizes (D : Observations L G W) (r : G →* Matrix W W ℤ)
    (x : GK L → Matrix W W ℤ_[p]) : Prop :=
  x D.τ = (Int.castRingHom ℤ_[p]).mapMatrix D.betti ∧
    ∀ z : Frobenius L, z.v ∉ D.exceptional → z.φ⁻¹ ∈ D.U → ∀ t : G,
      let A := (Int.castRingHom ℤ_[p]).mapMatrix (r t)
      Commute (x z.φ⁻¹) A ∧ (x z.φ⁻¹ * A).trace = (D.values z t : ℤ_[p])

omit [Fintype G] in
theorem Observations.realizes.matching (h : D.realizes r x) (k : D.realizes r y) :
    Tests r x y :=
  ⟨D.U,D.τ,D.exceptional,D.opened,D.finite,D.cover,h.1.trans k.1.symm,
    fun z hz hg t ↦ ⟨(h.2 z hz hg t).1,(k.2 z hz hg t).1,
      (h.2 z hz hg t).2.trans (k.2 z hz hg t).2.symm⟩⟩

omit [Fintype G] in
theorem Observations.fits.transport (h : D.fits r a x)
    (he : ∀ g, truncation p a (y g) = truncation p a (x g)) : D.fits r a y := by
  refine ⟨(he _).trans h.1,?_⟩
  intro z hz hg t
  obtain ⟨h₁,h₂⟩ := h.2 z hz hg t
  dsimp only at *
  have eq (A : Matrix W W ℤ_[p]) :
      toZModPow a A.trace = (truncation p a A).trace := by simp only [Matrix.trace,map_sum]; rfl
  rw [eq,map_mul,map_mul,he]
  rw [map_mul,map_mul] at h₁
  rw [eq,map_mul] at h₂
  exact ⟨h₁,h₂⟩

omit [Fintype G] in
theorem Observations.realizes_of_fits (h : ∀ a, D.fits r a x) : D.realizes r x := by
  refine ⟨FiniteMonodromy.ext_integral fun a ↦ (h a).1,?_⟩
  intro z hz hg t
  exact ⟨FiniteMonodromy.ext_integral fun a ↦ ((h a).2 z hz hg t).1,
    ext_of_toZModPow.mp fun a ↦ ((h a).2 z hz hg t).2⟩

theorem recover_with_values [CharZero F] [IsAlgClosed F] (E : Chebotarev L)
    (h : Multiplicities (linear (bettiAt F r)) d) (hd : Function.Injective d)
    {Q : ℕ → (GK L → Matrix W W ℤ_[p]) → Prop}
    (hq : ∀ a b : ℕ, a ≤ b → 0 < b →
      ∃ x : GK L → Matrix W W ℤ_[p], Response D r b x ∧ Q a x) :
    ∃ R : GK L → Matrix W W ℤ_[p], D.realizes r R ∧ ∀ a : ℕ, ∃ x, Q a x ∧
      ∀ g, truncation p a (R g) = truncation p a (x g) := by
  obtain ⟨R,hR⟩ := recover E h hd (D:=D) (Q:=fun a x ↦ Q a x ∧ D.fits r a x)
    (fun a b hab hb ↦ by
      obtain ⟨x,hx,hQ⟩ := hq a b hab hb
      exact ⟨x,hx,hQ,hx.agrees.lower hab⟩)
  refine ⟨R,Observations.realizes_of_fits ?_,?_⟩
  · intro a
    obtain ⟨x,⟨-,hh⟩,he⟩ := hR a
    exact hh.transport he
  · intro a
    obtain ⟨x,⟨hQ,-⟩,he⟩ := hR a
    exact ⟨x,hQ,he⟩
end BUFM.PositiveBG.RealCohomology.Descent.TwistedTrace
end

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

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}
    {T : GK L → Matrix W W ℤ_[p]}

omit [Fintype α] [NeZero n] in
/-- Only the finite action in a single labelling is used here. -/
theorem Sample.response (Y : Sample P c B R a) (h : D.fits r a R) : Response D r a R := by
  let u := (permutations P Y.j).comp P.sections.zero
  have hz (g v) : u g v = (toZModPow a).mapMatrix (R g) *ᵥ v :=
    Y.j.injective ((permutations_apply _ _ _).trans (Y.zero g v))
  refine ⟨h,?_,?_⟩
  · have e : (fun g ↦ truncation p a (R g)) = fun g ↦ Recovered.columns (u g) :=
      funext fun g ↦ (Recovered.columns_of_matrix (hz g)).symm
    rw [e]
    exact ((permutations_lc Y.j).comp_continuous P.sections.cont).comp Recovered.columns
  · intro s t
    have e (v : W → ZMod (p^a)) :
        truncation p a (R (s*t)) *ᵥ v =
        (truncation p a (R s) * truncation p a (R t)) *ᵥ v := by
      unfold truncation
      rw [← hz,map_mul,Equiv.Perm.mul_apply,hz,hz,mulVec_mulVec]
    ext i j
    have ee := e (Pi.single j 1)
    rw [mulVec_single_one,mulVec_single_one] at ee
    exact congrFun ee i

def Sample.moveSection (Y : Sample P c B R a)
    (h : ∀ g, truncation p a (T g) = truncation p a (R g)) : Sample P c B T a where
  V := Y.V
  j := Y.j
  zero g v := by
    change _ = Y.j (truncation p a (T g) *ᵥ v)
    rw [h]; exact Y.zero g v
  circle := Y.circle
/-- For every pair of precisions one may pick new covers. At the lower
precision Q can express a cup identity or a test on a single Frobenius. -/
def PairedSamples (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ)
    (P : PointedLine L m) (c : I → P.pr.ker) (B : I → Matrix W W ℤ) (p : ℕ) [Fact p.Prime]
    (Q : ∀ a, ∀ R : GK L → Matrix W W ℤ_[p], Sample P c B R a → Prop) : Prop :=
  ∀ a b : ℕ, a ≤ b → 0 < b →
    ∃ x : GK L → Matrix W W ℤ_[p], Nonempty (Sample P c B x b) ∧ D.fits r b x ∧
      (0 < a → ∃ Y : Sample P c B x a, Q a x Y)

theorem PairedSamples.assemble (E : Chebotarev L)
    (hρ : Ranks (bettiAt Cplx.{u} r) (label j) survives) (hz : IsPrimitiveRoot ζ n)
    {Q : ∀ a, ∀ R : GK L → Matrix W W ℤ_[p], Sample P c B R a → Prop}
    (h : PairedSamples D r P c B p Q) :
    ∃ R : GK L → Matrix W W ℤ_[p], D.realizes r R ∧ AtEach P c B R ∧
      ∀ a : ℕ, 0 < a → ∃ x, (∀ g, truncation p a (R g) = truncation p a (x g)) ∧
        ∃ Y : Sample P c B x a, Q a x Y := by
  have hd := label_bijective (α:=α) j hz
  obtain ⟨R,t,s⟩ := recover_with_values E
    (hρ.multiplicities hd Dwork.Fermat.Characters.val all_survivors)
    (hd.injective.comp (fun _ _ e ↦ Dwork.Fermat.Characters.ext e)) (D:=D)
    (Q:=fun a x ↦ 0 < a → ∃ Y : Sample P c B x a, Q a x Y)
    (fun a b hab hb ↦ by
      obtain ⟨x,⟨Y⟩,hv,hQ⟩ := h a b hab hb
      exact ⟨x,Y.response hv,hQ⟩)
  refine ⟨R,t,?_,?_⟩
  · intro a ha
    obtain ⟨x,hQ,he⟩ := s a
    obtain ⟨Y,-⟩ := hQ ha
    exact ⟨Y.moveSection he⟩
  · intro a ha
    obtain ⟨x,hQ,he⟩ := s a
    exact ⟨x,he,hQ ha⟩
def FiniteRead (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ)
    (P : PointedLine L m) (c : I → P.pr.ker) (B : I → Matrix W W ℤ)
    (g : P.Γ) (A : Matrix W W ℤ_[p]) : Prop :=
  PairedSamples D r P c B p fun a _ Y ↦ ∀ v,
    P.identify g • Y.j v = Y.j (truncation p a A *ᵥ v)

theorem FiniteRead.separate (E : Chebotarev L)
    (hρ : Ranks (bettiAt Cplx.{u} r) (label j) survives) (hz : IsPrimitiveRoot ζ n)
    {g : P.Γ} {A : Matrix W W ℤ_[p]} (h : FiniteRead D r P c B g A)
    (hr : D.realizes r R) : SeparateRead r P c B R g A := by
  obtain ⟨x,hx,-,hQ⟩ := PairedSamples.assemble E hρ hz h
  refine ⟨x,hx.matching hr,?_⟩
  intro a ha
  obtain ⟨y,he,Y,hY⟩ := hQ a ha
  exact ⟨Y.moveSection he,hY⟩

/-- A test on the section itself may also use its own pair of finite levels. -/
theorem FiniteRead.at_section (E : Chebotarev L)
    (hρ : Ranks (bettiAt Cplx.{u} r) (label j) survives) (hz : IsPrimitiveRoot ζ n)
    {g : GK L} {A : Matrix W W ℤ_[p]} (h : FiniteRead D r P c B (P.sections.zero g) A)
    (hr : D.realizes r R) (hR : AtEach P c B R) : R g = A := by
  have hh := hR.restore E hρ hz (h.separate E hρ hz hr)
  apply FiniteMonodromy.ext_integral
  intro a
  by_cases ha : 0 < a
  · obtain ⟨Y,hY⟩ := hh a ha
    ext i j
    have he := Y.j.injective ((Y.zero g (Pi.single j 1)).symm.trans (hY (Pi.single j 1)))
    rw [mulVec_single_one,mulVec_single_one] at he
    exact congrFun he i
  obtain rfl : a = 0 := Nat.eq_zero_of_not_pos ha
  haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _
/-- The predicates passed to this lemma only concern the reduced matrices. -/
theorem PairedSamples.matrix (E : Chebotarev L)
    (hρ : Ranks (bettiAt Cplx.{u} r) (label j) survives) (hz : IsPrimitiveRoot ζ n)
    {Q : ∀ a : ℕ, (GK L → Matrix W W (ZMod (p^a))) → Prop}
    (h : PairedSamples D r P c B p (fun a x _ ↦ Q a (fun g ↦ truncation p a (x g)))) :
    ∃ R : GK L → Matrix W W ℤ_[p], D.realizes r R ∧
      ∃ hR : AtEach P c B R, ∀ a, 0 < a → Q a (hR.fermat.r a) := by
  obtain ⟨x,hx,hR,hQ⟩ := h.assemble E hρ hz
  refine ⟨x,hx,hR,?_⟩
  intro a ha
  obtain ⟨y,he,Y,hY⟩ := hQ a ha
  have eq : ⇑(hR.fermat.r a) = fun g ↦ truncation p a (y g) := by
    funext g
    rw [← hR.fermat.reduce,hR.action]
    exact he g
  rw [eq]
  exact hY
/-- The covariance test is imposed separately on each finite module.
The cup product is tested directly on pairs of vectors. -/
def FibreLaw (s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop) (J : Matrix W W ℤ)
    (q : GK L → ℤ_[p]) (a : ℕ) (X : GK L → Matrix W W (ZMod (p^a))) : Prop :=
  (∀ g A H, s g A H → X g * (Int.castRingHom _).mapMatrix A =
    (Int.castRingHom _).mapMatrix H * X g) ∧
  ∀ g (x y : W → ZMod (p^a)), (X g *ᵥ x) ⬝ᵥ
    ((Int.castRingHom _).mapMatrix J *ᵥ (X g *ᵥ y)) =
      toZModPow a (q g) * (x ⬝ᵥ ((Int.castRingHom _).mapMatrix J *ᵥ y))

def FibreSamples (D : Observations L (α → rootsOfUnity n K) W)
    (r : (α → rootsOfUnity n K) →* Matrix W W ℤ)
    (P : PointedLine L m) (c : I → P.pr.ker) (B : I → Matrix W W ℤ)
    (s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop) (J : Matrix W W ℤ)
    (q : GK L → ℤ_[p]) : Prop :=
  PairedSamples D r P c B p fun a x _ ↦ FibreLaw s J q a (fun g ↦ truncation p a (x g))

theorem FibreSamples.full (E : Chebotarev L)
    (hρ : Ranks (bettiAt Cplx.{u} r) (label j) survives) (hz : IsPrimitiveRoot ζ n)
    {s : GK L → Matrix W W ℤ → Matrix W W ℤ → Prop} {J : Matrix W W ℤ}
    {q : GK L → ℤ_[p]} (h : FibreSamples D r P c B s J q) :
    ∃ R : GK L → Matrix W W ℤ_[p], D.realizes r R ∧ AtEach P c B R ∧
    (∀ g A H, s g A H → (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (R g) *
        (Int.castRingHom _).mapMatrix A = (Int.castRingHom _).mapMatrix H *
        (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (R g)) ∧
    (∀ g, ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (R g))ᵀ *
        (Int.castRingHom _).mapMatrix J * (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (R g) =
      (algebraMap ℤ_[p] ℚ_[p]) (q g) • (Int.castRingHom ℚ_[p]).mapMatrix J) := by
  obtain ⟨R,hR,H,hQ⟩ := PairedSamples.matrix E hρ hz (Q:=FibreLaw s J q) h
  have hh (a : ℕ) : FibreLaw s J q a (H.fermat.r a) := by
    by_cases ha : 0 < a
    · exact hQ a ha
    obtain rfl : a = 0 := Nat.eq_zero_of_not_pos ha
    haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _,fun _ _ _ ↦ Subsingleton.elim _ _⟩
  refine ⟨R,hR,H,?_,?_⟩
  · intro g A B hs
    rw [← H.action g]
    exact (H.fermat.rational_intertwining g A B).mpr fun a ↦ (hh a).1 g A B hs
  · intro g
    rw [← H.action g]
    exact (H.fermat.rational_pairing g J (q g)).mpr fun a ↦ (hh a).2 g
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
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

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
abbrev OddValues (L : Type u) [Field L] [NumberField L] (O : Operators e hz) :=
  Observations L (Slots (labels D e) → rootsOfUnity D.m N) O.W

def OddFibre (C : PointedLine L D.m) (S : RootLoops C.pr D.m) (O : Operators e hz)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O) : Prop :=
  FibreSamples V O.a C S.circles O.circleMatrix
    (fun g A B ↦ ∃ z b : Slots (labels D e) → rootsOfUnity D.m N,
      (∀ i, actOn g (Q.subfield (z i).val.val) = Q.subfield (b i).val.val) ∧
        O.a z = A ∧ O.a b = B) O.J.val (fun g ↦ ((epsilon L p g) ^ ((2:ℤ)-D.m)).val)

variable {V : OddValues L O} {X : OddSamples C S O Q p}

omit [NumberField N] in
theorem OddFibre.full (E : Chebotarev L) (h : OddFibre C S O Q p V) :
    ∃ X : OddSamples C S O Q p, V.realizes O.a X.r := by
  obtain ⟨R,hR,hh,hn,hp⟩ := FibreSamples.full E O.ranks (anchor_primitive hz) h
  exact ⟨⟨R,hh,fun g z b he ↦ hn g _ _ ⟨z,b,he,rfl,rfl⟩,hp⟩,hR⟩

def OddComparison (C : PointedLine L D.m) (S : RootLoops C.pr D.m) (O : Operators e hz)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O)
    (d : finrank L N = 2) (f : CircleComparison O S (quadraticSign Q d) p → Prop) : Prop :=
  ∃ T, V.realizes O.a (T.s.comp C.sections.zero) ∧ f T

omit [NumberField N] in
theorem odd_comparison {d : finrank L N = 2} {f : CircleComparison O S (quadraticSign Q d) p → Prop}
    (h : V.realizes O.a X.r) (t : OddComparison C S O Q p V d f) : X.testWithTraces d f := by
  obtain ⟨T,ht,hf⟩ := t
  exact ⟨T,ht.matching h,hf⟩
def Operators.zeroAt (O : Operators e hz) (A : Matrix O.W O.W ℤ_[p])
    {v : Place N} (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  exact Nonempty (Geometric.EtaleTrace D.m (Primes.norm v)
    (0 : AlgebraicClosure (residueAt v))
    (Hypersurface.diagonal (m:=D.m) (I:=Slots (labels D e)))
    ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix A)
    (fun z ↦ (Int.castRingHom ℚ_[p]).mapMatrix
      (O.a (matchRoots (PositiveBG.Orientation.tag_primitive hz hv) (anchor_primitive hz) ∘ z))))

def OddZero (C : PointedLine L D.m) (S : RootLoops C.pr D.m) (O : Operators e hz)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O) : Prop :=
  ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m, ∃ A,
    FiniteRead V O.a C S.circles O.circleMatrix (C.sections.zero (Q.emb z.φ⁻¹)) A ∧
    O.zeroAt (p:=p) A hv

theorem OddZero.matching (E : Chebotarev L) (h : V.realizes O.a X.r)
    (t : OddZero C S O Q p V) : X.etaleFermat := by
  intro z hp hv
  obtain ⟨A,hA,he⟩ := t z hp hv
  have e := hA.at_section E O.ranks (anchor_primitive hz) h X.covers
  exact (show O.zeroAt (X.r (Q.emb z.φ⁻¹)) hv from e.symm ▸ he)
def OddMoving (C : PointedLine L D.m) (S : RootLoops C.pr D.m) (O : Operators e hz)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O)
    (hn : Nonreal N)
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
          ∃ A : Matrix O.W O.W ℤ_[p], FiniteRead V O.a C S.circles O.circleMatrix (J.inside z.φ⁻¹) A ∧
            O.movingAt ht' r A

omit [NumberField N] in
theorem OddMoving.matching (E : Chebotarev L) (h : V.realizes O.a X.r)
    {hn : Nonreal N} {d : finrank L N = 2}
    (t : OddMoving C S O Q p V hn d) : X.separateFrobenius hn d := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  dsimp only
  intro φ hp r
  obtain ⟨A,hd,hf⟩ := t w Q' hH hK hs z hx φ hp r
  exact ⟨A,hd.separate E O.ranks (anchor_primitive hz) h,hf⟩
def OddPeriods (C : PointedLine L D.m) (S : RootLoops C.pr D.m) (O : Operators e hz)
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime] (V : OddValues L O) (R₀ : Kummer.CrystallineRings)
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
        OddComparison C S O Q p V d fun U ↦ U.stalk.fibreHodge J Y ht' (liftCompletion (standardCp p)) s) ∧
      (OddComparison C S O Q p V d fun U ↦ U.stalk.smoothFibres J R₀.cris (algebraMap H K t)) ∧
        ∀ {V₁ : Curves.Valuation.{u} p} [CharZero V₁.D] (κ : ℤ_[p] ≃+* V₁.D)
          {ξ : V₁.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        OddComparison C S O Q p V d fun U ↦ U.stalk.oneLabel J R₀ H₀ h₀ P₀ κ hx Y.coordinates ht'

omit [NumberField N] in
theorem OddPeriods.matching (h : V.realizes O.a X.r)
    {hn : Nonreal N} {d : finrank L N = 2} {Y : Ground.Projective.Relative (labels D e) N}
    (b : OddPeriods C S O Q p V R₀ H₀ h₀ P₀ hn d Y) :
    X.periodsByTraces R₀ H₀ h₀ P₀ hn d Y := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hr' hdeg hs t ht
  obtain ⟨hY,hF,hG⟩ := b w Q' hr' hdeg hs t ht
  exact ⟨fun s ↦ odd_comparison h (hY s),odd_comparison h hF,fun κ _ hx ↦ odd_comparison h (hG κ hx)⟩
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

open Descent.TwistedTrace
attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PrimeAction

abbrev EvenValues (C : Betti m K) :=
  Observations K (ULift.{u} (Fin m) → rootsOfUnity m (AlgebraicClosure K)) C.W

def EvenFibre (P : PointedLine K m) (U₀ : Circles C P.pr) (p : ℕ) [Fact p.Prime]
    (B : AllCoordinates C) (Z₀ : EvenValues C) : Prop :=
  FibreSamples Z₀ B.a P U₀.etale (fun i ↦ (U₀.betti i).val)
    (fun g A H ↦ (A = C.J ∧ H = C.J) ∨ ∃ d b : diagonals m (AlgebraicClosure K),
      Coordinates g d b ∧ C.a d = A ∧ C.a b = H) C.Q.val (fun g ↦ ((epsilon K p g) ^ ((2:ℤ)-m)).val)

variable {Z₀ : EvenValues C} {X : EvenSamples P U₀ p} {B₀ : AllCoordinates C}

theorem EvenFibre.full (E : Chebotarev K) (hω : IsPrimitiveRoot ω m)
    (h : EvenFibre P U₀ p B₀ Z₀) : ∃ X : EvenSamples P U₀ p, Z₀.realizes B₀.a X.r := by
  obtain ⟨R,hR,hh,hn,hp⟩ := FibreSamples.full E B₀.ranks (Betti.chosen_primitive hω) h
  exact ⟨⟨R,hh,fun g ↦ hn g _ _ (.inl ⟨rfl,rfl⟩),
    fun g d b he ↦ hn g _ _ (.inr ⟨d,b,he,rfl,rfl⟩),hp⟩,hR⟩

def EvenComparison (P : PointedLine K m) (U₀ : Circles C P.pr) (p : ℕ) [Fact p.Prime]
    (B : AllCoordinates C) (Z₀ : EvenValues C)
    (f : PrimeAction U₀.loops p → Prop) : Prop :=
  ∃ T, Z₀.realizes B.a (T.s.comp P.sections.zero) ∧ f T

theorem even_comparison {f : PrimeAction U₀.loops p → Prop}
    (h : Z₀.realizes B₀.a X.r) (t : EvenComparison P U₀ p B₀ Z₀ f) : X.testWithTraces B₀ f := by
  obtain ⟨T,ht,hf⟩ := t
  exact ⟨T,ht.matching h,hf⟩
def EvenMoving (P : PointedLine K m) (U₀ : Circles C P.pr) (p : ℕ) [Fact p.Prime]
    (B : AllCoordinates C) (Z₀ : EvenValues C)
    (hω : IsPrimitiveRoot ω m) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          ∃ D : Matrix C.W C.W ℤ_[p], FiniteRead Z₀ B.a P U₀.etale (fun i ↦ (U₀.betti i).val)
              (P.sections.path Y x hx z.φ⁻¹) D ∧
          Nonempty (Hypersurface.Geometric.EtaleTrace m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix D)
            (fun g ↦ (Int.castRingHom ℚ_[p]).mapMatrix (C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))))

theorem EvenMoving.matching (E : Chebotarev K) (h : Z₀.realizes B₀.a X.r)
    {hω : IsPrimitiveRoot ω m} (t : EvenMoving P U₀ p B₀ Z₀ hω) :
    X.separateFrobenius B₀ hω := by
  intro L _ _ _ Y hr x hx z hp a
  obtain ⟨D,hd,hf⟩ := t Y hr x hx z hp a
  exact ⟨D,hd.separate E B₀.ranks (Betti.chosen_primitive hω) h,hf⟩
def EvenPeriods (P : PointedLine K m) (U₀ : Circles C P.pr) (p : ℕ) [Fact p.Prime]
    (B : AllCoordinates C) (Z₀ : EvenValues C) (D : ReciprocitySystem.{u}) (M : Rational.Models)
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
    (EvenComparison P U₀ p B Z₀ fun T ↦ T.pole P.sections Y x hx κ.toRingHom A n) ∧
    (∀ v : atPrime L p, (atField v.val x)^m ≠ 1 →
      ∀ a : O v.val, atField v.val x = into (O v.val) a → IsUnit (a^m-1) →
      EvenComparison P U₀ p B Z₀ fun T ↦ T.atCompletion P.sections Y x hx M v) ∧
    (∀ v : PointAt L p, (atField v.v x)^m ≠ 1 →
      ∀ a : O v.v, atField v.v x = into (O v.v) a → a ∈ IsLocalRing.maximalIdeal (O v.v) →
      EvenComparison P U₀ p B Z₀ fun T ↦ T.ordinaryWeightZero P.sections Y x hx D κ.toRingHom A n v)

theorem EvenPeriods.matching (h : Z₀.realizes B₀.a X.r)
    {D : ReciprocitySystem.{u}} {M : Rational.Models} {hω : IsPrimitiveRoot ω m} {n : ℕ}
    (t : EvenPeriods P U₀ p B₀ Z₀ D M hω n) :
    X.periodsByTraces B₀ D M hω n := by
  haveI := (fixedLattice.{u} p).char
  intro hp
  dsimp only
  intro L _ _ _ Y hr x hx
  obtain ⟨hu,hs,hg⟩ := t hp Y hr x hx
  exact ⟨even_comparison h hu,fun v hv a ha hm ↦ even_comparison h (hs v hv a ha hm),
    fun v hv a ha hm ↦ even_comparison h (hg v hv a ha hm)⟩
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

inductive EvenPairs (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K) (U : Circles Y.betti (s₀.line K m).pr)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hd : Circles.NodalPresentation (Y.ranked hω) U)
    (s : Circles.full_prime_images hω (Y.ranked hω) (Fintype.card ι) U)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ Z : EvenValues Y.betti,
        EvenFibre (s₀.line K m) U p (Y.entire hω) Z ∧
        EvenMoving (s₀.line K m) U p (Y.entire hω) Z hω ∧
        EvenPeriods (s₀.line K m) U p (Y.entire hω) Z P M hω (Fintype.card ι))

theorem EvenPairs.restrict (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    (Chebotarev K) → EvenPairs P s₀ M m K ι ht dim ho he →
    EvenSplitTests P s₀ M m K ι ht dim ho he := by
  rintro E ⟨Y,U,hω,hd,h,H⟩
  refine .sheaves Y U hω hd h ?_
  intro p fp hp hm
  obtain ⟨Z,hZ,hX,hP⟩ := H p hp hm
  obtain ⟨X,h⟩ := hZ.full E hω
  exact ⟨X,hX.matching E h,hP.matching h⟩

def EvenFromPairs (s₀ : AllPoints.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenPairs Q.family.inertiaSystem s₀ M m K ι ht dim ho he

theorem EvenFromPairs.restrict {s₀ : AllPoints.{u}} {M : Rational.Models}
    (e : EvenFromPairs s₀ M) (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) :
    EvenFromSplit s₀ M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenPairs.restrict _ _ _ _ _ _ _ _ _ _ (E K) hQ.2⟩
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

inductive OddPairs (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (R : RootLoops (s₀.line L D.m).pr D.m) (Y : OnProjective e N) (hb : (Y.ops hz).boundaryInvariants)
    (hp : (Y.ops hz).LocalVariation)
    (hi : oneBasedCircuit Q d (s₀.line L D.m) R)
    (atTwo : ∃ Z : OddValues L (Y.ops hz),
        OddFibre (s₀.line L D.m) R (Y.ops hz) Q 2 Z ∧
        OddZero (s₀.line L D.m) R (Y.ops hz) Q 2 Z ∧
        OddMoving (s₀.line L D.m) R (Y.ops hz) Q 2 Z hn d)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ Z : OddValues L (Y.ops hz),
        OddFibre (s₀.line L D.m) R (Y.ops hz) Q ℓ Z ∧
        OddZero (s₀.line L D.m) R (Y.ops hz) Q ℓ Z ∧
        OddMoving (s₀.line L D.m) R (Y.ops hz) Q ℓ Z hn d ∧
        OddPeriods (s₀.line L D.m) R (Y.ops hz) Q ℓ Z R₀ H₀ h₀ P₀ hn d D₀)

theorem OddPairs.restrict (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    Chebotarev L → OddPairs R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
      OddSplitTests R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro E ⟨R,Y,hb,hp,hi,h₂,H⟩
  refine .sheaves R Y hb hp hi ?_ ?_
  · obtain ⟨Z,hZ,hf,hs⟩ := h₂
    obtain ⟨F,h⟩ := hZ.full E
    exact ⟨F,hf.matching E h,hs.matching E h⟩
  · obtain ⟨C,hC,b,h₁⟩ := H
    refine ⟨C,hC,b,?_⟩
    dsimp only
    intro ℓ fp hℓ hdim hsplit
    obtain ⟨Z,hZ,hf,hs,hw⟩ := h₁ ℓ hℓ hdim hsplit
    obtain ⟨F,h⟩ := hZ.full E
    exact ⟨F,hf.matching E h,hs.matching E h,OddPeriods.matching _ _ _ _ h hw⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromPairs (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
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
      OddPairs F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e

theorem OddFromPairs.specialize {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromPairs T H)
    (E : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) : OddFromSplit T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddPairs.restrict _ _ _ _ _ _ _ _ _ _ _ (E L) (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)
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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMOnForms (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U) hr)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromPairs (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryOnForms (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U) hr)
    (e : RealCohomology.IntegralPencil.EvenFromPairs.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_paired_precisions : Boston.Inertial.{u,u} :=
  torsion_from_split_traces d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem away_from_paired_precisions : Boston.FiniteImage.{u,u} :=
  away_from_split_traces d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem statements_from_paired_precisions : Boston.FullResults.{u} :=
  statements_from_split_traces d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

theorem witt_from_paired_precisions : Deformation.FullWittCorollary.{u} :=
  witt_from_split_traces d Λ Z E₁ L T
    U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.specialize (fun K _ _ ↦ (E₁.split K).quotients)⟩ c' a₀ r
    (e.restrict (fun K _ _ ↦ (E₁.split K).quotients)) M

end BUFM.PositiveBG

end


