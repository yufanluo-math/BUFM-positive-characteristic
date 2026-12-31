import CoreBatch16192


-- JrRecCesSupport
section


/-! The support input using the published degree and archimedean conventions. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes TameGeometry Geometry
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open SingleBlock.Components.Algebraic
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 390000

structure CesDuality.{a} : Prop where
  finite : FiniteLocal.Statements.{a}
  globalEuler : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    Liu.Ordinary.Theorem71 K p
  poitou : ∀ (K : Type a) [Field K] [NumberField K],
    ∃ I : ∀ v : Place K, Poitou.LocalInvariant v, ∀ (p : ℕ) [Fact p.Prime],
      Poitou.Ces.Proposition410 I p
  compactDual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    CompactDual.Bar.Scalar.Theorem451 K p

theorem CesDuality.toBarDuality (H : CesDuality.{u}) : BarDuality.{u} where
  localEuler := FiniteLocal.euler H.finite
  globalEuler := fun K _ _ p _ ↦ Liu.Ordinary.formula (H.globalEuler K p)
  dimension := FiniteLocal.dimension H.finite
  poitou := by
    intro K _ _
    obtain ⟨I,hI⟩ := H.poitou K
    exact ⟨I,fun p _ ↦ Poitou.Ces.terminal (hI p)⟩
  compactDual := fun K _ _ p _ ↦ CompactDual.Bar.Scalar.printed (H.compactDual K p)

structure CesSupport.{a} : Prop where
  count : ∀ (K : Type a) [Field K] [NumberField K], IntegralLevels.ClassCount K
  rank : RationalRank
  pairings : CesDuality.{a}
  power : NikolovSegal.{a}
  borel : BorelSpringer.{a}
  semisimple : Steinberg.{a}
  regular : EmbeddingDimension.Localization.{a}
  ega : Fibres.Change.EGA.{a}
  cohomology : Parameters.Punctured.Cohomology.BrodmannRung.{a}
  framed : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Thorne.{a} p
  products : TensorCompletion.LemmaThreeDVR.{a}

theorem CesSupport.toBarSupport (H : CesSupport.{u}) : BarSupport.{u} where
  count := H.count
  rank := H.rank
  pairings := H.pairings.toBarDuality
  power := H.power
  borel := H.borel
  semisimple := H.semisimple
  regular := H.regular
  ega := H.ega
  cohomology := H.cohomology
  framed := H.framed
  products := H.products

theorem CesSupport.toSupport (H : CesSupport.{u}) : Support.{u} := H.toBarSupport.toSupport

theorem CesSupport.arithmetic (h : CesSupport.{u}) (d : FiniteReciprocity.{u}) :
    Published.SupportArithmetic d :=
  h.toSupport.arithmetic d

end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.CesSupport.toSupport
#print axioms BUFM.PositiveBG.Journal.CesSupport.arithmetic

end


-- JrRecRadHeight
section


/-! Existence of a maximal irreducible closed solvable normal subgroup
by minimizing the height of the corresponding prime ideal. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 190000
namespace Affine

variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H R : Subgroup (GL ι k)}


theorem finite_height {A : Type u} [CommRing A] [IsNoetherianRing A] (P : Ideal A)
    [P.IsPrime] : P.FiniteHeight := by
  obtain ⟨n,y,hy⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian P)
  have hm : P ∈ (Ideal.span (Set.range y)).minimalPrimes := by
    rw [show Ideal.span (Set.range y) = P from hy]
    exact ⟨⟨inferInstance,le_rfl⟩,fun _ h _ ↦ h.2⟩
  have he := Geometry.Parameters.HeightBound.height n y P hm
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P,← WithBot.coe_natCast,
    WithBot.coe_le_coe] at he
  exact ⟨Or.inr (he.trans_lt (by simp)).ne⟩

theorem trivial_closed : hull (⊥ : Subgroup (GL ι k)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  change x = 1
  apply Units.ext
  ext i j
  let p : Pol ι k := X (false,i,j) - C ((1 : Matrix ι ι k) i j)
  have he (z : GL ι k) : plug z p = z.val i j - (1 : Matrix ι ι k) i j := by
    unfold p
    rw [map_sub]
    exact congrArg₂ (· - ·) (aeval_X (coords z) (false,i,j)) (aeval_C (coords z) _)
  have hp : p ∈ equations (⊥ : Subgroup (GL ι k)) := by
    intro z hz
    rw [he,Subgroup.mem_bot.mp hz]
    exact sub_self _
  exact sub_eq_zero.mp ((he x).symm.trans (hx p hp))

def SolvableNormal (H R : Subgroup (GL ι k)) : Prop :=
  geometricSoluble R ∧ R ≤ H ∧ H ≤ R.normalizer

theorem trivial_candidate (H : Subgroup (GL ι k)) : SolvableNormal H ⊥ := by
  refine ⟨(geometricSoluble_iff _).mpr ⟨trivial_closed,?_,inferInstance⟩,bot_le,?_⟩
  · intro D _ _ _
    exact bot_le
  intro x _
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  simp only [Subgroup.mem_bot]
  constructor
  · rintro rfl
    group
  intro h
  apply mul_left_cancel (a:=x)
  refine mul_right_cancel (show x*y*x⁻¹ = x*1*x⁻¹ from ?_)
  simpa only [mul_one,mul_inv_cancel] using h

theorem minimal (H : Subgroup (GL ι k)) :
    ∃ R, SolvableNormal H R ∧ ∀ L, SolvableNormal H L → R ≤ L → L ≤ R := by
  let P (n : ℕ) := ∃ R, SolvableNormal H R ∧ (equations R).height = n
  have he : ∃ n, P n := by
    have hs := trivial_candidate H
    letI := hs.1.2.1
    letI := finite_height (equations (⊥ : Subgroup (GL ι k)))
    obtain ⟨n,h⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hs.1.2.1.ne_top)
    exact ⟨n,⊥,hs,h.symm⟩
  obtain ⟨R,hR,h⟩ := Nat.find_spec he
  refine ⟨R,hR,fun L hL hle ↦ ?_⟩
  by_contra hu
  have ht : equations L < equations R := lt_of_le_of_ne (equations_anti hle)
    (fun hp ↦ hu (hL.1.1.symm.le.trans ((hull_le hp.ge).trans hR.1.1.le)))
  letI := hL.1.2.1
  letI := finite_height (equations L)
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hL.1.2.1.ne_top)
  have hv := Ideal.height_strict_mono_of_is_prime ht
  rw [←hm,h] at hv
  have hmin := Nat.find_min' he (show P m from ⟨L,hL,hm.symm⟩)
  exact (not_lt_of_ge (Nat.cast_le.mpr hmin)) hv

end Affine
end BUFM.SingleBlock.Components.Algebraic
end

#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.minimal

end


-- JrRecRadFunctions
section


/-! Regular functions on the group and their left and right translates. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 190000
namespace Affine
variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H R : Subgroup (GL ι k)}

def polynomial (H : Subgroup (GL ι k)) : Submodule k (H → k) where
  carrier := {f | ∃ p : Pol ι k, ∀ x : H, plug x.val p = f x}
  zero_mem' := ⟨0,fun x ↦ map_zero _⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun x ↦ (map_add _ _ _).trans (congrArg₂ (· + ·) (hp x) (hq x))⟩
  smul_mem' := by
    rintro r f ⟨p,hp⟩
    exact ⟨C r * p,fun x ↦ (map_mul _ _ _).trans
      (congrArg₂ (· * ·) (aeval_C (coords x.val) r) (hp x))⟩

theorem poly_one : (1 : H → k) ∈ polynomial H := ⟨1,fun _ ↦ map_one _⟩

theorem poly_mul {f g : H → k} (hf : f ∈ polynomial H) (hg : g ∈ polynomial H) :
    f*g ∈ polynomial H := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun x ↦ (map_mul _ _ _).trans (congrArg₂ (· * ·) (hp x) (hq x))⟩

theorem poly_inv {f : H → k} (hf : f ∈ polynomial H) :
    (fun g : H ↦ f g⁻¹) ∈ polynomial H := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := morph_id.inv.pull p
  exact ⟨q,fun x ↦ (hq x.val).trans (hp x⁻¹)⟩

theorem poly_det [Fintype κ] [DecidableEq κ] {A : H → Matrix κ κ k}
    (ha : ∀ i j, (fun g ↦ A g i j) ∈ polynomial H) :
    (fun g ↦ (A g).det) ∈ polynomial H := by
  change ∀ i j, ∃ p : Pol ι k, ∀ x : H, plug x.val p = A x i j at ha
  choose P hP using ha
  refine ⟨Matrix.det P,fun x ↦ ?_⟩
  have he : (plug x.val).mapMatrix P = A x := Matrix.ext (hP · · x)
  rw [RingHom.map_det]
  exact congrArg Matrix.det he

section General
variable {T : Type u} [Group T]
def move (a b : T) : (T → k) →ₗ[k] (T → k) where
  toFun f x := f (a*x*b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem move_move (a b c d : T) (f : T → k) :
    move a b (move c d f) = move (c*a) (b*d) f := by
  ext x
  change f (c*(a*x*b)*d) = f (c*a*x*(b*d))
  simp only [mul_assoc]

theorem move_id (f : T → k) : move 1 1 f = f := by
  ext x
  change f (1*x*1) = _
  rw [one_mul,mul_one]

def bounded (f : T → k) := ∃ E : Submodule k (T → k), E.FG ∧ ∀ a b, move a b f ∈ E

theorem bounded_add {f g : T → k} (h : bounded f) (j : bounded g) : bounded (f+g) := by
  obtain ⟨V,hV,e⟩ := h
  obtain ⟨W,hW,e'⟩ := j
  exact ⟨V ⊔ W,hV.sup hW,fun a b ↦ Submodule.mem_sup.mpr ⟨_,e a b,_,e' a b,rfl⟩⟩

theorem bounded_mul {f g : T → k} (h : bounded f) (j : bounded g) : bounded (f*g) := by
  obtain ⟨V,hV,e⟩ := h
  obtain ⟨W,hW,e'⟩ := j
  exact ⟨V*W,hV.mul hW,fun a b ↦ Submodule.mul_mem_mul (e a b) (e' a b)⟩

end General

theorem poly_move {f : H → k} (h : f ∈ polynomial H) (a b : H) :
    move a b f ∈ polynomial H := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := (((morph_const a.val).mul morph_id).mul (morph_const b.val)).pull p
  exact ⟨q,fun x ↦ (hq x.val).trans (hp (a*x*b))⟩

end Affine
end BUFM.SingleBlock.Components.Algebraic
end

#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.poly_move
#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.poly_det
#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.bounded_mul

end


-- JrRecRadBounded
section


/-! A finite-dimensional bound for all two-sided translates of a regular function. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 190000
namespace Affine
variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H R : Subgroup (GL ι k)}

def letters (H : Subgroup (GL ι k)) :
    Bool × ι × ι → (H → k) := fun s x ↦ coords x.val s

theorem entry [Fintype κ] {V : Submodule k (H → k)}
    (A : H → Matrix κ κ k) (ha : ∀ i j, (fun x ↦ A x i j) ∈ V)
    (B C : Matrix κ κ k) (i j : κ) :
    (fun x ↦ (B * A x * C) i j) ∈ V := by
  have he : (fun x ↦ (B * A x * C) i j) =
      ∑ l : κ, ∑ m : κ, (B i m * C l j) • (fun x ↦ A x m l) := by
    funext x
    simp only [Matrix.mul_apply,Finset.sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ by ring))
  rw [he]
  exact V.sum_mem fun l _ ↦ V.sum_mem fun m _ ↦ V.smul_mem _ (ha m l)

theorem letter_bounded (s : Bool × ι × ι) : bounded (letters H s) := by
  let V := Submodule.span k (Set.range (letters H))
  have h (t : Bool × ι × ι) : letters H t ∈ V := Submodule.subset_span (Set.mem_range_self t)
  refine ⟨V,Submodule.fg_span (Set.finite_range _),?_⟩
  intro a b
  rcases s with ⟨_|_,i,j⟩
  · exact entry (V:=V) (fun x ↦ x.val.val) (fun r t ↦ h (false,r,t)) a.val.val b.val.val i j
  · have eq : move a b (letters H (true,i,j)) =
        fun x : H ↦ (b.val.inv * x.val.inv * a.val.inv) i j := by
      ext x
      change (b.val.inv * (x.val.inv * a.val.inv)) i j = _
      rw [mul_assoc]
    rw [eq]
    exact entry (V:=V) (fun x ↦ x.val.inv) (fun r t ↦ h (true,r,t)) b.val.inv a.val.inv i j

theorem of_polynomial {f : H → k} (h : f ∈ polynomial H) : bounded f := by
  obtain ⟨p,hp⟩ := h
  rw [← funext hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    let z : H → k := fun _ ↦ a
    refine ⟨Submodule.span k {z},Submodule.fg_span (Set.finite_singleton _),?_⟩
    intro x y
    have he : move x y (fun g : H ↦ plug g.val (C a)) = z := by
      funext g
      exact aeval_C (coords (x*g*y).val) _
    rw [he]
    exact Submodule.mem_span_singleton_self _
  | add f g hf hg =>
    simp only [map_add]
    exact bounded_add hf hg
  | mul_X f t hf =>
    have hx (x : H) : plug x.val (X t) = letters H t x := aeval_X (coords x.val) t
    simp only [map_mul,hx]
    exact bounded_mul hf (letter_bounded t)

end Affine
end BUFM.SingleBlock.Components.Algebraic
end

#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.letter_bounded
#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.of_polynomial

end


-- JrRecRadPiece
section


/-! Finite-dimensional translation-stable spaces of regular functions. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 190000
namespace Affine
variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H R : Subgroup (GL ι k)}

structure Piece (E : Submodule k (H → k)) : Prop where
  finite : E.FG
  reg : E ≤ polynomial H
  stable : ∀ a b : H, ∀ f ∈ E, move a b f ∈ E

theorem below {E V : Submodule k (H → k)} (h : Piece E) (he : V ≤ E) :
    FiniteDimensional k V := by
  letI := Module.Finite.iff_fg.mpr h.finite
  exact FiniteDimensional.of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he)

theorem singleton {f : H → k} (hf : f ∈ polynomial H) :
    ∃ E : Submodule k (H → k), Piece E ∧ f ∈ E := by
  let X : Set (H → k) := Set.range (fun z : H × H ↦ move z.1 z.2 f)
  let E := Submodule.span k X
  have he (x y : H) : move x y f ∈ E := Submodule.subset_span (show _ ∈ X from ⟨(x,y),rfl⟩)
  refine ⟨E,⟨?_,?_,?_⟩,by simpa only [move_id] using he 1 1⟩
  · obtain ⟨V,hV,h⟩ := of_polynomial hf
    have hu : E ≤ V := Submodule.span_le.mpr (by rintro _ ⟨z,rfl⟩; exact h _ _)
    letI := Module.Finite.iff_fg.mpr hV
    exact Module.Finite.iff_fg.mp (FiniteDimensional.of_injective
      (Submodule.inclusion hu) (Submodule.inclusion_injective hu))
  · exact Submodule.span_le.mpr (by rintro _ ⟨z,rfl⟩; exact poly_move hf _ _)
  intro a b
  suffices E ≤ E.comap (move a b) from fun _ hx ↦ this hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨z,rfl⟩
  change move a b (move z.1 z.2 f) ∈ E
  rw [move_move]
  exact he _ _

theorem many (s : Finset (H → k)) (hs : ∀ f ∈ s, f ∈ polynomial H) :
    ∃ E : Submodule k (H → k), Piece E ∧ ∀ f ∈ s, f ∈ E := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥,⟨Submodule.fg_bot,bot_le,?_⟩,by simp⟩
    intro a b f hf
    simp only [Submodule.mem_bot] at *
    rw [hf,map_zero]
  | insert f s _ ih =>
    obtain ⟨E,hE,hf⟩ := singleton (hs _ (Finset.mem_insert_self _ _))
    obtain ⟨V,hV,h⟩ := ih (fun g hg ↦ hs g (Finset.mem_insert_of_mem hg))
    refine ⟨E ⊔ V,⟨hE.finite.sup hV.finite,sup_le hE.reg hV.reg,?_⟩,?_⟩
    · intro a b g hg
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hg
      exact Submodule.mem_sup.mpr ⟨_,hE.stable a b _ hx,_,hV.stable a b _ hy,(map_add _ _ _).symm⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact Submodule.mem_sup_left hf
    exact Submodule.mem_sup_right (h g hg)

end Affine
end BUFM.SingleBlock.Components.Algebraic
end

#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.many
#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.below

end


-- JrRecRadSamples
section


/-! A basis of evaluations including a prescribed nonzero evaluation. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 190000
namespace Affine

variable {k T : Type u} [Field k] (E : Submodule k (T → k))

def value (x : T) : Module.Dual k E :=
  (LinearMap.proj x).comp E.subtype

variable [FiniteDimensional k E]

theorem spanning : ⊤ ≤ Submodule.span k (Set.range (value E)) := by
  apply eq_top_iff.mp
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  refine le_bot_iff.mp ?_
  intro f hf
  obtain ⟨g,rfl⟩ := (Module.evalEquiv k E).surjective f
  have hg : g = 0 := by
    apply Subtype.ext
    funext x
    exact (Submodule.mem_dualAnnihilator _).mp hf _ (Submodule.subset_span
      (Set.mem_range_self x))
  rw [hg,map_zero]
  exact Submodule.zero_mem _

structure Sample where
  I : Type u
  [fin : Fintype I]
  [dec : DecidableEq I]
  b : Basis I k E
  points : I → T
  chart : ∀ i (f : E), b.repr f i = f.val (points i)

attribute [instance] Sample.fin Sample.dec

theorem of_dual {I : Type u} [Fintype I] [DecidableEq I]
    (c : Basis I k (Module.Dual k E)) (a : I → T) (hv : ∀ i, c i = value E (a i)) :
    ∃ b : Basis I k E, ∀ i (f : E), b.repr f i = f.val (a i) := by
  let e := Module.evalEquiv k E
  let b := c.dualBasis.map e.symm
  have hp (i j : I) : value E (a i) (b j) = if i = j then 1 else 0 := by
    rw [←hv]
    change e (b j) (c i) = _
    rw [show b j = e.symm (c.dualBasis j) from Basis.map_apply _ _ _,e.apply_symm_apply]
    exact c.dualBasis_apply_self j i
  refine ⟨b,fun i f ↦ ?_⟩
  have he : b.dualBasis i = value E (a i) := by
    apply b.ext
    intro j
    rw [hp,b.dualBasis_apply_self]
    by_cases h : i = j <;> simp [h,eq_comm]
  exact (b.dualBasis_apply i f).symm.trans (DFunLike.congr_fun he f)

theorem sample_at (x : T) (hx : ∃ f : E, f.val x ≠ 0) :
    ∃ a : Sample E, ∃ i : a.I, a.points i = x := by
  have h : LinearIndepOn k id {value E x} := by
    obtain ⟨f,hf⟩ := hx
    exact (linearIndepOn_singleton_iff k).mpr (fun he ↦ hf (DFunLike.congr_fun he f))
  have hi : ({value E x} : Set (Module.Dual k E)) ⊆ Set.range (value E) :=
    Set.singleton_subset_iff.mpr (Set.mem_range_self x)
  let c := Basis.extendLe h hi (spanning E)
  letI : Finite (h.extend hi) := c.linearIndependent.finite
  letI := Fintype.ofFinite (h.extend hi)
  obtain ⟨i,he⟩ := Basis.subset_extendLe h hi (spanning E) (Set.mem_singleton (value E x))
  have ha (j : h.extend hi) : ∃ y : T, c j = value E y ∧ (j = i → y = x) := by
    by_cases hij : j = i
    · exact ⟨x,hij.symm ▸ he,fun _ ↦ rfl⟩
    obtain ⟨y,hy⟩ := Basis.extendLe_subset h hi (spanning E) (Set.mem_range_self j)
    exact ⟨y,hy.symm,fun h ↦ (hij h).elim⟩
  choose a ha hb using ha
  obtain ⟨b,hb'⟩ := of_dual E c a ha
  exact ⟨⟨_,b,a,hb'⟩,i,hb i rfl⟩

end Affine
end BUFM.SingleBlock.Components.Algebraic
end

#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.sample_at

end


-- JrRecRadMinors
section


/-! Transformation of an evaluation determinant by a right translation. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 190000
namespace Affine

variable {k T : Type u} [Field k] {E : Submodule k (T → k)}
    (s : Sample E)

def samples (a : s.I → T) : E →ₗ[k] (s.I → k) where
  toFun f i := f.val (a i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def table (a : s.I → T) : Matrix s.I s.I k :=
  LinearMap.toMatrix s.b (Pi.basisFun k s.I) (samples s a)

theorem table_apply (a : s.I → T) (i j : s.I) : table s a i j = (s.b j).val (a i) := by
  rw [table,LinearMap.toMatrix_apply,Pi.basisFun_repr]
  rfl

def minor (a : s.I → T) : k := (table s a).det

theorem origin : minor s s.points = 1 := by
  have h : table s s.points = 1 := by
    ext i j
    rw [table_apply,←s.chart,s.b.repr_self,Finsupp.single_apply,Matrix.one_apply]
    by_cases h : i = j <;> simp [h,eq_comm]
  rw [minor,h,Matrix.det_one]

theorem vanishes (a : s.I → T) (i : s.I) (hi : ∀ f : E, f.val (a i) = 0) :
    minor s a = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ (table_apply s a i j).trans (hi _)

variable [Group T]

theorem times (a : s.I → T) (z : T) (U : E →ₗ[k] E)
    (hu : ∀ (f : E) x, (U f).val x = f.val (x*z)) :
    minor s (fun i ↦ a i * z) = minor s a * LinearMap.det U := by
  have he : samples s (fun i ↦ a i*z) = (samples s a).comp U := by
    apply LinearMap.ext
    intro f
    funext i
    exact (hu f (a i)).symm
  unfold minor table
  rw [he,LinearMap.toMatrix_comp _ s.b,Matrix.det_mul,LinearMap.det_toMatrix]

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
    {H R : Subgroup (GL ι k)}

theorem poly_minor {V : Submodule k (H → k)} (hv : V ≤ polynomial H) (b : Sample V)
    (a : b.I → H) : (fun g : H ↦ minor b (fun i ↦ a i * g)) ∈ polynomial H := by
  apply poly_det
  intro i j
  have he := poly_move (hv (b.b j).property) (a i) 1
  have h : (fun g : H ↦ table b (fun l ↦ a l * g) i j) = move (a i) 1 (b.b j).val := by
    funext g
    rw [table_apply]
    exact congrArg _ (mul_one _).symm
  rw [h]
  exact he

end Affine
end BUFM.SingleBlock.Components.Algebraic
end

#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.origin
#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.times
#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.poly_minor

end


-- JrRecRadCharacter
section


/-! The determinant character of translations on functions vanishing on a normal subgroup. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 190000
namespace Affine
variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H R : Subgroup (GL ι k)}
variable {E : Submodule k (H → k)} (h : Piece E)
    {D : Subgroup H} [hn : D.Normal]

def zeroAt (E : Submodule k (H → k)) (D : Subgroup H) : Submodule k (H → k) where
  carrier := {f | f ∈ E ∧ ∀ d ∈ D, f d = 0}
  zero_mem' := ⟨E.zero_mem,fun _ _ ↦ rfl⟩
  add_mem' hf hg := ⟨E.add_mem hf.1 hg.1,fun d hd ↦ by rw [Pi.add_apply,hf.2 d hd,hg.2 d hd,add_zero]⟩
  smul_mem' c _ hf := ⟨E.smul_mem c hf.1,fun d hd ↦ by rw [Pi.smul_apply,hf.2 d hd,smul_zero]⟩

omit hn in
theorem zero_le : zeroAt E D ≤ E := fun _ hf ↦ hf.1

def right (d : D) : Module.End k (zeroAt E D) where
  toFun f := ⟨fun x ↦ f.val (x*d.val),by
    refine ⟨?_,fun x hx ↦ f.property.2 _ (D.mul_mem hx d.property)⟩
    have he := h.stable 1 d.val f.val f.property.1
    simpa only [move,LinearMap.coe_mk,AddHom.coe_mk,one_mul] using he⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def twist (D : Subgroup H) [hn : D.Normal] (g : H) :
    Module.End k (zeroAt E D) where
  toFun f := ⟨fun x ↦ f.val (g⁻¹*x*g),h.stable g⁻¹ g _ f.property.1,
      fun x hx ↦ f.property.2 _ (hn.conj_mem' x hx g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def conjMap (g : H) : zeroAt E D ≃ₗ[k] zeroAt E D where
  toLinearMap := twist h D g
  invFun := twist h D g⁻¹
  left_inv f := by
    apply Subtype.ext
    funext x
    change f.val (g⁻¹*((g⁻¹)⁻¹*x*g⁻¹)*g) = f.val x
    simp [mul_assoc]
  right_inv f := by
    apply Subtype.ext
    funext x
    change f.val ((g⁻¹)⁻¹*(g⁻¹*x*g)*g⁻¹) = f.val x
    simp [mul_assoc]

def conjElement (g : H) (d : D) : D := ⟨g*d.val*g⁻¹,hn.conj_mem _ d.property _⟩

include h in
theorem same_character (g : H) (d : D) :
    LinearMap.det (right h (conjElement g d)) = LinearMap.det (right h d) := by
  let e := conjMap (D:=D) h g
  have he : right h (conjElement g d) =
      e.toLinearMap.comp ((right h d).comp e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change f.val (x*(g*d.val*g⁻¹)) = f.val ((g⁻¹)⁻¹*(g⁻¹*x*g*d.val)*g⁻¹)
    simp [mul_assoc]
  rw [he]
  exact LinearMap.det_conj _ e

omit hn in
theorem inverse_character (d : D) :
    LinearMap.det (right h d) * LinearMap.det (right h d⁻¹) = 1 := by
  have he : (right h d).comp (right h d⁻¹) = LinearMap.id := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.val (mul_inv_cancel_right x d.val)
  rw [← LinearMap.det_comp,he,LinearMap.det_id]

end Affine
end BUFM.SingleBlock.Components.Algebraic
end

#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.same_character
#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.inverse_character

end


-- JrRecRadSeparation
section


/-! Regular invariant functions separate the identity coset from all other cosets. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 190000
namespace Affine
variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H R : Subgroup (GL ι k)}
variable {E : Submodule k (H → k)} (h : Piece E)
    {D : Subgroup H} [hn : D.Normal]

def witness (s : Sample (zeroAt E D)) (z : H) (y : H) : k :=
  minor s (fun i ↦ s.points i * z⁻¹ * y) * minor s (fun i ↦ s.points i * z * y⁻¹)

omit hn in
theorem witness_one (s : Sample (zeroAt E D)) (z : H) (i : s.I) (hi : s.points i = z) :
    witness s z 1 = 0 := by
  have hv (f : zeroAt E D) : f.val (s.points i * z⁻¹ * 1) = 0 := by
    rw [hi,mul_inv_cancel,mul_one]
    exact f.property.2 1 D.one_mem
  rw [witness,vanishes s _ i hv,zero_mul]

omit hn in
theorem witness_at (s : Sample (zeroAt E D)) (z : H) : witness s z z = 1 := by
  simp only [witness,inv_mul_cancel_right,mul_inv_cancel_right,origin,one_mul]

omit hn in
include h in
theorem witness_poly (s : Sample (zeroAt E D)) (z : H) :
    witness s z ∈ polynomial H := by
  have he := (zero_le (D:=D)).trans h.reg
  exact poly_mul (poly_minor he s (fun i ↦ s.points i * z⁻¹))
    (poly_inv (poly_minor he s (fun i ↦ s.points i * z)))

include h in
theorem witness_invariant (s : Sample (zeroAt E D)) (z y : H) (d : D) :
    witness s z (y*d.val) = witness s z y := by
  let a := fun i ↦ s.points i * z⁻¹ * y
  let b := fun i ↦ s.points i * z * y⁻¹
  have h₁ : (fun i ↦ s.points i * z⁻¹ * (y*d.val)) = fun i ↦ a i * d.val :=
    funext fun i ↦ (mul_assoc _ _ _).symm
  have h₂ : (fun i ↦ s.points i * z * (y*d.val)⁻¹) =
      fun i ↦ b i * (conjElement y d⁻¹).val := by
    funext i
    change _ = (s.points i * z * y⁻¹) * (y*d.val⁻¹*y⁻¹)
    simp only [_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  rw [witness,witness,h₁,h₂,times _ _ _ (right h d) (fun _ _ ↦ rfl),
    times _ _ _ (right h (conjElement y d⁻¹)) (fun _ _ ↦ rfl),same_character,
    mul_mul_mul_comm,inverse_character,mul_one]

theorem separate (hR : hull R = R) (hn' : H ≤ R.normalizer)
    (z : H) (hz : z.val ∉ R) :
    ∃ f : H → k, f ∈ polynomial H ∧ f 1 = 0 ∧ f z = 1 ∧
      ∀ y : H, ∀ d : R.subgroupOf H, f (y*d.val) = f y := by
  have ht : ¬ Satisfies R z.val := fun t ↦ hz (hR.le t)
  unfold Satisfies at ht
  push_neg at ht
  obtain ⟨p,hp,hz⟩ := ht
  let f := fun y : H ↦ plug y.val p
  have hf : f ∈ polynomial H := ⟨p,fun _ ↦ rfl⟩
  obtain ⟨V,hV,hf'⟩ := singleton hf
  let L := R.subgroupOf H
  letI : L.Normal := Subgroup.normal_subgroupOf_of_le_normalizer hn'
  letI := below hV (zero_le (D:=L))
  have hw : f ∈ zeroAt V L := ⟨hf',fun d hd ↦ hp d.val hd⟩
  obtain ⟨s,i,hi⟩ := sample_at (zeroAt V L) z ⟨⟨f,hw⟩,hz⟩
  exact ⟨witness s z,witness_poly hV s z,witness_one s z i hi,witness_at s z,
    witness_invariant hV s z⟩

end Affine
end BUFM.SingleBlock.Components.Algebraic
end

#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.separate

end


-- JrRecRadFamily
section


/-! Choose a finite system defining the identity coset by invariant functions. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 190000
namespace Affine
variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H R : Subgroup (GL ι k)}

theorem compact {A : Type u} [CommRing A] [IsNoetherianRing A] (s : Set A) :
    ∃ t : Finset A, (t : Set A) ⊆ s ∧ s ⊆ Ideal.span (t : Set A) := by
  obtain ⟨n,f,hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (Ideal.span s))
  have he (i : Fin n) : f i ∈ Submodule.span A s := by
    change f i ∈ Ideal.span s
    rw [←hf]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose t ht hs using fun i ↦ Submodule.mem_span_finite_of_mem_span (he i)
  let u := Finset.univ.biUnion t
  have ha : Submodule.span A (Set.range f) ≤ Ideal.span (u : Set A) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Submodule.span_mono (show (t i : Set A) ⊆ (u : Set A) from
      fun _ hx ↦ Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩) (hs i)
  rw [hf] at ha
  refine ⟨u,fun x hx ↦ ?_,fun _ hx ↦ ha (Ideal.subset_span hx)⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
  exact ht i hi

def fixed (E : Submodule k (H → k)) (D : Subgroup H) : Submodule k (H → k) where
  carrier := {f | f ∈ E ∧ ∀ y : H, ∀ d : D, f (y*d.val) = f y}
  zero_mem' := ⟨E.zero_mem,fun _ _ ↦ rfl⟩
  add_mem' hf hg := ⟨E.add_mem hf.1 hg.1,fun y d ↦ congrArg₂ (· + ·) (hf.2 y d) (hg.2 y d)⟩
  smul_mem' c _ hf := ⟨E.smul_mem c hf.1,fun y d ↦ congrArg (c • ·) (hf.2 y d)⟩

theorem fixed_le {E : Submodule k (H → k)} {D : Subgroup H} :
    fixed E D ≤ E := fun _ hf ↦ hf.1

theorem family (hR : hull R = R) (hn : H ≤ R.normalizer) :
    ∃ E : Submodule k (H → k), Piece E ∧ (1 : H → k) ∈ E ∧
      ∀ z : H, (∀ f : fixed E (R.subgroupOf H), f.val z = f.val 1) → z.val ∈ R := by
  let a := fun (p : Pol ι k) (x : H) ↦ plug x.val p
  let s := {p : Pol ι k | a p 1 = 0 ∧
      ∀ y : H, ∀ d : R.subgroupOf H, a p (y*d.val) = a p y}
  obtain ⟨t,ht,hg⟩ := compact s
  have hp : ∀ f ∈ insert (1 : H → k) (t.image a), f ∈ polynomial H := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact poly_one
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨p,fun _ ↦ rfl⟩
  obtain ⟨E,hE,he⟩ := many _ hp
  refine ⟨E,hE,he _ (Finset.mem_insert_self _ _),?_⟩
  intro z hz
  have hle : Ideal.span (t : Set (Pol ι k)) ≤ RingHom.ker (plug z.val) := by
    refine Ideal.span_le.mpr ?_
    intro p hpt
    have hx := ht hpt
    have hu : a p ∈ fixed E (R.subgroupOf H) :=
      ⟨he _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a hpt)),hx.2⟩
    exact (hz ⟨a p,hu⟩).trans hx.1
  by_contra hu
  obtain ⟨f,⟨p,hp⟩,hf,hv,hw⟩ := separate hR hn z hu
  have ht' : p ∈ s := ⟨(hp 1).trans hf,fun y d ↦
    (hp _).trans ((hw y d).trans (hp y).symm)⟩
  exact one_ne_zero (hv.symm.trans ((hp z).symm.trans (hle (hg ht'))))

end Affine
end BUFM.SingleBlock.Components.Algebraic
end

#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.family

end


-- JrRecRadMatrix
section


/-! The representation on right-invariant regular functions. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 190000
namespace Affine
variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H R : Subgroup (GL ι k)}
variable {E : Submodule k (H → k)} (h : Piece E)
    {D : Subgroup H} [hn : D.Normal]

def shift (g : H) : Module.End k (fixed E D) where
  toFun f := ⟨fun x ↦ f.val (x*g),by
    constructor
    · have he := h.stable 1 g f.val f.property.1
      simpa only [move,LinearMap.coe_mk,AddHom.coe_mk,one_mul] using he
    intro y d
    have hx : y*d.val*g = (y*g)*(g⁻¹*d.val*g) := by group
    change f.val (y*d.val*g) = f.val (y*g)
    rw [hx]
    exact f.property.2 (y*g) ⟨_,hn.conj_mem' _ d.property g⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_one : shift (D:=D) h 1 = LinearMap.id := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext y
  exact congrArg f.val (mul_one y)

theorem shift_mul (g t : H) :
    shift (D:=D) h (g*t) = (shift h g).comp (shift h t) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext y
  exact congrArg f.val (mul_assoc y g t).symm

variable (s : Sample (fixed E D))

def matrix (g : H) : Matrix s.I s.I k := LinearMap.toMatrix s.b s.b (shift h g)

theorem matrix_one : matrix h s 1 = 1 := by
  rw [matrix,shift_one,LinearMap.toMatrix_id]

theorem matrix_mul (g t : H) : matrix h s (g*t) = matrix h s g * matrix h s t := by
  unfold matrix
  rw [shift_mul,LinearMap.toMatrix_comp _ s.b]

def represent : H →* GL s.I k where
  toFun g := ⟨matrix h s g,matrix h s g⁻¹,
    by rw [←matrix_mul,mul_inv_cancel,matrix_one],
    by rw [←matrix_mul,inv_mul_cancel,matrix_one]⟩
  map_one' := Units.ext (matrix_one h s)
  map_mul' g t := Units.ext (matrix_mul h s g t)

theorem regular : Morphism (represent h s) := by
  intro i j
  obtain ⟨p,hp⟩ := poly_move (h.reg (s.b j).property.1) (s.points i) 1
  refine ⟨p,fun x ↦ ?_⟩
  change plug x.val p = LinearMap.toMatrix s.b s.b (shift h x) i j
  rw [hp,LinearMap.toMatrix_apply,s.chart]
  exact congrArg (s.b j).val (mul_one _)

theorem kernel_iff (g : H) :
    represent h s g = 1 ↔ ∀ f : fixed E D, ∀ x : H, f.val (x*g) = f.val x := by
  have hm : represent h s g = 1 ↔ shift (D:=D) h g = LinearMap.id := by
    rw [← (LinearMap.toMatrix s.b s.b).injective.eq_iff,LinearMap.toMatrix_id]
    exact ⟨fun he ↦ congrArg Units.val he,fun he ↦ Units.ext he⟩
  rw [hm]
  constructor
  · intro he f x
    exact congrArg (fun t : fixed E D ↦ t.val x) (DFunLike.congr_fun he f)
  exact fun he ↦ LinearMap.ext fun f ↦ Subtype.ext (funext (he f))

end Affine
end BUFM.SingleBlock.Components.Algebraic
end

#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.kernel_iff
#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.regular

end


-- JrRecRadImage
section


/-! A closed normal subgroup is the kernel of an algebraic representation. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 190000
namespace Affine
variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H R : Subgroup (GL ι k)}

theorem closed_normal (hR : hull R = R) (hr : R ≤ H) (hn : H ≤ R.normalizer) :
    ∃ (κ : Type u) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Nonempty κ) (f : H →* GL κ k),
      Morphism f ∧ pull f ⊥ = R := by
  obtain ⟨E,hE,he,hs⟩ := family hR hn
  let D := R.subgroupOf H
  letI : D.Normal := Subgroup.normal_subgroupOf_of_le_normalizer hn
  letI := below hE (fixed_le (D:=D))
  have hm : (1 : H → k) ∈ fixed E D := ⟨he,fun _ _ ↦ rfl⟩
  obtain ⟨s,i,_⟩ := sample_at (fixed E D) 1 ⟨⟨1,hm⟩,one_ne_zero⟩
  refine ⟨s.I,s.fin,s.dec,⟨i⟩,represent hE s,regular hE s,le_antisymm ?_ ?_⟩
  · intro z hz
    let g : H := ⟨z,sub _ _ hz⟩
    apply hs g
    intro f
    have ht : represent hE s g = 1 := (at_pull _ _ g).mp hz
    simpa only [one_mul] using (kernel_iff hE s g).mp ht f 1
  intro z hz
  let g : H := ⟨z,hr hz⟩
  apply (at_pull _ _ g).mpr
  exact (kernel_iff hE s g).mpr fun f x ↦ f.property.2 x ⟨g,hz⟩

variable [Fintype κ] [DecidableEq κ] {f : H →* GL κ k} {B : Subgroup (GL κ k)}

theorem normal_preimage (hn : f.range ≤ B.normalizer) : H ≤ (pull f B).normalizer := by
  intro x hx
  let a : H := ⟨x,hx⟩
  have hc (b : H) {y : GL ι k} (hy : y ∈ pull f B) : b.val * y * b.val⁻¹ ∈ pull f B := by
    let t : H := ⟨y,sub f B hy⟩
    have hf : f t ∈ B := (at_pull f B t).mp hy
    apply (at_pull f B (b * t * b⁻¹)).mpr
    rw [map_mul,map_mul,map_inv]
    exact (Subgroup.mem_normalizer_iff.mp (hn (show f b ∈ f.range from ⟨b,rfl⟩)) _).mp hf
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  refine ⟨hc a,fun hy ↦ ?_⟩
  have ht : x⁻¹ * (x * y * x⁻¹) * (x⁻¹)⁻¹ ∈ pull f B := hc a⁻¹ hy
  simpa [mul_assoc] using ht

theorem semi (hf : QuotientMap f) (hk : geometricSoluble (pull f ⊥))
    (hm : ∀ L, SolvableNormal H L → pull f ⊥ ≤ L → L ≤ pull f ⊥) : Semi f.range := by
  intro B hb hle hn
  have hk' := (geometricSoluble_iff _).mp hk
  have hb' := (geometricSoluble_iff _).mp hb
  have hp : geometricSoluble (pull f B) := (geometricSoluble_iff _).mpr
    ⟨(hf _ hle).mpr hb'.closed,hf.connected hk' hle hb'.connected,
      soluble_pull hk'.soluble hb'.soluble⟩
  have he : pull f B ≤ pull f ⊥ :=
    hm _ ⟨hp,sub f B,normal_preimage hn⟩ (mono _ bot_le)
  exact le_bot_iff.mp ((push_pull hle).ge.trans ((mono_push f he).trans
    (push_pull (bot_le : (⊥ : Subgroup _) ≤ f.range)).le))

theorem reduce [IsAlgClosed k] (hc : hull H = H) :
    ∃ (κ : Type u) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Nonempty κ) (f : H →* GL κ k),
      Morphism f ∧ geometricSoluble (pull f ⊥) ∧ Semi f.range := by
  obtain ⟨R,hR,hm⟩ := minimal H
  obtain ⟨κ,_,_,_,f,hf,hk⟩ := closed_normal hR.1.1 hR.2.1 hR.2.2
  subst R
  exact ⟨κ,inferInstance,inferInstance,inferInstance,f,hf,hR.1,
    semi (hf.regular.quotient hc) hR.1 hm⟩

end Affine
end BUFM.SingleBlock.Components.Algebraic
end

#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.closed_normal
#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.reduce

end


-- JrRecRadBorels
section


/-! Borel subgroups correspond across a regular quotient with connected solvable kernel. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 190000
namespace Affine
variable {k ι κ : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {H R : Subgroup (GL ι k)}

variable [Fintype κ] [DecidableEq κ] {f : H →* GL κ k} {B : Subgroup (GL κ k)}
    {L : Subgroup (GL ι k)}

theorem pull_soluble (hq : QuotientMap f) (hk : geometricSoluble (pull f ⊥))
    (hb : geometricSoluble B) (hle : B ≤ f.range) : geometricSoluble (pull f B) := by
  have hk' := (geometricSoluble_iff _).mp hk
  have hb' := (geometricSoluble_iff _).mp hb
  exact (geometricSoluble_iff _).mpr ⟨(hq _ hle).mpr hb'.closed,
    hq.connected hk' hle hb'.connected,soluble_pull hk'.soluble hb'.soluble⟩

theorem within (f : H →* GL κ k) (hl : L ≤ H) : L ≤ pull f (push f L) := by
  intro x hx
  let t : H := ⟨x,hl hx⟩
  exact (at_pull f _ t).mpr ⟨t,hx,rfl⟩

theorem push_borel [IsAlgClosed k] (hc : hull H = H) (hf : Morphism f)
    (hk : geometricSoluble (pull f ⊥)) (hL : geometricBorel H L) :
    geometricBorel f.range (push f L) ∧ pull f (push f L) = L := by
  have hq := hf.regular.quotient hc
  have hs : geometricSoluble (push f L) :=
    ⟨hf.regular.closed_connected_image hL.2.1 hL.1.1 hL.1.2.1,
      hf.regular.prime hL.2.1 hL.1.2.1,soluble_push hL.2.1 hL.1.2.2⟩
  have he : pull f (push f L) = L :=
    le_antisymm (hL.2.2 _ (within f hL.2.1) (sub _ _)
      (pull_soluble hq hk hs (sub' f L))) (within f hL.2.1)
  refine ⟨⟨hs,sub' f L,?_⟩,he⟩
  intro B hl hb hs'
  have hsub : L ≤ pull f B := he.ge.trans (mono f hl)
  have ht := hL.2.2 _ hsub (sub f B) (pull_soluble hq hk hs' hb)
  exact (push_pull hb).ge.trans (mono_push f ht)

theorem lift_conjugacy (x : H) {P : Subgroup (GL κ k)}
    (he : B.map (MulAut.conj (f x)).toMonoidHom = P) :
    (pull f B).map (MulAut.conj x.val).toMonoidHom = pull f P := by
  subst P
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    let t : H := ⟨y,sub f B hy⟩
    apply (at_pull f _ (x*t*x⁻¹)).mpr
    refine ⟨f t,(at_pull f _ t).mp hy,?_⟩
    rw [map_mul,map_mul,map_inv]
    rfl
  intro y hy
  let t : H := ⟨y,sub _ _ hy⟩
  have hfp := (at_pull f _ t).mp hy
  obtain ⟨z,hz,h⟩ := hfp
  have ht : f (x⁻¹*t*x) = z := by
    rw [map_mul,map_mul,map_inv,←h]
    change (f x)⁻¹ * (f x * z * (f x)⁻¹) * f x = z
    group
  refine ⟨(x⁻¹*t*x).val,(at_pull f _ _).mpr (ht.symm ▸ hz),?_⟩
  change x.val * (x.val⁻¹*y*x.val) * x.val⁻¹ = _
  group

end Affine
end BUFM.SingleBlock.Components.Algebraic
end

#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.push_borel
#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.lift_conjugacy

end


-- JrRecRadConjugate
section


/-! It suffices to know conjugacy in connected semisimple matrix groups. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SingleBlock.Components.Algebraic
open Matrix Module MvPolynomial
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 190000
namespace Affine

def Conjugacy.{a} : Prop :=
  ∀ {k ι : Type a} [Field k] [IsAlgClosed k] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Subgroup (GL ι k)), hull H = H → (equations H).IsPrime → Semi H →
    ∀ L S, geometricBorel H L → geometricBorel H S →
      ∃ x ∈ H, L.map (MulAut.conj x).toMonoidHom = S

theorem borel (h : Conjugacy.{u}) : BorelSpringer.{u} where
  conjugacy := by
    intro k ι _ _ _ _ _ H hc hp L S hl hs
    obtain ⟨κ,_,_,_,f,hf,hk,ht⟩ := reduce hc
    obtain ⟨hb,he⟩ := hf.image hc hp
    obtain ⟨hL,hL'⟩ := push_borel hc hf hk hl
    obtain ⟨hS,hS'⟩ := push_borel hc hf hk hs
    obtain ⟨_,⟨g,rfl⟩,hg⟩ := h f.range hb he ht _ _ hL hS
    refine ⟨g.val,g.property,?_⟩
    rw [←hL',←hS']
    exact lift_conjugacy g hg
  radical := by
    intro k ι _ _ _ _ _ H hc _
    exact reduce hc

end Affine
end BUFM.SingleBlock.Components.Algebraic
end

#print axioms BUFM.SingleBlock.Components.Algebraic.Affine.borel

end


-- JrRecRadSupport
section


/-! The arithmetic support input with the algebraic radical quotient constructed internally. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes TameGeometry Geometry
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open SingleBlock.Components.Algebraic
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 390000

structure RadSupport.{a} : Prop where
  count : ∀ (K : Type a) [Field K] [NumberField K], IntegralLevels.ClassCount K
  rank : RationalRank
  pairings : CesDuality.{a}
  power : NikolovSegal.{a}
  borel : Affine.Conjugacy.{a}
  semisimple : Steinberg.{a}
  regular : EmbeddingDimension.Localization.{a}
  ega : Fibres.Change.EGA.{a}
  cohomology : Parameters.Punctured.Cohomology.BrodmannRung.{a}
  framed : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Thorne.{a} p
  products : TensorCompletion.LemmaThreeDVR.{a}

theorem RadSupport.toCesSupport (H : RadSupport.{u}) : CesSupport.{u} where
  count := H.count
  rank := H.rank
  pairings := H.pairings
  power := H.power
  borel := Affine.borel H.borel
  semisimple := H.semisimple
  regular := H.regular
  ega := H.ega
  cohomology := H.cohomology
  framed := H.framed
  products := H.products

theorem RadSupport.toSupport (H : RadSupport.{u}) : Support.{u} := H.toCesSupport.toSupport

theorem RadSupport.arithmetic (h : RadSupport.{u}) (d : FiniteReciprocity.{u}) :
    Published.SupportArithmetic d :=
  h.toSupport.arithmetic d

end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.RadSupport.toSupport
#print axioms BUFM.PositiveBG.Journal.RadSupport.arithmetic

end


-- JrRecBrauerObstruction
section


/-! Right-exactness of second cohomology from vanishing in degree three for the kernel. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite CompactDual.Bar
open scoped Classical
universe u
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
variable {G M N : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup N]
    {A : Action G M} {B : Action G N} {p b : ℕ} [Fact p.Prime]

theorem lc_of_factor {X Y Z : Type*} [TopologicalSpace X] {f : X → Y} {g : X → Z}
    (hf : IsLocallyConstant f) (h : ∀ x y, f x = f y → g x = g y) :
    IsLocallyConstant g := by
  rw [IsLocallyConstant.iff_exists_open] at hf ⊢
  intro x
  obtain ⟨U,hU,hx,he⟩ := hf x
  exact ⟨U,hU,hx,fun y hy ↦ h y x (he y hy)⟩

variable (j : M →+ N) (hj : ∀ g x, j (A g x) = B g (j x))

def subaction (hj : ∀ g x, j (A g x) = B g (j x)) : Action G j.ker where
  toFun g := ((A g).comp j.ker.subtype).codRestrict j.ker (by
    intro x
    change j (A g x.val) = 0
    rw [hj,show j x.val = 0 from x.property,map_zero])
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    change A 1 x.val = x.val
    rw [map_one]; rfl
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    change A (g*h) x.val = A g (A h x.val)
    rw [map_mul]; rfl

include hj in
theorem sub_lc (hA : IsLocallyConstant A) : IsLocallyConstant (subaction j hj) := by
  apply lc_of_factor hA
  intro x y e
  exact AddMonoidHom.ext fun t ↦ Subtype.ext (DFunLike.congr_fun e t.val)

include hj in
theorem obstruction [IsTopologicalGroup G] (hA : IsLocallyConstant A)
    (h : Poitou.NoThree (subaction j hj))
    (c : ZTwo B) (hc : ∀ g k, c.val g k ∈ j.range) :
    ∃ z : ZTwo A, ∀ g k, j (z.val g k) = c.val g k := by
  let u := Function.invFun j
  let t := fun g k ↦ u (c.val g k)
  have he (g k) : j (t g k) = c.val g k :=
    Function.invFun_eq (AddMonoidHom.mem_range.mp (hc g k))
  have ht : LC₂ t := c.property.1.comp u
  have hk (g a b) : d₂ A t g a b ∈ j.ker := by
    change j (d₂ A t g a b) = 0
    rw [d₂,map_sub,map_add,map_sub,hj,he,he,he,he]
    exact c.property.2 g a b
  let D := fun g a b ↦ (⟨_,hk g a b⟩ : j.ker)
  have hD : LC₃ D := lc_of_factor (d_two_lc hA ht) (fun _ _ e ↦ Subtype.ext e)
  have hd (g a b l) : d₃ (subaction j hj) D g a b l = 0 :=
    Subtype.ext (d₃_d₂ A t g a b l)
  obtain ⟨z,hz,hδ⟩ := h D hD hd
  let Z := fun g k ↦ (z g k).val
  have hZ : LC₂ Z := hz.comp j.ker.subtype
  refine ⟨⟨t - Z,ht.sub hZ,?_⟩,?_⟩
  · intro g a b
    have hv : d₂ A Z g a b = d₂ A t g a b :=
      congrArg Subtype.val (congrFun (congrFun (congrFun hδ g) a) b)
    rw [show d₂ A (t - Z) g a b = d₂ A t g a b - d₂ A Z g a b by
      simp only [d₂,Pi.sub_apply,map_sub]; abel,hv,sub_self]
  · intro g k
    change j (t g k - (z g k).val) = _
    rw [map_sub,he,show j (z g k).val = 0 from (z g k).property,sub_zero]

end Residue
end BUFM.PositiveBG.Journal
end

#print axioms BUFM.PositiveBG.Journal.Residue.obstruction

end
