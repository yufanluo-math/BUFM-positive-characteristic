import Lean
import Verify
import CoreBatch16113


-- RationalGrading
section





/-! # Descent of the rational grading on the full diagonal action at zero -/

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal.Ground.Projective.FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
open Matrix Module Finset Diamond
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 480000
namespace ScalarChange
variable {R E Δ I W : Type u} [Field R] [Field E] [CharZero R] [CharZero E] [Algebra R E]
    [CommGroup Δ] [Fintype Δ] [Fintype I] [AddCommGroup W] [Module R W] [FiniteDimensional R W]
    {b : I → Δ →* Rˣ} {r : Δ →* Module.End R W} {w : I → ℤ}
    {T : ℤ → Module.End R W}

omit [CharZero R] [CharZero E] [Fintype Δ] [Fintype I] in
theorem compose_distinct (E : Type u) [Field E] [Algebra R E] (hb : Function.Injective b) :
    Function.Injective (fun i ↦ compose (b i) E) := by
  intro i j h
  apply hb
  ext g
  apply (algebraMap R E).injective
  exact congrArg (fun f : Δ →* Eˣ ↦ (f g).val) h

omit [FiniteDimensional R W] [Fintype I] in
theorem projection_degree (hb : Function.Injective b) (B : Basis I E (E ⊗[R] W))
    (hB : ∀ i, B i ∈ weight (change r E) (compose (b i) E))
    (hT : ∀ j i, (T j).baseChange E (B i) = (if w i = j then (1:E) else 0) • B i)
    (j : ℤ) (i : I) (x : W) (hx : x ∈ weight r (b i)) :
    T j x = (if w i = j then (1:R) else 0) • x := by
  let P := projector (change r E) (compose (b i) E)
  have h : ((T j).baseChange E).comp P = (if w i = j then (1:E) else 0) • P := by
    apply B.ext
    intro k
    rw [LinearMap.comp_apply,LinearMap.smul_apply]
    by_cases h : k = i
    · subst k
      have he : P (B i) = B i := Diamond.fixed (hB i)
      rw [he,hT]
    have he : P (B k) = 0 := Diamond.vanishes ((compose_distinct E hb).ne h) (hB k)
    rw [he,map_zero,smul_zero]
  have hm : (1:E) ⊗ₜ[R] x ∈ weight (change r E) (compose (b i) E) := by
    rw [baseChange]
    exact Submodule.tmul_mem_baseChange_of_mem _ hx
  have hf : P ((1:E) ⊗ₜ[R] x) = (1:E) ⊗ₜ[R] x := Diamond.fixed hm
  have he := LinearMap.congr_fun h ((1:E) ⊗ₜ[R] x)
  rw [LinearMap.comp_apply,LinearMap.smul_apply,hf,LinearMap.baseChange_tmul] at he
  apply embedding (E:=E) (N:=R)
  dsimp only
  split_ifs at he ⊢ <;> simp_all only [one_smul,zero_smul,TensorProduct.tmul_zero]

theorem descendFrame (hb : Function.Injective b) (B : Basis I E (E ⊗[R] W))
    (hB : ∀ i, B i ∈ weight (change r E) (compose (b i) E))
    (hT : ∀ j i, (T j).baseChange E (B i) = (if w i = j then (1:E) else 0) • B i) :
    ∃ D : Basis I R W, (∀ i, D i ∈ weight r (b i)) ∧
      ∀ j i, T j (D i) = (if w i = j then (1:R) else 0) • D i := by
  have line (i : I) : ∃ x : W, x ∈ weight r (b i) ∧ x ≠ 0 := by
    have he : (⟨B i,hB i⟩ : weight (change r E) (compose (b i) E)) ≠ 0 :=
      fun h ↦ B.ne_zero i (congrArg Subtype.val h)
    have ht : 0 < finrank R (weight r (b i)) := by
      rw [← rank (E:=E)]
      exact (finrank_pos_iff (R:=E)).mpr ⟨_,0,he⟩
    haveI := finrank_pos_iff.mp ht
    obtain ⟨x,hx⟩ := exists_ne (0 : weight r (b i))
    exact ⟨x.val,x.property,fun h ↦ hx (Subtype.ext h)⟩
  choose x hx hn using line
  have hi := independent hb hx hn
  have hc : Fintype.card I = finrank R W :=
    (finrank_eq_card_basis B).symm.trans Module.finrank_baseChange
  refine ⟨Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' hc).ge,?_,?_⟩
  · intro i
    rw [Basis.mk_apply]
    exact hx i
  intro j i
  rw [Basis.mk_apply]
  exact projection_degree hb B hB hT j i _ (hx i)

end ScalarChange
end BUFM.Dwork.DualPair.Integral.Diagonal.Ground.Projective.FermatRank
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered.Origin
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 550000
variable {R I V W Δ : Type u} [Field R] [CommGroup Δ] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {a : Δ →* Matrix W W R} {T : HodgeAction Δ V R}
    {b : I → Δ →* Rˣ} {w : I → ℤ} {M : Matrix V V R} {c : I → R}

omit [DecidableEq V] in

theorem in_basis (D : Basis I R (V → R)) (h : ∀ i, M *ᵥ D i = c i • D i) (x : V → R) :
    D.equivFun (M *ᵥ x) = diagonal c *ᵥ D.equivFun x := by
  suffices he : D.equivFun.toLinearMap.comp M.mulVecLin =
      (diagonal c).mulVecLin.comp D.equivFun.toLinearMap from LinearMap.congr_fun he x
  apply D.ext
  intro i
  change D.equivFun (M *ᵥ D i) = diagonal c *ᵥ D.equivFun (D i)
  rw [h,map_smul]
  funext j
  rw [Pi.smul_apply,smul_eq_mul,mulVec_diagonal,D.equivFun_self]
  by_cases he : j = i
  · rw [he]
  rw [if_neg (Ne.symm he),mul_zero,mul_zero]

omit [DecidableEq V] in
theorem in_basis_range (D : Basis I R (V → R)) (h : ∀ i, M *ᵥ D i = c i • D i) :
    Submodule.map D.equivFun.toLinearMap (LinearMap.range M.mulVecLin) =
      LinearMap.range (diagonal c).mulVecLin := by
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(in_basis D h x).symm⟩
  rintro ⟨x,rfl⟩
  obtain ⟨z,rfl⟩ := D.equivFun.surjective x
  exact ⟨_,⟨z,rfl⟩,in_basis D h z⟩

def of_basis (C : Comparison a T (RingHom.id R))
    (D : Basis I R (V → R)) (hD : ∀ g i, T.a g *ᵥ D i = (b i g).val • D i)
    (hw : ∀ j i, T.d j *ᵥ D i = (if w i = j then (1:R) else 0) • D i) :
    Comparison a (action b w) (RingHom.id R) where
  fil := C.fil
  decreasing := C.decreasing
  stable := C.stable
  graded j := (C.graded j).trans (D.equivFun.ofSubmodules _ _
    (in_basis_range (M:=T.d j) (c:=fun i ↦ if w i = j then 1 else 0) D (hw j)))
  natural := by
    intro j g x hx
    exact (congrArg D.equivFun (C.natural j g x hx)).trans
      (in_basis (M:=T.a g) (c:=fun i ↦ (b i g).val) D (hD g) _)

end BUFM.Dwork.DualPair.Integral.Bundle.Filtered.Origin
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent

namespace Native
open Ground Ground.Projective Ground.Projective.FermatRank
open Ground.Projective.FermatRank.ScalarChange RealCohomology.Descent BUFM.Control.Adeles.Pieces Diamond
open scoped TensorProduct

variable {N R : Type u} [Field N] [Field R] [CharZero E] [CharZero R] [CharZero N]
    [Algebra N E] [Algebra R E] {ζ : N} (hz : IsPrimitiveRoot ζ m)
    (hs : ∃ x, IsPrimitiveRoot (algebraMap R E x) m)
    {J : Type u} [Fintype J] [DecidableEq J]
    (U : HodgeAction (Slots s → rootsOfUnity m E) J R)

def moduleAction : (Slots s → rootsOfUnity m E) →* Module.End R (J → R) where
  toFun g := (U.a g).mulVecLin
  map_one' := by
    rw [map_one]
    apply LinearMap.ext
    intro x
    exact one_mulVec x
  map_mul' g h := by rw [map_mul,mulVecLin_mul]; rfl

abbrev aligned (s : ι → ZMod m) {N E : Type u} [Field N] [Field E]
    [Algebra N E] {ζ : N} (hz : IsPrimitiveRoot ζ m) :=
  Diagonal.relabel s hz (anchor_primitive (hz.map_of_injective (algebraMap N E).injective))

omit [DecidableEq ι] [CharZero N] [CharZero R] [CharZero E] in
theorem aligned_value (t : Characters (Slots s) m) (z : Slots s → rootsOfUnity m N) :
    algebraMap R E (characters (algebraMap R E) hs.choose_spec t (aligned (E:=E) s hz z)).val =
      algebraMap N E (FermatRank.character N t z).val :=
  atBase_value hz (algebraMap N E) hs t z

omit [DecidableEq ι] [CharZero N] [CharZero R] [CharZero E] in
include hz in
theorem aligned_injective :
    Function.Injective (characters (s:=s) (algebraMap R E) hs.choose_spec) := by
  intro i j h
  apply Characters.ext
  apply (all_labels (anchor_primitive hz)).injective
  apply MonoidHom.ext
  intro z
  apply Units.ext
  apply (algebraMap N E).injective
  change algebraMap N E (FermatRank.character N i z).val = algebraMap N E (FermatRank.character N j z).val
  rw [← aligned_value hz hs,← aligned_value hz hs,h]

variable {V : Type u} [AddCommGroup V] [Module N V] [FiniteDimensional N V]
    (r : (Slots s → rootsOfUnity m N) →* Module.End N V) (d : ℤ → Module.End N V)

structure DescentData (hz : IsPrimitiveRoot ζ m) (U : HodgeAction (Slots s → rootsOfUnity m E) J R)
    (r : (Slots s → rootsOfUnity m N) →* Module.End N V) (d : ℤ → Module.End N V) where
  iso : E ⊗[R] (J → R) ≃ₗ[E] E ⊗[N] V
  natural : ∀ z x, iso (((U.a (aligned (E:=E) s hz z)).mulVecLin).baseChange E x) =
    (r z).baseChange E (iso x)
  pieces : ∀ j x, iso (((U.d j).mulVecLin).baseChange E x) = (d j).baseChange E (iso x)

omit [DecidableEq ι] in
theorem frame (F : DescentData hz U r d) (hr : rankFormula r)
    (hd : ∀ j (t : Characters (Slots s) m), ∀ x ∈ Diamond.weight r (FermatRank.character N t),
      d j x = (if Ground.index t = j then (1:N) else 0) • x) :
    ∃ D : Basis (Characters (Slots s) m) R (J → R),
      (∀ g i, U.a g *ᵥ D i = (characters (algebraMap R E) hs.choose_spec i g).val • D i) ∧
      ∀ j i, U.d j *ᵥ D i = (if Ground.index i = j then (1:R) else 0) • D i := by
  obtain ⟨C,hC⟩ := lineBasis r (anchor_primitive hz) hr
  let B := (Algebra.TensorProduct.basis E C).map F.iso.symm
  have eqB (i) : F.iso (B i) = (1:E) ⊗ₜ[N] C i := by
    dsimp only [B,Basis.map_apply]
    rw [LinearEquiv.apply_symm_apply,Algebra.TensorProduct.basis_apply]
  have hb := aligned_injective (s:=s) hz hs
  have hg (i) : B i ∈ Diamond.weight (ScalarChange.change (moduleAction U) E)
      (compose (characters (algebraMap R E) hs.choose_spec i) E) := by
    intro g
    obtain ⟨z,rfl⟩ := (aligned (E:=E) s hz).surjective g
    apply F.iso.injective
    change F.iso (((U.a (aligned (E:=E) s hz z)).mulVecLin).baseChange E (B i)) =
      F.iso (algebraMap R E (characters (algebraMap R E) hs.choose_spec i (aligned (E:=E) s hz z)).val • B i)
    rw [F.natural,map_smul,eqB,LinearMap.baseChange_tmul,hC i z,aligned_value hz hs,
      TensorProduct.tmul_smul,TensorProduct.smul_tmul',Algebra.smul_def (Diamond.value _ z)]
    rfl
  have ht (j : ℤ) (i) : ((U.d j).mulVecLin).baseChange E (B i) =
      (if Ground.index i = j then (1:E) else 0) • B i := by
    apply F.iso.injective
    rw [F.pieces,map_smul,eqB,LinearMap.baseChange_tmul,hd j i _ (hC i)]
    split_ifs <;> simp only [one_smul,zero_smul,TensorProduct.tmul_zero]
  obtain ⟨D,hD,hT⟩ := descendFrame (w:=Ground.index) (T:=fun j ↦ (U.d j).mulVecLin) hb B hg ht
  exact ⟨D,fun g i ↦ hD i g,hT⟩

end Native
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Diagonal
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
variable {O E N W ι : Type u} [CommRing O] [IsDomain O] [Field E] [Field N]
    [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} {ζ : N} {ξ : Oˣ} {f : O →+* E} {j : N →+* E}
    (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 4200000

open Hecke PositiveBG
namespace Ground
variable {α K : Type u} [Fintype α] [Field K] {w : (ZMod m)ˣ}

open Bundle

open Polynomial
set_option maxHeartbeats 4800000
variable (ρ : N →+* K) {t : K}

open scoped TensorProduct
namespace Projective

namespace FermatRank
open BUFM.PositiveBG.RealCohomology.Descent BUFM.Control.Adeles.Pieces
variable {Δ V : Type u} [CommGroup Δ] [Fintype Δ] [CharZero N] [AddCommGroup V] [Module N V]

open Diamond
open BUFM.Periods.Weil.RationalDescent
namespace ScalarChange
variable [CharZero E] [Algebra N E] (r : Δ →* Module.End N V) (χ : Δ →* Nˣ)

abbrev Full (C : Graded (Line N m) (symmetry s N)) :=
  letI := (atZero N m).toAlgebra
  (Slots s → rootsOfUnity m N) →* Module.End N (N ⊗[Line N m] C.V)

def marked (j : N →+* ℂ) (C : Graded (Line N m) (symmetry s N)) (r : Full C) : Prop :=
  letI := ((ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).symm.toRingHom.comp j).toAlgebra
  letI := (atZero N m).toAlgebra
  (∀ z : symmetry s N, r z.val = (C.ρ z).baseChange N) ∧
  (∀ z : rootsOfUnity m N, r (fun _ ↦ z) = 1) ∧
  (∀ t : Slots s → ZMod m, (∑ i, t i) = 0 →
    finrank (ULift.{u} ℂ) (Diamond.weight (change r (ULift.{u} ℂ)) (label (algebraMap N (ULift.{u} ℂ)) t)) =
      if ∀ i, t i ≠ 0 then 1 else 0) ∧
  ∀ t : Characters (Slots s) m, ∀ x ∈ Diamond.weight (change r (ULift.{u} ℂ)) (label (algebraMap N (ULift.{u} ℂ)) t.val),
    ((C.d (index t)).baseChange N).baseChange (ULift.{u} ℂ) x = x

variable {j₀ : N →+* ℂ} {C : Graded (Line N m) (symmetry s N)} {r₀ : Full C}

omit [DecidableEq ι] [CharZero N] in
theorem marked.complex (H : marked j₀ C r₀) : complexFibres j₀ C := ⟨r₀,H⟩

omit [DecidableEq ι] in
include hz in
theorem marked.formula (H : marked j₀ C r₀) :
    letI := (atZero N m).toAlgebra
    rankFormula r₀ ∧ ∀ k (t : Characters (Slots s) m), ∀ x ∈ Diamond.weight r₀ (character N t),
      (C.d k).baseChange N x = (if index t = k then (1:N) else 0) • x := by
  letI := (atZero N m).toAlgebra
  letI := ((ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).symm.toRingHom.comp j₀).toAlgebra
  letI : CharZero (ULift.{u} ℂ) := (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).toRingHom.charZero
  obtain ⟨_,hs,hm,hd⟩ := H
  refine ⟨from_sum_zero (anchor_primitive hz) r₀ hs hm,?_⟩
  intro k t x hx
  apply degree_formula C _ _ _ k
  refine descend (E:=ULift.{u} ℂ) r₀ (character N t) _ ?_ x hx
  unfold character
  rw [compose_label]
  exact hd t

end ScalarChange
end FermatRank
end Projective
end Ground
end BUFM.Dwork.DualPair.Integral.Diagonal
end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open Ground Ground.Projective Ground.Projective.FermatRank.ScalarChange Native
open scoped TensorProduct
variable {N : Type u} [Field N] {ζ : N}
    {C₀ : Graded (Line N m) (symmetry s N)} {r₀ : Full C₀}
    {j₀ : N →+* ℂ}
set_option maxHeartbeats 10000000

structure GradedCrystal (p : ℕ) [Fact p.Prime] (s : ι → ZMod m) (E : Type u) [Field E] where
  W : Type u
  [fin : Fintype W]
  [dec : DecidableEq W]
  a : (Slots s → rootsOfUnity m E) →* Matrix W W (PrimeField.{u} p)
  φ : Matrix W W (PrimeField.{u} p)
  invertible : IsUnit φ
  commute : ∀ z, φ * a z = a z * φ
  J : Type u
  [fJ : Fintype J]
  [dJ : DecidableEq J]
  U : HodgeAction (Slots s → rootsOfUnity m E) J (PrimeField.{u} p)
  comparison : Filtered.Comparison a U (RingHom.id (PrimeField.{u} p))
  bottom : comparison.fil 0 = ⊤
  top : comparison.fil ((↑(m-2:ℕ):ℤ)+1) = ⊥
  weak : Filtered.Origin.Admissible (m-2)
    (fun j ↦ Filtered.Origin.rational (down p) (comparison.fil j))
    ((down p).toRingHom.mapMatrix φ).mulVecLin

attribute [instance] GradedCrystal.fin GradedCrystal.dec GradedCrystal.fJ GradedCrystal.dJ

namespace GradedCrystal
variable (G₀ : GradedCrystal p s E) (hz : IsPrimitiveRoot ζ m) (j : N →+* E)

def matchesGrading (r₀ : Full C₀) : Prop :=
  letI := (atZero N m).toAlgebra
  letI := j.toAlgebra
  letI := (via i).toAlgebra
  Nonempty (DescentData hz G₀.U r₀ (fun k ↦ (C₀.d k).baseChange N))

variable [CharZero N] [CharZero E]

def labelled (hs : ∃ y, IsPrimitiveRoot (via i y) m) (H : marked j₀ C₀ r₀) (F : G₀.matchesGrading i hz j r₀) :
    ZeroFibre s i hs.choose_spec Ground.index := by
  letI := (atZero N m).toAlgebra
  letI := j.toAlgebra
  letI := (via i).toAlgebra
  have h := H.formula hz
  haveI : CharZero (PrimeField.{u} p) := (down p).toRingHom.charZero
  have hD := Native.frame hz (E:=E) (R:=PrimeField.{u} p) hs G₀.U r₀ (fun k ↦ (C₀.d k).baseChange N)
    F.some h.1 h.2
  exact {
    W := G₀.W
    a := G₀.a
    φ := G₀.φ
    invertible := G₀.invertible
    commute := G₀.commute
    comparison := Filtered.Origin.of_basis G₀.comparison hD.choose hD.choose_spec.1 hD.choose_spec.2
    bottom := G₀.bottom
    top := G₀.top
    weak := G₀.weak }

end GradedCrystal

end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG



end
end


-- SharedGrading
section





/-! # Common geometric diagonal action at zero for all split coefficient primes -/

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

variable {B : PlaceData p E K₀} {x : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x) D.m}

open Ground
variable {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} (hz : IsPrimitiveRoot ζ D.m) (hξ : IsPrimitiveRoot ξ₀ D.m)
    {t : K} (ht : t ^ D.m ≠ 1) (Y : Ground.Family (labels D e) N)
    (b : K →+* B.L)

namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E]
open Filtered.Conjugate
set_option maxHeartbeats 14800000
set_option synthInstance.maxHeartbeats 930000
variable {hz hξ ht Y b} {hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m}

open Ground.Projective FermatRank.ScalarChange
variable [CharZero N] {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ}

structure SharedFibre (B : PlaceData p E K₀)
    (hz : IsPrimitiveRoot ζ D.m) (ht : t ^ D.m ≠ 1) (H : marked j₀ C₀ r₀)
    (b : K →+* B.L) where
  crystal : GradedCrystal p (labels D e) E
  matchZero : crystal.matchesGrading B.embed hz ((B.base.toRingHom.comp b).comp (algebraMap N K)) r₀
  deRham : Filtered.Comparison
    (((via B.embed).mapMatrix.toMonoidHom.comp crystal.a).comp ((baseRoots B e hz b).toMonoidHom.comp
      (symmetry (labels D e) N).subtype))
    (FermatRank.family hz C₀ (H.complex.formula hz j₀ C₀)).coordinates.B
    ((B.base.toRingHom.comp b).comp (atSection (algebraMap N K) ht))

def SharedFibre.base (hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m) {H : marked j₀ C₀ r₀}
    (X : SharedFibre B hz ht H b) :
    BaseFibre B hs hz ht (FermatRank.family hz C₀ (H.complex.formula hz j₀ C₀)).coordinates b := by
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  exact ⟨X.crystal.labelled B.embed hz _ hs H X.matchZero, X.deRham⟩
end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

open PlaceRing RealCohomology.LocalParameter

open PrimitiveDescent
set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)

open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)

variable (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open scoped TensorProduct
open Ground.Projective TateFixed.Inertial
variable (O₁ : Operators e hz) (ρ : GK K →* Matrix O₁.W O₁.W ℤ_[p])

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)

def pointGraded (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Hc : marked j₀ C₀ r₀)
    {x : K} (ht : x ^ D.m ≠ 1) : Prop :=
  ∀ (E : Type u) [Field E] [Algebra ℚ_[p] E] [IsAlgClosure ℚ_[p] E],
  ∀ (v : atPrime K p) (a : O v.val), atField v.val x = into (O v.val) a →
    a ∈ maximalIdeal (O v.val) → IsUnit (1-a^D.m) →
    ∀ (w : RootIdeal K) (hw : Above w v.val),
      let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
      let d₀ := position w₀
      let Z := localPeriods (h₀ p) d₀
      let B := withEmbedding d₀ R₀ H₀ h₀ E
      let b := originalSection d₀ (h₀ p) (H₀.all.stable p) E
      ∀ hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m,
      ∃ X₀ : ReferenceLabel.SharedFibre B hz ht Hc b,
        ReferenceLabel.nativeFirst Z (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix).toMonoidHom.comp (ρ.comp (decomp w).subtype))
          (deRhamPlace.realize d₀ R₀ H₀ h₀ E (P₀ w₀))
          (constant_compatibility d₀ R₀ H₀ h₀ E) (originalAction p O₁) (X₀.base hs)

variable {R₀ H₀ h₀ P₀ ht Hc}
omit [DecidableEq ι] in
theorem pointGraded.original (h : pointGraded O₁ ρ R₀ H₀ h₀ P₀ Hc ht) :
    pointOriginal O₁ ρ R₀ H₀ h₀ P₀
      (FermatRank.family hz C₀ (Hc.complex.formula hz j₀ C₀)).coordinates ht := by
  intro E _ _ _ v a ea ha hu w hw w₀ d₀ Z B b hs
  obtain ⟨X₀,hX⟩ := h E v a ea ha hu w hw hs
  exact ⟨X₀.base hs,hX⟩

end IntegralStalk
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

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

open Levels.Transport

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)

def OddGradedFibre (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Hc : marked j₀ C₀ r₀) : Prop :=
  let Y := FermatRank.family hz C₀ (Hc.complex.formula hz j₀ C₀)
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1), ∃ η : Between w t ht,
      letI := matrixOrder ι
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      ∀ ρ : GK K →* Matrix O.W O.W ℤ_[p], (∀ g, T.entries η (Q'.emb g) (ρ g)) →
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        IntegralStalk.pointHodge O ρ Y ht' (liftCompletion (standardCp p)) s) ∧
      IntegralStalk.pointSmooth O ρ R₀.cris (algebraMap H K t) ∧
        IntegralStalk.pointGraded O ρ R₀ H₀ h₀ P₀ Hc ht'

variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}

omit [DecidableEq ι] in
theorem OddGradedFibre.original (h : OddGradedFibre O Q T R₀ H₀ h₀ P₀ Hc) :
    OddOriginalFibre O Q T R₀ H₀ h₀ P₀
      (FermatRank.family hz C₀ (Hc.complex.formula hz j₀ C₀)) := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx
  obtain ⟨η,hη⟩ := h w Q' hH hK hs z hx
  refine ⟨η,fun ρ hρ ↦ ?_⟩
  obtain ⟨a,b,c⟩ := hη ρ hρ
  exact ⟨a,b,c.original _ _⟩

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

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

inductive OddGradedPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (s : ComplexPoints.Compass.AnalyticAt (ComplexPoints.Compass.geometric
      (hz.map_of_injective Q.subfield.injective)) D.m) (Y : OnProjective e N)
    (X : ComplexPoints.Compass.Integral D.m (Y.ops hz).W)
    (hd : X.Rotates (Y.ops hz).B.val)
    (hc : ∀ v, X.turn 0 v = (Y.ops hz).C.val *ᵥ v)
    (hb : (Y.ops hz).AtInfinity X)
    (hp : (Y.ops hz).LocalVariation)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X 2),
        oddCentral (Y.ops hz) Q T ∧
        OddPrecision (Y.ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : FermatRank.ScalarChange.marked (Y.ops hz).j C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X ℓ),
        oddCentral (Y.ops hz) Q T ∧
        OddPrecision (Y.ops hz) Q T ∧
        OddGradedFibre (Y.ops hz) Q T R₀ H₀ h₀ P₀ hC)

theorem OddGradedPaths.precision (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddGradedPaths R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddPrecisionPaths R₀ H₀ h₀ P₀ Q hr hn d hz e := by
  rintro ⟨s,Y,X,hd,hc,hb,hp,⟨T,a,b⟩,⟨G,r,hG,f,k⟩⟩
  refine .sheaves s Y X hd hc hb hp ⟨T,a,b⟩ ⟨G,hG.complex,f,?_⟩
  dsimp only
  intro ℓ hl g i j
  obtain ⟨T',a',b',p'⟩ := k ℓ g i j
  exact ⟨T',a',b',p'.original⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromGraded (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddGradedPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromGraded.precision {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromGraded T H) : OddFromPrecision T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddGradedPaths.precision _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.CuspidalClasses.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.forms.realizations Z.forms.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.forms.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : Tilt.InertialTensors.injection P ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.NumericalInputs (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.TestedTransfers (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (hr : LocalWD.Polar.FinitePairs.SignAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromGraded (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) (hP.filtered.canonical hΦ.1).localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.forms.realizations).core (Z.forms.model U))
    (e : RealCohomology.IntegralPencil.EvenFromPrecision.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_shared_grading : Boston.Inertial.{u,u} :=
  torsion_from_finite_traces d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.precision⟩ c' a₀ r e M

theorem away_from_shared_grading : Boston.FiniteImage.{u,u} :=
  away_from_finite_traces d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.precision⟩ c' a₀ r e M

theorem statements_from_shared_grading : Boston.FullResults.{u} :=
  statements_from_finite_traces d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.precision⟩ c' a₀ r e M

theorem witt_from_shared_grading : Deformation.FullWittCorollary.{u} :=
  witt_from_finite_traces d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,g.2.precision⟩ c' a₀ r e M
end BUFM.PositiveBG

end



end


-- AdelicActions
section


/-! # Pullback of automorphic functions and their irreducible submodules -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate

/-- The real algebra of archimedean coordinates of a number field.
Conjugate embeddings are paired, including the fixed embeddings. -/
def realRing (K : Type u) [Field K] [NumberField K] : Subring (Emb K → ℂ) where
  carrier := {x | LocalWD.Infinity.Compatible x}
  one_mem' s := (map_one (starRingEnd ℂ)).symm
  zero_mem' s := (map_zero (starRingEnd ℂ)).symm
  neg_mem' {x} hx s := by
    change -x (mate s) = conj (-x s)
    rw [hx s, map_neg]
  add_mem' {x y} hx hy s := by
    change x (mate s) + y (mate s) = conj (x s + y s)
    rw [hx s, hy s, map_add]
  mul_mem' {x y} hx hy s := by
    change x (mate s) * y (mate s) = conj (x s * y s)
    rw [hx s, hy s, map_mul]

abbrev Factor (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  GL (Ix.{u} n) (realRing K)

def evalAt (s : Emb K) : realRing K →+* ℂ :=
  (Pi.evalRingHom _ s).comp (realRing K).subtype

def coordinates : (realRing K)ˣ →* LocalWD.Infinity.components K where
  toFun x := ⟨fun s ↦ Units.map (evalAt s).toMonoidHom x, x.val.property⟩
  map_one' := by apply Subtype.ext; funext s; apply Units.ext; rfl
  map_mul' x y := by apply Subtype.ext; funext s; apply Units.ext; rfl

def atDet : Factor K n →* LocalWD.Infinity.components K :=
  coordinates.comp GeneralLinearGroup.det

def toField (f : K ≃ₐ[ℚ] L) (s : Emb K) : Emb L := s.comp f.symm.toAlgHom

theorem toField_mate (f : K ≃ₐ[ℚ] L) (s : Emb K) :
    toField f (mate s) = mate (toField f s) := by ext; rfl

def restriction (f : K ≃ₐ[ℚ] L) : realRing L →+* realRing K where
  toFun x := ⟨fun s ↦ x.val (toField f s),fun s ↦ by dsimp only; rw [toField_mate]; exact x.property _⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem restriction_inverse (f : K ≃ₐ[ℚ] L) (x : realRing L) :
    restriction f.symm (restriction f x) = x := by
  apply Subtype.ext
  funext s
  change x.val (toField f (toField f.symm s)) = x.val s
  apply congrArg x.val
  apply AlgHom.ext
  intro b
  change s (f (f.symm b)) = s b
  rw [f.apply_symm_apply]

def fieldRing (f : K ≃ₐ[ℚ] L) : realRing L ≃+* realRing K where
  __ := restriction f
  invFun := restriction f.symm
  left_inv := restriction_inverse f
  right_inv := restriction_inverse f.symm

def atField (f : K ≃ₐ[ℚ] L) : Factor L n ≃* Factor K n :=
  Units.mapEquiv (fieldRing f).mapMatrix.toMulEquiv

theorem atField_entry (f : K ≃ₐ[ℚ] L) (d : Factor L n) (s : Emb K) (i j : Ix.{u} n) :
    ((atField f d).val i j).val s = (d.val i j).val (toField f s) := rfl

theorem dual_entry (d : Factor K n) (s : Emb K) (i j : Ix.{u} n) :
    ((Hermitian.dual d).val i j).val s = (d⁻¹.val j i).val s := rfl

def flipRing : realRing K →+* realRing K where
  toFun x := ⟨fun s ↦ x.val (mate s),fun s ↦ x.property (mate s)⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def unitary (K : Type u) [Field K] [NumberField K] (n : ℕ) : Subgroup (Factor K n) where
  carrier := {x | Hermitian.dual x = GeneralLinearGroup.map flipRing x}
  one_mem' := (map_one _).trans (map_one _).symm
  mul_mem' {x y} hx hy := (map_mul _ x y).trans
    ((congrArg₂ (· * ·) hx hy).trans (map_mul _ x y).symm)
  inv_mem' {x} hx := (map_inv _ x).trans ((congrArg Inv.inv hx).trans (map_inv _ x).symm)

theorem unitary_iff (d : Factor K n) :
    d ∈ unitary K n ↔ ∀ (s : Emb K) (i j : Ix.{u} n),
        (d⁻¹.val j i).val s = (d.val i j).val (mate s) := by
  constructor
  · intro h s i j
    exact congrArg (fun g : Factor K n ↦ (g.val i j).val s)
      (show Hermitian.dual d = GeneralLinearGroup.map flipRing d from h)
  intro h
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext s
  exact h s i j

theorem unitary_dual (d : Factor K n) (hd : d ∈ unitary K n) :
    Hermitian.dual d ∈ unitary K n := by
  apply (unitary_iff _).mpr
  intro s i j
  rw [←map_inv,dual_entry,dual_entry,inv_inv]
  exact (unitary_iff _).mp ((unitary K n).inv_mem hd) s j i

theorem unitary_field (f : K ≃ₐ[ℚ] L) (d : Factor L n) (hd : d ∈ unitary L n) :
    atField f d ∈ unitary K n := by
  apply (unitary_iff _).mpr
  intro s i j
  rw [←map_inv,atField_entry,atField_entry,toField_mate]
  exact (unitary_iff _).mp hd _ i j

theorem special_dual (d : Factor K n) (hd : GeneralLinearGroup.det d = 1) :
    GeneralLinearGroup.det (Hermitian.dual d) = 1 := by
  apply Units.ext
  change (d⁻¹.val)ᵀ.det = 1
  rw [Matrix.det_transpose]
  exact congrArg Units.val (show GeneralLinearGroup.det d⁻¹ = 1 by rw [map_inv,hd,inv_one])

theorem special_field (f : K ≃ₐ[ℚ] L) (d : Factor L n) (hd : GeneralLinearGroup.det d = 1) :
    GeneralLinearGroup.det (atField f d) = 1 := by
  apply Units.ext
  change ((restriction f).mapMatrix d.val).det = 1
  rw [← RingHom.map_det (restriction f)]
  rw [show d.val.det = 1 from congrArg Units.val hd,map_one]

def SmoothEntry (r : ℝ → Factor K n) : Prop :=
  ∀ (s : Emb K) (i j : Ix.{u} n), DifferentiableAt ℝ (fun t ↦ ((r t).val i j).val s) 0

/-- The determinant-one tangent directions suffice on a space with a central character. -/
structure Arc (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  path : ℝ → Factor K n
  start : path 0 = 1
  special : ∀ t, GeneralLinearGroup.det (path t) = 1
  forward : SmoothEntry path
  backward : SmoothEntry (fun t ↦ (path t)⁻¹)

structure Preserves (σ : Factor L n ≃* Factor K n) : Prop where
  compact : ∀ d ∈ unitary L n, σ d ∈ unitary K n
  arc : ∀ r : Arc L n, ∃ s : Arc K n, ∀ t, s.path t = σ (r.path t)

theorem preservesDual : Preserves (K:=K) (n:=n) Hermitian.dual where
  compact := unitary_dual
  arc r := by
    refine ⟨⟨fun t ↦ Hermitian.dual (r.path t), by dsimp only; rw [r.start,map_one],
      fun t ↦ special_dual _ (r.special t), ?_, ?_⟩, fun _ ↦ rfl⟩
    · exact fun s i j ↦ r.backward s j i
    · intro s i j
      change DifferentiableAt ℝ (fun t ↦ ((Hermitian.dual (r.path t))⁻¹.val i j).val s) 0
      simp only [← map_inv,dual_entry, inv_inv]
      exact r.forward s j i

theorem preservesField (f : K ≃ₐ[ℚ] L) : Preserves (n:=n) (atField f) where
  compact := unitary_field f
  arc r := by
    refine ⟨⟨fun t ↦ atField f (r.path t), by dsimp only; rw [r.start,map_one],
      fun t ↦ special_field f _ (r.special t), ?_, ?_⟩, fun _ ↦ rfl⟩
    · exact fun s i j ↦ r.forward (toField f s) i j
    · intro s i j
      change DifferentiableAt ℝ (fun t ↦ ((atField f (r.path t))⁻¹.val i j).val s) 0
      simp only [← map_inv,atField_entry]
      exact r.backward (toField f s) i j

theorem preservesId : Preserves (K:=K) (n:=n) (MulEquiv.refl _) :=
  ⟨fun _ h ↦ h,fun r ↦ ⟨r,fun _ ↦ rfl⟩⟩

theorem atField_symm (f : K ≃ₐ[ℚ] L) : (atField f (n:=n)).symm = atField f.symm := by
  rfl

theorem dual_symm :
    (Hermitian.dual : Factor K n ≃* _).symm = Hermitian.dual := by
  rfl

abbrev Coefficient := ULift.{u} ℂ
abbrev Form (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  Functions (Factor K n) K n
abbrev Piece (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  Submodule Coefficient.{u} (Form K n)

/-- A weighted pullback on the full adelic group. -/
structure Change (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] (n : ℕ) where
  arch : Factor L n ≃* Factor K n
  fin : FiniteGL L n ≃* FiniteGL K n
  keep : Preserves arch
  back : Preserves arch.symm
  factor : Factor L n × FiniteGL L n →* Coefficient.{u}ˣ
  trivial : ∀ (r : Arc L n) t, factor (r.path t,1) = 1

namespace Change
def transpose : Change K K n where
  arch := Hermitian.dual
  fin := Hermitian.dual
  keep := preservesDual
  back := by rw [dual_symm]; exact preservesDual
  factor := 1
  trivial _ _ := rfl

def isomorphism [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b) :
    Change K L n where
  arch := atField f
  fin := moveGroup f hf n
  keep := preservesField f
  back := by rw [atField_symm]; exact preservesField _
  factor := 1
  trivial _ _ := rfl

def character (χ : ClassChar K) : Change K K n where
  arch := MulEquiv.refl _
  fin := MulEquiv.refl _
  keep := preservesId
  back := preservesId
  factor := (Units.map complexLift.{u}.toMonoidHom).comp
    (((χ.inf.comp atDet).comp (MonoidHom.fst _ _)) *
      ((χ.fin.comp GeneralLinearGroup.det).comp (MonoidHom.snd _ _)))
  trivial r t := by
    change Units.map complexLift.{u}.toMonoidHom
      (χ.inf (coordinates (GeneralLinearGroup.det (r.path t))) *
        χ.fin (GeneralLinearGroup.det (1 : FiniteGL K n))) = 1
    rw [r.special, map_one, map_one, map_one, map_one, one_mul, map_one]

variable (c : Change K L n)
def pullback : Form K n ≃ₗ[Coefficient.{u}] Form L n where
  toFun x d g := (c.factor (d,g)).val * x (c.arch d) (c.fin g)
  invFun y d g := (c.factor (c.arch.symm d,c.fin.symm g))⁻¹.val * y (c.arch.symm d) (c.fin.symm g)
  left_inv x := by
    funext d g
    dsimp only
    rw [c.arch.apply_symm_apply,c.fin.apply_symm_apply,←mul_assoc,Units.inv_mul,one_mul]
  right_inv y := by
    funext d g
    dsimp only
    rw [c.arch.symm_apply_apply,c.fin.symm_apply_apply,←mul_assoc,Units.mul_inv,one_mul]
  map_add' x y := by
    funext d g
    exact mul_add _ _ _
  map_smul' a x := by
    funext d g
    exact mul_left_comm _ _ _

def inverse : Change L K n where
  arch := c.arch.symm
  fin := c.fin.symm
  keep := c.back
  back := c.keep
  factor := (c.factor.comp (c.arch.symm.toMonoidHom.prodMap c.fin.symm.toMonoidHom))⁻¹
  trivial r t := by
    obtain ⟨s,hs⟩ := c.back.arc r
    change (c.factor (c.arch.symm (r.path t),c.fin.symm 1))⁻¹ = 1
    rw [←hs t,map_one,c.trivial,inv_one]

theorem pullback_inverse : c.inverse.pullback = c.pullback.symm := by
  apply LinearEquiv.ext
  intro x
  funext d g
  rfl
end Change

def shift (a : Factor K n) (x : Form K n) : Form K n :=
  fun d g ↦ x (d*a) g

def Derivative (r : Arc K n) (x y : Form K n) : Prop :=
  ∀ d g, HasDerivAt (fun t ↦ (x (d*r.path t) g).down) (y d g).down 0

structure Invariant (V : Piece K n) : Prop where
  finite : ∀ g : FiniteGL K n, ∀ x ∈ V, translate g x ∈ V
  compact : ∀ d ∈ unitary K n, ∀ x ∈ V, shift d x ∈ V
  tangent : ∀ (r : Arc K n), ∀ x ∈ V, ∃ y ∈ V, Derivative r x y

namespace Change
variable (c : Change K L n)
abbrev image (V : Piece K n) : Piece L n := V.map c.pullback.toLinearMap

theorem translate_pull (x : Form K n) (a : FiniteGL L n) :
    translate a (c.pullback x) = (c.factor (1,a)).val • c.pullback (translate (c.fin a) x) := by
  funext d g
  change (c.factor (d,g*a)).val * x (c.arch d) (c.fin (g*a)) =
    (c.factor (1,a)).val * ((c.factor (d,g)).val * x (c.arch d) (c.fin g * c.fin a))
  rw [show (d,g*a) = (d,g)*(1,a) by simp, map_mul, map_mul, Units.val_mul,
    mul_assoc, mul_left_comm]

theorem shift_pull (x : Form K n) (a : Factor L n) :
    shift a (c.pullback x) = (c.factor (a,1)).val • c.pullback (shift (c.arch a) x) := by
  funext d g
  change (c.factor (d*a,g)).val * x (c.arch (d*a)) (c.fin g) =
    (c.factor (a,1)).val * ((c.factor (d,g)).val * x (c.arch d * c.arch a) (c.fin g))
  rw [show (d*a,g) = (d,g)*(a,1) by simp, map_mul, map_mul, Units.val_mul,
    mul_assoc, mul_left_comm]

theorem derivative_pull (r : Arc L n) (s : Arc K n) (e : ∀ t, s.path t = c.arch (r.path t))
    {x y : Form K n} (h : Derivative s x y) :
    Derivative r (c.pullback x) (c.pullback y) := by
  intro d g
  have hx : (fun t ↦ (c.pullback x (d*r.path t) g).down) =
      fun t ↦ (c.factor (d,g)).val.down * (x (c.arch d*s.path t) (c.fin g)).down := by
    funext t
    change ((c.factor (d*r.path t,g)).val * x (c.arch (d*r.path t)) (c.fin g)).down = _
    rw [show (d*r.path t,g) = (d,g)*(r.path t,1) by simp, map_mul, c.trivial, mul_one,
      map_mul, e t]
    rfl
  rw [hx]
  exact (h (c.arch d) (c.fin g)).const_mul (c.factor (d,g)).val.down
end Change

theorem Invariant.move {V : Piece K n} (h : Invariant V) (c : Change K L n) :
    Invariant (c.image V) where
  finite a := by
    rintro _ ⟨x,hx,rfl⟩
    change translate a (c.pullback x) ∈ c.image V
    rw [c.translate_pull]
    exact (c.image V).smul_mem _ ⟨_, h.finite _ _ hx, rfl⟩
  compact a ha := by
    rintro _ ⟨x,hx,rfl⟩
    change shift a (c.pullback x) ∈ c.image V
    rw [c.shift_pull]
    exact (c.image V).smul_mem _ ⟨_, h.compact _ (c.keep.compact _ ha) _ hx, rfl⟩
  tangent r := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,hs⟩ := c.keep.arc r
    obtain ⟨y,hy,hxy⟩ := h.tangent s _ hx
    exact ⟨_,⟨y,hy,rfl⟩,c.derivative_pull r s hs hxy⟩

structure Minimal (V : Piece K n) : Prop extends Invariant V where
  nonzero : V ≠ ⊥
  simple : ∀ W ≤ V, Invariant W → W = ⊥ ∨ W = V

theorem Change.left (c : Change K L n) (V : Piece K n) :
    c.inverse.image (c.image V) = V := by
  unfold Change.image
  rw [pullback_inverse,Submodule.map_equiv_eq_comap_symm,LinearEquiv.symm_symm]
  exact Submodule.comap_map_eq_of_injective c.pullback.injective _

theorem Change.right (c : Change K L n) (V : Piece L n) :
    c.image (c.inverse.image V) = V := by
  unfold Change.image
  rw [pullback_inverse,Submodule.map_equiv_eq_comap_symm]
  exact Submodule.comap_map_eq_of_injective c.pullback.symm.injective _

theorem Minimal.move {V : Piece K n} (h : Minimal V) (c : Change K L n) :
    Minimal (c.image V) where
  toInvariant := h.toInvariant.move c
  nonzero eq := by
    apply h.nonzero
    rw [← c.left V,eq]
    exact Submodule.map_bot _
  simple W hW hI := by
    have le : c.inverse.image W ≤ V :=
      (Submodule.map_mono hW).trans (c.left V).le
    rcases h.simple _ le (hI.move c.inverse) with h0|he
    · left
      rw [← c.right W, h0]
      exact Submodule.map_bot _
    · right
      rw [← c.right W, he]
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate

variable {V : Piece K n}

theorem uniqueDerivative {r : Arc K n} {x y z : Form K n} (h : Derivative r x y)
    (h' : Derivative r x z) : y = z := by
  funext d g
  apply ULift.ext
  exact (h d g).unique (h' d g)

def Minimal.space (h : Minimal V) : Space (Factor K n) K n where
  functions := V
  nonzero := Submodule.nontrivial_iff_ne_bot.mpr h.nonzero
  stable := h.finite

def Invariant.rotate (h : Invariant V) :
    unitary K n →* Module.End Coefficient.{u} V where
  toFun d :=
    { toFun x := ⟨shift d.val x.val, h.compact d.val d.property _ x.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext d g
    change x.val (d*1) g = x.val d g
    rw [mul_one]
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext d g
    change x.val (d*(a.val*b.val)) g = x.val (d*a.val*b.val) g
    rw [mul_assoc]

theorem Invariant.derive (h : Invariant V) (r : Arc K n) (x : V) :
    ∃ y : V, Derivative r x.val y.val := by
  obtain ⟨y,hy,e⟩ := h.tangent r _ x.property
  exact ⟨⟨y,hy⟩,e⟩

def Invariant.direction (h : Invariant V) (r : Arc K n) : Module.End Coefficient.{u} V where
  toFun x := (h.derive r x).choose
  map_add' x y := by
    apply Subtype.ext
    apply uniqueDerivative (h.derive r (x+y)).choose_spec
    exact fun d g ↦ ((h.derive r x).choose_spec d g).add ((h.derive r y).choose_spec d g)
  map_smul' a x := by
    apply Subtype.ext
    apply uniqueDerivative (h.derive r (a • x)).choose_spec
    exact fun d g ↦ ((h.derive r x).choose_spec d g).const_mul a.down
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate

open CuspidalTensor.Multiplicity
variable {V : Piece K n}

theorem Minimal.joint (h : Minimal V) (U : Submodule Coefficient.{u} V)
    (hf : Preserved h.space.action U) (hc : Preserved h.toInvariant.rotate U)
    (ht : ∀ T ∈ Set.range h.toInvariant.direction, ∀ x ∈ U, T x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  let W := U.map V.subtype
  have hW : W ≤ V := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hi : Invariant W := by
    constructor
    · rintro g _ ⟨x,hx,rfl⟩
      exact ⟨h.space.action g x, hf g x hx, rfl⟩
    · rintro d hd _ ⟨x,hx,rfl⟩
      exact ⟨h.toInvariant.rotate ⟨d,hd⟩ x, hc _ x hx, rfl⟩
    · rintro r _ ⟨x,hx,rfl⟩
      exact ⟨_,⟨h.toInvariant.direction r x,ht _ ⟨r,rfl⟩ x hx,rfl⟩,
        (h.toInvariant.derive r x).choose_spec⟩
  rcases h.simple W hW hi with e|e
  · left
    apply (Submodule.map_injective_of_injective V.injective_subtype)
    rw [Submodule.map_bot]
    exact e
  · right
    apply (Submodule.map_injective_of_injective V.injective_subtype)
    rw [Submodule.map_top,Submodule.range_subtype]
    exact e

structure Admissibility (h : Minimal V) : Prop where
  smooth : ∀ x, ∃ L : FiniteLevel K n, ∀ g ∈ L.product, h.space.action g x = x
  finite : ∀ x : V,
    FiniteDimensional Coefficient.{u}
      ↥(translates h.toInvariant.rotate (Submodule.span Coefficient.{u} {x}))
  types : ∀ (U : Submodule Coefficient.{u} V) (hh : SimplePart h.toInvariant.rotate U),
    FiniteDimensional Coefficient.{u} U → ∀ L : FiniteLevel K n,
    finiteMultiplicity hh.2.1 (FixSpace (h.space.action.comp L.product.subtype))

def Admissibility.model {h : Minimal V} (a : Admissibility h) : h.space.Archimedean where
  C := unitary K n
  compact := h.toInvariant.rotate
  operators := Set.range h.toInvariant.direction
  joint := h.joint
  commute _ _ _ := rfl
  differential := by
    rintro _ ⟨r,rfl⟩ g x
    apply Subtype.ext
    apply uniqueDerivative (h.toInvariant.derive r (h.space.action g x)).choose_spec
    exact fun d b ↦ (h.toInvariant.derive r x).choose_spec d (b*g)
  smooth := a.smooth
  compactFinite := a.finite
  admissible := a.types
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate

/-- The rectangular unipotent radical for a coordinate subspace. -/
def OffBlock {R : Type u} [CommRing R] (s : Set (Ix.{u} n)) (d : GL (Ix.{u} n) R) : Prop :=
  ∀ i j, (i ∉ s ∨ j ∈ s) → (d.val-1) i j = 0

namespace OffBlock
variable {R S : Type u} [CommRing R] [CommRing S]
  {s : Set (Ix.{u} n)} {d : GL (Ix.{u} n) R}

theorem determinant (h : OffBlock s d) : GeneralLinearGroup.det d = 1 := by
  let e : Matrix (Ix.{u} n) (Ix.{u} n) R := diagonal fun i ↦ if i ∈ s then 1 else 0
  let b := d.val-1
  have he : e*b = b := by
    ext i j
    dsimp only [e,b]
    rw [diagonal_mul]
    split_ifs with hi
    · rw [one_mul]
    rw [zero_mul,h i j (.inl hi)]
  have hz : b*e = 0 := by
    ext i j
    dsimp only [e,b]
    rw [mul_diagonal, zero_apply]
    split_ifs with hj
    · rw [h i j (.inr hj),zero_mul]
    rw [mul_zero]
  have eq := Matrix.det_one_add_mul_comm e b
  rw [he,hz,add_zero,Matrix.det_one,show 1+b = d.val from add_sub_cancel _ _] at eq
  exact Units.ext eq

theorem inverse (h : OffBlock s d) : OffBlock s d⁻¹ := by
  have hz : (d.val-1)*(d.val-1) = 0 := by
    ext i j
    rw [mul_apply,zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ∈ s
    · rw [h i k (.inr hk),zero_mul]
    rw [h k j (.inl hk),mul_zero]
  have eq : d.val * (1-(d.val-1)) = 1 := by
    have e : d.val * (d.val-1) = d.val-1 := by
      rw [sub_mul,one_mul,sub_eq_zero] at hz
      exact hz
    rw [mul_sub,mul_one,e,sub_sub_cancel]
  have h1 : d⁻¹.val = 1-(d.val-1) := by
    calc
      _ = d⁻¹.val * (d.val * (1-(d.val-1))) := by rw [eq,mul_one]
      _ = _ := by rw [←mul_assoc,Units.inv_mul,one_mul]
  intro i j hij
  rw [h1,sub_right_comm,sub_self,zero_sub,Matrix.neg_apply,h i j hij,neg_zero]

theorem dual (h : OffBlock s d) : OffBlock sᶜ (Hermitian.dual d) := by
  intro i j hij
  have hh : j ∉ s ∨ i ∈ s := by
    simp only [Set.mem_compl_iff,not_not] at hij
    exact Or.symm hij
  change ((d⁻¹.val)ᵀ - 1) i j = 0
  rw [← Matrix.transpose_one,← Matrix.transpose_sub]
  exact h.inverse j i hh

theorem map {a : GL (Ix.{u} n) S} (h : OffBlock s d) (e : R ≃+* S)
    (he : ∀ i j, a.val i j = e (d.val i j)) : OffBlock s a := by
  intro i j hij
  have eq := sub_eq_zero.mp (h i j hij)
  rw [Matrix.sub_apply,he,eq,Matrix.one_apply,Matrix.one_apply]
  split <;> simp
end OffBlock

abbrev Point (K : Type u) [Field K] [NumberField K] (n : ℕ) := Factor K n × FiniteGL K n
def Radical (s : Set (Ix.{u} n)) (u : Point K n) : Prop := OffBlock s u.1 ∧ OffBlock s u.2

def Change.onGroup (c : Change K L n) : Point L n ≃* Point K n :=
  c.arch.prodCongr c.fin

def Change.transport (c : Change K L n) : Prop :=
  ∀ (s : Set (Ix.{u} n)), s.Nonempty → sᶜ.Nonempty →
    ∃ t : Set (Ix.{u} n), t.Nonempty ∧ tᶜ.Nonempty ∧
      (∀ u, Radical s u → Radical t (c.onGroup u) ∧ c.factor u = 1) ∧
      (∀ v, Radical t v → Radical s (c.onGroup.symm v))

theorem Change.transpose_transport : (transpose (K:=K) (n:=n)).transport := by
  intro s hs hc
  refine ⟨sᶜ,hc,by rwa [compl_compl], ?_,?_⟩
  · exact fun u hu ↦ ⟨⟨hu.1.dual,hu.2.dual⟩,rfl⟩
  intro v hv
  rw [← compl_compl s]
  exact ⟨hv.1.dual,hv.2.dual⟩

theorem Change.character_transport (χ : ClassChar K) :
    (character (n:=n) χ).transport := by
  intro s hs hc
  refine ⟨s,hs,hc,?_,fun v h ↦ h⟩
  intro u hu
  refine ⟨hu,?_⟩
  change Units.map complexLift.{u}.toMonoidHom
      (χ.inf (coordinates (GeneralLinearGroup.det u.1)) * χ.fin (GeneralLinearGroup.det u.2)) = 1
  rw [hu.1.determinant,hu.2.determinant,map_one,map_one,map_one,one_mul,map_one]

theorem Change.isomorphism_transport [Algebra K L] (f : K ≃ₐ[ℚ] L)
    (hf : ∀ b, f b = algebraMap K L b) : (isomorphism (n:=n) f hf).transport := by
  intro s hs hc
  let e := pullEquiv (placeMap f hf) (components f hf)
  exact ⟨s,hs,hc,
    fun u hu ↦ ⟨⟨hu.1.map (fieldRing f) (fun _ _ ↦ rfl),hu.2.map e (fun _ _ ↦ rfl)⟩,rfl⟩,
    fun v hv ↦ ⟨hv.1.map (fieldRing f).symm (fun _ _ ↦ rfl),hv.2.map e.symm (fun _ _ ↦ rfl)⟩⟩

def value (x : Form K n) (g : Point K n) : Coefficient.{u} := x g.1 g.2

/-- Vanishing of the constant term on each maximal radical.
On the compact additive quotient, zero belongs to the uniform
closed convex hull of the translates exactly when the mean is zero.
We use only equally weighted finite sums, allowing repetitions. -/
def Cuspidal (x : Form K n) : Prop :=
  ∀ s : Set (Ix.{u} n), s.Nonempty → sᶜ.Nonempty →
    ∀ (g : Point K n) (a : ℂ) (ε : ℝ), 0 < ε →
    ∃ (m : ℕ) (b : Fin (m+1) → Point K n), (∀ i, Radical s (b i)) ∧
      ∀ u : Point K n, Radical s u →
        ‖∑ i, a * (value x (b i * u * g)).down‖ < ε * (m + 1 : ℝ)

theorem Change.apply_value (c : Change K L n) (x : Form K n) (g : Point L n) :
    (value (c.pullback x) g).down =
      (c.factor g).val.down * (value x (c.onGroup g)).down := rfl

theorem Cuspidal.move {x : Form K n} (h : Cuspidal x) (c : Change K L n)
    (hc : c.transport) : Cuspidal (c.pullback x) := by
  intro s hs hc' g a ε hε
  obtain ⟨t,ht,ht',hf,hb⟩ := hc s hs hc'
  obtain ⟨m,b,hr,he⟩ := h t ht ht' (c.onGroup g) (a*(c.factor g).val.down) ε hε
  refine ⟨m,fun i ↦ c.onGroup.symm (b i),fun i ↦ hb _ (hr i),?_⟩
  intro u hu
  have ee : (∑ i, a * (value (c.pullback x) (c.onGroup.symm (b i) * u * g)).down) =
      ∑ i, a * (c.factor g).val.down * (value x (b i * c.onGroup u * c.onGroup g)).down := by
    apply Finset.sum_congr rfl
    intro i _
    rw [c.apply_value,map_mul,map_mul,(hf _ (hb _ (hr i))).2,(hf _ hu).2,one_mul,
      one_mul,map_mul,map_mul,c.onGroup.apply_symm_apply,←mul_assoc a]
  rw [ee]
  exact he (c.onGroup u) (hf _ hu).1

theorem line_cusp (x : Form K 1) : Cuspidal x := by
  rintro s ⟨i, hi⟩ ⟨j, hj⟩
  exact False.elim (hj (Subsingleton.elim i j ▸ hi))

def constants (K : Type u) [Field K] [NumberField K] : Piece K 1 :=
  Submodule.span Coefficient.{u} {(1 : Form K 1)}

theorem minimal_one : Minimal (constants K) where
  finite g x hx := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact hx
  compact d hd x hx := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact hx
  tangent r x hx := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨0, (constants K).zero_mem, fun d g ↦ ?_⟩
    exact hasDerivAt_const (0 : ℝ) (a * (1 : Coefficient.{u})).down
  nonzero := by
    intro e
    have h : (1 : Form K 1) ∈ constants K := Submodule.subset_span (Set.mem_singleton _)
    rw [e,Submodule.mem_bot] at h
    exact (one_ne_zero : (1 : Coefficient.{u}) ≠ 0) (congrFun (congrFun h 1) 1)
  simple W hW _ := by
    by_cases hw : W = ⊥
    · exact Or.inl hw
    obtain ⟨x,hx,hn⟩ := (Submodule.ne_bot_iff W).mp hw
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (hW hx)
    have ha : a ≠ 0 := by
      intro e
      rw [e,zero_smul] at hn
      exact hn rfl
    apply Or.inr
    apply le_antisymm hW
    apply Submodule.span_le.mpr
    rintro _ rfl
    simpa only [inv_smul_smul₀ ha] using W.smul_mem a⁻¹ hx
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits SinglePlace.Induction.IdeleOrder

def original (K : Type u) [Field K] [NumberField K] : K →+* realRing K where
  toFun b := ⟨fun s ↦ s b,fun _ ↦ rfl⟩
  map_one' := Subtype.ext (funext fun s ↦ map_one s)
  map_mul' x y := Subtype.ext (funext fun s ↦ map_mul s x y)
  map_zero' := Subtype.ext (funext fun s ↦ map_zero s)
  map_add' x y := Subtype.ext (funext fun s ↦ map_add s x y)

def rational (m : GL (Ix.{u} n) K) : Point K n :=
  (GeneralLinearGroup.map (original K) m,GeneralLinearGroup.map (adele K) m)

theorem atFinite_field [Algebra K L] (f : K ≃ₐ[ℚ] L)
    (hf : ∀ b, f b = algebraMap K L b) (x : K) :
    pullEquiv (placeMap f hf) (components f hf) (adele L (f x)) = adele K x := by
  apply determine
  intro v
  rw [show pullEquiv (placeMap f hf) (components f hf) (adele L (f x)) =
    pullRing (placeMap f hf) (components f hf) (adele L (f x)) from rfl]
  let w := placeMap f hf v
  let r := components f hf v w rfl
  rw [pull_value (components f hf) (adele L (f x)) (rfl : placeMap f hf v = w)]
  have e : ((fractions (v:=v) (w:=w) r).toRingHom.comp
      ((atPlace w).comp ((adele L).comp f.toRingEquiv.toRingHom))) =
      (atPlace v).comp (adele K) := by
    apply IsFractionRing.ringHom_ext (A:=𝓞 K)
    intro a
    change fractions (v:=v) (w:=w) r (atPlace w (adele L (f (algebraMap (𝓞 K) K a)))) =
      atPlace v (adele K (algebraMap (𝓞 K) K a))
    have hh : f (algebraMap (𝓞 K) K a) = algebraMap (𝓞 L) L (Split.basic K L a) := hf _
    rw [hh,diagonal_integral,diagonal_integral]
    have hr : r (PlaceRing.incl w.val (Split.basic K L a)) = PlaceRing.incl v.val a :=
      (completion_over_iso f hf ((placeMap_spec f hf).mp (rfl : placeMap f hf v = w))).choose_spec a
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=FractionRing (O w))
      (L:=FractionRing (O v)) r (PlaceRing.incl w.val (Split.basic K L a))).trans
        (congrArg (PlaceRing.into (O v)) hr)
  exact DFunLike.congr_fun e x

theorem rational_field [Algebra K L] (f : K ≃ₐ[ℚ] L)
    (hf : ∀ b, f b = algebraMap K L b) (m : GL (Ix.{u} n) L) :
    (Change.isomorphism f hf).onGroup (rational m) =
      rational (GeneralLinearGroup.map f.symm.toRingEquiv.toRingHom m) := by
  apply Prod.ext
  · rfl
  apply Units.ext
  apply Matrix.ext
  intro i j
  change pullEquiv (placeMap f hf) (components f hf) (adele L (m.val i j)) =
    adele K (f.symm (m.val i j))
  simpa only [f.apply_symm_apply] using atFinite_field f hf (f.symm (m.val i j))

theorem rational_transpose (m : GL (Ix.{u} n) K) :
    Change.transpose.onGroup (rational m) = rational (Hermitian.dual m) := by
  apply Prod.ext <;> apply Units.ext <;> apply Matrix.ext <;> intro i j <;> rfl

theorem determinant_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (m : GL (Ix.{u} n) R) : GeneralLinearGroup.det (GeneralLinearGroup.map f m) =
    Units.map f.toMonoidHom (GeneralLinearGroup.det m) := by
  apply Units.ext
  exact (f.map_det m.val).symm

theorem character_rational (χ : ClassChar K) (m : GL (Ix.{u} n) K) :
    (Change.character χ).factor (rational m) = 1 := by
  change Units.map complexLift.{u}.toMonoidHom
    (χ.inf (coordinates (GeneralLinearGroup.det (GeneralLinearGroup.map (original K) m))) *
      χ.fin (GeneralLinearGroup.det (GeneralLinearGroup.map (adele K) m))) = 1
  rw [determinant_map,determinant_map,mul_comm]
  have h : χ.fin (Units.map (adele K).toMonoidHom (GeneralLinearGroup.det m)) *
      χ.inf (coordinates (Units.map (original K).toMonoidHom (GeneralLinearGroup.det m))) = 1 :=
    χ.principal _
  rw [h,map_one]

def Left (x : Form K n) : Prop :=
  ∀ (m : GL (Ix.{u} n) K) (g : Point K n), value x (rational m * g) = value x g

def Change.respects (c : Change K L n) : Prop :=
  ∀ m : GL (Ix.{u} n) L, c.factor (rational m) = 1 ∧
    ∃ m' : GL (Ix.{u} n) K, c.onGroup (rational m) = rational m'

theorem Left.pull {x : Form K n} (h : Left x) (c : Change K L n) (hc : c.respects) :
    Left (c.pullback x) := by
  intro m g
  obtain ⟨e,m',he⟩ := hc m
  apply ULift.ext
  rw [c.apply_value,c.apply_value,map_mul,e,one_mul,map_mul,he,h]

structure Elementary (c : Change K L n) : Prop where
  rational : c.respects
  radical : c.transport

theorem elementary_dual : Elementary (Change.transpose (K:=K) (n:=n)) :=
  ⟨fun m ↦ ⟨rfl,_,rational_transpose m⟩,Change.transpose_transport⟩

theorem elementary_character (χ : ClassChar K) :
    Elementary (Change.character (n:=n) χ) :=
  ⟨fun m ↦ ⟨character_rational χ m,m,rfl⟩, Change.character_transport χ⟩

theorem elementary_field [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ b, f b = algebraMap K L b) :
    Elementary (Change.isomorphism (n:=n) f hf) :=
  ⟨fun m ↦ ⟨rfl,_,rational_field f hf m⟩,Change.isomorphism_transport f hf⟩

structure Discrete (V : Piece K n) : Prop extends Minimal V where
  left : ∀ x ∈ V, Left x
  cusp : ∀ x ∈ V, Cuspidal x

theorem Discrete.move {V : Piece K n} (h : Discrete V) {c : Change K L n}
    (e : Elementary c) : Discrete (c.image V) where
  toMinimal := h.toMinimal.move _
  left := by
    rintro _ ⟨x,hx,rfl⟩
    exact (h.left x hx).pull _ e.rational
  cusp := by
    rintro _ ⟨x,hx,rfl⟩
    exact (h.cusp x hx).move _ e.radical

theorem discrete_line : Discrete (constants K) where
  toMinimal := minimal_one
  left x hx := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact fun _ _ ↦ rfl
  cusp x _ := line_cusp x
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end
