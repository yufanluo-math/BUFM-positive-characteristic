import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Exact
import CupKernels
import CoreBatch00683
import BandContinuity
import CoreBatch00331
import BUFM.TateDual
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Galois.Basic
import CoreBatch00619


-- HomologicalShift
section







/-! # A natural dimension shift for the Ext used in local cohomology

We compute the left derived functors of the linear Yoneda functor in
the opposite category. The resolution used here is the one in mathlib.
-/
noncomputable section
namespace BUFM.SupportSequence
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical ZeroObject
universe u
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 4500

variable {R : Type u} [CommRing R]
abbrev Mod (R : Type u) [CommRing R] := ModuleCat.{u} R
local notation "M" => Mod R
variable {X X' Y Y' : Mod R}

abbrev dual (Y : M) : M ⥤ Mᵒᵖ :=
  ((linearYoneda R M).obj Y).rightOp

abbrev C (X Y : M) := ((dual Y).mapHomologicalComplex (ComplexShape.down ℕ)).obj (projectiveResolution X).complex
abbrev E (X Y : M) (n : ℕ) := unop ((C X Y).homology n)

def chain (a : X ⟶ X') (Y : M) : C X Y ⟶ C X' Y :=
  ((dual Y).mapHomologicalComplex (ComplexShape.down ℕ)).map (ProjectiveResolution.lift a (projectiveResolution X) (projectiveResolution X'))

def cochain (X : M) (b : Y ⟶ Y') : C X Y' ⟶ C X Y :=
  (NatTrans.mapHomologicalComplex (NatTrans.rightOp ((linearYoneda R M).map b)) (ComplexShape.down ℕ)).app (projectiveResolution X).complex

def pull (a : X ⟶ X') (Y : M) (n : ℕ) : E X' Y n ⟶ E X Y n :=
  (homologyMap (chain a Y) n).unop

def push (X : M) (b : Y ⟶ Y') (n : ℕ) : E X Y n ⟶ E X Y' n :=
  (homologyMap (cochain X b) n).unop

theorem right_exact {T : ShortComplex M} (hT : T.Exact) [Epi T.g] (Y : M) :
    (T.map (dual Y)).Exact ∧ Epi (dual Y |>.map T.g) := by
  constructor
  · rw [← ShortComplex.exact_unop_iff]
    rw [ShortComplex.moduleCat_exact_iff]
    change ∀ f : T.X₂ ⟶ Y, T.f ≫ f = 0 → ∃ g : T.X₃ ⟶ Y, T.g ≫ g = f
    exact fun f h ↦ hT.desc' f h
  · suffices Mono ((dual Y).map T.g).unop from @op_epi_of_mono _ _ _ _ ((dual Y).map T.g).unop this
    rw [ModuleCat.mono_iff_injective]
    change Function.Injective (fun f : T.X₃ ⟶ Y ↦ T.g ≫ f)
    exact fun _ _ h ↦ (cancel_epi T.g).mp h

theorem zeroth (X Y : M) :
    IsIso ((projectiveResolution X).fromLeftDerivedZero' (dual Y)) := by
  dsimp only [ProjectiveResolution.fromLeftDerivedZero']
  rw [ChainComplex.isIso_descOpcycles_iff]
  exact right_exact (projectiveResolution X).exact₀ Y

theorem vanish (X Y : M) [Injective Y] (n : ℕ) :
    IsZero ((C X Y).homology (n+1)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by apply ComplexShape.prev_eq'; rfl) (by simp),
    ← ShortComplex.exact_unop_iff, ShortComplex.moduleCat_exact_iff]
  let P := projectiveResolution X
  change ∀ f : P.complex.X (n+1) ⟶ Y, P.complex.d (n+2) (n+1) ≫ f = 0 →
    ∃ g : P.complex.X n ⟶ Y, P.complex.d (n+1) n ≫ g = f
  intro f hf
  exact ⟨(P.exact_succ n).descToInjective f hf, (P.exact_succ n).comp_descToInjective f hf⟩

def initialOp (X Y : M) : (C X Y).homology 0 ⟶ (dual Y).obj X :=
  (C X Y).homologyι 0 ≫ (projectiveResolution X).fromLeftDerivedZero' (dual Y)

theorem initialIso (X Y : M) : IsIso (initialOp X Y) := by
  haveI := zeroth X Y
  change IsIso ((ChainComplex.isoHomologyι₀ _).hom ≫
    (projectiveResolution X).fromLeftDerivedZero' (dual Y))
  infer_instance

theorem initial_left (a : X ⟶ X') (Y : M) :
    homologyMap (chain a Y) 0 ≫ initialOp X' Y = initialOp X Y ≫ (dual Y).map a := by
  unfold initialOp
  rw [homologyι_naturality_assoc, Category.assoc]
  exact congrArg (fun k ↦ (C X Y).homologyι 0 ≫ k)
    (ProjectiveResolution.fromLeftDerivedZero'_naturality a _ _
      (ProjectiveResolution.lift a _ _) (by simp) (dual Y))

abbrev changeY (b : Y ⟶ Y') : dual Y' ⟶ dual Y :=
  NatTrans.rightOp ((linearYoneda R M).map b)

theorem initial_right (X : M) (b : Y ⟶ Y') :
    homologyMap (cochain X b) 0 ≫ initialOp X Y = initialOp X Y' ≫ (changeY b).app X := by
  unfold initialOp
  rw [homologyι_naturality_assoc, Category.assoc]
  congr 1
  rw [← cancel_epi ((C X Y').pOpcycles 0), p_opcyclesMap_assoc,
    ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',
    ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc]
  exact ((changeY b).naturality _).symm

def elem (X Y : M) : ModuleCat.of R (X ⟶ Y) ⟶ E X Y 0 := (initialOp X Y).unop

theorem elem_bijective (X Y : M) : Function.Bijective (elem X Y) := by
  haveI := initialIso X Y
  haveI : IsIso (elem X Y) := by unfold elem; infer_instance
  exact ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
    (ModuleCat.epi_iff_surjective _).mp inferInstance⟩

theorem elem_left (a : X ⟶ X') (f : X' ⟶ Y) :
    pull a Y 0 (elem X' Y f) = elem X Y (a ≫ f) :=
  congrArg (fun k ↦ k f) (congrArg Quiver.Hom.unop (initial_left a Y))

theorem elem_right (b : Y ⟶ Y') (f : X ⟶ Y) :
    push X b 0 (elem X Y f) = elem X Y' (f ≫ b) :=
  congrArg (fun k ↦ k f) (congrArg Quiver.Hom.unop (initial_right X b))

variable {S T : ShortComplex (Mod R)}

def rows (X : M) (T : ShortComplex M) :
    ShortComplex (ChainComplex Mᵒᵖ ℕ) :=
  ShortComplex.mk (cochain X T.g) (cochain X T.f) (by
    apply HomologicalComplex.hom_ext
    intro i
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (z ≫ T.f) ≫ T.g = 0
    rw [Category.assoc, T.zero, comp_zero])

theorem rows_exact (X : M) (ht : T.ShortExact) : (rows X T).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  haveI := ht.mono_f
  haveI := ht.epi_g
  let A := (projectiveResolution X).complex.X i
  haveI : Projective A := by unfold A; infer_instance
  suffices H : (((rows X T).map (HomologicalComplex.eval Mᵒᵖ _ i)).unop).ShortExact from H.op
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    change ∀ z : A ⟶ T.X₂, z ≫ T.g = 0 → ∃ w : A ⟶ T.X₁, w ≫ T.f = z
    exact fun z h ↦ ht.exact.lift' z h
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective (fun z : A ⟶ T.X₁ ↦ z ≫ T.f)
    exact fun _ _ h ↦ (cancel_mono T.f).mp h
  · rw [ModuleCat.epi_iff_surjective]
    change Function.Surjective (fun z : A ⟶ T.X₂ ↦ z ≫ T.g)
    exact fun z ↦ ⟨_, Projective.factorThru_comp z T.g⟩

theorem interchange (a : X ⟶ X') (b : Y ⟶ Y') :
    chain a Y' ≫ cochain X' b = cochain X b ≫ chain a Y := by
  exact (NatTrans.mapHomologicalComplex (changeY b) _).naturality
    (ProjectiveResolution.lift a _ _)

def rowMap (a : X ⟶ X') (T : ShortComplex M) : rows X T ⟶ rows X' T where
  τ₁ := chain a T.X₃
  τ₂ := chain a T.X₂
  τ₃ := chain a T.X₁
  comm₁₂ := interchange a T.g
  comm₂₃ := interchange a T.f

def shift (X : M) (ht : T.ShortExact) (n : ℕ) :
    E X T.X₃ n ⟶ E X T.X₁ (n+1) :=
  ((rows_exact X ht).δ (n+1) n (by simp)).unop

theorem shift_left (a : X ⟶ X') (ht : T.ShortExact) (n : ℕ) (z : E X' T.X₃ n) :
    shift X ht n (pull a T.X₃ n z) = pull a T.X₁ (n+1) (shift X' ht n z) :=
  congrArg (fun k ↦ k z) (congrArg Quiver.Hom.unop
    (HomologicalComplex.HomologySequence.δ_naturality (rowMap a T)
      (rows_exact X ht) (rows_exact X' ht) _ _ (show (ComplexShape.down ℕ).Rel (n+1) n by simp)))

theorem shift_exact (X : M) (ht : T.ShortExact) (n : ℕ) :
    Function.Exact (push X T.g n) (shift X ht n) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((rows_exact X ht).homology_exact₁ (n+1) n (by simp)).unop

theorem elem_zero (X Y : M) [Injective Y] (n : ℕ) (x : E X Y (n+1)) :
    x = 0 :=
  congrArg (fun f : E X Y (n+1) ⟶ E X Y (n+1) ↦ f x)
    ((vanish X Y n).unop.eq_of_src (𝟙 _) 0)

theorem shift_surjective (X : M) (ht : T.ShortExact) [Injective T.X₂] (n : ℕ) :
    Function.Surjective (shift X ht n) := by
  have h : Function.Exact (shift X ht n) (push X T.f (n+1)) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((rows_exact X ht).homology_exact₃ (n+1) n (by simp)).unop
  exact fun z ↦ (h z).mp (elem_zero _ _ _ _)

theorem shift_injective (X : M) (ht : T.ShortExact) [Injective T.X₂] (n : ℕ) :
    Function.Injective (shift X ht (n+1)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,hy⟩ := (shift_exact X ht (n+1) x).mp hx
  rw [← hy,elem_zero X T.X₂ n y,map_zero]

theorem push_left (a : X ⟶ X') (b : Y ⟶ Y') (n : ℕ) (x : E X' Y n) :
    push X b n (pull a Y n x) = pull a Y' n (push X' b n x) := by
  have h : homologyMap (chain a Y') n ≫ homologyMap (cochain X' b) n =
      homologyMap (cochain X b) n ≫ homologyMap (chain a Y) n := by
    rw [← homologyMap_comp, ← homologyMap_comp, interchange]
  exact congrArg (fun k ↦ k x) (congrArg Quiver.Hom.unop h.symm)

/-- Ext in the version used by the powers-of-ideals diagram. -/
abbrev classicalExt (X Y : M) (n : ℕ) : M :=
  ((Ext R M n).obj (op X)).obj Y

def back (a : X ⟶ X') (Y : M) (n : ℕ) :
    classicalExt X' Y n ⟶ classicalExt X Y n :=
  ((Ext R M n).map a.op).app Y

def comparison (X Y : M) (n : ℕ) : E X Y n ≅ classicalExt X Y n :=
  ((projectiveResolution X).isoLeftDerivedObj (dual Y) n).unop

theorem comparison_left (a : X ⟶ X') (Y : M) (n : ℕ) (z : E X' Y n) :
    back a Y n ((comparison X' Y n).hom z) = (comparison X Y n).hom (pull a Y n z) :=
  congrArg (fun k ↦ k z) (congrArg Quiver.Hom.unop
    (ProjectiveResolution.isoLeftDerivedObj_hom_naturality a
      (projectiveResolution X) (projectiveResolution X')
      (ProjectiveResolution.lift a _ _) (by simp) (dual Y) n))

theorem comparison_inv (a : X ⟶ X') (Y : M) (n : ℕ) (z : classicalExt X' Y n) :
    (comparison X Y n).inv (back a Y n z) = pull a Y n ((comparison X' Y n).inv z) :=
  congrArg (fun k ↦ k z) (congrArg Quiver.Hom.unop
    (ProjectiveResolution.isoLeftDerivedObj_inv_naturality a
      (projectiveResolution X) (projectiveResolution X')
      (ProjectiveResolution.lift a _ _) (by simp) (dual Y) n))

end BUFM.SupportSequence
end

#print axioms BUFM.SupportSequence.shift_left
#print axioms BUFM.SupportSequence.shift_exact
#print axioms BUFM.SupportSequence.shift_surjective
#print axioms BUFM.SupportSequence.shift_injective
#print axioms BUFM.SupportSequence.comparison_left
#print axioms BUFM.SupportSequence.comparison_inv
#print axioms BUFM.SupportSequence.elem_bijective
#print axioms BUFM.SupportSequence.push_left


end


-- ShiftedKernels
section


/-! # Recovering the two adjoints from the two kernels -/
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

variable {p b : ℕ} [Fact p.Prime]
variable {G M U K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [Field K] {A : Action G M} {D : Action G (Mu K p b)}
    {Ω : Places G U} {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}

def shiftedTrace (r : HCThree D Ω →+ CompactSupport.Circle) :
    Lim.three D Ω →+ CompactSupport.Circle :=
  r.comp (Lim.identify _ _).toAddMonoidHom

def inTwo (r : HCThree D Ω →+ CompactSupport.Circle) (ha : IsLocallyConstant A)
    (hd : IsLocallyConstant D) :
    Lim.two A Ω →+ (Segment.HOne (dual A D) →+ CompactSupport.Circle) :=
  (transpose (dualCup (trace_of_map r) ha hd)).comp (Lim.identify _ _).toAddMonoidHom

def inThree (r : HCThree D Ω →+ CompactSupport.Circle) (A : Action G M) :
    Lim.three A Ω →+ (invariants (dual A D) →+ CompactSupport.Circle) :=
  (dualThree (trace_of_map r) A).comp (Lim.identify _ _).toAddMonoidHom

theorem inverse_sign {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {C : AddSubgroup (X × Y)} (x : Lim.changed C) :
    Lim.reverse _ (Lim.forward _ x) = x :=
  Subtype.ext (Lim.sign_sign x.val)

omit [Fact p.Prime] in
theorem apply_two (r : HCThree D Ω →+ CompactSupport.Circle) (ha : IsLocallyConstant A)
    (hd : IsLocallyConstant D) (x : Lim.changed (compactCycles A Ω))
    (y : cocycles (dual A D)) :
    inTwo r ha hd (Lim.clsTwo A Ω x) (qOne _ y) =
      shiftedTrace r (Lim.clsThree D Ω (first ha hd x y)) := by
  have e := Lim.compare_one ha hd (Lim.forward _ x) y
  rw [inverse_sign] at e
  change dualCup (trace_of_map r) ha hd (qOne _ y) (Lim.identify _ _ (cl _ _ x)) =
    r (Lim.identify _ _ (Lim.clsThree D Ω (first ha hd x y)))
  rw [Lim.identify_apply,first_class,e]
  exact dualCup_apply y _

omit [Fact p.Prime] [IsTopologicalGroup G] in
theorem apply_three (r : HCThree D Ω →+ CompactSupport.Circle)
    (x : Lim.changed (thirdCycles A Ω)) (y : invariants (dual A D)) :
    inThree r A (Lim.clsThree A Ω x) y =
      shiftedTrace r (Lim.clsThree D Ω (Lim.cupZero x y)) := by
  have e := Lim.compare_zero (Lim.forward _ x) y
  rw [inverse_sign] at e
  change dualThree (trace_of_map r) A (Lim.identify _ _ (cl _ _ x)) y =
    r (Lim.identify _ _ (Lim.clsThree D Ω (Lim.cupZero x y)))
  rw [Lim.identify_apply,e]
  exact three_on_cycles _ _

def tests (Ω : Places G U) (ha : IsLocallyConstant A) (hd : IsLocallyConstant D) : Prop :=
  Both (Lim.clsTwo A Ω) (qOne (dual A D))
    (fun x y ↦ Lim.clsThree D Ω (first ha hd x y)) ∧
  Both (Lim.clsThree A Ω) (id : invariants (dual A D) → _)
    (fun x y ↦ Lim.clsThree D Ω (Lim.cupZero x y))

omit [Fact p.Prime] [IsTopologicalGroup G] in
theorem bounded (x : Lim.three D Ω) : p^b • x = 0 := by
  apply (Lim.identify (thirdBounds D Ω) (thirdCycles D Ω)).injective
  rw [map_nsmul,map_zero]
  exact third_killed _

def ringTrace (r : HCThree D Ω →+ CompactSupport.Circle) : Lim.three D Ω →+ ZMod (p^b) :=
  (identify (bounded (D:=D) (Ω:=Ω))).symm (shiftedTrace r)

omit [Fact p.Prime] [IsTopologicalGroup G] in
theorem shift_injective {r : HCThree D Ω →+ CompactSupport.Circle}
    (hr : Function.Injective r) : Function.Injective (shiftedTrace r) :=
  hr.comp (Lim.identify (thirdBounds D Ω) (thirdCycles D Ω)).injective

end Detection
end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end

end


-- CompactAdjoints
section


/-! # Recovering the two adjoints from the two kernels -/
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

variable {p b : ℕ} [Fact p.Prime]
variable {G M U K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [Field K] {A : Action G M} {D : Action G (Mu K p b)}
    {Ω : Places G U} {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}



theorem direct {X Y Z α β : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Finite Y]
    (hy : ∀ y : Y, p^b • y = 0) (hz : ∀ z : Z, p^b • z = 0)
    (f : X →+ Y →+ CompactSupport.Circle) (w : Z →+ CompactSupport.Circle)
    (hw : Function.Injective w)
    (a : α → X) (c : β → Y) (v : α → β → Z)
    (ha : Function.Surjective a) (hc : Function.Surjective c)
    (e : ∀ x y, f (a x) (c y) = w (v x y)) (h : Both a c v) :
    Finite X ∧ ∃ t : X ≃+ (Y →+ ZMod (p^b)), ∀ x y, t (a x) (c y) = (identify hz).symm w (v x y) := by
  have he (x y) : f (a x) (c y) = 0 ↔ v x y = 0 := by
    rw [e,← map_zero w,hw.eq_iff]
  obtain ⟨hf,hg⟩ := perfect f ha hc he h
  refine ⟨hf,(AddEquiv.ofBijective f hg).trans (identify hy).symm,fun x y ↦ ?_⟩
  apply fraction_injective (p^b)
  exact (identify_value hy (f (a x)) (c y)).trans
    ((e x y).trans (identify_value hz w (v x y)).symm)

theorem adjoints [Finite (Segment.HOne (dual A D))] [Finite (invariants (dual A D))]
    {r : HCThree D Ω →+ CompactSupport.Circle} (hr : Function.Injective r)
    (h : tests Ω ha hd) :
    Finite (Lim.two A Ω) ∧ Nonempty (Adjoints Ω ha hd (ringTrace r)) := by
  obtain ⟨hf,t,ht⟩ := direct (X:=Lim.two A Ω) (Y:=Segment.HOne (dual A D))
    (Z:=Lim.three D Ω) (α:=↥(Lim.changed (compactCycles A Ω))) (β:=↥(cocycles (dual A D)))
    (killed_one (A:=A) (D:=D)) (bounded (D:=D) (Ω:=Ω)) (inTwo (A:=A) (D:=D) r ha hd)
    (shiftedTrace r) (shift_injective hr) (Lim.clsTwo A Ω) (qOne (dual A D))
    (fun x y ↦ Lim.clsThree D Ω (first ha hd x y)) (onto _ _) (onto _ _)
    (apply_two r ha hd) h.1
  obtain ⟨_,s,hs⟩ := direct (X:=Lim.three A Ω) (Y:=↥(invariants (dual A D)))
    (Z:=Lim.three D Ω) (α:=↥(Lim.changed (thirdCycles A Ω))) (β:=↥(invariants (dual A D)))
    (killed_zero (A:=A) (D:=D)) (bounded (D:=D) (Ω:=Ω)) (inThree r A)
    (shiftedTrace r) (shift_injective hr) (Lim.clsThree A Ω) id
    (fun x y ↦ Lim.clsThree D Ω (Lim.cupZero x y)) (onto _ _) Function.surjective_id
    (apply_three (A:=A) r) h.2
  exact ⟨hf,⟨⟨t,s,ht,hs⟩⟩⟩

end Detection
end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end

end


-- AnnulusImages
section



/-! # A finite closed cover of the exterior by annuli and the remaining part -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open LocalSystem Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] {p : Y → ℂ} {δ : C(↥disc,ℂ)} {n : ℕ}
variable {ε R : ℝ}
namespace Blocks
variable {g : I → C(Y,Y)} (A : Blocks E p g ε R)

def shell (i : I) (z : Band E R) : Y := (A.copy i).f z.val

def rest := (⋃ i, (A.copy i).f '' {z | size z < 2 * cutoff R})ᶜ

def sets : Option I → Set Y
  | some i => range (A.shell i)
  | none => A.rest

theorem rest_closed : IsClosed A.rest :=
  (isOpen_iUnion (fun i ↦ (A.copy i).opened _ (isOpen_lt size_cont continuous_const)
    (fun _ hz ↦ Wide.fits_twice (le_of_lt hz)))).isClosed_compl

theorem joint {i j : I} {z t : Band E R} (e : A.shell i z = A.shell j t) :
    i = j ∧ z = t := by
  have h := A.unique i j z.val t.val (Wide.fits_twice z.prop.2.2) (Wide.fits_twice t.prop.2.2) e
  exact ⟨h.1,Subtype.ext h.2⟩

theorem seam {i : I} {z : Band E R} (h : A.shell i z ∈ A.rest) :
    size z.val = 2 * cutoff R := by
  exact z.prop.2.2.eq_or_lt.resolve_right (fun u ↦ h (mem_iUnion.mpr ⟨i,_,u,rfl⟩))

def image (i : I) (t : ↥disc) (z : Band E R) : Y := (A.copy i).f (z.step t)

theorem image_continuous (i : I) : Continuous (fun x : ↥disc × Band E R ↦ A.image i x.1 x.2) :=
  (A.copy i).continuous.comp_continuous (Band.step_cont A.chart.radius) (fun x ↦
    Wide.fits_twice ((x.2.step_over A.chart.radius x.1).1.le.trans x.2.prop.2.2))

theorem image_fixed (i : I) (t : ↥disc) (z : Band E R) (h : z.stop t = circlePoint 0) :
    A.image i t z = A.shell i z := by rw [image,z.step_fixed A.chart.radius t h];rfl

variable [FiniteDimensional ℝ E] [T2Space Y]

theorem embedding (i : I) : IsClosedEmbedding (A.shell i) := by
  letI : CompactSpace (Band E R) := band_compact
  have he : Continuous (A.shell i) :=
    (A.copy i).continuous.comp_continuous continuous_subtype_val
      (fun z ↦ Wide.fits_twice z.prop.2.2)
  exact he.isClosedEmbedding (fun _ _ h ↦ (A.joint h).2)

theorem closed (i : Option I) : IsClosed (A.sets i) := by
  cases i with
  | none => exact A.rest_closed
  | some i => exact (A.embedding i).isClosed_range

theorem covers (x : A.chart.ball.exterior g) : ∃ i, x.val ∈ A.sets i := by
  by_cases h : x.val ∈ A.rest
  · exact ⟨none,h⟩
  obtain ⟨i,u,hu,e⟩ := mem_iUnion.mp (not_not.mp h)
  have h₀ := ((A.copy i).reference (Wide.fits_twice (le_of_lt hu))).mp
    ((congrArg p e).trans x.prop.1)
  have h₁ : cutoff R ≤ size u := le_of_not_gt fun ht ↦
    A.remains x (mem_iUnion.mpr ⟨i,_,ht,e⟩)
  exact ⟨some i,⟨u,h₀,h₁,le_of_lt hu⟩,e⟩

end Blocks
end BUFM.Singular
end

end


-- AnnulusGluing
section


/-! # The preliminary motion on the exterior -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open LocalSystem Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] {p : Y → ℂ} {δ : C(↥disc,ℂ)} {n : ℕ}
variable {ε R : ℝ}
namespace Blocks
variable {g : I → C(Y,Y)} (A : Blocks E p g ε R)

def approach (t : ↥disc) (y : Y) : Y :=
  if h : ∃ q : I × Band E R, A.shell q.1 q.2 = y then
    A.image h.choose.1 t h.choose.2
  else y

theorem approach_eq (i : I) (t : ↥disc) (z : Band E R) :
    A.approach t (A.shell i z) = A.image i t z := by
  have h : ∃ q : I × Band E R, A.shell q.1 q.2 = A.shell i z := ⟨(i,z),rfl⟩
  have e := A.joint h.choose_spec
  rw [approach,dif_pos h,e.1,e.2]

theorem approach_rest (t : ↥disc) {y : Y} (h : y ∈ A.rest) : A.approach t y = y := by
  by_cases e : ∃ q : I × Band E R, A.shell q.1 q.2 = y
  · obtain ⟨⟨i,z⟩,rfl⟩ := e
    rw [A.approach_eq,A.image_fixed i t z (z.stop_outer t (A.seam h))]
  exact dif_neg e

theorem approach_initial (y : Y) : A.approach (circlePoint 0) y = y := by
  by_cases e : ∃ q : I × Band E R, A.shell q.1 q.2 = y
  · obtain ⟨⟨i,z⟩,rfl⟩ := e
    rw [A.approach_eq,A.image_fixed i _ z z.stop_base]
  exact dif_neg e

theorem approach_face (i : I) (t : ↥disc) (z : Fibre E R) (hz : ‖z.val.2‖ = R) :
    A.approach t ((A.copy i).f z.val) = (A.copy i).f (faceAt A.chart.radius t z hz).val := by
  have h : size z.val = cutoff R := by rw [size_one (unit_quad z),hz]
  let u : Band E R := ⟨z.val,unit_quad z,h.ge,by linarith [cutoff_pos R]⟩
  rw [show (A.copy i).f z.val = A.shell i u from rfl,A.approach_eq,image,u.step_face A.chart.radius t z hz rfl]

variable [FiniteDimensional ℝ E] [T2Space Y]

theorem approach_continuous [Finite I] :
    Continuous (fun q : ↥disc × A.chart.ball.exterior g ↦ A.approach q.1 q.2.val) := by
  let X := ↥(A.chart.ball.exterior g)
  let S : Option I → Set (↥disc × X) := fun i ↦ (fun q ↦ q.2.val) ⁻¹' A.sets i
  have e : (⋃ i, S i) = univ :=
    eq_univ_of_forall (fun q ↦ mem_iUnion.mpr (A.covers q.2))
  letI := Fintype.ofFinite I
  apply (locallyFinite_of_finite S).continuous e
    (fun i ↦ (A.closed i).preimage continuous_snd.subtype_val)
  intro i
  rw [continuousOn_iff_continuous_restrict]
  cases i with
  | none =>
    have h : Continuous (fun q : S none ↦ q.val.2.val) := continuous_subtype_val.snd.subtype_val
    exact h.congr (fun q ↦ (A.approach_rest _ q.prop).symm)
  | some i =>
    let b := (A.embedding i).isEmbedding.toHomeomorph
    let f : S (some i) → range (A.shell i) := fun q ↦ ⟨q.val.2.val,q.prop⟩
    have hf : Continuous f := continuous_subtype_val.snd.subtype_val.subtype_mk _
    have hb := b.symm.continuous.comp hf
    refine ((A.image_continuous i).comp (continuous_subtype_val.fst.prodMk hb)).congr (fun q ↦ ?_)
    have he : A.shell i (b.symm (f q)) = q.val.2.val := congrArg Subtype.val (b.apply_symm_apply (f q))
    change A.image i q.val.1 (b.symm (f q)) = A.approach q.val.1 q.val.2.val
    rw [← A.approach_eq,he]

end Blocks
end BUFM.Singular
end

end


-- AnnulusRange
section


/-! # Control of the image and its parameter after gluing -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open LocalSystem Pair Pair.Rotation
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] {p : Y → ℂ} {δ : C(↥disc,ℂ)} {n : ℕ}
variable {ε R : ℝ}
namespace Blocks
variable {g : I → C(Y,Y)} (A : Blocks E p g ε R)

theorem image_over (i : I) (t : ↥disc) (z : Band E R) :
    p (A.image i t z) = diskAtOne ε (z.stop t) := by
  obtain ⟨hs,hq⟩ := z.step_over A.chart.radius t
  rw [image,(A.copy i).over _ (Wide.fits_twice (hs.le.trans z.prop.2.2)),hq]
  rfl

theorem image_out (i : I) (t : ↥disc) (z : Band E R) : A.image i t z ∉ A.holes := by
  obtain ⟨hs,_⟩ := z.step_over A.chart.radius t
  exact A.away i (Wide.fits_twice (hs.le.trans z.prop.2.2)) (z.prop.2.1.trans hs.ge)

theorem face_over (i : I) (t : ↥disc) (z : Fibre E R) (hz : ‖z.val.2‖ = R) :
    p (A.approach t ((A.copy i).f z.val)) = diskAtOne ε t := by
  have h : size z.val = cutoff R := by rw [size_one (unit_quad z),hz]
  let u : Band E R := ⟨z.val,unit_quad z,h.ge,by linarith [cutoff_pos R]⟩
  rw [show (A.copy i).f z.val = A.shell i u from rfl,A.approach_eq,A.image_over,u.stop_inner t h]

variable [FiniteDimensional ℝ E] [T2Space Y]

theorem approach_out (t : ↥disc) (x : A.chart.ball.exterior g) :
    A.approach t x.val ∉ A.holes ∧ ‖p (A.approach t x.val) - 1‖ ≤ ε := by
  obtain ⟨i,hi⟩ := A.covers x
  cases i with
  | none =>
    rw [A.approach_rest t hi,show p x.val = diskAtOne ε (circlePoint 0) from x.prop.1]
    exact ⟨A.remains x,small_on_disk A.chart.base _⟩
  | some i =>
    obtain ⟨z,e⟩ := (show x.val ∈ range (A.shell i) from hi)
    rw [← e,A.approach_eq,A.image_over]
    exact ⟨A.image_out i t z,small_on_disk A.chart.base _⟩

end Blocks
end BUFM.Singular
end

end


-- DualCheckTwist
section




/-! # The twisted coefficient dual and the cochains for finite duality

The evaluation isomorphism uses the existence of a basis of the twist
only in its proof. No basis of the coefficient module is required.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped TensorProduct
namespace BUFM.CompactSupport.Twist
open BUFM.Primes BUFM.Primes.NormSymbol
universe u
section Algebra
variable {R M T : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup T] [Module R M] [Module R T]

def ev : Module.Dual R M ⊗[R] T →ₗ[R] (M →ₗ[R] T) :=
  TensorProduct.lift LinearMap.smulRightₗ

theorem ev_tmul (f : Module.Dual R M) (t : T) (x : M) :
    ev (f ⊗ₜ[R] t) x = f x • t := rfl

theorem bijective (e : R ≃ₗ[R] T) :
    Function.Bijective (ev (M := M) (R := R) (T := T)) := by
  let inv : (M →ₗ[R] T) →ₗ[R] (Module.Dual R M ⊗[R] T) :=
    { toFun f := (e.symm.toLinearMap.comp f) ⊗ₜ[R] e 1
      map_add' := by intro f g; rw [LinearMap.comp_add, TensorProduct.add_tmul]
      map_smul' := by intro c f; rw [LinearMap.comp_smul, TensorProduct.smul_tmul']; rfl }
  have left : Function.LeftInverse inv ev := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul f t =>
      have h : e.symm.toLinearMap.comp (ev (f ⊗ₜ[R] t)) = (e.symm t) • f := by
        ext x
        change e.symm (f x • t) = e.symm t * f x
        rw [map_smul, smul_eq_mul, mul_comm]
      change (e.symm.toLinearMap.comp _) ⊗ₜ[R] e 1 = _
      rw [h, TensorProduct.smul_tmul, ←e.map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  have right : Function.RightInverse inv ev := by
    intro f
    ext x
    change e.symm (f x) • e 1 = _
    rw [←e.map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  exact ⟨left.injective, right.surjective⟩

end Algebra
variable {G M K : Type u} [Group G] [AddCommGroup M] [Field K] [CharZero K]
    {p b : ℕ} [Fact p.Prime] [Module (ZMod (p^b)) M]

theorem twist_bijective :
    Function.Bijective (ev (M := M) (R := ZMod (p^b)) (T := Mu K p b)) := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p^b)
  exact bijective (LinearEquiv.ofBijective
    (AddMonoidHom.toZModLinearMapEquiv (p^b) (identify hζ).toAddMonoidHom)
    (identify hζ).bijective)

def canonical :
    Module.Dual (ZMod (p^b)) M ⊗[ZMod (p^b)] Mu K p b ≃+ (M →+ Mu K p b) :=
  (LinearEquiv.ofBijective ev twist_bijective).toAddEquiv.trans
    (AddMonoidHom.toZModLinearMapEquiv (p^b)).symm

theorem canonical_tmul (f : Module.Dual (ZMod (p^b)) M) (t : Mu K p b) (x : M) :
    canonical (f ⊗ₜ[ZMod (p^b)] t) x = f x • t := rfl

variable (A : Action G M) (D : Action G (Mu K p b))

def contragredient (g : G) :
    Module.Dual (ZMod (p^b)) M →ₗ[ZMod (p^b)] Module.Dual (ZMod (p^b)) M where
  toFun f := f.comp (AddMonoidHom.toZModLinearMapEquiv (p^b) (A g⁻¹))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def diagonal (g : G) :=
  TensorProduct.map (contragredient (p := p) (b := b) A g)
    (AddMonoidHom.toZModLinearMapEquiv (p^b) (D g))

theorem equivariant (g : G) (z : Module.Dual (ZMod (p^b)) M ⊗[ZMod (p^b)] Mu K p b) :
    canonical (diagonal A D g z) = dual A D g (canonical z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul f t =>
    unfold diagonal
    rw [TensorProduct.map_tmul]
    apply AddMonoidHom.ext
    intro x
    rw [dual_apply, canonical_tmul, canonical_tmul]
    exact (ZMod.map_smul (D g) (f (A g⁻¹ x)) t).symm

#print axioms canonical_tmul
#print axioms equivariant
end BUFM.CompactSupport.Twist


end
end


-- EquivariantPolynomials
section



/-! # Interpolation by coordinate polynomials on a finite Galois set -/
noncomputable section
namespace BUFM.FiniteInterpolation
open MvPolynomial
open scoped Classical
universe u v w t
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {σ : Type u} {E : Type v} [Field E] {I : Type w} [Fintype I]

/-- The separating coordinate depends only on the set of disagreements.
This convention makes the interpolation equivariant. -/
def factorAt (x y : σ → E) (D : Set σ) : MvPolynomial σ E :=
  if h : D.Nonempty then
    let i := Classical.choose h
    (X i - C (y i)) * C ((x i - y i)⁻¹)
  else 1

def factor (x y : σ → E) : MvPolynomial σ E :=
  factorAt x y {i | x i ≠ y i}

theorem left (x y : σ → E) : eval x (factor x y) = 1 := by
  unfold factor factorAt
  split
  · rename_i h
    have he : x (Classical.choose h) ≠ y (Classical.choose h) := Classical.choose_spec h
    simp [mul_inv_cancel₀ (sub_ne_zero.mpr he)]
  · exact map_one _

theorem right {x y : σ → E} (h : x ≠ y) : eval y (factor x y) = 0 := by
  have he : {i | x i ≠ y i}.Nonempty := Function.ne_iff.mp h
  simp [factor,factorAt,he]

theorem functorial (g : E →+* E) (x y : σ → E) :
    MvPolynomial.map g (factor x y) = factor (g ∘ x) (g ∘ y) := by
  have he : {i | (g ∘ x) i ≠ (g ∘ y) i} = {i | x i ≠ y i} := by
    ext i
    simp [g.injective.eq_iff]
  unfold factor
  rw [he]
  unfold factorAt
  split <;> simp

def interpolate (x : I → σ → E) (f : I → E) : MvPolynomial σ E :=
  ∑ i, C (f i) * ∏ j, factor (x i) (x j)

theorem interpolate_at {x : I → σ → E} (hx : Function.Injective x) (f : I → E) (i : I) :
    eval (x i) (interpolate x f) = f i := by
  rw [interpolate,map_sum,Finset.sum_eq_single i]
  · simp [left]
  · intro j _ hj
    rw [map_mul,map_prod,Finset.prod_eq_zero (Finset.mem_univ i) (right (hx.ne hj)),mul_zero]
  · simp

theorem invariant {x : I → σ → E} {f : I → E} (g : E →+* E) (e : Equiv.Perm I)
    (hx : ∀ i, g ∘ x i = x (e i)) (hf : ∀ i, g (f i) = f (e i)) :
    MvPolynomial.map g (interpolate x f) = interpolate x f := by
  rw [interpolate,map_sum]
  refine Finset.sum_equiv e (by simp) fun i _ ↦ ?_
  rw [map_mul,map_C,hf,map_prod]
  congr 1
  exact Finset.prod_equiv e (by simp) (fun j _ ↦ by rw [functorial,hx,hx])

end BUFM.FiniteInterpolation
end

end


-- PolynomialDescent
section


/-! # Descent of regular functions on finite geometric fibres -/
noncomputable section
namespace BUFM.FiniteInterpolation
open MvPolynomial
open scoped Classical
universe u v w t
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {σ : Type u} {E : Type v} [Field E] {I : Type w} [Fintype I]

variable {K : Type t} [Field K] [Algebra K E] [IsGalois K E]

theorem descent (P : MvPolynomial σ E)
    (h : ∀ g : E ≃ₐ[K] E, MvPolynomial.map g.toRingEquiv.toRingHom P = P) :
    ∃ Q : MvPolynomial σ K, MvPolynomial.map (algebraMap K E) Q = P := by
  have c (d : σ →₀ ℕ) : ∃ a, algebraMap K E a = coeff d P := by
    have hc : coeff d P ∈ (⊥ : IntermediateField K E) := by
      rw [← InfiniteGalois.fixedField_bot,IntermediateField.mem_fixedField_iff]
      intro g _
      change g.toRingEquiv.toRingHom (coeff d P) = _
      rw [← coeff_map,h]
    exact IntermediateField.mem_bot.mp hc
  choose f hf using c
  refine ⟨∑ d ∈ P.support, monomial d (f d),?_⟩
  rw [map_sum]
  exact Eq.trans (Finset.sum_congr rfl (fun d _ ↦ by rw [map_monomial,hf])) P.as_sum.symm

theorem permutation {x : I → σ → E} {f : I → E} (hx : Function.Injective x)
    (g : E →+* E) (h : ∀ i, ∃ j, (∀ u, g (x i u) = x j u) ∧ g (f i) = f j) :
    MvPolynomial.map g (interpolate x f) = interpolate x f := by
  choose e he hf using h
  have hi : Function.Injective e := by
    intro i j hij
    apply hx
    funext u
    apply g.injective
    rw [he,he,hij]
  let s : Equiv.Perm I :=
    Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨hi,rfl⟩)
  exact invariant g s (fun i ↦ funext (he i)) hf

theorem equivariant {x : I → σ → E} {f : I → E} (hx : Function.Injective x)
    (h : ∀ (g : E ≃ₐ[K] E) i, ∃ j, (∀ u, g (x i u) = x j u) ∧ g (f i) = f j) :
    ∃ Q : MvPolynomial σ K, ∀ i, eval₂Hom (algebraMap K E) (x i) Q = f i := by
  obtain ⟨Q,hQ⟩ := descent (K:=K) (interpolate x f)
    (fun g ↦ permutation hx g.toRingEquiv.toRingHom (h g))
  refine ⟨Q, fun i ↦ ?_⟩
  change eval₂ (algebraMap K E) (x i) Q = _
  rw [← eval_map,hQ,interpolate_at hx]


section Substitution
variable {D : Type w} [CommRing D]

def parameters (j : K →+* D) (P : MvPolynomial (D ⊕ σ) K) : MvPolynomial σ D :=
  eval₂Hom (C.comp j) (Sum.elim C X) P

omit [IsGalois K E] in
theorem substitute (j : K →+* D) (P : MvPolynomial (D ⊕ σ) K)
    (φ : D →+* E) (x : σ → E) (hj : ∀ k, φ (j k) = algebraMap K E k) :
    eval₂Hom φ x (parameters j P) = eval₂Hom (algebraMap K E) (Sum.elim φ x) P := by
  rw [parameters,map_eval₂Hom]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro k
    simp only [eval₂Hom_C,RingHom.comp_apply,hj]
  · intro a
    cases a <;> simp
end Substitution

end BUFM.FiniteInterpolation
end

end


-- SeparatedMonomials
section


/-! # Expanding a regular function on two fibres and a group of roots of unity -/
noncomputable section
namespace BUFM.FiniteInterpolation
open MvPolynomial
open scoped Classical
universe u v w t
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 340000
variable {K : Type u} [Field K] {E : Type v} [Field E] [Algebra K E]
    {D : Type w} [CommRing D]

def inputs (φ ψ : D →+* E) (z : E) : D ⊕ D ⊕ Unit → E :=
  Sum.elim φ (Sum.elim ψ (fun _ ↦ z))

theorem expansion (j : K →+* D) (P : MvPolynomial (D ⊕ D ⊕ Unit) K) :
    ∃ (n : ℕ) (x y : Fin n → D) (d : Fin n → ℕ),
    ∀ (φ ψ : D →+* E) (z : E), (∀ k, φ (j k) = algebraMap K E k) →
      (∑ i, φ (x i) * ψ (y i) * z ^ (d i)) =
        eval₂Hom (algebraMap K E) (inputs φ ψ z) P := by
  induction P using MvPolynomial.induction_on with
  | C k =>
    refine ⟨1,fun _ ↦ j k,fun _ ↦ 1,fun _ ↦ 0,fun φ ψ z h ↦ ?_⟩
    simp [h]
  | add P Q hP hQ =>
    obtain ⟨n,x,y,d,hx⟩ := hP
    obtain ⟨m,u,v,e,hy⟩ := hQ
    refine ⟨n+m,Fin.append x u,Fin.append y v,Fin.append d e,fun φ ψ z h ↦ ?_⟩
    rw [Fin.sum_univ_add,map_add,←hx φ ψ z h,←hy φ ψ z h]
    simp only [Fin.append_left,Fin.append_right]
  | mul_X P i hP =>
    obtain ⟨n,x,y,d,hx⟩ := hP
    rcases i with a | a | a
    · refine ⟨n,fun i ↦ x i * a,y,d, fun φ ψ z h ↦ ?_⟩
      rw [map_mul,eval₂Hom_X',← hx φ ψ z h,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      change φ (x i * a) * ψ _ * _ = _ * φ a
      rw [map_mul]
      ac_rfl
    · refine ⟨n,x,fun i ↦ y i * a,d, fun φ ψ z h ↦ ?_⟩
      rw [map_mul,eval₂Hom_X',← hx φ ψ z h,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      change φ (x i) * ψ (y i * a) * z ^ (d i) = φ (x i) * ψ (y i) * z ^ (d i) * ψ a
      rw [map_mul,←mul_assoc,mul_right_comm]
    · refine ⟨n,x,y,fun i ↦ d i+1, fun φ ψ z h ↦ ?_⟩
      rw [map_mul,eval₂Hom_X',← hx φ ψ z h,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ ↦ by rw [pow_succ,←mul_assoc];rfl)

end BUFM.FiniteInterpolation
end

end


-- RatioCoefficients
section



/-! # Coefficients in the intersection of two subfields -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open Polynomial
variable {A : Type u} {Y : Type v} [Field A] [IsAlgClosed A] [Field Y]
  {F : Type t} [Field F] (j : F →+* Y) (σ : A →+* Y)

theorem factor_lifts {q : A[X]} (hq : q ≠ 0) {m : Y[X]} (hm : m.Monic)
    (hd : m ∣ q.map σ) : m ∈ lifts σ := by
  letI := σ.toAlgebra
  have hn : q.map σ ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).mpr hq
  have hs : (q.map σ).Splits (RingHom.id Y) :=
    (splits_id_iff_splits _).mpr (IsAlgClosed.splits_domain q)
  apply mem_lift_of_splits_of_roots_mem_range A (splits_of_splits_of_dvd _ hn hs hd) hm
  intro a ha
  have h := Multiset.mem_of_le (roots.le_of_dvd hn hd) ha
  rw [roots_map _ (IsAlgClosed.splits_codomain _)] at h
  obtain ⟨b,_,hb⟩ := Multiset.mem_map.mp h
  exact ⟨b,hb⟩

theorem fixed_factor (g : Y →+* Y)
    (hf : ∀ a : A, ∀ b : F, σ a = j b → g (σ a) = σ a)
    {q : A[X]} (hq : q ≠ 0) {m : F[X]} (hm : m.Monic)
    (hd : m.map j ∣ q.map σ) : (m.map j).map g = m.map j := by
  have h := (lifts_iff_coeff_lifts _).mp (factor_lifts σ hq (hm.map j) hd)
  ext n
  rw [coeff_map]
  obtain ⟨a,ha⟩ := h n
  exact (congrArg g ha.symm).trans ((hf a (m.coeff n) (ha.trans (coeff_map _ _))).trans ha)

end BUFM.FixedField
end

end


-- RatioRoots
section


/-! # Root invariance over the larger field -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open Polynomial
variable {A : Type u} {Y : Type v} [Field A] [IsAlgClosed A] [Field Y]
  {F : Type t} [Field F] (j : F →+* Y) (σ : A →+* Y)

theorem root_move (g : Y →+* Y)
    (hf : ∀ a : A, ∀ b : F, σ a = j b → g (σ a) = σ a)
    {x : Y} (q : A[X]) (q' : F[X]) (hq : q'.Monic)
    (he : q'.map j = q.map σ) (hz : (q'.map j).eval x = 0)
    {f : F[X]} (hr : (f.map j).eval x = 0) :
    (f.map j).eval (g x) = 0 := by
  letI := j.toAlgebra
  have hq' : aeval x q' = 0 := by rw [aeval_def,eval₂_eq_eval_map];exact hz
  have hq₀ : q ≠ 0 := by
    intro h
    apply (hq.map j).ne_zero
    rw [he,h,Polynomial.map_zero]
  let m := minpoly F x
  have hm : m.Monic := minpoly.monic (show IsIntegral F x from ⟨q',hq,hq'⟩)
  have hh := fixed_factor j σ g hf hq₀ hm
    (he ▸ (Polynomial.map_dvd j (minpoly.dvd F x hq')))
  have ha : (m.map j).eval x = 0 := by
    rw [eval_map]
    exact minpoly.aeval F x
  have ha' : (m.map j).eval (g x) = 0 := by
    rw [← hh,eval_map,eval₂_hom,ha,map_zero]
  have hfx : aeval x f = 0 := by rw [aeval_def,eval₂_eq_eval_map];exact hr
  obtain ⟨r,h⟩ : m.map j ∣ f.map j := Polynomial.map_dvd j (minpoly.dvd F x hfx)
  rw [h,eval_mul,ha',zero_mul]

end BUFM.FixedField
end

end


-- RatioRelations
section



/-! # All polynomial relations from a single test on fractions -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open Polynomial
variable {A : Type u} {Y : Type v} [Field A] [IsAlgClosed A] [Field Y]
  {F : Type t} [Field F] (j : F →+* Y) (σ : A →+* Y)

open scoped nonZeroDivisors
universe w
theorem move_relations {K : Type w} [Field K] [Algebra K A] [Algebra.IsAlgebraic K A]
    {R : Type t} [CommRing R] (ι : R →+* Y) (hin : Function.Injective ι)
    (i : K →+* R) (hc : ∀ a, ι (i a) = σ (algebraMap K A a))
    (g : Y →+* Y)
    (hf : ∀ a : A, ∀ b c : R, ι c ≠ 0 → σ a * ι c = ι b → g (σ a) = σ a)
    (z : A) (f : R[X]) (he : (f.map ι).eval (σ z) = 0) :
    (f.map ι).eval (g (σ z)) = 0 := by
  letI : IsDomain R := Function.Injective.isDomain ι hin
  let F := FractionRing R
  let j : F →+* Y := IsFractionRing.lift hin
  let β := algebraMap R F
  have hj (x : R) : j (β x) = ι x := IsFractionRing.lift_algebraMap hin _
  have hs : ∀ a : A, ∀ b : F, σ a = j b → g (σ a) = σ a := by
    intro a b e
    obtain ⟨b,c,hc,rfl⟩ := IsFractionRing.div_surjective (A:=R) b
    have hn : ι c ≠ 0 := (map_ne_zero_iff ι hin).mpr (nonZeroDivisors.ne_zero hc)
    rw [map_div₀,show j (algebraMap R F b) = ι b from hj b,
      show j (algebraMap R F c) = ι c from hj c,eq_div_iff hn] at e
    exact hf a b c hn e
  let P := minpoly K z
  let q := P.map (algebraMap K A)
  let q' := P.map (β.comp i)
  have hq : q'.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral z)).map _
  have hh : q'.map j = q.map σ := by
    unfold q' q
    rw [map_map,map_map]
    exact congrArg (fun h ↦ P.map h) (RingHom.ext fun a ↦ (hj _).trans (hc a))
  have hqz : (q'.map j).eval (σ z) = 0 := by
    rw [hh,eval_map,eval₂_hom,show q.eval z = 0 by
      unfold q;rw [eval_map];exact minpoly.aeval K z,map_zero]
  have heq : (f.map β).map j = f.map ι := by
    rw [map_map,show j.comp β = ι from RingHom.ext hj]
  rw [← heq] at he ⊢
  exact root_move j σ g hs q q' hq hh hqz he

end BUFM.FixedField
end

end


-- ShortTensor
section




/-! # Bounded degree representatives in the tensor product -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


open scoped TensorProduct
open Polynomial Algebra.TensorProduct
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {M : Type t} [Field M] [Algebra k M]

theorem polynomial_tensor (t : M)
    (short : ∀ a : M, ∃ f : k[X], f.degree < n ∧ f.eval₂ (algebraMap k M) t = a)
    (x : R ⊗[k] M) :
    ∃ f : R[X], f.degree < n ∧ f.eval₂ includeLeftRingHom (1 ⊗ₜ[k] t) = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0,by rw [degree_zero]; exact WithBot.bot_lt_coe _,eval₂_zero _ _⟩
  | add x y hx hy =>
    obtain ⟨f,hf,rfl⟩ := hx
    obtain ⟨g,hg,rfl⟩ := hy
    exact ⟨f+g,(degree_add_le _ _).trans_lt (max_lt hf hg),eval₂_add _ _⟩
  | tmul b a =>
    obtain ⟨f,hf,rfl⟩ := short a
    refine ⟨C b * f.map (algebraMap k R),?_,?_⟩
    · apply lt_of_le_of_lt (degree_mul_le _ _)
      exact (add_le_add degree_C_le degree_map_le).trans_lt (by rwa [zero_add])
    · rw [eval₂_mul,eval₂_C,eval₂_map,includeLeftRingHom_comp_algebraMap]
      let i : M →ₐ[k] R ⊗[k] M := includeRight
      have he := hom_eval₂ f (algebraMap k M) i.toRingHom t
      change (b ⊗ₜ[k] (1:M)) * f.eval₂ (i.toRingHom.comp (algebraMap k M))
        (i.toRingHom t) = _
      rw [← he]
      change (b ⊗ₜ[k] (1:M)) * ((1:R) ⊗ₜ[k] _) = _
      rw [tmul_mul_tmul,mul_one,one_mul]

end BUFM.FixedField
end

end


-- OrbitGenerator
section



/-! # A generator and its finite orbit in any overfield -/
noncomputable section
namespace BUFM.FixedField
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 410000
universe u v t
variable {p n d j : ℕ} [hp : Fact p.Prime]


variable {K : Type u} [Field K] [CharZero K] {A : Type v} [Field A] [Algebra K A]
  (L : IntermediateField K A) [FiniteDimensional K L]

theorem stabilizer_generator :
    ∃ z : L, ∀ g : A ≃ₐ[K] A, g z.val = z.val → g ∈ L.fixingSubgroup := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element K L
  have h : Algebra.adjoin K ({a} : Set L) = ⊤ := by
    rw [← IntermediateField.adjoin_algebraic_toSubalgebra
      (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z),ha]
    rfl
  refine ⟨a,?_⟩
  intro g hg
  have he : g.toAlgHom.comp L.val = L.val := by
    apply AlgHom.ext_of_adjoin_eq_top h
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact hg
  exact fun x ↦ DFunLike.congr_fun he x

omit [CharZero K] in
theorem finite_orbit {Y : Type t} {I : Type*} (σ : A → Y)
    (f : I → A ≃ₐ[K] A) (z : L) :
    (Set.range fun i : I ↦ σ (f i z.val)).Finite := by
  apply (Set.finite_range fun φ : L →ₐ[K] A ↦ σ (φ z)).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨(f i).toAlgHom.comp L.val,rfl⟩

end BUFM.FixedField
end

end


-- PDNumerator
section


/-! # Divisibility of every cleared prefix of a zero expansion -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}


/-- A prefix ending at index n has denominator n!, including its last term. -/
def numerator (q : W) (f : ℕ → W) (n : ℕ) : W :=
  ∑ i ∈ range (n+1), ((n.factorial / i.factorial : ℕ) : W) * f i * q^i

theorem eval_numerator [CharZero E] (k : W →+* E) (q : W) (f : ℕ → W) (n : ℕ) :
    k (numerator q f n) = (n.factorial:E) * ∑ i ∈ range (n+1), term k q f i := by
  rw [numerator,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : ((n.factorial / i.factorial : ℕ):E) * i.factorial = (n.factorial:E) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [map_mul,map_mul,map_natCast,map_pow,← h,term]
  have hn : (i.factorial:E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  ring

structure Reflects (k : W →+* E) (q : W) (D : Subring E) : Prop where
  regular : k q ≠ 0
  first : ∀ w : W, ∀ z ∈ D, k w = k q * z → q ∣ w

theorem Reflects.power (H : Reflects k q D) (hq : k q ∈ D) (n : ℕ)
    (w : W) (z : E) (hz : z ∈ D) (e : k w = k q^n * z) : q^n ∣ w := by
  induction n generalizing w with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    rw [pow_succ',mul_assoc] at e
    obtain ⟨b,hb⟩ := H.first w _ (mul_mem (pow_mem hq _) hz) e
    rw [hb,map_mul] at e
    rw [hb,pow_succ']
    exact mul_dvd_mul_left _ (ih b (mul_left_cancel₀ H.regular e))

theorem Reflects.cleared [CharZero E] (H : Reflects k q D) (hq : k q ∈ D)
    (h : Expands D k q f 0) (n : ℕ) :
    q^(n+1) ∣ numerator q f n := by
  obtain ⟨z,hz,e⟩ := h (n+1)
  refine H.power hq _ _ _ (neg_mem (mul_mem (natCast_mem D n.factorial) hz)) ?_
  rw [eval_numerator,add_eq_zero_iff_eq_neg.mp e.symm]
  ring


end BUFM.Periods.SeriesRing

end
end
