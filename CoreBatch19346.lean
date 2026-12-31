import Thm13Odd
import CoreBatch19307
import PencilTaylorOdd


-- DiscFrame
section




set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

local notation "I₀" => Characters (Slots (labels D e)) D.m

local notation "δ₀" => s.comp (algebraMap K (AlgebraicClosure K))

/-- A de Rham basis indexed by Fermat characters suffices. The determinant
identity from cup product forces the normalized leading terms to remain
independent after taking residues. -/
theorem of_filtered_columns (hSen : senRational) (hf : completedFixed p)
    (hr : ∀ g : GK K, (ρ g).det ^ 2 = ((epsilon K p g)^((2:ℤ)-D.m)).val ^ Fintype.card O.W)
    (b : I₀ ≃ O.W) (V : I₀ → O.W → X.V.Y) (hv : LinearIndependent X.V.Y V)
    (hg : ∀ a : stabilizer s, ∀ i, (DR.scalar X).mapMatrix (ρ (atEmbedding s a)) *ᵥ
      (X.ρ a.val ∘ V i) = V i)
    (hd : ∀ (z : symmetry (labels D e) N) i, (Int.castRingHom X.V.Y).mapMatrix (O.a z.val) *ᵥ V i =
      inclusion X δ₀ (Diamond.value (label (algebraMap N K) i.val) z.val) • V i)
    (ht : ∀ i j, X.V.ι t.val ^ (-Ground.index i) * V i j ∈ X.O) :
    weightFrame O ρ (CpL.{u} p) s := by
  let M : Matrix O.W O.W X.V.Y := Matrix.of (fun i j ↦ V (b.symm j) i)
  have hM : M.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_cols_iff_isUnit.mp
      (show LinearIndependent X.V.Y M.col from hv.comp _ b.symm.injective))).ne_zero
  let y : I₀ → O.W → X.O := fun i j ↦ ⟨_,ht i j⟩
  let A : Matrix O.W O.W X.O := Matrix.of (fun i j ↦ y (b.symm j) i)
  have hA : X.O.val.toRingHom.mapMatrix A = weighted (X.V.ι t.val) (Ground.index ∘ b.symm) M := by
    ext i j
    rw [weighted_entry]
    rfl
  have hdet := reduced_nonsingular X hSen hf (stabilizer s)
    (fun g ↦ ρ (atEmbedding s g)) (slot_count (admissible D e).injective) (oddDegree D).le
    b.symm M A (by intro g; rw [hr,character_embedding s g]) hM
    (by intro g;ext i j; exact congrFun (hg g (b.symm j)) i) hA
  let Z := (proj X).mapMatrix A
  have hi : LinearIndependent (CpL.{u} p).C Z.col := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hsp : ⊤ ≤ Submodule.span (CpL.{u} p).C (Set.range Z.col) :=
    (columns_span Z hdet _ (fun j ↦ Submodule.subset_span (Set.mem_range_self j))).ge
  let B := (Basis.mk hi hsp).reindex b.symm
  have hb (i) : B i = proj X ∘ y i := by
    change ((Basis.mk hi hsp).reindex b.symm) i = _
    rw [Basis.reindex_apply,Basis.mk_apply]
    change proj X ∘ y (b.symm (b i)) = _
    rw [b.symm_apply_apply]
  refine ⟨B,?_,?_⟩
  · intro z i
    rw [hb]
    let a := δ₀ (Diamond.value (label (algebraMap N K) i.val) z.val)
    have h : (Int.castRingHom X.V.Y).mapMatrix (O.a z.val) *ᵥ (Subtype.val ∘ y i) =
        Subtype.val ∘ (X.canonical a • y i) := by
      change _ *ᵥ (X.V.ι t.val ^ (-Ground.index i) • V i) = _
      rw [Matrix.mulVec_smul,hd,smul_comm]
      rfl
    rw [integer_action X _ _ _ h]
    funext j
    change proj X (X.canonical a * y i j) = emb (CpL.{u} p) a * proj X (y i j)
    rw [_root_.map_mul,proj_canonical]
  intro g i
  rw [hb]
  exact normalized_action X (ρ (atEmbedding s g)) g.val _ _ _ (hg g i) rfl

end HodgeColumn
end BUFM.PoleProof
end

end


-- DiscAtPlace
section



set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

section
variable (p : ℕ) [Fact p.Prime]
abbrev belowCopy : Bar.{u} p ≃+* A p := ULift.ringEquiv

def barChar : CharZero (Bar.{u} p) :=
  charZero_of_injective_ringHom (belowCopy.{u} p).symm.toRingHom.injective

theorem barAlgebraic : Algebra.IsAlgebraic ℤ_[p] (Bar.{u} p) := by
  haveI : Algebra.IsAlgebraic ℤ_[p] (A p) :=
    (IsFractionRing.comap_isAlgebraic_iff (K:=ℚ_[p])).mpr inferInstance
  let a : Bar.{u} p →ₐ[ℤ_[p]] A p := ⟨(belowCopy p).toRingHom,fun _ ↦ rfl⟩
  exact Algebra.IsAlgebraic.of_injective a a.injective

theorem barClosed : IsAlgClosed (Bar.{u} p) := by
  apply IsAlgClosed.of_exists_root
  intro f _ hf
  let a := (belowCopy.{u} p).toRingHom
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (f.map a)
    (by rw [Polynomial.degree_map_eq_of_injective a.injective]
        exact (Polynomial.degree_pos_of_irreducible hf).ne')
  refine ⟨(belowCopy p).symm z,a.injective ?_⟩
  rw [← Polynomial.eval₂_at_apply,← Polynomial.eval_map,_root_.map_zero]
  exact hz
end

attribute [local instance] barChar barAlgebraic barClosed

theorem all_coordinates (j : K →+* A p) :
    ∃ (v : PointAt K p) (δ : G p), ∀ a : K, δ ((position v).globalMap (algebraMap K _ a)) = j a := by
  let b := belowCopy.{u} p
  obtain ⟨P⟩ := AdicPlace.exists_place p (Bar.{u} p)
  obtain ⟨⟨z,t⟩,ht⟩ := (bijective_restriction (K:=K) P).surjective
    (b.symm.toRingHom.comp j).toRatAlgHom
  let v := atPlace z
  letI : IsDomain (PlaceRing.O v.v) := (integral v).domain
  letI : Field (localField v) := @FractionRing.field _ _ (integral v).domain
  letI := structureMap v
  let l : localField v →ₐ[ℚ_[p]] A p := fieldEmbedding v (b.toRingHom.comp (evalLocal v t))
    (fun x ↦ congrArg b (on_scalars v t x))
  let r : localField v →ₐ[ℚ_[p]] A p := givenEmbedding v
  letI := r.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ_[p] (localField v) (A p) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (r.commutes x).symm
  let g := l.liftNormal (F:=ℚ_[p]) (K₁:=localField v) (K₂:=A p) (A p)
  let δ := AlgEquiv.ofBijective g (g.normal_bijective ℚ_[p] (A p) (A p))
  refine ⟨v,δ,fun a ↦ ?_⟩
  rw [← (position v).coordinate_global]
  refine (l.liftNormal_commutes (F:=ℚ_[p]) (K₁:=localField v) (K₂:=A p) (A p) (PlaceRing.atField v.v a)).trans ?_
  exact congrArg b (DFunLike.congr_fun ht a)

end HodgeColumn
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

attribute [local instance] barChar barAlgebraic
variable {v : PointAt K p}

theorem coordinate_closed (d : Position v) (g : G p)
    (hg : ∀ x : K, g (d.globalMap (algebraMap K _ x)) = d.globalMap (algebraMap K _ x))
    (a : localField v) : g (d.coordinate a) = d.coordinate a := by
  let b := belowCopy.{u} p
  let c := b.symm.toRingHom
  obtain ⟨P⟩ := AdicPlace.exists_place p (Bar.{u} p)
  have hb (x : ℤ_[p]) : d.coordinate (localBase v x) = TateFixed.base p x := d.i.scalar_map x
  obtain ⟨f,hf⟩ := fromBaseScalars v (c.comp d.coordinate)
    (fun x ↦ congrArg c (hb x))
  obtain ⟨f',hf'⟩ := fromBaseScalars v (c.comp (g.toRingEquiv.toRingHom.comp d.coordinate))
    (fun x ↦ congrArg c ((congrArg g (hb x)).trans (g.commutes (algebraMap ℤ_[p] ℚ_[p] x))))
  have h : f' = f := by
    apply restrict_injective v P
    ext1 x
    change evalLocal v f' (PlaceRing.atField v.v x) = evalLocal v f (PlaceRing.atField v.v x)
    rw [hf', hf]
    change c (g (d.coordinate _)) = c (d.coordinate _)
    rw [d.coordinate_global, hg]
  apply c.injective
  rw [h] at hf'
  exact DFunLike.congr_fun (hf'.symm.trans hf) a

theorem coordinates_onto (d : Position v) (a : stabilizer d.globalMap) :
    ∃ g : decomp v.w, d.lift g = a.val ∧ g.val = atEmbedding d.globalMap a := by
  obtain ⟨g,hg⟩ := d.onto a.val (by
    intro x
    obtain ⟨y,hy⟩ := (d.i.image x.val).mp x.property
    rw [← hy]
    exact coordinate_closed d a.val a.property y)
  refine ⟨g,hg,(determined d.globalMap a ?_).symm⟩
  intro x
  rw [← hg]
  exact d.onGlobal _ _

end HodgeColumn
end BUFM.PoleProof
end



end


-- DiscConjugate
section



set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

/-- Change only the scalar embedding of a basis of column vectors. -/
theorem mapped_columns {I W D : Type u} [Fintype W] [DecidableEq W] [Field D]
    (b : W ≃ I) (B : Basis I D (W → D)) (f : D ≃+* D) :
    ∃ A : Basis I D (W → D), ∀ i, A i = f ∘ B i := by
  let M : Matrix W W D := Matrix.of (fun i j ↦ B (b j) i)
  have hv : LinearIndependent D M.col := B.linearIndependent.comp _ b.injective
  have hm : IsUnit (M.map f.toRingHom) :=
    (Matrix.linearIndependent_cols_iff_isUnit.mp hv).map f.toRingHom.mapMatrix
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hm).ne_zero
  have hi := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hsp : ⊤ ≤ Submodule.span D (Set.range (M.map f.toRingHom).col) :=
    (columns_span _ hdet _ (fun j ↦ Submodule.subset_span (Set.mem_range_self j))).ge
  refine ⟨(Basis.mk hi hsp).reindex b,fun i ↦ ?_⟩
  rw [Basis.reindex_apply,Basis.mk_apply]
  change f ∘ B (b (b.symm i)) = _
  rw [b.apply_symm_apply]

def moved (δ : G p) := δ.toRingEquiv.toRingHom.comp s

theorem stabilizer_back (δ : G p) (a : stabilizer (moved s δ)) :
    ∃ g : stabilizer s, a.val * δ = δ * g.val ∧
      atEmbedding (moved s δ) a = atEmbedding s g := by
  let g : stabilizer s := ⟨δ⁻¹ * a.val * δ, by
    intro x
    change δ.symm (a.val (moved s δ (algebraMap K _ x))) = _
    rw [a.property]
    exact δ.symm_apply_apply _⟩
  have hg : a.val * δ = δ * g.val := by
    change _ = δ * (δ⁻¹ * a.val * δ)
    group
  refine ⟨g,hg,determined _ a ?_⟩
  intro x
  change (a.val * δ) (s x) = δ (s (actOn _ x))
  rw [hg, ← embedding_apply]
  rfl

theorem move_eigenvector {W : Type u} [Fintype W] {E : Type u} [Field E]
    (f : E ≃+* E) {R S : Matrix W W E} (hr : R.map f.toRingHom = S)
    {x y : W → E} {a : E} (h : R *ᵥ x = a • y) :
    S *ᵥ (f ∘ x) = f a • (f ∘ y) := by
  subst S
  funext j
  refine ((f.toRingHom.map_mulVec R x j).symm).trans ?_
  rw [h]
  exact _root_.map_mul f a (y j)

end HodgeColumn
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

/-- All embeddings inducing the same local prime give the same comparison,
after applying the corresponding automorphism to the period columns. -/
theorem move_frame (δ : G p) (h : weightFrame O ρ C s) :
    weightFrame O ρ C (moved s δ) := by
  obtain ⟨B,hd,hg⟩ := h
  obtain ⟨A,hA⟩ := mapped_columns (Fintype.equivOfCardEq (count O).symm) B (operation C δ)
  refine ⟨A,?_,?_⟩
  · intro z i
    rw [hA]
    have hF (a : K) : operation C δ (valuesOnK C s a) = valuesOnK C (moved s δ) a :=
      on_base C δ _
    rw [← hF]
    apply move_eigenvector (operation C δ) _ (hd z i)
    ext j k
    exact map_intCast (operation C δ) (O.a z.val j k)
  intro a i
  obtain ⟨g,ha,he⟩ := stabilizer_back s δ a
  have hs : operation C a.val ∘ operation C δ ∘ B i =
      operation C δ ∘ operation C g.val ∘ B i := by
    funext t
    change (operation C a.val * operation C δ) (B i t) =
      (operation C δ * operation C g.val) (B i t)
    rw [← _root_.map_mul,ha,_root_.map_mul]
  have hf (n) : operation C δ (Inertial.factor C g.val n) = Inertial.factor C a.val n := by
    have hc : χ a.val = χ g.val :=
      (character_embedding _ a).trans ((congrArg (epsilon K p) he).trans (character_embedding _ g).symm)
    rw [factor_fixed,Inertial.factor,Inertial.factor,hc]
  rw [hA,hs,← hf]
  apply move_eigenvector (operation C δ) _ (hg g i)
  unfold galois
  rw [he]
  ext l k
  let q := algebraMap ℤ_[p] ℚ_[p] (ρ (atEmbedding s g) l k)
  exact (on_base C δ (algebraMap ℚ_[p] _ q)).trans (congrArg (emb C) (δ.commutes q))

include hx in
theorem all_frame (Y : Relative (labels D e) N)
    (hY : Y.C = family (oddDegree D).le (slot_count (admissible D e).injective) N)
    (h : ∀ v : PointAt K p, weightFrame O ρ C (position v).globalMap)
    (j : K →+* A p) : ∃ τ : AlgebraicClosure K →+* A p,
      (∀ a : K, τ (algebraMap K _ a) = j a) ∧ pointHodge O ρ Y hx C τ := by
  obtain ⟨v,δ,hδ⟩ := all_coordinates j
  exact ⟨moved (position v).globalMap δ,hδ, point_hodge O ρ hx C _ _ _ Y hY
    (move_frame O ρ C _ δ (h v))⟩

end HodgeColumn
end BUFM.PoleProof
end



end


-- DiscLinear
section



set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

section Matrices
variable {I W R L F : Type u} [Fintype I] [DecidableEq I]
    [Fintype W] [DecidableEq W] [CommRing R] [Field F] [Field L]
    (j : R →+* F)

theorem independent_columns (e : I ≃ W) (M : Matrix I I R) (hm : IsUnit M.det)
    (U : I → I → F) (hu : LinearIndependent F U) :
    LinearIndependent F (fun i ↦ (rect e M).map j *ᵥ U i) := by
  have h : Injective (toLin' ((rect e M).map j)) := by
    intro x y he
    change rect e (M.map j) *ᵥ x = rect e (M.map j) *ᵥ y at he
    rw [rect_mulVec,rect_mulVec] at he
    have hi := ((Matrix.isUnit_iff_isUnit_det M).mpr hm).map j.mapMatrix
    exact Matrix.mulVec_injective_of_isUnit hi (e.symm.surjective.injective_comp_right he)
  exact hu.map' _ (LinearMap.ker_eq_bot.mpr h)

theorem column_action {A : Matrix W W R} {M : Matrix W I R}
    {σ : R → R} (τ : F →+* F) (hστ : ∀ a, τ (j a) = j (σ a))
    (hM : A * M.map σ = M) (x : I → F) (hx : ∀ i, τ (x i) = x i) :
    A.map j *ᵥ (τ ∘ (M.map j *ᵥ x)) = M.map j *ᵥ x := by
  have h : τ ∘ (M.map j *ᵥ x) = (M.map σ).map j *ᵥ x := by
    have h' : (M.map j).map τ = (M.map σ).map j := by ext i k; exact hστ (M i k)
    funext i
    rw [Function.comp_apply,RingHom.map_mulVec,h',show τ ∘ x = x from funext hx]
  rw [h,mulVec_mulVec,←Matrix.map_mul,hM]

theorem column_eigen {A : Matrix W W R} {M : Matrix W I R}
    {D₀ : Matrix I I R} (hM : A * M = M * D₀) (x : I → F) (a : F)
    (hd : D₀.map j *ᵥ x = a • x) :
    A.map j *ᵥ (M.map j *ᵥ x) = a • (M.map j *ᵥ x) := by
  rw [mulVec_mulVec,←Matrix.map_mul,hM,Matrix.map_mul,←mulVec_mulVec,hd,Matrix.mulVec_smul]

end Matrices

end HodgeColumn
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

section Eigenvalue
variable {J N₁ L R F : Type u} [Fintype J] [Field N₁]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [NormedAlgebra ℚ_[p] L]
    [CommRing R] [Algebra ℚ_[p] R] [Field F] [Algebra ℚ_[p] F] {m : ℕ} [NeZero m]
    (j : R →ₐ[ℚ_[p]] F) (b : L →ₐ[ℚ_[p]] F)
    {E : Type u} [Field E] [Algebra ℚ_[p] E] (f : E →ₐ[ℚ_[p]] L)

theorem diagonal_read (κ : N₁ →+* L) (hs : m ∣ p-1) (z : J → rootsOfUnity m N₁) :
    let A := rep (Section.character (via f) κ hs) z
    let D := (AtCoefficient.PrimitiveDescent.down p).toRingHom.mapMatrix A
    (D.map (algebraMap ℚ_[p] R)).map j.toRingHom =
      Matrix.diagonal (fun t : Characters J m ↦ Diamond.value (label (b.toRingHom.comp κ) t.val) z) := by
  intro A D
  ext i k
  change j (algebraMap ℚ_[p] R ((AtCoefficient.PrimitiveDescent.down p)
    (Matrix.diagonal (fun t : Characters J m ↦ (Section.character (via f) κ hs t z).val) i k))) = _
  rw [j.commutes]
  by_cases h : i = k
  · subst k
    rw [diagonal_apply_eq,diagonal_apply_eq,← b.commutes]
    let c := (Section.character (via f) κ hs i z).val
    have h : algebraMap ℚ_[p] L ((AtCoefficient.PrimitiveDescent.down p) c) =
        Diamond.value (label κ i.val) z :=
      (via_apply f _).symm.trans (Section.character_eq (via f) κ hs i z)
    rw [h]
    rfl
  rw [diagonal_apply_ne _ h,diagonal_apply_ne _ h,_root_.map_zero,_root_.map_zero]

theorem taylor_eigen (κ : N₁ →+* L) (hs : m ∣ p-1) (z : J → rootsOfUnity m N₁)
    (hz : ∏ i, z i = 1) (hc : Fintype.card J = m) (h₂ : 2 ≤ m)
    {x : L} (hx : ‖x‖ < 1) (w : Characters J m) :
    let A := rep (Section.character (via f) κ hs) z
    let D := (AtCoefficient.PrimitiveDescent.down p).toRingHom.mapMatrix A
    let u := b ∘ Taylor.column hc h₂ (splitPrime hs) hx w
    (D.map (algebraMap ℚ_[p] R)).map j.toRingHom *ᵥ u =
      Diamond.value (label (b.toRingHom.comp κ) w.val) z • u := by
  intro A D u
  have h := diagonal_read j b f κ hs z
  dsimp only at h
  rw [show (D.map _).map j.toRingHom = _ from h]
  funext t
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  by_cases hv : Taylor.column hc h₂ (splitPrime hs) hx w t = 0
  · rw [show u t = 0 by exact (_root_.map_eq_zero b).mpr hv,mul_zero,mul_zero]
  rw [Taylor.column_character hx (splitPrime hs) hc h₂ b.toRingHom (b.toRingHom.comp κ) hs z hz w t hv]
end Eigenvalue

end HodgeColumn
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

section Copies

variable {v : PointAt K p} (d : Position v)
local instance localDom : IsDomain (PlaceRing.O v.v) := (integral v).domain
local instance localFld : Field (localField v) := @FractionRing.field _ _ (integral v).domain
local instance localAlg : Algebra ℚ_[p] (localField v) := structureMap v

theorem crystalline_action (a : G p) (r : ULift.{u} B.R) :
    X.ρ a (Shared.crystalline X.period r) =
      Shared.crystalline X.period (Crystalline.Rational.action B a r) := by
  exact (congrArg (X.ρ a) (X.V.constant_copy r.down)).trans
    ((X.onC a r.down).trans (X.V.constant_copy (B.σ a r.down)).symm)

theorem completion_fixed (g : decomp v.w) (y : localField v) :
    X.ρ (d.lift g) (Shared.atCompletion d X.period y) = Shared.atCompletion d X.period y := by
  change X.ρ _ (X.canonical (d.coordinate y)).val = (X.canonical (d.coordinate y)).val
  rw [X.natural,d.fixes_coordinate]

theorem completion_label :
    (Shared.atCompletion d X.period).toRingHom.comp (PlaceRing.atField v.v) =
      DR.inclusion X (d.globalMap.comp (algebraMap K _)) := by
  ext1 y
  change (X.canonical (d.coordinate (PlaceRing.atField v.v y))).val = _
  rw [d.coordinate_global]
  rfl

theorem completion_character (i : Characters (Slots (labels D e)) D.m)
    (z : symmetry (labels D e) N) :
    Diamond.value (label ((Shared.atCompletion d X.period).toRingHom.comp
      ((PlaceRing.atField v.v).comp (algebraMap N K))) i.val) z.val =
      DR.inclusion X (d.globalMap.comp (algebraMap K _))
        (Diamond.value (label (algebraMap N K) i.val) z.val) := by
  rw [←completion_label X d]
  rfl

end Copies

end HodgeColumn
end BUFM.PoleProof
end



end


-- DiscSeries
section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

section FieldColumn
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]
    {L : Type u} [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] [CharZero L]
    (hc : Fintype.card J = m) (h₂ : 2 ≤ m) (hs : m ∣ p-1) {x : L}
    (hx : letI := Taylor.nfield L p; ‖x‖ < 1)
    {F R : Type u} [Field F] [CommRing R] [Algebra ℚ_[p] R] [Algebra ℚ_[p] F]
    (b : L →ₐ[ℚ_[p]] F)

def seriesColumn (z : Characters J m) : Characters J m → L :=
  letI := Taylor.nfield L p
  letI := Taylor.nalgebra L p
  letI : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  Taylor.column hc h₂ (splitPrime hs) hx z

theorem series_independent : LinearIndependent F (fun i ↦ b.toRingHom ∘ seriesColumn hc h₂ hs hx i) := by
  letI := Taylor.nfield L p
  letI := Taylor.nalgebra L p
  letI : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  exact Taylor.column_independent hx (splitPrime hs) hc h₂ b.toRingHom

theorem series_eigen (j : R →ₐ[ℚ_[p]] F)
    {E : Type u} [Field E] [Algebra ℚ_[p] E] (f : E →ₐ[ℚ_[p]] L)
    (κ : N →+* L) (z : J → rootsOfUnity m N)
    (hz : ∏ i, z i = 1) (w : Characters J m) :
    let A := rep (Section.character (via f) κ hs) z
    let D := (AtCoefficient.PrimitiveDescent.down p).toRingHom.mapMatrix A
    let u := b.toRingHom ∘ seriesColumn hc h₂ hs hx w
    (D.map (algebraMap ℚ_[p] R)).map j.toRingHom *ᵥ u =
      Diamond.value (label (b.toRingHom.comp κ) w.val) z • u := by
  letI := Taylor.nfield L p
  letI := Taylor.nalgebra L p
  letI : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  exact taylor_eigen j b f κ hs z hz hc h₂ hx w
end FieldColumn

end HodgeColumn
end BUFM.PoleProof
end


end


-- DiscField
section



set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

open PlaceRing
variable {Ω : Ground.Rings.{u}} {H₀ : Ω.base.rings.BaseLaws}
    {h₀ : Valid Ω.base.rings.cris} {m₀ : Shared.Matches Ω.family}
    (P : Shared.Criteria Ω.family m₀ H₀ h₀) (hSen : senRational)
    (hs : D.m ∣ p-1)
    (hr : ∀ g : GK K, (ρ g).det ^ 2 = ((epsilon K p g)^((2:ℤ)-D.m)).val ^ Fintype.card O.W)
    (v : PointAt K p)

include hr in
theorem taylor_frame (hnear : Specialization.Small v.v x 1)
    (h : pointTaylor O ρ Ω.base.rings H₀ h₀ (P.fields hSen) x hs
      (oddDegree D).le (slot_count (admissible D e).injective)) :
    weightFrame O ρ (CpL.{u} p) (position v).globalMap := by
  let d := position v
  let w : atPrime K p := ⟨v.v, (not_iff_not.mp Primes.below_ne).mp v.char⟩
  obtain ⟨a,ha,hma⟩ := RealCohomology.LocalParameter.at_zero hnear
  have hau : IsUnit (1 - a^D.m) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      ((IsLocalRing.maximalIdeal (PlaceRing.O v.v)).pow_mem_of_mem hma D.m (NeZero.pos _))
  letI : IsDomain (PlaceRing.O v.v) := (integral v).domain
  letI : Field (localField v) := @FractionRing.field _ _ (integral v).domain
  letI := structureMap v
  letI := SinglePlace.OrdinaryGrading.finite v
  letI : CharZero (localField v) := charZero_of_injective_ringHom (atField v.v).injective
  let X := Ω.atPrime p
  let J := Shared.crystalline X.period
  let b := Shared.atCompletion d X.period
  let Z := localPeriods (h₀ p) d
  let b₀ := PlaceRing.atField v.v
  let κ := b₀.comp (algebraMap N K)
  let f := completionOver d (h₀ p)
  let hc := slot_count (admissible D e).injective
  let h₂ := (oddDegree D).le
  have ht := Taylor.small_section v x a ha hma
  let I := Characters (Slots (labels D e)) D.m
  obtain ⟨e₀,M,hM,hg,hφ,hz',hfil⟩ := h w a ha hma hau v.w v.above
  let U : I → I → X.V.Y := fun i ↦ b.toRingHom ∘ seriesColumn hc h₂ hs ht i
  let V : I → O.W → X.V.Y := fun i ↦ (rect e₀ M).map J.toRingHom *ᵥ U i
  have hi := series_independent hc h₂ hs ht b
  have hi' := independent_columns J.toRingHom e₀ M hM U hi
  refine of_filtered_columns O ρ d.globalMap X hSen (m₀.ax p) hr e₀ V hi' ?_ ?_ ?_
  · intro g i
    obtain ⟨u,hu,hu'⟩ := coordinates_onto d g
    rw [← hu',← hu]
    have H := column_action J.toRingHom (X.ρ (d.lift u)).toRingEquiv.toRingHom
      (crystalline_action X (d.lift u)) (hg u) (U i) (fun k ↦ completion_fixed X d u _)
    have hh : (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (ρ u.val)).map
        (algebraMap ℚ_[p] Z.R)).map J.toRingHom = (DR.scalar X).mapMatrix (ρ u.val) := by
      ext i k
      exact J.commutes _
    rw [← hh]
    exact H
  · intro z i
    have H := column_eigen J.toRingHom (hz' z) (U i) _
      (series_eigen hc h₂ hs ht b J f κ z.val z.property i)
    have hh : ((originalAction p O z).map (algebraMap ℚ_[p] Z.R)).map J.toRingHom =
        (Int.castRingHom X.V.Y).mapMatrix (O.a z.val) := by
      ext l k
      exact (J.commutes _).trans (map_intCast (algebraMap ℚ_[p] X.V.Y) (O.a z.val l k))
    rw [← hh,← completion_character X d i z]
    exact H
  intro i l
  have H := hfil i (e₀.symm l)
  rw [show V i = (M.map J.toRingHom *ᵥ U i) ∘ e₀.symm from rect_mulVec e₀ (M.map J.toRingHom) (U i)]
  exact H

end HodgeColumn
end BUFM.PoleProof
end

/-! At the split auxiliary prime, one set of filtered columns gives
both the marking and all the labelled Hodge--Tate comparisons. -/
set_option autoImplicit false
set_option Elab.async false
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

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

open BUFM.PoleProof.HodgeColumn BUFM.PoleProof.Ordinary

def zeroTaylor (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (hs : D.m ∣ p-1) (c : T.Tower) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1), BUFM.Disc.Near p H t →
      let η := Between.chosenPath w t ht
      let ρ := (c.stalk η).comp Q'.emb
      IntegralStalk.pointTaylor O ρ R₀ H₀ h₀ P₀ (algebraMap H K t) hs (oddDegree D).le
          (slot_count (admissible D e).injective)

variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}


open LocalModel.ScalarPeriods.FieldData

set_option maxHeartbeats 24000000
set_option maxRecDepth 6900
set_option synthInstance.maxHeartbeats 1320000

theorem zeroTaylor.single {H₀ : Ω.base.rings.BaseLaws}
    {h₀ : Valid Ω.base.rings.cris} {m₀ : Shared.Matches Ω.family}
    (P : Shared.Criteria Ω.family m₀ H₀ h₀) (hSen : senRational)
    (hU : eigenUnits Ω p)
    (Hc : marked j₀ (BUFM.PoleProof.family (oddDegree D).le (slot_count (admissible D e).injective) N)
      (BUFM.PoleProof.action (oddDegree D).le (slot_count (admissible D e).injective) N))
    (hs : D.m ∣ p-1) (c : T.Tower) (hd : stalkDet (O:=O) T)
    (h : zeroTaylor O Q T Ω.base.rings H₀ h₀ (P.fields hSen) hs c) :
    atZeroSingle Ω O Q T Ω.base.rings H₀ h₀ (P.fields hSen) Hc c := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hc z hx hz'
  have ht : (algebraMap H K z) ^ D.m ≠ 1 := by
    rw [← map_pow]
    exact fun h ↦ hx ((algebraMap H K).injective (h.trans (map_one _).symm))
  have hp := h w Q' hH hK hc z hx hz'
  let η := Between.chosenPath w z hx
  let ρ := (c.stalk η).comp Q'.emb
  have h₂ := (oddDegree D).le
  have hj := slot_count (admissible D e).injective
  refine ⟨all_frame O ρ ht _ _ rfl ?_,?_⟩
  · intro v
    let v₀ : atPrime K p := ⟨v.v,(not_iff_not.mp Primes.below_ne).mp v.char⟩
    exact taylor_frame O ρ P hSen hs (hd w Q' c η) v (GoodPencil.in_maximal hz' v₀) hp
  have hscope : BUFM.PoleProof.Section.scopedFields Ω.base.rings H₀ h₀ (P.fields hSen) p :=
    BUFM.PoleProof.Section.scope_actual H₀ h₀ m₀ P hSen hU
  exact pointRaw.single O ρ hs h₂ hj H₀ hU Hc
    (pointMatrix.raw O ρ hs h₂ hj hscope ht
      (pointForms.matrix O ρ hs h₂ hj ht (pointTaylor.forms O ρ hs h₂ hj hscope hp)))

end CharacterPair
end BUFM.PositiveBG
end



end


-- EvenDiscCore
section

open Lean HypothesisTransfer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000

namespace BUFM.EvenDisc
partial def unletBody (e : Expr) (b : Name) (v : Array Arg := #[]) : Array Arg × Expr :=
  let e' := stripFront e
  match e' with
  | .forallE n d body bi =>
    let x := mkFVar ⟨.num b v.size⟩
    unletBody (body.instantiate1 x) b (v.push ⟨x,n,bi,d⟩)
  | _ => (v,e')

structure Step where
  p : Nat
  ht : Nat
  fld : Nat
  deriving Inhabited

abbrev Series := Std.HashMap Name Step
abbrev Map := Std.HashMap Name Name

def openBody (d : DefinitionVal) : Array Arg × Array Arg × Expr :=
  let (params,_) := expose d.type `outer
  let body := stripFront (d.value.beta (params.map (·.x)))
  let (vs,q) := unletBody body `guards
  (params,vs,q)

def raw := #[`BUFM.PositiveBG.RealCohomology.IntegralPencil.PrimeAction.geometricSplit,
  `BUFM.PositiveBG.RealCohomology.IntegralPencil.PrimeAction.OpenSplit]

def rules (env : Environment) (names : Array Name) : CoreM Series := do
  let mut s : Series := {}
  for n in names do
    if raw.contains n then continue
    let some (.defnInfo d) := env.toKernelEnv.find? n | throwError "not a predicate {n}"
    let (xs,vs,_) := openBody d
    let k := xs.findIdx fun r ↦ (r.n == `ℓ || r.n == `p) && r.d.isConstOf `Nat
    let j := vs.findIdx (·.d.isAppOf `Ne)
    let f := vs.findIdx (·.d.isAppOf `Field)
    unless k < xs.size && j < vs.size && j > 0 && f < j do
      throwError "unrecognized parameter {n}"
    s := s.insert n ⟨k,j,f⟩
  return s

def near (a : Step) (us : List Level) (xs vs : Array Expr) : Expr :=
  mkApp4 (mkConst `BUFM.Disc.Near us) xs[a.p]! vs[a.fld-1]! vs[a.fld]! vs[a.ht-1]!

def atDisc (a : Step) (d : DefinitionVal) : Expr :=
  let (xs,vs,q) := openBody d
  let req := near a (d.levelParams.map Level.param) (xs.map (·.x)) (vs.map (·.x))
  let cols := vs.insertIdx! (a.ht+1) ⟨mkFVar ⟨`here⟩,`small,.default,req⟩
  HypothesisTransfer.bind xs (HypothesisTransfer.bind cols q) true


def adjust? (e : Expr) : Option Expr := do
  unless e.isForall && e.bindingDomain!.isSort do return ← none
  let fs := (Array.range e.looseBVarRange).map fun i ↦ mkFVar ⟨.num `prior i⟩
  let (vs,q) := unletBody (e.instantiateRev fs) `unpacked
  unless vs.size == 8 && vs[1]!.d.isAppOf `Field && vs[7]!.d.isAppOf `Ne &&
      q.isAppOf `And do return ← none
  let lhs := q.appFn!.appArg!
  let .const c us := lhs.getAppFn | return ← none
  let p ← if c == `BUFM.PositiveBG.RealCohomology.LocalParameter.RegularAtInfinity then
      some lhs.getAppArgs[9]! else
    if c == `BUFM.PositiveBG.RealCohomology.IntegralPencil.PrimeAction.pole then
      some lhs.getAppArgs[6]! else none
  let req := mkApp4 (mkConst `BUFM.Disc.Near us) p vs[0]!.x vs[1]!.x vs[6]!.x
  let vs := vs.push ⟨mkFVar ⟨`witness⟩,`small,.default,req⟩
  return (HypothesisTransfer.bind vs q).abstract fs

def adjust (e : Expr) : Expr := e.replace adjust?


def holder (x : Expr) : Expr := mkFVar ⟨x.fvarId!.name ++ `needs⟩

abbrev Context := Std.HashMap FVarId Expr

def use? (s : Series) (Γ : Context) (t : Expr) : Option Expr := do
  let head := t.getAppFn
  unless head.isFVar do return ← none
  let mut d ← Γ[head.fvarId!]?
  d := stripFront d
  let vs := t.getAppArgs
  let mut k := 0
  while d.isForall && k < vs.size do
    d := d.bindingBody!.instantiate1 vs[k]!
    k := k+1
  if k == 8 && vs.size == k && d.isForall && d.bindingDomain!.isAppOf `BUFM.Disc.Near &&
      vs.back!.isFVar then
    return mkApp t (mkApp (holder vs.back!) d.bindingDomain!)
  let .const p us := d.getAppFn | return ← none
  let a ← s[p]?
  if vs.size != k + a.ht + 1 || !vs.back!.isFVar then return ← none
  let req := near a us d.getAppArgs (vs.extract k vs.size)
  return mkApp t (mkApp (holder vs.back!) req)

def discharge (x b : Expr) (reuse : Bool) : Expr := Id.run do
  let held := holder x
  if !b.containsFVar held.fvarId! then return b
  let isHit := fun (e : Expr) ↦ e.isApp && e.appFn! == held
  let some req := b.find? isHit | return b
  let y := mkFVar ⟨x.fvarId!.name ++ `localProof⟩
  let replace := fun body : Expr ↦ body.replace fun e ↦ if isHit e then some y else none
  if reuse && b.isLambda then
    return mkLambda b.bindingName! b.binderInfo b.bindingDomain!
      ((replace (b.bindingBody!.instantiate1 y)).abstract #[y])
  return mkLambda `small .default req.appArg! ((replace b).abstract #[y])

partial def walk (s : Series) (reuse : Bool) (Γ : Context) (i : Nat) (t : Expr) : Expr :=
  t.replace fun e ↦
    if !e.hasFVar && !e.isLambda && !e.isLet && !e.hasLooseBVars &&
        (e.isConst || e.isForall || e.isSort) then some e else
    match e with
    | .lam n d body bi =>
        let x := mkFVar ⟨.num `view i⟩
        let b := walk s reuse (Γ.insert x.fvarId! d) (i+1) (body.instantiate1 x)
        some <| mkLambda n bi d ((discharge x b reuse).abstract #[x])
    | .letE n d v body flag =>
        let x := mkFVar ⟨.num `view i⟩
        let b := walk s reuse (Γ.insert x.fvarId! d) (i+1) (body.instantiate1 x)
        some <| mkLet n d (walk s reuse Γ i v) (b.abstract #[x]) flag
    | .forallE .. => some e
    | .app .. => if e.isAppOfArity `id 2 then some (walk s reuse Γ i e.appArg!) else if e.getAppNumArgs ≥ 8 then use? s Γ e else none
    | _ => none

def rewriteDecl (s : Series)  (env : Environment) (dst : Name → Name) (h : Map) (c : ConstantInfo) :
    CoreM (Declaration × Map) := do
  let n := c.name
  let name := dst n
  let mut h := h.insert n name
  if let .inductInfo v := c then
    unless v.all == [n] do throwError "mutual inductive {n}"
    for k in v.ctors do h := h.insert k (dst k)
    h := h.insert (n ++ `rec) (name ++ `rec)
  let type := DworkPass.sub h c.type
  let names := fun (l : List Name) ↦ l.map fun k ↦ (h[k]?).getD k
  let d ← match c with
    | .thmInfo v => pure (.thmDecl {v with name, type, value := DworkPass.sub h (if (v.value.find? fun e ↦ e.isConst && (s.contains e.constName! || raw.contains e.constName!)).isSome then walk s ((`BUFM.PositiveBG.RealCohomology.Sheaf.project).isPrefixOf n || n == `BUFM.PositiveBG.PotentialCM.ring_stage) {} 0 (adjust v.value) else v.value), all := names v.all} : Declaration)
    | .defnInfo v => pure (.defnDecl {v with name, type, value := DworkPass.sub h (if let some a := s[n]? then atDisc a v else if raw.contains n then adjust v.value else if n == `BUFM.PositiveBG.RealCohomology.Sheaf.project then walk s true {} 0 v.value else v.value), all := names v.all})
    | .inductInfo v => do
      let ctors ← v.ctors.mapM fun k => do
        let a ← DworkPass.getC env k
        pure ({name := dst k, type := DworkPass.sub h a.type} : Constructor)
      let info : InductiveType := {name, type, ctors}
      pure (.inductDecl v.levelParams v.numParams [info] false)
    | _ => throwError "unexpected kind {n}"
  return (d,h)

def build (s : Series) (dst : Name → Name) (fix : Array (Name × Name)) (todo : Array Name) :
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
    let (d,h') ← rewriteDecl s env dst h c
    if d.hasSorry then throwError "incomplete term {k}"
    try
      addDecl d
    catch err =>
      throwError "failure at index {count} on {k}\n{err.toMessageData}"
    let v ← DworkPass.getC (← getEnv) (dst k)
    unless v.type == DworkPass.sub h' c.type && v.levelParams == c.levelParams do
      throwError "type mismatch for {v.name}"
    h := h'
    count := count+1
  for k in pending do
    unless h.contains k do throwError "orphan {k}"
  logInfo m!"Checked {count} declarations, using {fix.size} replacements"
  return h
end BUFM.EvenDisc



end
