import CoreBatch10289
import CoreBatch10291
import CoreBatch00258
import CoreBatch10281
import CoreBatch10276
import CoreBatch10294
import CoreBatch10278
import CoreBatch10292
import CoreBatch10282
import CoreBatch00293
import CoreBatch00753
import CoreBatch00345
import CoreBatch00301


-- Positive.PairedWeights
section


/-! # Conjugate weights in the regular orbit -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes
namespace SinglePlace.Induction

variable {G ι k : Type u} [Group G] [Fintype ι] [LinearOrder ι] [Field k]
    {σ : G →* Equiv.Perm ι} {c : G} {χ : G →* kˣ} {η : σ.ker →* kˣ}
    {o : ι}

namespace Orbit
variable (Q : Orbit σ c o)
include Q

omit [Fintype ι] in
theorem half_orbit : ∃ e : ({i : ι // i < σ c i} ⊕ {i : ι // i < σ c i}) ≃ ι,
    ∀ i, e (.inr i) = σ c (e (.inl i)) := by
  let A := {i : ι // i < σ c i}
  let f : A ⊕ A → ι := Sum.elim Subtype.val (fun i ↦ σ c i.val)
  suffices hf : Function.Bijective f from ⟨Equiv.ofBijective f hf,fun _ ↦ rfl⟩
  constructor
  · rintro (⟨i,hi⟩|⟨i,hi⟩) (⟨j,hj⟩|⟨j,hj⟩) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change i = σ c j at h
      rw [h,Q.twice] at hi
      exact False.elim ((lt_asymm hi) hj)
    · change σ c i = j at h
      rw [← h,Q.twice] at hj
      exact False.elim ((lt_asymm hi) hj)
    · exact congrArg Sum.inr (Subtype.ext ((σ c).injective h))
  intro i
  rcases lt_or_gt_of_ne (Q.different i) with h|h
  · exact ⟨.inr ⟨σ c i,by rwa [Q.twice]⟩,Q.twice i⟩
  exact ⟨.inl ⟨i,h⟩,rfl⟩

theorem weights : ∃ a : ι ≃ Fin (Fintype.card ι), ∀ i : ι,
    (a i).val + (a (σ c i)).val + 1 = Fintype.card ι := by
  let A := {i : ι // i < σ c i}
  obtain ⟨e,he⟩ := Q.half_orbit
  let b := Fintype.equivFin A
  have h : Fintype.card A + Fintype.card A = Fintype.card ι :=
    Fintype.card_sum.symm.trans (Fintype.card_congr e)
  let a := e.symm.trans ((Equiv.sumCongr b (b.trans Fin.revPerm)).trans
    (finSumFinEquiv.trans (finCongr h)))
  have ha (i : A) : (a (e (.inl i))).val + (a (e (.inr i))).val + 1 =
      Fintype.card ι := by
    simp only [a,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,
      Sum.map_inl, Sum.map_inr,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]
    change (b i).val + (Fintype.card A + (b i).rev.val) + 1 = Fintype.card ι
    rw [Fin.val_rev]
    omega
  refine ⟨a,fun i ↦ ?_⟩
  obtain ⟨i|i,rfl⟩ := e.surjective i
  · rw [← he]
    exact ha i
  rw [he,Q.twice,← he,add_comm (a (e (.inr i))).val]
  exact ha i

end Orbit

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.ProjectPeriodSubobjects
section



/-! # Which subspace is obtained by projecting a rational period subobject -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open scoped Classical
variable [Algebra ℚ_[p] F] [Normal ℚ_[p] F]

namespace Description
variable (Y : Description κ ν Φ M) {C C' : Submodule Y.X.K Y.X.V}

def projected (C : Submodule Y.X.K Y.X.V) :=
  Submodule.span F (Y.X.read '' (C : Set Y.X.V))

theorem projected_eq (a : Y.rational.Intrinsic C)
    (h : Y.component.compatible.X.corresponds C U) :
    Y.projected C = U := by
  let i : Y.X.Label × Y.X.H := Classical.choice inferInstance
  refine Eq.trans ?_ (Identify.recover _ h i)
  let f : Y.X.V → Y.X.V := fun x ↦ Y.X.φ^[Y.X.height i.1.out] (Y.X.op i.2 x)
  have e : f '' (C : Set Y.X.V) = (C : Set Y.X.V) := Y.transport a _ _
  unfold projected
  conv_lhs => rw [← e,Set.image_image]
  apply congrArg (Submodule.span F)
  apply congrArg (fun g : Y.X.V → Fin n → F ↦ g '' (C : Set Y.X.V))
  funext z
  change Y.X.read (f z) = onEntries (Y.period.H.τ i).symm
    (Y.component.coordinates (1 ⊗ₜ[Y.period.K] (z : Y.period.V)) i)
  rw [Y.component.original]
  exact (Y.X.factor Y.regular i z).symm

def dimension (C : Submodule Y.X.K Y.X.V) (j : ℕ) :=
  finrank Y.X.L (C.baseChange Y.X.L ⊓ Y.X.fil j : Submodule Y.X.L _)

theorem of_depth (h : Y.component.compatible.X.corresponds C U) (j : ℕ) :
    Y.dimension C j =
      Fintype.card Y.X.H * ∑ s, depth (Y.X.flags Y.regular s) U j :=
  Y.period.H.depth_at (Y.component.compatible.filtration h) j

end Description
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.AuxiliaryFibre
section



/-! # Auxiliary admissibility from the integral sheaf and good reduction -/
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
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

namespace Lattice
omit [Algebra L H]
variable (T : Lattice δ pr D ι k p) (J : Path δ pr Q')
    {φ : H →+* ℂ} {x : GK H} {σ : GK K →* GK K}

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E] {b : FractionRing T.V.D →+* E}
    {Λ : CoefficientTheory.{u}} {U : Parameters.{u}} {e : ι ≃ Index D.r}

def cohomology (hd : finrank H K = 2) (h : Crystals p e (scalarExtension b (T.fibre J)))
    (reg : Λ.regularCrystal T.κ b (T.fibre J)) (finite : FiniteRamification (T.fibre J)) :
    Cohomology Λ Q' e (fun g ↦ T.system.mat (J.j (Q'.emb g))) T.κ b (T.fibre J) :=
  ⟨h,reg,T.levels J,finite,T.paired J hd,T.f.toRingHom,T.fibre_reduction J⟩

end Lattice

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.AtOnePoint
section




/-! # Smooth specialization at one base field, before choosing real lifts -/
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
  RelativeFrobenius Coefficient
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {T : Lattice δ pr D ι k 2} {R : Lattice δ pr D ι k₁ ℓ} {ζ : K} {e : ι ≃ Index D.r}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}
    {J : Path δ pr Q'} {Δ : Type u} [Group Δ] {i₁ i₂ : Δ}
    {G : GeometricFibre D ι k₁ i₁ i₂} {t : K}

def AtPoint (Λ : CoefficientTheory.{u}) (U : Parameters.{u})
    (T : Lattice δ pr D ι k 2) (R : Lattice δ pr D ι k₁ ℓ)
    (J : Path δ pr Q') (e : ι ≃ Index D.r) (ζ : K) (G : GeometricFibre D ι k₁ i₁ i₂)
    (t : K) : Prop :=
  letI := matrixOrder ι
  Nonempty (T.MatchingData J R U e ζ) ∧ Crystals ℓ e (R.extended J) ∧
    Λ.regularCrystal R.κ (base R.V) (R.fibre J) ∧ Boundary G ℓ t (R.extended J)

omit [NumberField L] [Algebra L H] in
theorem AtPoint.smooth (h : AtPoint Λ U T R J e ζ G t)
    (hU : U.restricts) (hz : IsPrimitiveRoot ζ D.m) (hd : finrank H K = 2) (x : GK H) :
    SmoothPencil Λ U Q' x (T.system.mat ∘ J.j) e ζ ℓ
      (R.system.mat ∘ J.inside) G t := by
  letI := matrixOrder ι
  obtain ⟨⟨m⟩,hc,hr,hi⟩ := h
  refine .fibre R.κ (base R.V) (R.fibre J)
    (R.cohomology J hd hc hr m.counts.finite.2) hi ?_
  intro A B _ _ _ _ _ _ _ X Y Q₂ _ _ hs y ψ hy he
  exact m.projectors hU hz hs hy he

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.GeometricSections
section



/-! # From smooth and boundary cohomology at each parameter to both residual systems -/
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
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}
    {T : Lattice (quadraticSign Q d) pr D ι k 2}
    {R : Lattice (quadraticSign Q d) pr D ι k₁ ℓ}
    {C : Comparison.Punctures D pr T.system R.system}

def AtPoints (Λ : CoefficientTheory.{u}) (U : Parameters.{u}) (hn : Nonreal N)
    (P : LinePaths pr D.m) (e : ι ≃ Index D.r) (ζ : N)
    (T : Lattice (quadraticSign Q d) pr D ι k 2)
    (R : Lattice (quadraticSign Q d) pr D ι k₁ ℓ)
    (C : Comparison.Punctures D pr T.system R.system) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1), (∀ v : Place H, Primes.below v = ℓ → Small v t 1) →
      AtPoint Λ U T R (sectionAt P Q d hn w z Q' hs t ht) e
        (algebraMap N K ζ) C.E (algebraMap H K t)

omit [NumberField N] in
theorem AtPoints.sections (h : AtPoints Λ U hn P e ζ T R C)
    (hU : U.restricts) (hz : IsPrimitiveRoot ζ D.m) :
    OnSections Λ U Q P e ζ ℓ T.system R.system C := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hH hd hs t ht hm x _ _
  have ha := hz.map_of_injective (algebraMap N K).injective
  exact (h w z Q' hH hd hs t ht hm).smooth hU ha hd x

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.DyadicGeometricPoint
section






/-! # One character fibre with its Hodge periods and its Lefschetz projector -/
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
  RelativeFrobenius Coefficient
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {T : Lattice δ pr D ι k 2} {R : Lattice δ pr D ι k₁ ℓ} {ζ : K} {e : ι ≃ Index D.r}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}
    {J : Path δ pr Q'} {Δ : Type u} [Group Δ] {i₁ i₂ : Δ}
    {G : GeometricFibre D ι k₁ i₁ i₂} {t : K}

def GeometricPoint (Λ : CoefficientTheory.{u})
    (T : Lattice δ pr D ι k 2) (R : Lattice δ pr D ι k₁ ℓ)
    (u : (Closure T.V.D)ˣ) (v : (Closure R.V.D)ˣ)
    (J : Path δ pr Q') (e : ι ≃ Index D.r) (ζ : K) (G : GeometricFibre D ι k₁ i₁ i₂)
    (t : K) : Prop :=
  letI := matrixOrder ι
  KatzGrading R.iota (R.extended J) e ζ v.val ∧
    FixedSingle D.m u v (base T.V) (base R.V) (T.fibre J) (R.fibre J) ∧
    FermatReductions ℓ e (R.extended J) ∧ Λ.regularCrystal R.κ (base R.V) (R.fibre J) ∧
    Boundary G ℓ t (R.extended J)

omit [NumberField H] [NumberField L] [Algebra L H] in
theorem GeometricPoint.atPoint {u : (Closure T.V.D)ˣ} {v : (Closure R.V.D)ˣ}
    (h : GeometricPoint Λ T R u v J e ζ G t)
    (hu : IsPrimitiveRoot u D.m) (hv : IsPrimitiveRoot v D.m)
    (C : Coefficient.Comparison T.V.D) (j : Closure T.V.D ≃+* Closure R.V.D)
    (hj : j u.val = v.val) (hd : D.m ∣ ℓ-1) (B : Parameters.{u}) :
    AtPoint Λ (Hodge.parameters (adicParameters B)) T R J e ζ G t := by
  letI := matrixOrder ι
  obtain ⟨hw,hc,hf,hg⟩ := h
  exact ⟨⟨C,j,v.val,IsPrimitiveRoot.coe_units_iff.mpr hv,.localField T.V T.κ C j,hw.converted,
    (hc.compare hu hv (j:=j.toRingHom) (i:=RingHom.id _) hj).counts⟩,hf.crystals hd,hg⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.AllDyadicGeometricPoints
section




/-! # A single comparison for the character on every section -/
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
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}
    {T : Lattice (quadraticSign Q d) pr D ι k 2}
    {R : Lattice (quadraticSign Q d) pr D ι k₁ ℓ}
    {C : Comparison.Punctures D pr T.system R.system}

open Coefficient

def GeometricPoints (Λ : CoefficientTheory.{u}) (hn : Nonreal N)
    (P : LinePaths pr D.m) (e : ι ≃ Index D.r) (ζ : N)
    (T : Lattice (quadraticSign Q d) pr D ι k 2)
    (R : Lattice (quadraticSign Q d) pr D ι k₁ ℓ)
    (u : (Closure T.V.D)ˣ) (v : (Closure R.V.D)ˣ)
    (C : Comparison.Punctures D pr T.system R.system) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1), (∀ v : Place H, Primes.below v = ℓ → Small v t 1) →
      GeometricPoint Λ T R u v (sectionAt P Q d hn w z Q' hs t ht) e
        (algebraMap N K ζ) C.E (algebraMap H K t)

omit [NumberField N] in
theorem GeometricPoints.atPoints {u : (Closure T.V.D)ˣ} {v : (Closure R.V.D)ˣ}
    (h : GeometricPoints Λ hn P e ζ T R u v C)
    (hu : IsPrimitiveRoot u D.m) (hv : IsPrimitiveRoot v D.m)
    (hsplit : D.m ∣ ℓ-1) (B : Parameters.{u}) : AtPoints Λ (Hodge.parameters (adicParameters B)) hn P e ζ T R C := by
  obtain ⟨X⟩ := comparison_exists T.V.D
  obtain ⟨Y⟩ := comparison_exists R.V.D
  obtain ⟨j,hj⟩ := matching_roots X.j Y.j
    (IsPrimitiveRoot.coe_units_iff.mpr hu) (IsPrimitiveRoot.coe_units_iff.mpr hv) D.positive
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hd hs t ht hm
  exact (h w z Q' hr hd hs t ht hm).atPoint hu hv X j hj hsplit B

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.DworkLine
section


/-! # The two Dwork sheaves over an arbitrary CM pair of fields -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Dwork Dwork.Matching Primes Specialization SinglePlace AuxiliaryPrime Completions
variable {ι k k₁ : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field k₁]
    {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N] [Algebra L N]
    {Q : FieldView L N} {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L}
    {D : Numbers} {e : ι ≃ Index D.r} {P : LinePaths pr D.m}
    {σ : GK L →* ℤ} {ζ : N} {ℓ : ℕ} [Fact ℓ.Prime]
    {M : System (σ.comp pr) ι k} {R : System (σ.comp pr) ι k₁}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}

/-- Geometric hypotheses on the pencil itself, before comparison
with a prescribed representation. The paths and the systems have
to be chosen simultaneously. -/
inductive DworkLine (Λ : CoefficientTheory.{u}) (U : Parameters.{u})
    (Q : FieldView L N) (d : finrank L N = 2) (ζ : N)
    (e : ι ≃ Index D.r) (k : Type u) [Field k]
    (ℓ : ℕ) [Fact ℓ.Prime] (k₁ : Type u) [Field k₁] : Prop
  | systems {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (pr : Γ →* GK L) (cont : Continuous pr) (P : LinePaths pr D.m) (classify : P.Classifies)
    (M : System ((quadraticSign Q d).comp pr) ι k) (R : System ((quadraticSign Q d).comp pr) ι k₁)
    (hm : IsLocallyConstant M.mat) (hr : IsLocallyConstant R.mat)
    (J : Comparison.Punctures D pr M R)
    (zero : GoodOrigin Q P e M) (auxzero : GoodOrigin Q P e R)
    (sections : OnSections Λ U Q P e ζ ℓ M R J)

def DworkSystems (Λ : CoefficientTheory.{u}) (U : Parameters.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N), RealBase L → Nonreal N → ∀ (d : finrank L N = 2)
    (D : Numbers) (ζ : N), IsPrimitiveRoot ζ D.m →
    ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2]
      (e : ι ≃ Index D.r), Nat.card k = 2^(2*D.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∀ {k₁ : Type u} [Field k₁] [Finite k₁] [CharP k₁ ℓ], Nat.card k₁ = ℓ →
        DworkLine Λ U Q d ζ e k ℓ k₁

end BUFM.PositiveBG

end
end


-- Positive.PrimitiveLine
section



/-! # Using only the unprojected fixed-point input at zero -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Dwork Dwork.Matching Primes Specialization SinglePlace AuxiliaryPrime Completions
variable {ι k k₁ : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field k₁]
    {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N] [Algebra L N]
    {Q : FieldView L N} {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L}
    {D : Numbers} {e : ι ≃ Index D.r} {P : LinePaths pr D.m}
    {σ : GK L →* ℤ} {ζ : N} {ℓ : ℕ} [Fact ℓ.Prime]
    {M : System (σ.comp pr) ι k} {R : System (σ.comp pr) ι k₁}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}

/-- Geometric hypotheses on the pencil itself, before comparison
with a prescribed representation. The paths and the systems have
to be chosen simultaneously. -/
inductive PrimitiveLine (Λ : CoefficientTheory.{u}) (U : Parameters.{u})
    (Q : FieldView L N) (d : finrank L N = 2) (ζ : N)
    (e : ι ≃ Index D.r) (k : Type u) [Field k]
    (ℓ : ℕ) [Fact ℓ.Prime] (k₁ : Type u) [Field k₁] : Prop
  | systems {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (pr : Γ →* GK L) (cont : Continuous pr) (P : LinePaths pr D.m) (classify : P.Classifies)
    (M : System ((quadraticSign Q d).comp pr) ι k) (R : System ((quadraticSign Q d).comp pr) ι k₁)
    (hm : IsLocallyConstant M.mat) (hr : IsLocallyConstant R.mat)
    (J : Comparison.Punctures D pr M R)
    (zero : FullOrigin Q P e M) (auxzero : FullOrigin Q P e R)
    (sections : OnSections Λ U Q P e ζ ℓ M R J)

def PrimitiveSystems (Λ : CoefficientTheory.{u}) (U : Parameters.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N), RealBase L → Nonreal N → ∀ (d : finrank L N = 2)
    (D : Numbers) (ζ : N), IsPrimitiveRoot ζ D.m →
    ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2]
      (e : ι ≃ Index D.r), Nat.card k = 2^(2*D.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∀ {k₁ : Type u} [Field k₁] [Finite k₁] [CharP k₁ ℓ], Nat.card k₁ = ℓ →
        PrimitiveLine Λ U Q d ζ e k ℓ k₁

theorem PrimitiveLine.apply {d : finrank L N = 2}
    (g : PrimitiveLine Λ U Q d ζ e k ℓ k₁) (hz : IsPrimitiveRoot ζ D.m) :
    DworkLine Λ U Q d ζ e k ℓ k₁ := by
  cases g with
  | systems pr cont P classify M R hm hr J zero auxzero sections =>
    exact .systems pr cont P classify M R hm hr J (zero.good hz) (auxzero.good hz) sections

theorem PrimitiveSystems.apply (g : PrimitiveSystems Λ U) : DworkSystems Λ U := by
  intro L N _ _ _ _ _ Q hr hn d D ζ hz ι k _ _ _ _ _ e hn'
  obtain ⟨b,h⟩ := g Q hr hn d D ζ hz e hn'
  exact ⟨b,fun ℓ _ hb hl hd _ _ _ _ hc ↦ (h ℓ hb hl hd hc).apply hz⟩

end BUFM.PositiveBG

end
end


-- Positive.TraceAtOrigin
section




/-! # Full trace formula on the original integral cohomology lattice -/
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

open Dwork.Fermat OrderedFlag
variable {ζ : N} {e : ι ≃ Index D.r}
    (T : Lattice δ pr D ι k p) {v : Place N} {ξ : FractionRing T.V.D}
    {hz : IsPrimitiveRoot ζ D.m} {hx : IsPrimitiveRoot ξ D.m}

local instance atResidue (w : Place N) [w.val.IsMaximal] : Field (residueAt w) :=
  Ideal.Quotient.field w.val


def OriginTrace (e : ι ≃ Index D.r) (g : Γ) (hz : IsPrimitiveRoot ζ D.m)
    (hx : IsPrimitiveRoot ξ D.m) (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  haveI := res_finite v
  letI := Fintype.ofFinite (residueAt v)
  let j := algebraMap (FractionRing T.V.D) (AlgebraicClosure (FractionRing T.V.D))
  let β := Fermat.Orientation.mapRoot (PositiveBG.Orientation.tag_primitive hz hv) hx.inv
  exact Nonempty (FullTrace (labels D e) (Fintype.card (residueAt v))
    (Fermat.twist (j.toMonoidHom.comp β)) ((j.comp (inc T.V)).mapMatrix (T.pair.top g).val))

omit [NumberField L] [Algebra L N] in
theorem origin_matrix {g : Γ} {hv : v ∉ atPrime N D.m}
    (h : OriginTrace T e g hz hx hv) : Realized D e (T.system.mat g) v := by
  haveI := res_max v
  haveI := res_finite v
  letI := Fintype.ofFinite (residueAt v)
  obtain ⟨M⟩ := h
  exact ⟨{ O := T.V.D, K := FractionRing T.V.D, q := T.red,
           W := T.pair.top g, red := rfl,
           β := Fermat.Orientation.mapRoot (PositiveBG.Orientation.tag_primitive hz hv) hx.inv,
           inj := Fermat.Orientation.injective _ _, full := M }⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.OneZeroSection
section


/-! # The two uses of the zero section have identical coefficients -/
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

open Dwork.Fermat OrderedFlag
variable {ζ : N} {e : ι ≃ Index D.r}
    (T : Lattice δ pr D ι k p) {v : Place N} {ξ : FractionRing T.V.D}
    {hz : IsPrimitiveRoot ζ D.m} {hx : IsPrimitiveRoot ξ D.m}




def AtOrigin (Q : FieldView L N) (P : LinePaths pr D.m) (e : ι ≃ Index D.r)
    (hz : IsPrimitiveRoot ζ D.m) (hx : IsPrimitiveRoot ξ D.m) : Prop :=
  ∃ S : Set (Place N), S.Finite ∧ ∀ z : Frobenius N, z.v ∉ S →
    ∀ hv : z.v ∉ atPrime N D.m, OriginTrace T e (P.zero (Q.emb z.φ⁻¹)) hz hx hv

variable {T}
omit [NumberField L] in
theorem AtOrigin.full (h : AtOrigin T Q P e hz hx) : FullOrigin Q P e T.system := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,fun z ho hv ↦ origin_matrix T (hs z ho hv)⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.CohomologyOnLine
section





/-! # From two integral cohomology actions to both monodromy and arithmetic specialization -/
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
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}
    {T : Lattice (quadraticSign Q d) pr D ι k 2}
    {R : Lattice (quadraticSign Q d) pr D ι k₁ ℓ}
    {C : Comparison.Punctures D pr T.system R.system}

variable [CharP k 2] [CharP k₁ ℓ] {hz : IsPrimitiveRoot ζ D.m} {hd : D.m ∣ ℓ-1}

/-- Only the geometric and comparison inputs on the original line.
No automorphic realization, prescribed representation or auxiliary
tower is among the parameters. -/
inductive Actions (Λ : CoefficientTheory.{u}) (U : Parameters.{u}) (Q : FieldView L N)
    (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (k : Type u) [Field k] [CharP k 2]
    (ℓ : ℕ) [Fact ℓ.Prime] (hd : D.m ∣ ℓ-1) (k₁ : Type u) [Field k₁] [CharP k₁ ℓ] : Prop
  | sheaves {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (pr : Γ →* GK L) (cont : Continuous pr) (P : LinePaths pr D.m) (classify : P.Classifies)
    (T : Lattice (quadraticSign Q d) pr D ι k 2)
    (R : Lattice (quadraticSign Q d) pr D ι k₁ ℓ)
    (A : Generators pr) (W : Monodromy A T e) (V : Monodromy A R e)
    (zero : AtOrigin T Q P e hz W.primitive_root)
    (auxzero : AtOrigin R Q P e hz V.primitive_root)
    (points : AtPoints Λ U hn P e ζ T R
      (punctures W V (unit_at_two D k) (unit_at_auxiliary hd)))

theorem Actions.primitive (h : Actions Λ U Q hn d hz e k ℓ hd k₁) (hU : U.restricts) :
    PrimitiveLine Λ U Q d ζ e k ℓ k₁ := by
  cases h with
  | sheaves pr cont P classify T R A W V zero auxzero points =>
    exact .systems pr cont P classify T.system R.system T.locally R.locally
      (punctures W V (unit_at_two D k) (unit_at_auxiliary hd))
      zero.full auxzero.full (points.sections hU hz)

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.FermatCohomologyAtZero
section



/-! # The residue root and the pullback convention at the origin -/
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

open Dwork.Fermat OrderedFlag
variable {ζ : N} {e : ι ≃ Index D.r}
    (T : Lattice δ pr D ι k p) {v : Place N} {ξ : FractionRing T.V.D}
    {hz : IsPrimitiveRoot ζ D.m} {hx : IsPrimitiveRoot ξ D.m}

local instance reductionField (w : Place N) [w.val.IsMaximal] : Field (residueAt w) :=
  Ideal.Quotient.field w.val


/-- One application of the Lefschetz formula in coordinates on full
cohomology, using the positive pullback character. -/
def OriginCohomology (e : ι ≃ Index D.r) (g : Γ) (hz : IsPrimitiveRoot ζ D.m)
    (hx : IsPrimitiveRoot ξ D.m) (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  haveI := res_finite v
  letI := Fintype.ofFinite (residueAt v)
  let j := algebraMap (FractionRing T.V.D) (AlgebraicClosure (FractionRing T.V.D))
  let β := Fermat.Orientation.mapRoot (PositiveBG.Orientation.tag_primitive hz hv) hx
  exact Nonempty (FermatBasis (labels D e) (Fintype.card (residueAt v))
    (Fermat.twist (j.toMonoidHom.comp β)) ((j.comp (inc T.V)).mapMatrix (T.pair.top g).val))

omit [NumberField L] [Algebra L N] in
theorem OriginCohomology.trace {g : Γ} {hv : v ∉ atPrime N D.m}
    (h : OriginCohomology T e g hz hx hv) : OriginTrace T e g hz hx hv := by
  haveI := res_max v
  haveI := res_finite v
  letI := Fintype.ofFinite (residueAt v)
  let j := algebraMap (FractionRing T.V.D) (AlgebraicClosure (FractionRing T.V.D))
  obtain ⟨C⟩ := h
  have ho : Odd (D.m-2) := by
    have hs : 2 ≤ D.m := by
      have := D.size
      unfold Numbers.m
      omega
    obtain ⟨n,hn⟩ := D.odd
    exact ⟨n-1,by omega⟩
  exact ⟨C.full j (PositiveBG.Orientation.tag_primitive hz hv) hx ho⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.CohomologicalSystems
section


/-! # The uniform integral pencil input for the dyadic argument -/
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
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}
    {T : Lattice (quadraticSign Q d) pr D ι k 2}
    {R : Lattice (quadraticSign Q d) pr D ι k₁ ℓ}
    {C : Comparison.Punctures D pr T.system R.system}

def Families (Λ : CoefficientTheory.{u}) (U : Parameters.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N), RealBase L → ∀ (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2]
      (e : ι ≃ Index D.r), Nat.card k = 2^(2*D.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D.n+1) < ℓ → ∀ hd : D.m ∣ ℓ-1,
      ∀ {k₁ : Type u} [Field k₁] [Finite k₁] [CharP k₁ ℓ], Nat.card k₁ = ℓ →
        Actions Λ U Q hn d hz e k ℓ hd k₁

theorem Families.primitive (h : Families Λ U) (hU : U.restricts) : PrimitiveSystems Λ U := by
  intro L N _ _ _ _ _ Q hr hn d D ζ hz ι k _ _ _ _ _ e hc
  obtain ⟨b,hb⟩ := h Q hr hn d D ζ hz e hc
  exact ⟨b,fun ℓ _ hl hs hd _ _ _ _ hk ↦ (hb ℓ hl hs hd hk).primitive hU⟩

end CharacterPair
end BUFM.PositiveBG

end
end
