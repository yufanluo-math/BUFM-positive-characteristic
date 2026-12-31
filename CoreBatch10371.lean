import CoreBatch10327
import CoreBatch10367
import CoreBatch00282
import CoreBatch10368


-- Positive.TheLabelledPeriodsOfTheSemistableSubquotients
section



/-! # The labelled periods at the subquotients of a semistable realization -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F] [Normal ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {ψ : G →* ℚ_[p]ˣ}
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

structure LabelledComparison (Y : Description κ ν Φ M)
    (s : G →* Matrix (Fin n) (Fin n) F) (u₁ : I →* G) (ψ : G →* ℚ_[p]ˣ)
    (S : I → R →ₐ[ℚ_[p]] R) (c : I → R)
    (F₀ : IntermediateField ℚ_[p] (A p))
    (d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p) where
  characters : Labels F₀ d S c u₁ ψ F (finrank ℚ_[p] Y.X.E)
  restrict : I →* Y.X.H
  locally : IsLocallyConstant restrict
  unramified : ∀ t, (restrict t).val.restrictNormal Y.X.K = 1
  model : G →* Matrix (Numbered.{u} n) (Numbered.{u} n) Y.X.E
  realizes : ∀ g, (algebraMap Y.X.E F).mapMatrix (model g) = reorder Equiv.ulift.{u}.symm s g
  objects : Y.subobjects ≃o {V : Submodule Y.X.E (Numbered.{u} n → Y.X.E) // Weil.Stable model V}
  dimension : ∀ C : Y.subobjects, finrank Y.X.K C.val =
    finrank ℚ_[p] Y.X.E * finrank Y.X.E (objects C).val
  line : ∀ (C D : Y.subobjects) (δ : G →* Y.X.E), C ≤ D →
    finrank Y.X.E (objects D).val = finrank Y.X.E (objects C).val + 1 →
    Weil.ByScalar model (objects C).val (objects D).val δ →
    let χ := (algebraMap Y.X.E F).toMonoidHom.comp δ
    characters.recorded χ ∧
    (∀ j : ℕ, finrank Y.X.L (Y.onQuotient C.val D.val j) = characters.level χ j) ∧
    Nonempty (Y.PeriodMap S c (χ.comp u₁) restrict C D)

def LabelledComparison.bases (D : Y.LabelledComparison s u₁ ψ S c F₀ d)
    (hc : Covers F₀ d) (he : ∀ g, (ψ (u₁ g)).val = algebraMap ℤ_[p] ℚ_[p] (χ (d g)).val)
    (hs : senRational) (ht : hyodo) : Y.Comparisons s u₁ ψ S c where
  characters := D.characters.table hc he hs ht Module.finrank_pos
  restrict := D.restrict
  locally := D.locally
  unramified := D.unramified
  model := D.model
  realizes := D.realizes
  objects := D.objects
  dimension := D.dimension
  line := D.line

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ReadingTheFiltrationFromCompletedPeriods
section


/-! # The character system and its filtration at a realized character -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]
open BUFM.Periods.Weil.Splitting.Spectral.CharacterPeriods
variable [TopologicalSpace I] {H R : Type u} [Group H] [CommRing R] [Algebra ℚ_[p] R]
    [Algebra ℚ_[p] F] {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {u₁ : I →* H} {ψ : H →* ℚ_[p]ˣ}
    {m : ℕ}
namespace LabelFields
variable (Z : LabelFields F₀ F m) {δ : H →* F} {i : Fin m} {n : ℤ}

variable [TopologicalSpace F] [T1Space F] [ContinuousMul F]
    (he : ∀ g, (ψ (u₁ g)).val = algebraMap ℤ_[p] ℚ_[p] (χ (d g)).val)
    (hc : Continuous ((scalarCyc F ψ).comp u₁))
    (ht : TatePeriod S (fun g ↦ ψ (u₁ g)))

include he hc ht

def labels (c : I → R) : Labels F₀ d S c u₁ ψ F m where
  top := inferInstance
  hausdorff := inferInstance
  recorded δ := Z.Admits d S c u₁ δ ∧ ∀ g, δ (u₁ g) ∈ Z.coeff
  weight δ := Z.weight d (δ.comp u₁)
  tate _ h := ⟨Z.closed he hc ht h.1,fun g ↦
    Z.coeff.mul_mem (h.2 g) (Z.coeff.algebraMap_mem (ψ (u₁ g)).val)⟩
  continuous _ h := h.1.1
  comparison _ h := h.1.2.1
  labelled i := by
    refine ⟨Z.field i,Z.contains i,Z.finite i,Z.embed i,?_⟩
    intro δ h
    obtain ⟨a,ha,hp⟩ := Z.has h.1 i
    exact ⟨a,ha,hp,Z.simultaneous h.1 h.2 i a ha⟩

theorem level (h : Z.Admits d S c u₁ δ) (hv : hyodo) (hb : Covers F₀ d)
    (w : Fin m → ℤ) (hw : ∀ i, Z.At d (δ.comp u₁) i (w i)) (j : ℤ) :
    (Z.labels he hc ht c).level δ j = (Finset.univ.filter (fun i ↦ j ≤ w i)).card := by
  unfold Labels.level
  congr 1
  apply Finset.filter_congr
  intro i _
  change j ≤ Z.weight d (δ.comp u₁) i ↔ _
  rw [Z.unique hv hb (Z.has h i) (hw i)]

end LabelFields
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.IndividualPeriodsOnActualSubquotients
section





/-! # Only the actual line subquotients and their periods -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F] [Normal ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {ψ : G →* ℚ_[p]ˣ}
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

variable [TopologicalSpace F]

structure LineComparison (Y : Description κ ν Φ M)
    (s : G →* Matrix (Fin n) (Fin n) F) (u₁ : I →* G)
    (S : I → R →ₐ[ℚ_[p]] R) (c : I → R)
    (F₀ : IntermediateField ℚ_[p] (A p))
    (d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p) where
  restrict : I →* Y.X.H
  locally : IsLocallyConstant restrict
  unramified : ∀ t, (restrict t).val.restrictNormal Y.X.K = 1
  continuous : ∀ i j, Continuous (fun g ↦ s (u₁ g) i j)
  model : G →* Matrix (Numbered.{u} n) (Numbered.{u} n) Y.X.E
  realizes : ∀ g, (algebraMap Y.X.E F).mapMatrix (model g) = reorder Equiv.ulift.{u}.symm s g
  objects : Y.subobjects ≃o {V : Submodule Y.X.E (Numbered.{u} n → Y.X.E) // Weil.Stable model V}
  dimension : ∀ C : Y.subobjects, finrank Y.X.K C.val =
    finrank ℚ_[p] Y.X.E * finrank Y.X.E (objects C).val
  line : ∀ (C D : Y.subobjects) (δ : G →* Y.X.E), C ≤ D →
    finrank Y.X.E (objects D).val = finrank Y.X.E (objects C).val + 1 →
    Weil.ByScalar model (objects C).val (objects D).val δ →
    let χ := (algebraMap Y.X.E F).toMonoidHom.comp δ
    (∃ w : (Y.X.E →ₐ[ℚ_[p]] A p) → ℤ,
      (∀ σ, CoefficientLabels.has F₀ d (δ.comp u₁) σ (w σ)) ∧
      ∀ j : ℕ, finrank Y.X.L (Y.onQuotient C.val D.val j) =
        (Finset.univ.filter (fun i ↦ (j:ℤ) ≤ w i)).card) ∧
    Nonempty (Y.PeriodMap S c (χ.comp u₁) restrict C D)


namespace LineComparison
variable [IsTopologicalRing F] (D : Y.LineComparison s u₁ S c F₀ d)

omit [Nontrivial R] in
theorem continuous_line {C B : Y.subobjects} {δ : G →* Y.X.E}
    (h : C ≤ B) (hd : finrank Y.X.E (D.objects B).val =
      finrank Y.X.E (D.objects C).val + 1)
    (hδ : Weil.ByScalar D.model (D.objects C).val (D.objects B).val δ) :
    Continuous (((algebraMap Y.X.E F).toMonoidHom.comp δ).comp u₁) := by
  apply hδ.continuous (D.objects.monotone h) hd (algebraMap Y.X.E F)
  intro i j
  change Continuous (fun g ↦ (algebraMap Y.X.E F).mapMatrix (D.model (u₁ g)) i j)
  simp only [D.realizes]
  exact D.continuous i.down j.down

end LineComparison
end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheCharacterTableFromActualLines
section


/-! # Recovering the characters and their labels from actual subquotients -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace Spectral.Description
open Isobaric CharacterPeriods
variable {F ι G I : Type u} [Field F] [Fintype ι] [DecidableEq ι] [Group G] [Group I]
    {n p q : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F} {ν : Slope F q}
    [Algebra ℚ_[p] F] [Normal ℚ_[p] F]
    {M Φ : Matrix (Fin n) (Fin n) F} {r : G →* Matrix ι ι F}
    {s : G →* Matrix (Fin n) (Fin n) F} {u₁ : I →* G} {ε : I → F}
    {Y : Description κ ν Φ M}
variable [TopologicalSpace I] {R : Type u} [CommRing R] [Nontrivial R] [Algebra ℚ_[p] R]
    {S : I → R →ₐ[ℚ_[p]] R} {c : I → R} {ψ : G →* ℚ_[p]ˣ}
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {F₀ : IntermediateField ℚ_[p] (BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.A p)}
    {d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p}

variable [TopologicalSpace F]

variable [IsTopologicalRing F] [T1Space F]

variable [IsAlgClosed F] [FiniteDimensional ℚ_[p] F₀]

def LineComparison.fields (_D : Y.LineComparison s u₁ S c F₀ d) :
    LabelFields F₀ F (finrank ℚ_[p] Y.X.E) :=
  CoefficientLabels.labels F Y.X.E F₀

def LineComparison.labelled (D : Y.LineComparison s u₁ S c F₀ d)
    (he : ∀ g, (ψ (u₁ g)).val = algebraMap ℤ_[p] ℚ_[p] (χ (d g)).val)
    (hc : Continuous ((scalarCyc F ψ).comp u₁))
    (ht : TatePeriod S (fun g ↦ ψ (u₁ g))) (hv : hyodo) (hb : Covers F₀ d) :
    Y.LabelledComparison s u₁ ψ S c F₀ d where
  characters := D.fields.labels he hc ht c
  restrict := D.restrict
  locally := D.locally
  unramified := D.unramified
  model := D.model
  realizes := D.realizes
  objects := D.objects
  dimension := D.dimension
  line := by
    intro C B δ h hd hδ
    let ρ := (algebraMap Y.X.E F).toMonoidHom.comp δ
    obtain ⟨⟨w,hw,hl⟩,⟨Z⟩⟩ := D.line C B δ h hd hδ
    have hn : finrank Y.X.K B.val = finrank Y.X.K C.val + finrank ℚ_[p] Y.X.E := by
      rw [D.dimension,D.dimension,hd,mul_add,mul_one]
    let X := Z.line h hn D.unramified
    let l := CoefficientLabels.list p Y.X.E
    have hw' (i) : D.fields.At d (ρ.comp u₁) i ((w ∘ l) i) :=
      CoefficientLabels.has.atLabel F (i:=i) (hw (l i))
    have hr : D.fields.Admits d S c u₁ ρ :=
      ⟨D.continuous_line h hd hδ,⟨X.realized,X.basis_action D.locally⟩,
        fun i ↦ ⟨(w ∘ l) i,hw' i⟩⟩
    exact ⟨⟨hr,fun g ↦ ⟨δ (u₁ g),rfl⟩⟩,fun j ↦ ((hl j).trans (CoefficientLabels.count w j)).trans
      (D.fields.level he hc ht hr hv hb (w ∘ l) hw' j).symm,⟨Z⟩⟩

end Spectral.Description
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.OneFixingSubgroupForAllCoefficientEmbeddings
section



/-! # One fixing group for every embedding of a normal coefficient field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 530000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {I F E : Type u} [Group I] [Field F] [Field E]
    {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
namespace RationalWeights

variable [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [Normal ℚ_[p] E]
    {δ : I →* E}

def fixes (F₀ : IntermediateField ℚ_[p] (A p)) (E : Type u) [Field E] [Algebra ℚ_[p] E]
    (g : G p) : Prop :=
  g ∈ F₀.fixingSubgroup ∧ ∀ (τ : E →ₐ[ℚ_[p]] A p) x, g (τ x) = τ x

omit [FiniteDimensional ℚ_[p] E] in
theorem fixes_of_one {g : G p} {σ : E →ₐ[ℚ_[p]] A p}
    (h : g ∈ (CoefficientLabels.field F₀ σ).fixingSubgroup) : fixes F₀ E g := by
  have he := (IntermediateField.mem_fixingSubgroup_iff _ _).mp h
  refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    (fun x hx ↦ he x (le_sup_left (a:=F₀) (b:=σ.fieldRange) hx)),?_⟩
  intro τ x
  letI := σ.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ_[p] E (A p) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (σ.commutes a).symm
  have hτ : τ x ∈ σ.fieldRange :=
    ⟨τ.restrictNormal E x,τ.restrictNormal_commutes E x⟩
  exact he _ (show τ x ∈ F₀ ⊔ σ.fieldRange from (show σ.fieldRange ≤ F₀ ⊔ σ.fieldRange from le_sup_right) hτ)

def rational (F₀ : IntermediateField ℚ_[p] (A p)) (d : I →* G p) (δ : I →* E)
    (w : (E →ₐ[ℚ_[p]] A p) → ℤ) :=
  ∃ B : Cp.{0} p,
    letI := ((emb B).comp (algebraMap ℚ_[p] (A p))).toAlgebra
    ∃ f : Basis (E →ₐ[ℚ_[p]] A p) B.C (E →ₗ[ℚ_[p]] B.C),
      ∀ g, fixes F₀ E (d g) → ∀ i v,
        f i (δ g * v) = factor B (d g) (-w i) * operation B (d g) (f i v)

end RationalWeights
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.TheLabelledWeightsOfOneRationalHodgeTateBasis
section


/-! # Matching the weights of rational forms with the embeddings of the coefficient field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 530000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {I F E : Type u} [Group I] [Field F] [Field E]
    {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
namespace RationalWeights

variable [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [Normal ℚ_[p] E]
    {δ : I →* E}

theorem rational.labelled {w : (E →ₐ[ℚ_[p]] A p) → ℤ} (h : rational F₀ d δ w) :
    ∃ π : Equiv.Perm (E →ₐ[ℚ_[p]] A p),
      ∀ σ, CoefficientLabels.has F₀ d δ σ (w (π σ)) := by
  obtain ⟨B,hB⟩ := h
  letI := ((emb B).comp (algebraMap ℚ_[p] (A p))).toAlgebra
  let i : A p →ₐ[ℚ_[p]] B.C := ⟨emb B,fun _ ↦ rfl⟩
  obtain ⟨f,hf⟩ := hB
  obtain ⟨π,hπ⟩ := pair_bases (embeddingBasis i E) f
  refine ⟨π,fun σ ↦ ⟨B,_,inv_ne_zero (hπ σ),?_⟩⟩
  intro g hg
  have hfix := fixes_of_one hg
  have he (τ : E →ₐ[ℚ_[p]] A p) (x : E) :
      operation B (d g) (i (τ x)) = i (τ x) :=
    (on_base _ _ _).trans (congrArg (emb B) (hfix.2 τ x))
  exact inverse_eigen (hπ σ) (i (σ (δ g))) _ (operation B (d g))
    (coordinates i (f (π σ)) (δ g) _ (operation B (d g)) he (hf g hfix (π σ)) σ)

theorem rational.filtered {w : (E →ₐ[ℚ_[p]] A p) → ℤ} (h : rational F₀ d δ w) :
    ∃ w' : (E →ₐ[ℚ_[p]] A p) → ℤ,
      (∀ σ, CoefficientLabels.has F₀ d δ σ (w' σ)) ∧
      ∀ j : ℤ, (Finset.univ.filter (fun i ↦ j ≤ w' i)).card =
        (Finset.univ.filter (fun i ↦ j ≤ w i)).card := by
  obtain ⟨π,hπ⟩ := h.labelled
  exact ⟨w ∘ π,hπ,card_ge w π⟩

end RationalWeights
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.AOneDimensionalQuotientOverTheRationalBase
section



/-! # One-dimensional quotient coordinates after restriction of scalars -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 530000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {I F E : Type u} [Group I] [Field F] [Field E]
    {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
namespace RationalWeights

open BUFM.Periods.Weil
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {U V : Submodule E (ι → E)} {r : G →* Matrix ι ι E}
    {δ : G →* E}

variable [Algebra ℚ_[p] E]

abbrev piece (M N : Submodule ℚ_[p] (ι → E)) :=
  N ⧸ M.comap N.subtype

def slot (M N : Submodule ℚ_[p] (ι → E)) :
    N →ₗ[ℚ_[p]] piece M N :=
  (M.comap N.subtype).mkQ

omit [DecidableEq ι] in
theorem identify (h : U ≤ V) (hd : finrank E V = finrank E U + 1) :
    ∃ (e : E ≃ₗ[ℚ_[p]] piece (U.restrictScalars ℚ_[p]) (V.restrictScalars ℚ_[p]))
      (v : ι → E), ∀ a : E, ∃ x : V.restrictScalars ℚ_[p],
      x.val = a • v ∧ slot (U.restrictScalars ℚ_[p]) (V.restrictScalars ℚ_[p]) x = e a := by
  let M := U.restrictScalars ℚ_[p]
  let N := V.restrictScalars ℚ_[p]
  obtain ⟨v,hv,hn⟩ := one_more h hd
  let L : E →ₗ[ℚ_[p]] N :=
    (LinearMap.toSpanSingleton E V (⟨v,hv⟩ : V)).restrictScalars ℚ_[p]
  let f := (slot M N).comp L
  have hf : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro x hx
      have hu : x • v ∈ U := (Submodule.Quotient.mk_eq_zero (M.comap N.subtype)).mp hx
      by_contra hx'
      exact hn ((U.smul_mem_iff hx').mp hu)
    intro z
    obtain ⟨w,rfl⟩ := (M.comap N.subtype).mkQ_surjective z
    obtain ⟨a,ha⟩ := modulo h hd hv hn w.val w.prop
    exact ⟨a,((Submodule.Quotient.eq (M.comap N.subtype) (x := w) (y := L a)).mpr ha).symm⟩
  exact ⟨LinearEquiv.ofBijective f hf,v,fun a ↦ ⟨L a,rfl,rfl⟩⟩

theorem on_slot (h : ByScalar r U V δ) (g : G) (x y : V.restrictScalars ℚ_[p])
    (he : y.val = r g *ᵥ x.val) (z : V.restrictScalars ℚ_[p])
    (hz : z.val = δ g • x.val) :
    slot (U.restrictScalars ℚ_[p]) (V.restrictScalars ℚ_[p]) y = slot (U.restrictScalars ℚ_[p]) (V.restrictScalars ℚ_[p]) z := by
  apply (Submodule.Quotient.eq ((U.restrictScalars ℚ_[p]).comap (V.restrictScalars ℚ_[p]).subtype) (x := y) (y := z)).mpr
  change y.val - z.val ∈ U
  rw [he,hz]
  exact h g _ x.prop

end RationalWeights
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.RationalHodgeTateDataForAnArbitrarySubquotient
section


/-! # Rational Hodge–Tate comparison for a subquotient after finite base change -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 530000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {I F E : Type u} [Group I] [Field F] [Field E]
    {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
namespace RationalWeights

open BUFM.Periods.Weil
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {U V : Submodule E (ι → E)} {r : G →* Matrix ι ι E}
    {δ : G →* E}

variable [Algebra ℚ_[p] E]

variable {H : Type u} [Group H] {u₁ : I →* G} {π : G →* H} {m : ℕ → ℕ}

def onPiece (d : I →* BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.G p)
    (u₁ : I →* G) (r : G →* Matrix ι ι E) (π : G →* H)
    (M N : Submodule ℚ_[p] (ι → E)) (m : ℕ → ℕ) : Prop :=
  ∃ B : Cp.{0} p,
    letI := ((emb B).comp (algebraMap ℚ_[p] (A p))).toAlgebra
    ∃ (J : Type u) (_ : Fintype J) (w : J → ℤ)
      (f : Basis J B.C (piece M N →ₗ[ℚ_[p]] B.C)),
      (∀ (g : I), π (u₁ g) = 1 → ∀ i (x y : N), y.val = r (u₁ g) *ᵥ x.val →
        f i (slot M N y) = factor B (d g) (-w i) * operation B (d g) (f i (slot M N x))) ∧
      ∀ j : ℕ, m j = (Finset.univ.filter (fun t ↦ (j : ℤ) ≤ w t)).card

theorem recount {J J' : Type*} [Fintype J] [Fintype J'] (w : J → ℤ) (a : J ≃ J')
    (j : ℤ) :
    (Finset.univ.filter (fun t ↦ j ≤ w t)).card =
      (Finset.univ.filter (fun t ↦ j ≤ (w ∘ a.symm) t)).card := by
  refine Finset.card_bij' (fun t _ ↦ a t) (fun t _ ↦ a.symm t) ?_ ?_
    (fun t _ ↦ a.symm_apply_apply t) (fun t _ ↦ a.apply_symm_apply t)
  · simp
  · simp

end RationalWeights
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.ReadingTheRationalComparisonOnAScalarQuotient
section


/-! # Extracting the rational forms of a one-dimensional coefficient quotient -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 530000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {I F E : Type u} [Group I] [Field F] [Field E]
    {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
namespace RationalWeights

open BUFM.Periods.Weil
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {U V : Submodule E (ι → E)} {r : G →* Matrix ι ι E}
    {δ : G →* E}

variable [Algebra ℚ_[p] E]

variable {H : Type u} [Group H] {u₁ : I →* G} {π : G →* H} {m : ℕ → ℕ}

variable [FiniteDimensional ℚ_[p] E]

theorem onPiece.rational_line
    (h : onPiece d u₁ r π (U.restrictScalars ℚ_[p]) (V.restrictScalars ℚ_[p]) m)
    (hUV : U ≤ V) (hd : finrank E V = finrank E U + 1) (hv : Stable r V)
    (hs : ByScalar r U V δ) (hk : ∀ g, fixes F₀ E (d g) → π (u₁ g) = 1) :
    ∃ w : (E →ₐ[ℚ_[p]] A p) → ℤ, rational F₀ d (δ.comp u₁) w ∧
      ∀ j : ℕ, m j = (Finset.univ.filter (fun t ↦ (j : ℤ) ≤ w t)).card := by
  obtain ⟨B,hB⟩ := h
  letI := ((emb B).comp (algebraMap ℚ_[p] (A p))).toAlgebra
  let b : A p →ₐ[ℚ_[p]] B.C := ⟨emb B,fun _ ↦ rfl⟩
  obtain ⟨J,tJ,w,f,he,hm⟩ := hB
  obtain ⟨e,v,hv'⟩ := identify (p := p) hUV hd
  let f' := f.map (LinearEquiv.congrLeft B.C B.C e.symm)
  let a : J ≃ (E →ₐ[ℚ_[p]] A p) := Fintype.equivOfCardEq
    ((finrank_eq_card_basis f').symm.trans (finrank_eq_card_basis (embeddingBasis b E)))
  refine ⟨w ∘ a.symm,⟨B,f'.reindex a,?_⟩,fun j ↦ (hm j).trans (recount w a j)⟩
  intro g hg i x
  rw [Basis.reindex_apply]
  dsimp only [f', Basis.map_apply]
  change f (a.symm i) (e (δ (u₁ g) * x)) =
    factor B (d g) (-w (a.symm i)) * operation B (d g) (f (a.symm i) (e x))
  obtain ⟨X,hX,hx⟩ := hv' x
  obtain ⟨Z,hZ,hz⟩ := hv' (δ (u₁ g) * x)
  let T : V.restrictScalars ℚ_[p] := ⟨r (u₁ g) *ᵥ X.val,hv _ _ X.prop⟩
  have ht := on_slot hs (u₁ g) X T rfl Z (by rw [hZ,hX,MulAction.mul_smul])
  rw [← hz,← ht,← hx]
  exact he g (hk g hg) (a.symm i) X T rfl

end RationalWeights
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.CountingTheLabelsOfASemistableScalarQuotient
section


/-! # The labelled multiplicities of a scalar quotient from rational comparison -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 530000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {I F E : Type u} [Group I] [Field F] [Field E]
    {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
namespace RationalWeights

open BUFM.Periods.Weil
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {U V : Submodule E (ι → E)} {r : G →* Matrix ι ι E}
    {δ : G →* E}

variable [Algebra ℚ_[p] E]

variable {H : Type u} [Group H] {u₁ : I →* G} {π : G →* H} {m : ℕ → ℕ}

variable [FiniteDimensional ℚ_[p] E] [Normal ℚ_[p] E]

theorem onPiece.labels
    (h : onPiece d u₁ r π (U.restrictScalars ℚ_[p]) (V.restrictScalars ℚ_[p]) m)
    (hUV : U ≤ V) (hd : finrank E V = finrank E U + 1) (hv : Stable r V)
    (hs : ByScalar r U V δ) (hk : ∀ g, fixes F₀ E (d g) → π (u₁ g) = 1) :
    ∃ w : (E →ₐ[ℚ_[p]] A p) → ℤ,
      (∀ σ, CoefficientLabels.has F₀ d (δ.comp u₁) σ (w σ)) ∧
      ∀ j : ℕ, m j = (Finset.univ.filter (fun t ↦ (j : ℤ) ≤ w t)).card := by
  obtain ⟨w,hw,hm⟩ := h.rational_line hUV hd hv hs hk
  obtain ⟨w',hw',he⟩ := hw.filtered
  exact ⟨w',hw',fun j ↦ (hm j).trans (he j).symm⟩

end RationalWeights
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.RestrictingARationalHodgeTateComparisonToAnySubgroup
section


/-! # Restricting a rational comparison to a subgroup -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 530000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {I F E : Type u} [Group I] [Field F] [Field E]
    {F₀ : IntermediateField ℚ_[p] (A p)} {d : I →* G p}
namespace RationalWeights

open BUFM.Periods.Weil
variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {U V : Submodule E (ι → E)} {r : G →* Matrix ι ι E}
    {δ : G →* E}

variable [Algebra ℚ_[p] E]

variable {H : Type u} [Group H] {u₁ : I →* G} {π : G →* H} {m : ℕ → ℕ}

theorem onPiece.along {M N : Submodule ℚ_[p] (ι → E)}
    (h : onPiece d u₁ r π M N m) {I' : Type u} [Group I'] (l : I' →* I) :
    onPiece (d.comp l) (u₁.comp l) r π M N m := by
  obtain ⟨B,hB⟩ := h
  letI := ((emb B).comp (algebraMap ℚ_[p] (A p))).toAlgebra
  obtain ⟨J,tJ,w,f,he,hm⟩ := hB
  exact ⟨B,J,tJ,w,f,fun t ↦ he (l t),hm⟩

end RationalWeights
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end
