import CoreBatch10385
import CoreBatch10386
import CoreBatch10317


-- Positive.FermatComparisonOnInclusionsBeforeScalarExtension
section



/-! # The Fermat fibre with comparison on rational inclusions -/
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
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

open Weil.Splitting.CrystalInput

def functorialAtFermat (Z : Crystalline.RationalPeriods ℚ_[p] G) (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
  ∀ {J : Type u} [Fintype J] [DecidableEq J]
    (P : Dwork.DualPair.Integral.Frame (combination u c l) J)
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (V : G →* GL J E), (∀ g, r g * P.U = P.U * (V g).val) →
  ∀ (d : J ≃ Fin (Fintype.card J)) (k : ℤ) (a : ℕ → E),
    ((X.q : E) ^ k) • X.full.Φ.val * F.U = F.U * diagonal (fun i ↦ a (d i).val) →
    let W := fun x ↦ Graded.filtration (X.lift x) (X.hodge x).w F.U d
    ∀ h : consecutive W k,
    ∃ (C : Period (normalized W k h) X.ν) (Y : Weil.Splitting.CrystalInput.ResidueData p C a), X.q = p ^ C.f ∧
      Y.withMaps Z
        (Isobaric.tensor ((Units.coeHom E).comp (ε ^ (-k))) ((Units.coeHom _).comp V))

theorem functorialAtFermat.integer {Z : Crystalline.RationalPeriods ℚ_[p] G} {X : CommonFibre p e E} (h : X.functorialAtFermat Z u r ε) :
    X.integerAtFermat Z u r ε := by
  intro c l J _ _ P F V hV d k a ha W hd
  obtain ⟨C,Y,hq,hz⟩ := h c l P F V hV d k a ha hd
  exact ⟨C,Y,hq,Y.fromMaps hz⟩

end CommonFibre

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.NormalCoefficientFieldOfFiniteMatrixFamilies
section



/-! # Finite Galois fields for finite collections of matrices -/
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
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

open Weil.Splitting.CrystalInput

namespace Coefficients
variable {K : Type v} [Field K] [Algebra K E]
    {I J : Type u} [Fintype J] [DecidableEq J]


open IntermediateField
omit [IsAlgClosed E] in
theorem finite_normal [CharZero K] [IsAlgClosure K E] {S : Set E} (h : S.Finite) :
    ∃ B : IntermediateField K E, FiniteDimensional K B ∧ IsGalois K B ∧ S ⊆ B := by
  haveI := IsAlgClosure.isAlgebraic (R:=K) (K:=E)
  haveI := IsAlgClosure.isAlgClosed (R:=K) (K:=E)
  haveI := h.to_subtype
  let B := IntermediateField.adjoin K S
  haveI : FiniteDimensional K B := IntermediateField.finiteDimensional_adjoin
    (fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  let C := normalClosure K B E
  haveI : FiniteDimensional K C := by unfold C; infer_instance
  haveI : IsGalois K C := by unfold C; infer_instance
  exact ⟨C,inferInstance,inferInstance,fun _ hx ↦ le_normalClosure B (subset_adjoin K S hx)⟩

omit [IsAlgClosed E] [Fintype J] [DecidableEq J] in
def entries (M : Matrix I J E) : Set E := Set.range fun t : I × J ↦ M t.1 t.2

omit [IsAlgClosed E] [Field E] [DecidableEq J] in
theorem entries_finite [Fintype I] (M : Matrix I J E) :
    (entries M).Finite := Set.finite_range _

omit [IsAlgClosed E] [Field E] [Fintype J] [DecidableEq J] in
theorem in_entries (M : Matrix I J E) (i : I) (j : J) :
    M i j ∈ entries M := ⟨(i,j), rfl⟩

omit [IsAlgClosed E] [Fintype J] [DecidableEq J] in
theorem mul_entries [Fintype I] {L : Type u} {B : IntermediateField K E}
    {M : Matrix L I E} {N : Matrix I J E} (hM : entries M ⊆ B) (hN : entries N ⊆ B) :
    entries (M * N) ⊆ B := by
  rintro _ ⟨⟨i,j⟩,rfl⟩
  change (M * N) i j ∈ B
  rw [Matrix.mul_apply]
  exact B.sum_mem fun t _ ↦ B.mul_mem (hM (in_entries _ _ _)) (hN (in_entries _ _ _))

end Coefficients
end CommonFibre
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.DescentOfAllMatricesOfARepresentationToTheSameField
section


/-! # Restriction of scalars of representation matrices in a single subfield -/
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
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

open Weil.Splitting.CrystalInput

namespace Coefficients
variable {K : Type v} [Field K] [Algebra K E]
    {I J : Type u} [Fintype J] [DecidableEq J]


omit [IsAlgClosed E] in
theorem descend (B : IntermediateField K E) (V : G →* Matrix J J E)
    (h : ∀ g, entries (V g) ⊆ B) :
    ∃ A : G →* Matrix J J B, ∀ g, (algebraMap B E).mapMatrix (A g) = V g := by
  let A : G → Matrix J J B := fun g ↦ Matrix.of fun i j ↦ ⟨V g i j, h g (in_entries _ _ _)⟩
  have ha (g : G) : (algebraMap B E).mapMatrix (A g) = V g := rfl
  have hi : Function.Injective ((algebraMap B E).mapMatrix : Matrix J J B →+* Matrix J J E) := by
    intro x y hxy
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun M : Matrix J J E ↦ M i j) hxy)
  refine ⟨⟨⟨A, hi ?_⟩, fun g h ↦ hi ?_⟩, ha⟩
  · rw [ha,map_one,map_one]
  · change (algebraMap B E).mapMatrix (A (g*h)) = (algebraMap B E).mapMatrix (A g * A h)
    rw [ha,map_mul,map_mul,ha,ha]

omit [IsAlgClosed E] [Fintype J] [DecidableEq J] in
theorem scaled_entries {B : IntermediateField K E} {M : Matrix I J E}
    {c : E} (hc : c ∈ B) (h : entries M ⊆ B) : entries (c • M) ⊆ B := by
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact B.mul_mem hc (h (in_entries M i j))

end Coefficients
end CommonFibre
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheFiniteFrameDataAtTheFermatReduction
section


/-! # One field for the two projector frames and the labelled filtrations -/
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
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

open Weil.Splitting.CrystalInput

namespace Coefficients
variable {K : Type v} [Field K] [Algebra K E]
    {I J : Type u} [Fintype J] [DecidableEq J]


variable {c : E} {l : symmetry (labels D e) E → E}
    (P : Dwork.DualPair.Integral.Frame (combination u c l) J)
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (a : ℕ → E)

/-- All entries of both frames and of the moving filtration are fixed before
restricting the action to the projected summand. Only the first dim J
entries of the list of Frobenius eigenvalues are used. -/
structure DefinedOver (B : IntermediateField K E) : Prop where
  coefficient : c ∈ B
  character : ∀ z, l z ∈ B
  betti : ∀ z, entries (u z) ⊆ B
  crystalline : ∀ z, entries (X.onCrystal z) ⊆ B
  inclusion : entries P.U ⊆ B
  left : entries P.L ⊆ B
  columns : entries F.U ⊆ B
  retraction : entries F.L ⊆ B
  frobenius : entries X.full.Φ.val ⊆ B
  values : ∀ i : Fin (Fintype.card J), a i.val ∈ B
  lifts : ∀ x, entries (X.lift x).U ⊆ B
  coordinates : ∀ x, entries (X.lift x).L ⊆ B

end Coefficients
end CommonFibre
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.ASingleNormalFieldForBothSidesOfTheFermatComparison
section


/-! # Simultaneous finite Galois descent for all the comparison data -/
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
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

open Weil.Splitting.CrystalInput

namespace Coefficients
variable {K : Type v} [Field K] [Algebra K E]
    {I J : Type u} [Fintype J] [DecidableEq J]


variable {c : E} {l : symmetry (labels D e) E → E}
    (P : Dwork.DualPair.Integral.Frame (combination u c l) J)
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (a : ℕ → E)


omit [IsAlgClosed E] in
theorem one_field [CharZero K] [IsAlgClosure K E] :
    ∃ B : IntermediateField K E, FiniteDimensional K B ∧ IsGalois K B ∧
      DefinedOver X P F a B := by
  have h₁ := ((Set.finite_singleton c).union (Set.finite_range l)).union
    ((Set.finite_iUnion (fun z ↦ entries_finite (u z))).union
      (Set.finite_iUnion (fun z ↦ entries_finite (X.onCrystal z))))
  have h₂ := ((entries_finite P.U).union (entries_finite P.L)).union
    ((entries_finite F.U).union (entries_finite F.L))
  have h₃ := (entries_finite X.full.Φ.val).union
    (Set.finite_range (fun i : Fin (Fintype.card J) ↦ a i.val))
  have h₄ := (Set.finite_iUnion (fun x ↦ entries_finite (X.lift x).U)).union
    (Set.finite_iUnion (fun x ↦ entries_finite (X.lift x).L))
  obtain ⟨B,hf,hg,h⟩ := finite_normal (K := K) ((h₁.union h₂).union (h₃.union h₄))
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff, Set.range_subset_iff,
    Set.singleton_subset_iff] at h
  rcases h with ⟨⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,⟨h₅,h₆⟩,h₇,h₈⟩,⟨h₉,h₁₀⟩,h₁₁,h₁₂⟩
  exact ⟨B,hf,hg,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩

end Coefficients
end CommonFibre
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.MatrixEntriesOfTheTwistedFermatSummandOverTheCommonField
section


/-! # Descent of the twisted representation through a fixed retraction -/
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
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

open Weil.Splitting.CrystalInput

namespace Coefficients
variable {K : Type v} [Field K] [Algebra K E]
    {I J : Type u} [Fintype J] [DecidableEq J]


variable {c : E} {l : symmetry (labels D e) E → E}
    (P : Dwork.DualPair.Integral.Frame (combination u c l) J)
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (a : ℕ → E)


omit [IsAlgClosed E] in
theorem DefinedOver.restrict {B : IntermediateField K E} (h : DefinedOver X P F a B)
    (hr : ∀ g, entries (r g) ⊆ B) (hε : ∀ g, (ε g).val ∈ B)
    (V : G →* GL J E) (hV : ∀ g, r g * P.U = P.U * (V g).val) (k : ℤ) :
    ∃ A : G →* Matrix J J B,
      (∀ g, ((ε g).val ^ (-k)) • (r g * P.U) = P.U * (algebraMap B E).mapMatrix (A g)) ∧
      ∀ g, (algebraMap B E).mapMatrix (A g) =
        Isobaric.tensor ((Units.coeHom E).comp (ε ^ (-k))) ((Units.coeHom _).comp V) g := by
  let R := Isobaric.tensor ((Units.coeHom E).comp (ε ^ (-k))) ((Units.coeHom _).comp V)
  have hR (g : G) : R g = (ε g).val ^ (-k) • (V g).val := by
    change ((ε g)^(-k)).val • (V g).val = _
    rw [Units.val_zpow_eq_zpow_val]
  have hB (g : G) : entries (R g) ⊆ B := by
    rw [hR]
    apply scaled_entries (B.pow_mem (hε g) (-k))
    have he : P.L * (r g * P.U) = (V g).val := by
      rw [hV,← Matrix.mul_assoc,P.lu,Matrix.one_mul]
    rw [← he]
    exact mul_entries h.left (mul_entries (hr g) h.inclusion)
  obtain ⟨A,hA⟩ := descend B R hB
  refine ⟨A,fun g ↦ ?_,hA⟩
  rw [hA,hR,hV,Matrix.mul_smul]

end Coefficients
end CommonFibre
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.CrystallineComparisonByExtensionOfTheChosenFiniteCoefficientField
section


/-! # Extension of the same field of definition on rational coefficient objects -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

variable {p : ℕ} [Fact p.Prime] [IsAlgClosed F]
open Unramified BUFM.PositiveBG.Crystalline

namespace ResidueData
variable (Y : ResidueData p P a)

variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F} {Z : RationalPeriods ℚ_[p] G}

variable [Algebra ℚ_[p] F] {U : IntermediateField ℚ_[p] F}

def byExtension (Z : RationalPeriods ℚ_[p] G) (s : G →* Matrix ι ι U) : Prop :=
  letI := Y.base
  ∃ (ι₀ : P.K ≃ₐ[ℚ_[p]] Z.F) (j : U →ₐ[ℚ_[p]] Y.E),
    (∀ x : U, algebraMap Y.E F (j x) = (x : F)) ∧
    letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
    letI : Algebra ℚ_[p] Y.asSingle.assembled.E := Y.coeff
    Nonempty (Y.asSingle.assembled.Comparison AlgEquiv.refl Z (j.toRingHom.mapMatrix.toMonoidHom.comp s))

theorem byExtension.maps {s : G →* Matrix ι ι U}
    (h : Y.byExtension Z s) (h' : ∀ g, (algebraMap U F).mapMatrix (s g) = r g) :
    Y.withMaps Z r := by
  letI := Y.base
  obtain ⟨ι₀,j,hj,he⟩ := h
  refine ⟨ι₀,j.toRingHom.mapMatrix.toMonoidHom.comp s,fun g ↦ ?_,he⟩
  rw [← h' g]
  apply Matrix.ext
  intro x y
  exact hj (s g x y)

end ResidueData
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheSameProjectedCoordinatesAfterAnyCoefficientExtension
section



/-! # Extending the entries of a projected frame from its finite field of definition -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] [Algebra E F]
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {U : Matrix W J E} {L : Matrix J W E}

open BUFM.PositiveBG.AtCoefficient.CommonFibre.Coefficients
variable {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F] [Algebra ℚ_[p] E]
    {B : IntermediateField ℚ_[p] F}

def extended (j : B →ₐ[ℚ_[p]] E) (N : Matrix W J F) (h : entries N ⊆ B) : Matrix W J E :=
  Matrix.of fun i k ↦ j ⟨N i k,h (in_entries N i k)⟩

omit [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J] in
theorem extended_eq (j : B →ₐ[ℚ_[p]] E) (hj : ∀ x : B, algebraMap E F (j x) = (x:F))
    (N : Matrix W J F) (h : entries N ⊆ B) : (extended j N h).map (algebraMap E F) = N :=
  Matrix.ext fun i k ↦ hj ⟨N i k,h (in_entries N i k)⟩

def over (j : B →ₐ[ℚ_[p]] E) (hj : ∀ x : B, algebraMap E F (j x) = (x:F))
    (P : Frame A J) (hu : entries P.U ⊆ B) (hl : entries P.L ⊆ B) : Lift E P where
  inclusion := extended j P.U hu
  coordinates := extended j P.L hl
  up := extended_eq j hj _ _
  down := extended_eq j hj _ _
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.ComparisonOverTheProjectedSpaceIndependentOfBettiCoordinates
section



/-! # A single comparison on the image over a finite extension, before any choice of Betti frame -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

variable {p : ℕ} [Fact p.Prime] [IsAlgClosed F]
open Unramified BUFM.PositiveBG.Crystalline

namespace ResidueData
variable (Y : ResidueData p P a)

variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F} {Z : RationalPeriods ℚ_[p] G}

variable [Algebra ℚ_[p] F] {U : IntermediateField ℚ_[p] F}


open Projected BUFM.Dwork.DualPair.Integral BUFM.PositiveBG.AtCoefficient.CommonFibre.Coefficients
variable {W : Type u} [Fintype W] [DecidableEq W] {M : Matrix W W F}
    {R : G → Matrix W W F} {c : G → F}

def projected (Z : RationalPeriods ℚ_[p] G) (U : IntermediateField ℚ_[p] F)
    (M : Matrix W W F) (R : G → Matrix W W F) (c : G → F) : Prop :=
  letI := Y.base
  ∃ (ι₀ : P.K ≃ₐ[ℚ_[p]] Z.F) (j : U →ₐ[ℚ_[p]] Y.E),
    (∀ x : U, algebraMap Y.E F (j x) = (x : F)) ∧
    letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
    letI : Algebra ℚ_[p] Y.asSingle.assembled.E := Y.coeff
    letI : IsScalarTower ℚ_[p] Y.asSingle.assembled.E (space Y.E M) :=
      inferInstanceAs (IsScalarTower ℚ_[p] Y.E (space Y.E M))
    ∃ T : G → space Y.E M →ₗ[Y.E] space Y.E M,
      (∀ g x, view (T g x) = c g • (R g *ᵥ view x)) ∧
      Nonempty (Y.asSingle.assembled.LinearComparison AlgEquiv.refl Z T)
end ResidueData
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ComparisonOnAProjectedRepresentationDefinedOverAFiniteExtension
section


/-! # Crystalline comparison over a finite coefficient field for the twisted summand -/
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
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

open Weil.Splitting.CrystalInput

def finiteComparison [Algebra ℚ_[p] E]
    (Z : Crystalline.RationalPeriods ℚ_[p] G) (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
  ∀ {J : Type u} [Fintype J] [DecidableEq J]
    (P : Dwork.DualPair.Integral.Frame (combination u c l) J)
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (d : J ≃ Fin (Fintype.card J)) (k : ℤ) (a : ℕ → E),
    ((X.q : E) ^ k) • X.full.Φ.val * F.U = F.U * diagonal (fun i ↦ a (d i).val) →
    let W := fun x ↦ Graded.filtration (X.lift x) (X.hodge x).w F.U d
    ∀ (h : consecutive W k) (B : IntermediateField ℚ_[p] E)
      [FiniteDimensional ℚ_[p] B] [IsGalois ℚ_[p] B],
      Coefficients.DefinedOver X P F a B →
      ∀ A : G →* Matrix J J B,
      (∀ g, ((ε g).val ^ (-k)) • (r g * P.U) = P.U * (algebraMap B E).mapMatrix (A g)) →
      ∃ (C : Period (normalized W k h) X.ν) (Y : ResidueData p C a), X.q = p ^ C.f ∧
        Y.byExtension Z A

end CommonFibre
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheComparisonOnEveryBettiFrameInTheFieldOfDefinition
section


/-! # The matrix comparison induced by comparison on the projected subspace -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
variable {F S : Type u} [Field F] {n q : ℕ}
    {B : S → Filtration F n} {ν : Slope F q}
    {a : ℕ → F} {P : Period B ν} {D : P.Compatible (diag n a)}
open CyclicCoordinates


namespace CrystalInput

variable {p : ℕ} [Fact p.Prime] [IsAlgClosed F]
open Unramified BUFM.PositiveBG.Crystalline

namespace ResidueData
variable (Y : ResidueData p P a)

variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {r : G →* Matrix ι ι F} {Z : RationalPeriods ℚ_[p] G}

variable [Algebra ℚ_[p] F] {U : IntermediateField ℚ_[p] F}


open Projected BUFM.Dwork.DualPair.Integral BUFM.PositiveBG.AtCoefficient.CommonFibre.Coefficients
variable {W : Type u} [Fintype W] [DecidableEq W] {M : Matrix W W F}
    {R : G → Matrix W W F} {c : G → F}

omit [DecidableEq W] in
theorem projected.extension {Y : ResidueData p P a} {s : G →* Matrix ι ι U}
    (h : Y.projected Z U M R c) (B : Frame M ι)
    (hu : entries B.U ⊆ U) (hl : entries B.L ⊆ U)
    (hs : ∀ g, c g • (R g * B.U) = B.U * (algebraMap U F).mapMatrix (s g)) :
    Y.byExtension Z s := by
  letI := Y.base
  obtain ⟨ι₀,j,hj,T,hT,⟨comp⟩⟩ := h
  refine ⟨ι₀,j,hj,?_⟩
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  letI : Algebra ℚ_[p] Y.asSingle.assembled.E := Y.coeff
  letI : IsScalarTower ℚ_[p] Y.asSingle.assembled.E (space Y.E M) :=
    inferInstanceAs (IsScalarTower ℚ_[p] Y.E (space Y.E M))
  let d := Projected.over j hj B hu hl
  let σ := j.toRingHom.mapMatrix.toMonoidHom.comp s
  refine ⟨comp.matrix d.coord σ ?_⟩
  intro g x
  apply d.intertwines (R g) (c g) (σ g) (T g) (hT g)
  refine (hs g).trans (congrArg (fun N ↦ B.U * N) ?_)
  exact Matrix.ext fun i k ↦ (hj (s g i k)).symm
end ResidueData
end CrystalInput
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.AFieldOfDefinitionBeforeAnyBettiFrameIsChosen
section



/-! # Entries required of the coefficient field before the Betti frame -/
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
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

open Weil.Splitting.CrystalInput


namespace Coefficients
variable {K : Type v} [Field K] [Algebra K E]
    {I J : Type u} [Fintype J] [DecidableEq J]


variable {c : E} {l : symmetry (labels D e) E → E}
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (a : ℕ → E)

structure CrystalField (u : symmetry (labels D e) E →* Matrix W W E) (B : IntermediateField K E) : Prop where
  coefficient : c ∈ B
  character : ∀ z, l z ∈ B
  betti : ∀ z, entries (u z) ⊆ B
  crystalline : ∀ z, entries (X.onCrystal z) ⊆ B
  columns : entries F.U ⊆ B
  retraction : entries F.L ⊆ B
  frobenius : entries X.full.Φ.val ⊆ B
  values : ∀ i : Fin (Fintype.card J), a i.val ∈ B
  lifts : ∀ x, entries (X.lift x).U ⊆ B
  coordinates : ∀ x, entries (X.lift x).L ⊆ B

end Coefficients
end CommonFibre
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.OneComparisonForTheBettiProjectorOverItsCoefficientField
section


/-! # An intrinsic projected comparison supplies all compatible Betti coordinates -/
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
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

open Weil.Splitting.CrystalInput


def projectorComparison [Algebra ℚ_[p] E]
    (Z : Crystalline.RationalPeriods ℚ_[p] G) (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E), IsIdempotentElem (combination u c l) →
  ∀ {J : Type u} [Fintype J] [DecidableEq J]
    (F : Dwork.DualPair.Integral.Frame (combination X.onCrystal c l) J)
    (d : J ≃ Fin (Fintype.card J)) (k : ℤ) (a : ℕ → E),
    ((X.q : E) ^ k) • X.full.Φ.val * F.U = F.U * diagonal (fun i ↦ a (d i).val) →
    let W := fun x ↦ Graded.filtration (X.lift x) (X.hodge x).w F.U d
    ∀ (h : consecutive W k) (B : IntermediateField ℚ_[p] E)
      [FiniteDimensional ℚ_[p] B] [IsGalois ℚ_[p] B],
      Coefficients.CrystalField X F a u B →
      ∃ (C : Period (normalized W k h) X.ν) (Y : ResidueData p C a), X.q = p ^ C.f ∧
        Y.projected Z B (combination u c l) r (fun g ↦ (ε g).val ^ (-k))

theorem projectorComparison.finite [Algebra ℚ_[p] E] {Z : Crystalline.RationalPeriods ℚ_[p] G}
    (h : X.projectorComparison Z u r ε) : X.finiteComparison Z u r ε := by
  intro c l J _ _ P F d k a ha W hf B _ _ hb A hA
  have field : Coefficients.CrystalField X F a u B :=
    ⟨hb.coefficient,hb.character,hb.betti,hb.crystalline,hb.columns,hb.retraction,
      hb.frobenius,hb.values,hb.lifts,hb.coordinates⟩
  obtain ⟨C,Y,hq,hY⟩ := h c l (Projected.Lift.idem P) F d k a ha hf B field
  exact ⟨C,Y,hq,ResidueData.projected.extension hY P hb.inclusion hb.left hA⟩
end CommonFibre
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.CoordinatesForTheImageOfTheCrystalProjector
section


/-! # The image of the crystalline projector and coordinates indexed by a finite ordinal -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

def selfLift (X : Frame A J) : Lift F X := ⟨X.U,X.L,rfl,rfl⟩

def basis (X : Frame A J) (d : J ≃ Fin (Fintype.card J)) :
    space F A ≃ₗ[F] (Fin (Fintype.card J) → F) :=
  (selfLift X).coord.trans (LinearEquiv.funCongrLeft F F d.symm)

omit [DecidableEq W] in
theorem basis_apply (X : Frame A J) (d : J ≃ Fin (Fintype.card J))
    (x : space F A) (j : Fin (Fintype.card J)) :
    basis X d x j = (X.L *ᵥ x.val) (d.symm j) := rfl

omit [DecidableEq W] in
theorem recover (X : Frame A J) (x : space F A) :
    X.U *ᵥ (X.L *ᵥ x.val) = x.val := by
  rw [mulVec_mulVec,X.ul]
  exact x.property

def step (A : Matrix W W F) (L : Matrix I W F) (w : I → ℤ) (j : ℤ) :
    Submodule F (space F A) := (Graded.slice L w j).comap (space F A).subtype
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheFiltrationOnAProjectedCrystallineSpace
section


/-! # The slice filtration is the inverse image of the ambient filtration -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

omit [Fintype H] in
theorem basis_mem (X : Frame A J) (d : J ≃ Fin (Fintype.card J))
    (Y : Eigenframe r (RingHom.id F) b) (w : I → ℤ) (j : ℤ) (x : space F A) :
    basis X d x ∈ (Graded.filtration Y w X.U d).D j ↔ x ∈ step A Y.L w j := by
  let e := LinearEquiv.funCongrLeft F F d.symm
  have h : X.L *ᵥ x.val ∈ Graded.slice (Y.L * X.U) w j ↔ x ∈ step A Y.L w j := by
    change (∀ i, w i < j → ((Y.L * X.U) *ᵥ (X.L *ᵥ x.val)) i = 0) ↔
      ∀ i, w i < j → (Y.L *ᵥ x.val) i = 0
    rw [← mulVec_mulVec,recover]
  constructor
  · rintro ⟨z,hz,hze⟩
    exact h.mp ((e.injective (show e z = e (X.L *ᵥ x.val) from hze)) ▸ hz)
  · exact fun hx ↦ ⟨_,h.mpr hx,rfl⟩

omit [Fintype H] in
theorem step_rank (X : Frame A J) (d : J ≃ Fin (Fintype.card J))
    (Y : Eigenframe r (RingHom.id F) b) (w : I → ℤ) (j : ℤ) :
    finrank F (step A Y.L w j) =
      finrank F ((Graded.filtration Y w X.U d).D j) := by
  apply LinearEquiv.finrank_eq
  apply (basis X d).ofSubmodules
  ext v
  obtain ⟨x,rfl⟩ := (basis X d).surjective v
  rw [basis_mem]
  exact ⟨fun ⟨y,hy,he⟩ ↦ (basis X d).injective he ▸ hy,fun h ↦ ⟨x,h,rfl⟩⟩
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TransportOfACrystallineProjectorAlongACoefficientEmbedding
section


/-! # Conjugating the projector and the frame by the same coefficient automorphism -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
    {X : Frame A J} {d : J ≃ Fin (Fintype.card J)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

def conjugate (X : Frame A J) (σ : F ≃+* F) : Frame (A.map σ) J where
  U := X.U.map σ
  L := X.L.map σ
  ul := (Matrix.map_mul (f:=σ.toRingHom)).symm.trans (congrArg (fun M ↦ M.map σ) X.ul)
  lu := (Matrix.map_mul (f:=σ.toRingHom)).symm.trans
    ((congrArg (fun M ↦ M.map σ) X.lu).trans (Matrix.map_one _ (map_zero σ) (map_one σ)))

omit [DecidableEq W] in
theorem mapped {I : Type u} (σ : F ≃+* F) (M : Matrix I W F) (x : W → F) :
    σ ∘ (M *ᵥ (σ.symm ∘ x)) = M.map σ *ᵥ x := by
  have h := funext (σ.toRingHom.map_mulVec M (σ.symm ∘ x))
  change σ ∘ _ = _ at h
  exact h.trans (congrArg ((M.map σ).mulVec)
    (show σ ∘ σ.symm ∘ x = x from funext fun i ↦ σ.apply_symm_apply (x i)))

def back (σ : F ≃+* F) (x : space F (A.map σ)) : space F A := by
  refine ⟨σ.symm ∘ x.val,?_⟩
  change A *ᵥ (σ.symm ∘ x.val) = σ.symm ∘ x.val
  have h : σ ∘ (A *ᵥ (σ.symm ∘ x.val)) = x.val := (mapped σ A x.val).trans x.property
  exact funext fun i ↦ σ.injective ((congrFun h i).trans (σ.apply_symm_apply _).symm)

omit [DecidableEq W] in
theorem conjugate_apply (X : Frame A J) (d : J ≃ Fin (Fintype.card J)) (σ : F ≃+* F)
    (x : space F (A.map σ)) :
    basis (conjugate X σ) d x = onEntries σ (basis X d (back σ x)) :=
  funext fun j ↦ (congrFun (mapped σ X.L x.val) (d.symm j)).symm
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end
