import CoreBatch10342
import CoreBatch10344
import CoreBatch10345
import CoreBatch10337
import CoreBatch10347
import CoreBatch10312
import CoreBatch10326
import CoreBatch10300
import CoreBatch00197
import CoreBatch10307
import CoreBatch10329
import CoreBatch00349
import CoreBatch10301
import CoreBatch10332


-- Positive.JointSystems
section



/-! # Finite image conditional on the two Dwork realizations and the remaining inputs -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀)
    (G : OddMatrices A₀ E L) (H : DyadicMatrices A₀ E L)


variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (D₀ : SymplecticConstruction A₀)
    (B : Parameters.{u}) (h : ParameterLaws B Λ A₀) (hc : B.characters) (g : DworkSystems Λ B)
    (M : Specialization.Approximation.{u})


include L T C A S T₀ D₀ h hc g M G H

theorem torsion_from_systems : Torsion.{u,u} :=
  torsion_from_matrices E L T A₀ C G H Λ A S T₀ D₀
    (dyadic_from_systems E A₀ Λ B h hc g) M

theorem away_from_systems : Unramified.{u,u} :=
  away (torsion_from_systems E L T A₀ C G H Λ A S T₀ D₀ B h hc g M)

end BUFM.PositiveBG

end
end


-- Positive.JointPencils
section



/-! # Finite image with two pencil hypotheses independent of the target representation -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀)
    (G : OddMatrices A₀ E L) (H : DyadicMatrices A₀ E L)


variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (B : Parameters.{u}) (h : ParameterLaws B Λ A₀) (hc : B.characters) (g : DworkSystems Λ B)
    (R : RealParameters.{u}) (r : RealParameterLaws R B A₀) (e : EvenPencils R B)
    (M : Specialization.Approximation.{u})


include L T C A S T₀ h hc g r e M G H

theorem torsion_from_pencils : Torsion.{u,u} :=
  torsion_from_systems E L T A₀ C G H Λ A S T₀ (e.construct E r) B h hc g M

theorem away_from_pencils : Unramified.{u,u} :=
  away (torsion_from_pencils E L T A₀ C G H Λ A S T₀ B h hc g R r e M)

end BUFM.PositiveBG

end
end


-- Positive.JointForms
section



/-! # Finite image from definite automorphic levels and the comparison on the linear group -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

def OddForms (A₀ : Spectra.{u}) (Φ : WeilSpectrum A₀) (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Y : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c
        (oddFactorAny V) PEmpty.{u+1}), FormsObligation A₀ Φ E L Y

def DyadicForms (A₀ : Spectra.{u}) (Φ : WeilSpectrum A₀) (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1},
        FormsObligation A₀ Φ E L Y


variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀)
    (Φ : WeilSpectrum A₀) (h₁ : Φ.lift) (h₂ : Φ.cyclic)
    (G : OddForms A₀ Φ E L) (H : DyadicForms A₀ Φ E L)


variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (B : Parameters.{u}) (h : ParameterLaws B Λ A₀) (hc : B.characters) (g : DworkSystems Λ B)
    (R : RealParameters.{u}) (r : RealParameterLaws R B A₀) (e : EvenPencils R B)
    (M : Specialization.Approximation.{u})


include L T C h₁ h₂ A S T₀ h hc g r e M G H


omit T C A S T₀ h hc g r e M H in
theorem OddForms.matrices : OddMatrices A₀ E L := by
  intro p n _ hp hn F _ _ hd hi φ c hφ U _ V P Y
  exact FormsObligation.matrices A₀ Φ E L (odd_standard hp Y) h₁ h₂
    (G p n hp hn F hd hi φ c hφ U V P Y)

omit T C A S T₀ h hc g r e M G in
theorem DyadicForms.matrices : DyadicMatrices A₀ E L := by
  intro p n _ hp hn F _ _ hd hi φ c hφ U _ V P Z hz he Y
  exact FormsObligation.matrices A₀ Φ E L (two_standard hp Y) h₁ h₂
    (H p n hp hn F hd hi φ c hφ U V P Z hz he Y)

theorem torsion_from_forms : Torsion.{u,u} :=
  torsion_from_pencils E L T A₀ C (OddForms.matrices E L A₀ Φ h₁ h₂ G)
    (DyadicForms.matrices E L A₀ Φ h₁ h₂ H) Λ A S T₀ B h hc g R r e M

theorem away_from_forms : Unramified.{u,u} :=
  away (torsion_from_forms E L T A₀ C Φ h₁ h₂ G H Λ A S T₀ B h hc g R r e M)


end BUFM.PositiveBG

end
end


-- Positive.JointCharacter
section



/-! # Finite image conditional on the two sheaves and ordinary induction from the chosen character -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀)
    (Φ : WeilSpectrum A₀) (h₁ : Φ.lift) (h₂ : Φ.cyclic)
    (G : OddForms A₀ Φ E L) (H : DyadicForms A₀ Φ E L)


variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (B : Parameters.{u}) (h : ParameterLaws B Λ A₀) (hc : B.characters) (g : DworkSystems Λ B)
    (R : RealParameters.{u}) (r : RealParameterLaws R B A₀) (I : Induction.Specializations.{u})
    (j : Induction.Recognition R) (e : RealSheaves R B)
    (M : Specialization.Approximation.{u})


include L T C h₁ h₂ A S T₀ h hc g r I j e M G H


theorem torsion_from_character : Torsion.{u,u} :=
  torsion_from_forms E L T A₀ C Φ h₁ h₂ G H Λ A S T₀ B h hc g R r
    (pencil_from_character E.inertia I j r.invariant e) M

theorem away_from_character : Unramified.{u,u} :=
  away (torsion_from_character E L T A₀ C Φ h₁ h₂ G H Λ A S T₀ B h hc g R r I j e M)


end BUFM.PositiveBG

end
end


-- Positive.JointIdeles
section




/-! # Finite image with the inducing character constructed from reciprocity -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀)
    (Φ : WeilSpectrum A₀) (h₁ : Φ.lift) (h₂ : Φ.cyclic)
    (G : OddForms A₀ Φ E L) (H : DyadicForms A₀ Φ E L)


variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (B : Parameters.{u}) (h : ParameterLaws B Λ A₀) (hc : B.characters) (g : DworkSystems Λ B)
    (R : RealParameters.{u}) (r : RealParameterLaws R B A₀) (I : Induction.ReciprocityLaws.{u})
    (j : Induction.Recognition R) (e : RealSheaves R B)
    (M : Specialization.Approximation.{u})


include L T C h₁ h₂ A S T₀ h hc g r I j e M G H


theorem torsion_from_ideles : Torsion.{u,u} :=
  torsion_from_character E L T A₀ C Φ h₁ h₂ G H Λ A S T₀ B h hc g R r
    (Induction.specializations_from_ideles I CompletionPrime.embedded) j e M

theorem away_from_ideles : Unramified.{u,u} :=
  away (torsion_from_ideles E L T A₀ C Φ h₁ h₂ G H Λ A S T₀ B h hc g R r I j e M)


end BUFM.PositiveBG

end
end


-- Positive.UniformMatrices
section




/-! # One source of matrix systems in odd and even characteristic -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000


open Primes.Marking.Ambient.Projection

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u})
    (A₀ : Spectra.{u}) (Φ : WeilSpectrum A₀) (h₁ : Φ.lift) (h₂ : Φ.cyclic)
    (D : DefiniteCatalogue.{u}) (hL : D.levels E) (hd : D.descends) (hr : D.realizes Φ)

include h₁ h₂ hL hd hr

theorem odd_matrices : OddMatrices A₀ E L := by
  intro p n _ hp hn F _ _ hF hi φ c hφ U _ V P Y
  intro L₁ N _ _ _ _ _ _ _ s I Q W₀ b r
  exact Centered.matrices_of_catalogue E (r:=r) (odd_standard hp Y) Φ h₁ h₂ D hL hd hr

theorem two_matrices : DyadicMatrices A₀ E L := by
  intro p n _ hp hn F _ _ hF hi φ c hφ U _ V P Z hz he Y
  intro L₁ N _ _ _ _ _ _ _ s I Q W₀ b r
  exact Centered.matrices_of_catalogue E (r:=r) (two_standard hp Y) Φ h₁ h₂ D hL hd hr

end BUFM.PositiveBG

end
end


-- Positive.JointCatalogue
section





/-! # Conditional finite image with a uniform comparison at definite level -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀)
    (Φ : WeilSpectrum A₀) (h₁ : Φ.lift) (h₂ : Φ.cyclic)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (hL : D.levels E) (hd : D.descends) (hr : D.realizes Φ)


variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (B : Parameters.{u}) (h : ParameterLaws B Λ A₀) (hc : B.characters) (g : PrimitiveSystems Λ B)
    (R : RealParameters.{u}) (r : RealParameterLaws R B A₀) (I : Induction.ReciprocityLaws.{u})
    (j : Induction.Recognition R) (e : RealSheaves R B)
    (M : Specialization.Approximation.{u})


include L T C h₁ h₂ A S T₀ h hc g r I j e M hL hd hr


theorem torsion_from_catalogue : Torsion.{u,u} :=
  torsion_from_pencils E L T A₀ C
    (odd_matrices E L A₀ Φ h₁ h₂ D hL hd hr) (two_matrices E L A₀ Φ h₁ h₂ D hL hd hr)
    Λ A S T₀ B h hc g.apply R r
    (pencil_from_character E.inertia
      (Induction.specializations_from_ideles I CompletionPrime.embedded) j r.invariant e) M

theorem away_from_catalogue : Unramified.{u,u} :=
  away (torsion_from_catalogue E L T A₀ C Φ h₁ h₂ D hL hd hr Λ A S T₀ B h hc g R r I j e M)


theorem statements_from_catalogue : Deformation.Statements.{u} :=
  Deformation.all_statements
    (torsion_from_catalogue E L T A₀ C Φ h₁ h₂ D hL hd hr Λ A S T₀ B h hc g R r I j e M)

end BUFM.PositiveBG

end
end


-- Positive.JointActions
section



/-! # Conditional finite image from the integral cohomology of the two characters -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀)
    (Φ : WeilSpectrum A₀) (h₁ : Φ.lift) (h₂ : Φ.cyclic)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (hL : D.levels E) (hd : D.descends) (hr : D.realizes Φ)


variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (B : Parameters.{u}) (h : ParameterLaws B Λ A₀) (hc : B.characters) (hB : B.restricts)
    (g : CharacterPair.Families Λ B)
    (R : RealParameters.{u}) (r : RealParameterLaws R B A₀) (I : Induction.ReciprocityLaws.{u})
    (j : Induction.Recognition R) (e : RealSheaves R B)
    (M : Specialization.Approximation.{u})


include L T C h₁ h₂ A S T₀ h hc hB g r I j e M hL hd hr


theorem torsion_from_actions : Torsion.{u,u} :=
  torsion_from_catalogue E L T A₀ C Φ h₁ h₂ D hL hd hr Λ A S T₀ B h hc
    (g.primitive hB) R r I j e M

theorem away_from_actions : Unramified.{u,u} :=
  away (torsion_from_actions E L T A₀ C Φ h₁ h₂ D hL hd hr Λ A S T₀ B h hc hB g R r I j e M)


theorem statements_from_actions : Deformation.Statements.{u} :=
  Deformation.all_statements
    (torsion_from_actions E L T A₀ C Φ h₁ h₂ D hL hd hr Λ A S T₀ B h hc hB g R r I j e M)

end BUFM.PositiveBG

end
end


-- Positive.JointIntegralFamilies
section



/-! # Conditional finite image from two integral geometric families -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀)
    (Φ : WeilSpectrum A₀) (h₁ : Φ.lift) (h₂ : Φ.cyclic)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (hL : D.levels E) (hd : D.descends) (hr : D.realizes Φ)


variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (B : Parameters.{u}) (h : ParameterLaws B Λ A₀) (hc : B.characters) (hB : B.restricts)
    (g : CharacterPair.Families Λ B)
    (R : RealParameters.{u}) (r : RealParameterLaws R B A₀) (I : Induction.ReciprocityLaws.{u})
    (j : Induction.Recognition R) (e : RealCohomology.Families R B)
    (M : Specialization.Approximation.{u})


include L T C h₁ h₂ A S T₀ h hc hB g r I j e M hL hd hr


theorem torsion_from_integral_families : Torsion.{u,u} :=
  torsion_from_actions E L T A₀ C Φ h₁ h₂ D hL hd hr Λ A S T₀ B h hc hB g R r I j e.real M

theorem away_from_integral_families : Unramified.{u,u} :=
  away (torsion_from_integral_families E L T A₀ C Φ h₁ h₂ D hL hd hr Λ A S T₀ B h hc hB g R r I j e M)


theorem statements_from_integral_families : Deformation.Statements.{u} :=
  Deformation.all_statements
    (torsion_from_integral_families E L T A₀ C Φ h₁ h₂ D hL hd hr Λ A S T₀ B h hc hB g R r I j e M)

end BUFM.PositiveBG

end
end


-- Positive.JointLocalParameters
section




/-! # Conditional consequences from strong cyclic base change of local parameters -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (Ψ : BaseChange.Packets.{u}) (C : Correspondence (Ψ.projections A₀))
    (h₂ : Ψ.strongChange)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (hL : D.levels E) (hd : D.descends) (hr : Ψ.compatibility D)


variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.Transvections.Classification.{u})
    (B : Parameters.{u}) (h : ParameterLaws B Λ (Ψ.projections A₀)) (hc : B.characters) (hB : B.restricts)
    (g : CharacterPair.Families Λ B)
    (R : RealParameters.{u}) (r : RealParameterLaws R B (Ψ.projections A₀)) (I : Induction.ReciprocityLaws.{u})
    (j : Induction.Recognition R) (e : RealCohomology.Families R B)
    (M : Specialization.Approximation.{u})


include L T C h₂ A S T₀ h hc hB g r I j e M hL hd hr


theorem torsion_from_packets : Torsion.{u,u} :=
  torsion_from_integral_families E L T (Ψ.projections A₀) C (Ψ.spectrum (Ψ.projections A₀))
    (Ψ.lift A₀) (Ψ.cyclic h₂ _) D hL hd (BaseChange.Packets.realizes hr E _)
    Λ A S T₀.laws B h hc hB g R r I j e M

theorem away_from_packets : Unramified.{u,u} :=
  away (torsion_from_packets E L T A₀ Ψ C h₂ D hL hd hr Λ A S T₀ B h hc hB g R r I j e M)


theorem statements_from_packets : Deformation.Statements.{u} :=
  Deformation.all_statements
    (torsion_from_packets E L T A₀ Ψ C h₂ D hL hd hr Λ A S T₀ B h hc hB g R r I j e M)

end BUFM.PositiveBG

end
end


-- Positive.JointCyclicInduction
section



/-! # Conditional consequences from prime cyclic induction and ordinary lifting -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (Ψ : BaseChange.Packets.{u}) (C : Correspondence (Ψ.projections A₀))
    (h₂ : Ψ.strongChange)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (hL : D.levels E) (hd : D.descends) (hr : Ψ.compatibility D)


variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.Transvections.Classification.{u})
    (B : Parameters.{u}) (h : ParameterLaws B Λ (Ψ.projections A₀)) (hc : B.characters) (hB : B.restricts)
    (g : CharacterPair.Families Λ B)
    (R : RealParameters.{u}) (Δ₀ : Induction.InductionSpectrum.{u})
    (c : Δ₀.CyclicLaws) (r : (Δ₀.ordinary R).lifting) (r' : R.galois B (Ψ.projections A₀))
    (I : Induction.ReciprocityLaws.{u}) (e : RealCohomology.Families (Δ₀.real R) B)
    (M : Specialization.Approximation.{u})


include L T C h₂ A S T₀ h hc hB g c r r' I e M hL hd hr


theorem torsion_from_cyclic_induction : Torsion.{u,u} :=
  torsion_from_packets E L T A₀ Ψ C h₂ D hL hd hr Λ A S T₀ B h hc hB g (Δ₀.real R)
    (Δ₀.real_laws E R r r') I (Δ₀.recognize c R) e M

theorem away_from_cyclic_induction : Unramified.{u,u} :=
  away (torsion_from_cyclic_induction E L T A₀ Ψ C h₂ D hL hd hr Λ A S T₀ B h hc hB g R Δ₀ c r r' I e M)


theorem statements_from_cyclic_induction : Deformation.Statements.{u} :=
  Deformation.all_statements
    (torsion_from_cyclic_induction E L T A₀ Ψ C h₂ D hL hd hr Λ A S T₀ B h hc hB g R Δ₀ c r r' I e M)

end BUFM.PositiveBG

end
end


-- Positive.JointFermat
section




/-! # Conditional finite image from the primitive Dwork systems -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀)
    (Φ : WeilSpectrum A₀) (h₁ : Φ.lift) (h₂ : Φ.cyclic)
    (G : OddForms A₀ Φ E L) (H : DyadicForms A₀ Φ E L)


variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (B : Parameters.{u}) (h : ParameterLaws B Λ A₀) (hc : B.characters) (g : PrimitiveSystems Λ B)
    (R : RealParameters.{u}) (r : RealParameterLaws R B A₀) (I : Induction.ReciprocityLaws.{u})
    (j : Induction.Recognition R) (e : RealSheaves R B)
    (M : Specialization.Approximation.{u})


include L T C h₁ h₂ A S T₀ h hc g r I j e M G H


theorem torsion_from_primitive : Torsion.{u,u} :=
  torsion_from_ideles E L T A₀ C Φ h₁ h₂ G H Λ A S T₀ B h hc g.apply R r I j e M

theorem away_from_primitive : Unramified.{u,u} :=
  away (torsion_from_primitive E L T A₀ C Φ h₁ h₂ G H Λ A S T₀ B h hc g R r I j e M)


theorem statements_from_primitive : Deformation.Statements.{u} :=
  Deformation.all_statements
    (torsion_from_primitive E L T A₀ C Φ h₁ h₂ G H Λ A S T₀ B h hc g R r I j e M)

end BUFM.PositiveBG

end
end


-- Positive.JointSheaves
section



/-! # Finite image conditional on the two geometric systems and rank-one arithmetic -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u}) (T : Completions.SolubleLaws.{u})
    (A₀ : Spectra.{u}) (C : Correspondence A₀)
    (Φ : WeilSpectrum A₀) (h₁ : Φ.lift) (h₂ : Φ.cyclic)
    (G : OddForms A₀ Φ E L) (H : DyadicForms A₀ Φ E L)


variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : LargeEllipticImages.{u}) (T₀ : Dwork.TransvectionLaws.{u})
    (B : Parameters.{u}) (h : ParameterLaws B Λ A₀) (hc : B.characters) (g : DworkSystems Λ B)
    (R : RealParameters.{u}) (r : RealParameterLaws R B A₀) (I : RankOneSupply.{u})
    (j : Induction.Recognition R) (e : RealSheaves R B)
    (M : Specialization.Approximation.{u})


include L T C h₁ h₂ A S T₀ h hc g r I j e M G H


theorem torsion_from_sheaves : Torsion.{u,u} :=
  torsion_from_forms E L T A₀ C Φ h₁ h₂ G H Λ A S T₀ B h hc g R r
    (even_pencils E.inertia I j r.invariant e) M

theorem away_from_sheaves : Unramified.{u,u} :=
  away (torsion_from_sheaves E L T A₀ C Φ h₁ h₂ G H Λ A S T₀ B h hc g R r I j e M)


end BUFM.PositiveBG

end
end


-- Positive.GradedCohomologyAtSections
section



/-! # Applying the same cohomology comparison to moving sections -/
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



open Coefficient Crystalline
variable {B : Rings.{u}}
variable {T : Middle (quadraticSign Q d) pr e k 2}
    {R : Middle (quadraticSign Q d) pr e k₁ ℓ}
    {h : (D.m : k) ≠ 0} {h₁ : (D.m : k₁) ≠ 0} {hz : IsPrimitiveRoot ζ D.m}
    {C : Comparison.Punctures D pr (T.lattice h).system (R.lattice h₁).system}
set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 620000

def GradedSections (B : Rings.{u}) (hn : Nonreal N)
    (P : LinePaths pr D.m) (e : ι ≃ Index D.r) (hz : IsPrimitiveRoot ζ D.m)
    (T : Middle (quadraticSign Q d) pr e k 2) (R : Middle (quadraticSign Q d) pr e k₁ ℓ)
    {A : Generators pr} (M : IntegralModel (quadraticSign Q d) pr) (ha : A.w (A.a^D.m) = 1) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w z Q' hs t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      T.allAtSection J ht' (algebraMap H K t) ∧ R.allAtSection J ht' (algebraMap H K t) ∧
        R.HodgeComparison J (algebraMap N K ζ) ∧
        R.smoothAt J B (algebraMap H K t) ∧
        M.charts A D.m ℓ ha J (algebraMap H K t)

omit [NumberField N] in
theorem GradedSections.middle {A : Generators pr}
    {M : IntegralModel (quadraticSign Q d) pr} {ha : A.w (A.a^D.m) = 1}
    (a : GradedSections B hn P e hz T R M ha) :
    IntegralSections B hn P e hz T R M ha := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hK hs t ht
  obtain ⟨a₁,a₂,b,c,f⟩ := a w z Q' hr hK hs t ht
  exact ⟨Middle.allAtSection.moving T _ a₁,Middle.allAtSection.moving R _ a₂,b,c,f⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.ComparisonsAtOnePrime
section




/-! # Separate fixed-point, period and boundary comparisons at a single prime -/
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

/-- Fixed-point identities at one prime, on the full graded cohomology. -/
def SectionTraces (hn : Nonreal N) (P : LinePaths pr D.m)
    (hz : IsPrimitiveRoot ζ D.m) (T : Middle (quadraticSign Q d) pr e k p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w z Q' hs t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      T.allAtSection J ht' (algebraMap H K t)

/-- The two period comparisons concern just the auxiliary prime. -/
def SectionPeriods (B : Rings.{u}) (hn : Nonreal N) (P : LinePaths pr D.m)
    (ζ : N) (R : Middle (quadraticSign Q d) pr e k p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w z Q' hs t ht
      R.HodgeComparison J (algebraMap N K ζ) ∧ R.smoothAt J B (algebraMap H K t)

/-- This condition uses paths but no local system. -/
def SectionCharts (hn : Nonreal N) (P : LinePaths pr D.m) (p : ℕ)
    (M : IntegralModel (quadraticSign Q d) pr) (ha : A.w (A.a^D.m) = 1) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let J := sectionAt P Q d hn w z Q' hs t ht
      M.charts A D.m p ha J (algebraMap H K t)

omit [NumberField N] in
theorem assemble_sections
    {T : Middle (quadraticSign Q d) pr e k 2} {R : Middle (quadraticSign Q d) pr e k₁ ℓ}
    {M : IntegralModel (quadraticSign Q d) pr} {ha : A.w (A.a^D.m) = 1}
    (t : SectionTraces hn P hz T) (r : SectionTraces hn P hz R)
    (l : SectionPeriods B hn P ζ R) (a : SectionCharts hn P ℓ M ha) :
    GradedSections B hn P e hz T R M ha := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z q hr hd hs x hx
  obtain ⟨f,g⟩ := l w z q hr hd hs x hx
  exact ⟨t w z q hr hd hs x hx,r w z q hr hd hs x hx,f,g,a w z q hr hd hs x hx⟩
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.IntegralModelBeforeScalars
section


/-! # Extension from the integral model before choosing the local coefficients -/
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

/-- This factorization takes place over ℤₚ. -/
structure OnModel (T : IntegralStalk X δ p) (M : IntegralModel δ pr) where
  ρ : M.Base →* Matrix X.W X.W ℤ_[p]
  generic : ∀ x, ρ (M.q x) = T.s x.val

def OnModel.extend {T : IntegralStalk X δ p} {M : IntegralModel δ pr}
    (Y : T.OnModel M) (C : ScalarChoice hz k p) : M.Lisse (T.specialize C).middle where
  ρ := (canonical p C.V.D).exists.choose.mapMatrix.toMonoidHom.comp Y.ρ
  generic := fun x ↦ congrArg (canonical p C.V.D).exists.choose.mapMatrix (Y.generic x)

/-- Realizations on a fixed Betti stalk, one coefficient prime at a time. -/
def Traces (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  ∀ {k : Type u} [Field k] [Finite k] [CharP k p] (C : ScalarChoice hz k p),
    (T.specialize C).middle.allAtOrigin Q P hz ∧ SectionTraces hn P hz (T.specialize C).middle

def Periods (B : Rings.{u}) (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  ∀ {k : Type u} [Field k] [Finite k] [CharP k p], Nat.card k = p →
    ∀ C : ScalarChoice hz k p, SectionPeriods B hn P ζ (T.specialize C).middle

def AtInfinity (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) (ha : A.w (A.a^D.m) = 1) : Prop :=
  ∃ M : IntegralModel (quadraticSign Q d) pr, Nonempty (T.OnModel M) ∧ SectionCharts hn P p M ha

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end
