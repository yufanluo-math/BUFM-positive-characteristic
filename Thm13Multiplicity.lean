import LVFields
import SpMultiplicity
import Thm13Transpose





set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500
noncomputable section
namespace BUFM.Jacquet.Transpose
open scoped Classical
open Filter Topology Matrix Module
universe u v w z
open BUFM PositiveBG PlaceRing Module Reduction Matrix Primes
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.SmoothDual
open MeasureTheory
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 570000
open Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical
open BUFM.FrameFull.BUFM.PositiveBG.PlaceRing.Definite

def GeometricTransferRest (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u})
    (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors) : Prop :=
  LocalLanglands.Level.Truncated.FieldCovariance Y.correspondence ∧ DualLaw Y.correspondence ∧
    ∃ H : LocalProducts Y,
      BUFM.FrameFull.BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.productProjection
        Y H A (ReferenceClassNumber.borel (Adelic.class_numbers E))

theorem restore_geometric (E : BUFM.FrameFull.BUFM.PositiveBG.Arithmetic.{u})
    (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (h : GeometricTransferRest E Y A) :
    RemainingTransfer E Y A :=
  ⟨LocalLanglands.Level.Truncated.FieldCovariance.levels (T:=Y.correspondence) h.1,h.2⟩
  
open Published.CuspidalModel.Adelic.CyclicForms in
theorem restore_matrices (h : matrixIndependence.{u}) : MatrixIndependence.{u} :=
  ⟨Journal.multiplicity_closed,h⟩

end BUFM.Jacquet.Transpose
end


/-! # Theorem 1.3 after global multiplicity one and WD comparison -/
open Lean HypothesisTransfer
namespace BUFM.Theorem13
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1400000000
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let src := `BUFM.Theorem13.via_smooth_duality
  let some (.thmInfo c) := env.find? src | throwError "missing comparison theorem"
  let us := c.levelParams.map Level.param
  let (a,t) := expose c.type `dual
  let tr := `BUFM.Jacquet.Transpose.RemainingTransfer
  let zz := `BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms
  unless a.size == 12 && a[4]!.d.isConstOf (zz ++ `MatrixIndependence) && a[5]!.d.isAppOfArity tr 3 &&
      t == mkConst `BUFM.Theorem13.Statement (us++us) do
    throwError "unexpected domains or conclusion"
  let p := a[5]!.d.getAppArgs
  let reduced := mkAppN (mkConst `BUFM.Jacquet.Transpose.GeometricTransferRest us) p
  let whole := mkAppN (mkConst `BUFM.Jacquet.Transpose.restore_geometric us) (p.push a[5]!.x)
  let partialInd := mkConst (zz ++ `matrixIndependence) us
  let matrices := mkApp (mkConst `BUFM.Jacquet.Transpose.restore_matrices us) a[4]!.x
  let vals := ((a.map (·.x)).set! 5 whole).set! 4 matrices
  let mut args : Array Arg := #[]
  for i in [:a.size] do
    let arg := a[i]!
    let domain := if i == 5 then reduced else if i == 4 then partialInd else PeriodPackage.substitute arg.d a vals
    let sources := (a.filter (fun v => (domain.abstract #[v.x]).hasLooseBVars)).map (·.n)
    logInfo m!"argument {args.size+1} {arg.n} {domain.getAppFn.constName?.getD `function}, depends on {sources}"
    args := args.push {arg with d := domain}
  let h := mkAppN (mkConst src us) vals
  register { name := `BUFM.Theorem13.via_multiplicity, levelParams := c.levelParams, type := bind args t, value := bind args h true }
  logInfo m!"Checked {args.size} inputs and target {t}"


end BUFM.Theorem13
