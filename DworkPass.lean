import PDClosedJoint
import CoreBatch10684
import CoreBatch10687





/-! Replace the two geometric kernel inputs and discharge the Dwork law. -/
open Lean HypothesisTransfer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000000

run_cmd Lean.Elab.Command.liftCoreM do
  DworkPass.rebuild
  let env ← getEnv
  let c ← DworkPass.getC env DworkPass.dst
  let (a,ty) := expose c.type `dyadicApplication
  unless a.size == 19 && !ty.hasFVar && ty.isConstOf `BUFM.Primes.GaloisModel.FiniteImage do
    throwError "Unexpected conclusion or input count"
  unless a[13]!.d.isConstOf DworkPass.newT do throwError "No Dwork input at slot 13"
  let proofD := mkConst `BUFM.Dwork.Pencils.Dyad.direct a[13]!.d.constLevels!
  let vals := (a.map (·.x)).set! 13 proofD
  let mut args : Array Arg := #[]
  for i in [:a.size] do
    if i == 13 then continue
    let arg := a[i]!
    let domain := PeriodPackage.substitute arg.d a vals
    logInfo m!"Input {args.size + 1} {arg.n} {domain.getAppFn.constName?.getD `expression}"
    args := args.push {arg with d := domain}
  let h := mkAppN (mkConst c.name (c.levelParams.map Level.param)) vals
  let target := `BUFM.PositiveBG.DyadPeriod.away
  register {name := target, levelParams := c.levelParams, type := bind args ty, value := bind args h true}
  logInfo m!"Checked {args.size} inputs and exact conclusion {ty}"
  PeriodPackage.checkClosure #[target] (PeriodPackage.excluded ++ DworkPass.solutions.map Prod.fst ++
    #[DworkPass.src, `BUFM.Dwork.Kantor, `BUFM.Dwork.TransvectionLaws])
