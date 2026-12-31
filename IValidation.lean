import CoreBatch19286
import Thm13Duality




open Lean HypothesisTransfer
namespace BUFM.Theorem13
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1400000000

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let src := `BUFM.Theorem13.from_thirteen
  let some (.thmInfo c) := env.find? src | throwError "missing from_thirteen"
  let some r := env.find? `BUFM.PositiveBG.DyadPeriod.away | throwError "missing DyadPeriod.away"
  let us := c.levelParams.map Level.param
  let (a,t) := expose c.type `localComparison
  let (b,_) := expose (r.instantiateTypeLevelParams us) `originalComparison
  let font := `BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine
  unless a.size == 13 && a[5]!.n == `unramified && t == mkConst `BUFM.Theorem13.Statement (us++us) do
    throwError "unexpected domains or conclusion"
  let p := b[9]!.d.getAppArgs
  let q := p[2]!.getAppArgs
  let z := mkApp (mkConst (font ++ `selected)) q[0]!.appArg!
  let period := mkAppN (mkConst (font ++ `LT.actual_unramified) us) #[z,q[1]!,p[0]!,p[1]!,q[3]!]
  let id := `BUFM.Theorem13.unramified_criterion
  register { name := id, levelParams := c.levelParams, type := a[5]!.d, value := period }
  let vals := (a.map (·.x)).set! 5 (mkConst id us)
  let mut args : Array Arg := #[]
  for i in [:a.size] do
    if i == 5 then continue
    let arg := a[i]!
    let domain := PeriodPackage.substitute arg.d a vals
    logInfo m!"argument {args.size+1} {arg.n} {domain.getAppFn.constName?.getD `function}"
    args := args.push {arg with d := domain}
  let h := mkAppN (mkConst src us) vals
  register { name := `BUFM.Theorem13.via_local_comparison, levelParams := c.levelParams, type := bind args t, value := bind args h true }
  logInfo m!"Checked {args.size} inputs and target {t}"



end BUFM.Theorem13
