import CoreBatch19187
import FrameSign08
import CoreBatch19291





set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 3400000000

run_cmd Lean.Elab.Command.liftCoreM <| PeriodPackage.check
