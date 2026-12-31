import CoreBatch10549
import BDInterface
import CoreBatch10560


-- FrameFull
section




/-! # Full arithmetic route with the direct flag criterion -/
open Lean
namespace FrameFull
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
open RebuildArithmetic (getOld readName translate Refs)

def target (n : Name) := `BUFM.FrameFull ++ n

def replacements : Array (Name × Name) := #[
  (`BUFM.PositiveBG.SinglePlace.LargeResidual.WithMaximum,
   `BUFM.PositiveBG.SinglePlace.LargeResidual.Auxiliary.Criterion),
  (`BUFM.PositiveBG.SinglePlace.LargeResidual.WithMaximum.all,
   `BUFM.PositiveBG.SinglePlace.LargeResidual.Auxiliary.Criterion.pass),
  (`BUFM.PositiveBG.SinglePlace.LargeResidual.LargePrimeTheorem,
   `BUFM.PositiveBG.SinglePlace.LargeResidual.Auxiliary.Criterion),
  (`BUFM.PositiveBG.SinglePlace.Seed.trace_lifting,
   `BUFM.PositiveBG.SinglePlace.Seed.ordered_trace_lifting),
  (`BUFM.PositiveBG.SinglePlace.Seed.Space.TraceLifting,
   `BUFM.PositiveBG.SinglePlace.Seed.Space.OrderedTraceLifting),
  (`BUFM.PositiveBG.SinglePlace.Seed.Space.TraceLifting.full,
   `BUFM.PositiveBG.SinglePlace.Seed.Space.OrderedTraceLifting.full),
  (`BUFM.PositiveBG.SinglePlace.Seed.Space.Lifting,
   `BUFM.PositiveBG.SinglePlace.Seed.Space.OrderedLifting),
  (`BUFM.PositiveBG.SinglePlace.Seed.lift,
   `BUFM.PositiveBG.SinglePlace.Seed.ordered_lift),
  (`BUFM.PositiveBG.SinglePlace.Form.Catalogue.Lift,
   `BUFM.PositiveBG.SinglePlace.Form.Catalogue.OrderedLift),
  (`BUFM.PositiveBG.SinglePlace.Form.Catalogue.lift,
   `BUFM.PositiveBG.SinglePlace.Form.Catalogue.ordered_lift),
  (`BUFM.PositiveBG.SinglePlace.Induction.InductionSpectrum.ordinary,
   `BUFM.PositiveBG.SinglePlace.Induction.InductionSpectrum.orderedOrdinary),
  (`BUFM.PositiveBG.SinglePlace.Induction.InductionSpectrum.real,
   `BUFM.PositiveBG.SinglePlace.Induction.InductionSpectrum.orderedReal),
  (`BUFM.PositiveBG.SinglePlace.Induction.InductionSpectrum.real_laws,
   `BUFM.PositiveBG.SinglePlace.Induction.InductionSpectrum.ordered_laws),
  (`BUFM.PositiveBG.SinglePlace.Induction.InductionSpectrum.recognize,
   `BUFM.PositiveBG.SinglePlace.Induction.InductionSpectrum.ordered_recognize),
  (`BUFM.PositiveBG.RealCohomology.OrdinaryFamilies.geometric,
   `BUFM.PositiveBG.RealCohomology.OrdinaryFamilies.ordered_geometric)]

def proofs := #[
  `BUFM.PositiveBG.SinglePlace.Induction.InductionSpectrum.ordered_lifting,
  `BUFM.PositiveBG.SinglePlace.Induction.InductionSpectrum.ordered_laws,
  `BUFM.PositiveBG.SinglePlace.Seed.Space.OrderedTraceLifting.full]

def setup : CoreM Refs := do
  let env ← getEnv
  let mut m : Refs := {}
  for (a,b) in FrameRoute.renamings ++ RebuildArithmetic.renamings do
    let _ ← getOld env a
    let _ ← getOld env b
    m := m.insert a b
  return m

def generate (items : String) : CoreM Unit := do
  let origin ← getEnv
  let fixed ← setup
  let mut m := fixed
  let mut count := 0
  for part in items.splitOn "\n" do
    if part.trim.isEmpty then continue
    let n := readName part.trim
    let c ← getOld origin n
    let env ← getEnv
    let mut h := if proofs.contains n then fixed else m
    if !proofs.contains n then
      for (a,b) in replacements do
        if proofs.contains b then
          if env.contains (target b) then h := h.insert a (target b)
        else
          h := h.insert a b
    let mut inputs := c.getUsedConstantsAsSet
    if let .inductInfo v := c then
      for q in v.ctors do
        inputs := inputs ++ (← getOld origin q).getUsedConstantsAsSet
        h := h.insert q (target q)
    for k in inputs do
      if !h.contains k && env.contains (target k) then h := h.insert k (target k)
    h := h.insert n (target n)
    if !proofs.contains n then m := h
    let t := translate h
    let name := target n
    let type := t c.type
    let allNames := fun (l : List Name) => l.map (fun k => (h[k]?).getD k)
    let d ← match c with
      | .defnInfo v => do
        let value := t v.value
        pure (.defnDecl {v with name, type, value, all := allNames v.all} : Declaration)
      | .thmInfo v => do
        let value := t v.value
        pure (.thmDecl {v with name, type, value, all := allNames v.all} : Declaration)
      | .inductInfo v => do
        unless v.all == [n] do throwError "unexpected mutual inductive {n}"
        let ctors ← v.ctors.mapM fun k => do
          let a ← getOld origin k
          pure ({ name := target k, type := t a.type } : Constructor)
        let info : InductiveType := {name, type, ctors}
        pure (.inductDecl v.levelParams v.numParams [info] false)
      | _ => throwError "unexpected declaration {n}"
    if d.hasSorry then throwError "incomplete term at {n}"
    try
      addDecl d
    catch err =>
      throwError "failed after {count} at {n}\n{err.toMessageData}"
    let v ← getOld (← getEnv) name
    unless v.type == type && v.levelParams == c.levelParams do throwError "changed statement {n}"
    count := count + 1
  logInfo m!"Checked {count} statements and proofs."

end FrameFull


end


-- FrameAll
section



/-! # Substitution of the directly proved dimension, series and odd prime transvection results
Only declarations affected by the revised hypotheses are rebuilt.
The level parameters and the translated expressions are checked on insertion.
-/
open Lean
namespace FrameAll
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
open RebuildArithmetic (getOld readName translate Refs)

def target (n : Name) :=
  if (`BUFM.FrameFull).isPrefixOf n then n.replacePrefix `BUFM.FrameFull `BUFM.FrameAll
  else `BUFM.FrameAll ++ n

def inputs : Array (Name × Name) := #[
  (`BUFM.Geometry.Fibres.Change.ClassicalMaps, `BUFM.Geometry.Bridge.DirectMaps),
  (`BUFM.Geometry.Fibres.Change.ClassicalMaps.apply, `BUFM.Geometry.Bridge.DirectMaps.apply),
  (`BUFM.Geometry.Fibres.RegularMaps, `BUFM.Geometry.Bridge.PowerSeriesMaps),
  (`BUFM.Geometry.Fibres.power_series, `BUFM.Geometry.Bridge.power_series),
  (`BUFM.Geometry.Parameters.Punctured.Cohomology.TopDegree, `BUFM.Geometry.Parameters.DimensionTheorems),
  (`BUFM.Geometry.Parameters.Punctured.Cohomology.ClassicalResults, `BUFM.Geometry.Parameters.DimensionTheorems),
  (`BUFM.Geometry.Parameters.Punctured.LocalCohomology, `BUFM.Geometry.Parameters.DimensionTheorems),
  (`BUFM.Geometry.Parameters.Punctured.Cohomology.TopDegree.complete, `BUFM.Geometry.Bridge.pass),
  (`BUFM.Geometry.Parameters.Punctured.Cohomology.ClassicalResults.localGroups, `BUFM.Geometry.Bridge.pass),
  (`BUFM.Geometry.Parameters.HeightBound.dimensions, `BUFM.Geometry.Bridge.pass),
  (`BUFM.Geometry.Parameters.Punctured.intersection_bound, `BUFM.Geometry.Bridge.connected),
  (`BUFM.Incidence.Completion.Dim.finite_type, `BUFM.Incidence.Completion.Dim.Unrestricted.finite_type),
  (`BUFM.Dwork.Transvections.Alternatives.Published, `BUFM.Dwork.Pencils.Dyadic),
  (`BUFM.Dwork.Transvections.Classification, `BUFM.Dwork.Pencils.Dyadic),
  (`BUFM.Dwork.Transvections.Alternatives.Published.derived, `BUFM.Dwork.Pencils.Dyadic.keep),
  (`BUFM.Dwork.Transvections.Classification.laws, `BUFM.Dwork.Pencils.Dyadic.laws),
  (`BUFM.Dwork.Transvections.prime, `BUFM.Dwork.Pencils.Dyadic.prime),
  (`BUFM.Dwork.Transvections.dyadic, `BUFM.Dwork.Pencils.Dyadic.dyadic)]

def setup : CoreM Refs := do
  let env ← getEnv
  let mut m : Refs := {}
  for (a,b) in inputs do
    let _ ← getOld env a
    let _ ← getOld env b
    m := m.insert a b
  return m

def generate (items : String) : CoreM Unit := do
  let origin ← getEnv
  let fixed ← setup
  let mut m := fixed
  let mut count := 0
  for part in items.splitOn "\n" do
    if part.trim.isEmpty then continue
    let old := readName part.trim
    let n := if origin.contains (FrameFull.target old) then FrameFull.target old else old
    let c ← getOld origin n
    let env ← getEnv
    let mut h := m
    let mut inputs := c.getUsedConstantsAsSet
    if let .inductInfo v := c then
      for q in v.ctors do
        inputs := inputs ++ (← getOld origin q).getUsedConstantsAsSet
        h := h.insert q (target q)
    for k in inputs do
      if !h.contains k && env.contains (target k) then h := h.insert k (target k)
    h := h.insert n (target n)
    m := h
    let t := translate h
    let name := target n
    let type := t c.type
    let allNames := fun (l : List Name) => l.map (fun k => (h[k]?).getD k)
    let d ← match c with
      | .defnInfo v => do
        let value := t v.value
        pure (.defnDecl {v with name, type, value, all := allNames v.all} : Declaration)
      | .thmInfo v => do
        let value := t v.value
        pure (.thmDecl {v with name, type, value, all := allNames v.all} : Declaration)
      | .inductInfo v => do
        unless v.all == [n] do throwError "unexpected mutual inductive {n}"
        let ctors ← v.ctors.mapM fun k => do
          let a ← getOld origin k
          pure ({ name := target k, type := t a.type } : Constructor)
        let info : InductiveType := {name, type, ctors}
        pure (.inductDecl v.levelParams v.numParams [info] false)
      | _ => throwError "unexpected declaration {n}"
    if d.hasSorry then throwError "incomplete term at {n}"
    try
      addDecl d
    catch err =>
      throwError "failed after {count} at {n}\n{err.toMessageData}"
    let v ← getOld (← getEnv) name
    unless v.type == type && v.levelParams == c.levelParams do throwError "changed statement {n}"
    count := count + 1
  logInfo m!"Checked {count} statements and proofs."

end FrameAll


end
