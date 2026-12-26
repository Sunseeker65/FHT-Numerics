import Lean.Elab.Command
import FHTNumerics

/-!
Information for the summary of a run; it decides nothing. `Audit.lean` is the check.
For each of the numbers r of `Definitions.lean` it looks for a theorem whose statement is exactly
`r ≠ 0`, and it prints the statements of `Results.lean`.
-/

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← _root_.Lean.MonadEnv.getEnv
  let mut numbers : Array Name := #[]
  let mut proofs : Array (Name × Name) := #[]
  let mut results : Array (Name × Expr) := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if (`FHTNumerics).isPrefixOf m then
      for n in d.constNames do
        let some c := env.find? n | continue
        if m == `FHTNumerics.Definitions && c.type.isConstOf ``Real then
          numbers := numbers.push n
        if let .thmInfo t := c then
          unless n.isInternalDetail do
            if m == `FHTNumerics.Results then results := results.push (n, t.type)
            if t.type.isAppOfArity ``Ne 3 then
              if let .const r _ := t.type.getArg! 1 then
                if (t.type.getArg! 2).nat? == some 0 then proofs := proofs.push (r, n)
  for r in numbers.qsort (·.toString < ·.toString) do
    match proofs.find? (·.1 == r) with
    | some (_, t) => logInfo m!"PROVED {r.getString!} {t.getString!}"
    | none => logInfo m!"OPEN {r.getString!}"
  for (n, t) in results do
    logInfo m!"RESULT {n.getString!} : {(← ppExpr t).pretty 1000000}"
