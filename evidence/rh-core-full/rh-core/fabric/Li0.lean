import Mathlib
open Real
#print Real.eulerMascheroniSeq'
#print Real.eulerMascheroniSeq
#print Real.one_half_lt_eulerMascheroniConstant
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for (n, _) in env.constants.toList do
    let s := n.toString
    if (s.splitOn "eulerMascheroni").length > 1 && (s.splitOn "Mathlib").length == 1 then logInfo s
