import Q1Parts.Assemble
import Lean

/-! Check which subproblem proofs occur in the assembled proof term. -/

open Lean

private partial def partDependencies (env : Environment) (pending : List Name)
    (seen : Std.HashSet Name) : Std.HashSet Name := Id.run do
  let n :: tail := pending | return seen
  if seen.contains n then return partDependencies env tail seen
  if n != ``OMA.solution && n.getRoot != `Q1Parts then
    return partDependencies env tail seen
  let some info := env.find? n | return partDependencies env tail seen
  return partDependencies env (info.getUsedConstantsAsSet.toList ++ tail) (seen.insert n)

run_cmd
  let seen := partDependencies (← getEnv) [``OMA.solution] {}
  let required := [``Q1Parts.irreducible, ``Q1Parts.arithmetic, ``Q1Parts.continuation,
    ``Q1Parts.orderBound, ``Q1Parts.admissible, ``Q1Parts.signedCompletion,
    ``Q1Parts.squareFactor, ``Q1Parts.orderTwo]
  for decl in required do
    unless seen.contains decl do
      throwError "The assembled proof does not use {decl}."
  logInfo "The proof term of OMA.solution uses the results of all six subproblems."
