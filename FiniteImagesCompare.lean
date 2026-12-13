module

import Lean
import all FiniteImagesSolution
import all FiniteImages.Local
import all FiniteImages.Integer
import all FiniteImages.Multiplication
import all FiniteImages.Lower
import all FiniteImages.Slots
import all FiniteImages.Six
import all FiniteImages.Exchange

/-! The comparison fixture is read as data. Its environment, proof terms
and extensions are never imported into the solution. -/

open Lean

private meta def compareExpr (env : Environment) (n : Name) (x y : Expr) : MetaM Unit := do
  let .ok _ := Lean.Kernel.check env {} x | throwError "ill-formed challenge expression for {n}"
  unless Lean.Kernel.isDefEqGuarded env {} x y do throwError "mismatch at {n}"

run_meta do
  let env ← getEnv
  if (env.getModuleIdx? `FiniteImagesChallenge).isSome then throwError "Challenge was imported"
  let path ← findOLean `FiniteImagesChallenge
  let parts ← readModuleDataParts #[path, OLeanLevel.server.adjustFileName path,
    OLeanLevel.private.adjustFileName path]
  let mut challenge : NameMap ConstantInfo := {}
  for (part, _) in parts do
    for c in part.constants do challenge := challenge.insert c.name c
  let mut todo := #[``FiniteImages.dvr_maximum_image,
    ``FiniteImages.integer_maximum_image,
    ``FiniteImages.multiplication_duality,
    ``FiniteImages.browkin_brzezinski_critical_slope_unbounded,
    ``FiniteImages.browkin_brzezinski_general_lower,
    ``FiniteImages.five_section_three_puncture_bound,
    ``FiniteImages.no_degree_six_three_puncture_circuit,
    ``FiniteImages.exchange_splitting,
    ``FiniteImages.grid_avoidance]
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := challenge.find? n | throwError "missing challenge declaration {n}"
    let some s := env.checked.get.find? n | throwError "missing solution declaration {n}"
    unless c.levelParams == s.levelParams do throwError "universe mismatch at {n}"
    compareExpr env n c.type s.type
    let mut deps := c.type.getUsedConstants
    match c, s with
    | .thmInfo _, .thmInfo _ =>
      logInfo m!"{n} Challenge/Solution Kernel.isDefEq=true"
    | .defnInfo d, .defnInfo e =>
      compareExpr env n d.value e.value
      deps := deps ++ d.value.getUsedConstants
    | _, _ => throwError "unexpected declaration kind at {n}"
    for dep in deps do
      if challenge.contains dep || (`FiniteImages).isPrefixOf dep then todo := todo.push dep
  logInfo m!"Compared {seen.size} declarations from Challenge without importing it"
