module
import Lean
import all FiniteImagesSolution
import all FiniteImages.Exchange
import all FiniteImages.Integer
import all FiniteImages.Layers
import all FiniteImages.Local
import all FiniteImages.Lower
import all FiniteImages.Lucas
import all FiniteImages.Multiplication
import all FiniteImages.Six
import all FiniteImages.Slots

/-! Check every local declaration recursively, including private helpers. -/

open Lean in
run_meta do
  let env ← getEnv
  if (env.getModuleIdx? `FiniteImagesChallenge).isSome then throwError "Challenge imported"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut checked : Nat := 0
  for mod in env.header.moduleNames do
    if (`OAI).isPrefixOf mod then throwError "Unexpected dependency {mod}"
    unless (`FiniteImages).isPrefixOf mod || mod == `FiniteImagesSolution do continue
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    for d in env.header.moduleData[idx.toNat]!.constants do
      let some c := env.checked.get.find? d.name | throwError "Missing declaration {d.name}"
      total := total + 1
      for ax in ← Lean.collectAxioms c.name do
        unless allowed.contains ax do throwError "Forbidden axiom {ax} in {c.name}"
      if let .thmInfo thm := c then
        let .ok ty := Lean.Kernel.check env {} thm.value | throwError "Rejected {thm.name}"
        unless Lean.Kernel.isDefEqGuarded env {} ty thm.type do throwError "Mismatch {thm.name}"
        checked := checked + 1
  for n in #[``FiniteImages.dvr_maximum_image,
    ``FiniteImages.integer_maximum_image,
    ``FiniteImages.multiplication_duality,
    ``FiniteImages.browkin_brzezinski_critical_slope_unbounded,
    ``FiniteImages.browkin_brzezinski_general_lower,
    ``FiniteImages.five_section_three_puncture_bound,
    ``FiniteImages.no_degree_six_three_puncture_circuit,
    ``FiniteImages.exchange_splitting,
    ``FiniteImages.grid_avoidance] do
    let ax ← Lean.collectAxioms n
    unless allowed.all ax.contains && ax.all allowed.contains do throwError "Unexpected axioms for {n}"
    logInfo m!"{n} verified with {ax}"
  logInfo m!"Swept {total} declarations and kernel checked {checked} theorem bodies"
  logInfo m!"Inspected {env.header.moduleNames.size} imported modules"
