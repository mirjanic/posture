import Posture

/-!
# Whole-library axiom audit

Prints one JSON object listing, for every declaration defined in a `Posture.*` module, the
axioms it depends on. `make lean` runs this file with `lake env lean tooling/AxiomAudit.lean` and
checks the output against the policy in `comparator.json` (permitted axioms) and
`deferred.json` (the declarations that are stated but not yet proved).

The audit reads the compiled kernel environment, so it sees what a text search cannot: `sorry`
(`sorryAx`), `native_decide` (`Lean.ofReduceBool`) and any locally declared `axiom`, including
through auxiliary declarations. `Lean.collectAxioms` is the function behind `#print axioms`.
Not part of any library target.
-/

open Lean

namespace Posture.Tooling

/-- The audited root: declarations of modules `Posture` and `Posture.*`. -/
def auditRoot : Name := `Posture

/-- The names of all constants defined in the modules under `auditRoot`. -/
def auditedConstants (env : Environment) : Array Name × Nat := Id.run do
  let mut names := #[]
  let mut modules := 0
  for h : i in [0:env.header.moduleNames.size] do
    if auditRoot.isPrefixOf env.header.moduleNames[i] then
      modules := modules + 1
      if let some data := env.header.moduleData[i]? then
        names := names ++ data.constNames
  return (names, modules)

/-- The kind of a constant, for the summary counts. -/
def constantKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Print the audit as a single line of JSON, between two marker lines. -/
def printAudit : CoreM Unit := do
  let env ← getEnv
  let (names, modules) := auditedConstants env
  let mut rows : Array Json := #[]
  for name in names do
    let some info := env.find? name | continue
    let axioms ← collectAxioms name
    rows := rows.push <| Json.mkObj [
      ("name", toJson name.toString),
      ("kind", toJson (constantKind info)),
      ("internal", toJson name.isInternalDetail),
      ("axioms", toJson (axioms.map (·.toString)))]
  let report := Json.mkObj [
    ("root", toJson auditRoot.toString),
    ("modules", toJson modules),
    ("declarations", Json.arr rows)]
  IO.println "MM-AXIOM-AUDIT-BEGIN"
  IO.println report.compress
  IO.println "MM-AXIOM-AUDIT-END"

end Posture.Tooling

#eval Posture.Tooling.printAudit
