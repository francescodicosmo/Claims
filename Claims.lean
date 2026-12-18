module

public meta import Lean.Elab.Command

meta section

open Lean Elab Command

namespace Claims

-- Store fully qualified claim names across module boundaries.
initialize registry : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[]
  }

/-- Records a statement as a definition of Prop, without assuming it to be true. -/
elab "claim " id:ident " : " statement:term : command => do
  let name := (← getCurrNamespace) ++ id.getId
  let spec := mkIdentFrom id (id.getId ++ `spec)
  -- Other modules need the statement even when definitions are private by default.
  if (← getEnv).header.isModule then
    elabCommand (← `(@[expose] public def $spec : Prop := $statement))
  else
    elabCommand (← `(def $spec : Prop := $statement))
  modifyEnv fun env => registry.addEntry env name

/-- Check all registered claims. An empty registry only warns in development mode. -/
private def checkRegisteredClaims (strict : Bool) : CommandElabM Unit := do
  let report : MessageData → CommandElabM Unit := fun msg =>
    if strict then logError msg else logWarning msg

  let env ← getEnv
  let names := registry.getState env

  if names.isEmpty && !strict then
    logWarning "No registered claim. Check imports."

  for name in names do
    let some info := env.find? name
      | report m!"Missing theorem {name}."
        continue

    -- Imported theorems can appear as axioms when their proofs are hidden.
    unless (info matches .thmInfo _) || getOriginalConstKind? env name == some .thm do
      report m!"{name} must be a theorem or lemma."
      continue

    let spec := name ++ `spec
    let some (.defnInfo decl) := env.find? spec
      | report m!"Specification {spec} not available."
        continue

    let correct ← liftTermElabM do
      Meta.isDefEq info.type decl.value

    unless correct do
      report m!"Wrong statement for {name}.\nExpected {decl.value}\nFound {info.type}"

/-- Report claim violations as warnings. -/
elab "#checkClaims" : command =>
  checkRegisteredClaims false

/-- Report claim violations as errors. -/
elab "#checkClaims!" : command =>
  checkRegisteredClaims true

end Claims
