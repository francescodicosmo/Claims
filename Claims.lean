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

/-- Verify the names and statements of theorems for local and imported claims.
Lean is still responsible for flagging proofs with `sorry`. -/
elab "#checkClaims" : command => do
  let env ← getEnv
  let names := registry.getState env
  if names.isEmpty then
    logWarning "No registered claim. Check imports."
  for name in names do
    let some info := env.find? name
      | logError m!"Missing theorem {name}."
        continue
    -- Imported theorems can have opaque bodies and appear as axioms.
    unless (info matches .thmInfo _) || getOriginalConstKind? env name == some .thm do
      logError m!"{name} must be a theorem or lemma."
      continue
    let spec := name ++ `spec
    let some (.defnInfo decl) := env.find? spec
      | logError m!"Specification {spec} not available."
        continue
    let correct ← liftTermElabM do
      Meta.isDefEq info.type decl.value
    unless correct do
      logError m!"Wrong statement for {name}.\nExpected {decl.value}\nFound {info.type}"

end Claims
