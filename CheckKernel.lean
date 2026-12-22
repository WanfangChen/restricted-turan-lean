import Lean.Replay
import Lean.Util.Path

/-!
Kernel replay for one locally compiled paper. Read the declarations from
the .olean, load only its imports, and submit the declarations to the kernel
again. Runtime helpers for recursive definitions are not proof terms. Check
that every such helper has a logical declaration, and leave helpers out
of the environment in which the kernel checks the proof terms.
-/

open Lean

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Expected one local .olean path")
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData file
  let env ← importModules data.imports {} (trustLevel := 0) (loadExts := false)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut helpers : Array Name := #[]
  for ci in data.constants do
    if ci.isUnsafe || ci.isPartial then
      let .str parent "_unsafe_rec" := ci.name
        | throw (IO.userError s!"Not eligible for kernel replay {ci.name}")
      let .defnInfo _ := ci
        | throw (IO.userError s!"Unexpected runtime declaration {ci.name}")
      helpers := helpers.push parent
      continue
    match ci with
    | .axiomInfo _ => throw (IO.userError s!"Local postulate {ci.name}")
    | .thmInfo _ => proofs := proofs + 1
    | _ => pure ()
    if decls.contains ci.name then
      throw (IO.userError s!"Duplicate declaration {ci.name}")
    decls := decls.insert ci.name ci
  if proofs == 0 then
    throw (IO.userError "No proofs found")
  for p in helpers do
    unless decls.contains p do
      throw (IO.userError s!"Missing logical definition {p}")
    IO.println s!"Excluded runtime helper {p}._unsafe_rec"
  let checked ← Environment.replay decls env
  for (n, _) in decls do
    unless checked.contains n do
      throw (IO.userError s!"Missing declaration {n}")
  IO.println s!"PASS {file}    constants {decls.size}    theorem constants including auxiliaries {proofs}    runtime helpers {helpers.size}"
