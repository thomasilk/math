import Lean

open Lean Meta

def reportTarget (reportModules : Array String) (name : Name) : MetaM Unit := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? name | throwError "Cannot find module for {name}"
  let some range ← findDeclarationRanges? name | throwError "Cannot find position for {name}"
  let type := (← getConstInfo name).type
  let formal := (← ppExpr type).pretty 94
  let mut refs := #[]
  for dep in type.getUsedConstants do
    if let some j := env.getModuleIdxFor? dep then
      let md := env.header.moduleNames[j.toNat]!
      if reportModules.contains md.toString then
        if let some info ← findDeclarationRanges? dep then
          refs := refs.push (Json.mkObj [("name", toJson dep.toString),
              ("module", toJson md.toString), ("line", toJson info.selectionRange.pos.line),
              ("end", toJson info.range.endPos.line)])
  IO.println <| (Json.mkObj [("name", toJson name.toString), ("refs", toJson refs),
    ("module", toJson env.header.moduleNames[i.toNat]!.toString),
    ("line", toJson range.selectionRange.pos.line), ("type", toJson formal)]).compress
