import Lean
import Lean.Util.FoldConsts
open Lean

/-- Export every direct project-to-project reference in types and proof terms. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Rainbow}] {} 0
  let mut ns : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`Rainbow).isPrefixOf m then
      for ci in data.constants do
        ns := ns.insert ci.name
  for n in ns do
    let some ci := env.checked.get.find? n | throw <| IO.userError s!"unknown {n}"
    let value := match ci with
      | .opaqueInfo v => some v.value
      | _ => ci.value?
    let category := match ci with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "def"
      | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "ctor"
      | .recInfo _ => "recursor"
      | _ => "other"
    IO.println s!"NODE\t{n}\t{category}\t{hash ci.type}\t{hash value}"
    if ci.type.hasSorry || (value.any fun v => v.hasSorry) then
      throw <| IO.userError s!"sorry in {n}"
    if category == "theorem" && value.isNone then
      throw <| IO.userError s!"body missing {n}"
    for a in ci.type.getUsedConstantsAsSet do
      if ns.contains a then IO.println s!"TYPE\t{n}\t{a}"
    if let some v := value then
      for a in v.getUsedConstantsAsSet do
        if ns.contains a then IO.println s!"BODY\t{n}\t{a}"
    for a in ci.getUsedConstantsAsSet do
      if ns.contains a then IO.println s!"EDGE\t{n}\t{a}"
