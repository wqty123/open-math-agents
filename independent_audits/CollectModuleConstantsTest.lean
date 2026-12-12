import B31PlaneAssembly

open Lean Lean.Meta

def collectConstants (env : Environment) (root : Name) : IO (List Name) := do
  let mut seen : NameSet := {}
  let mut todo : List Name := [root]
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | n :: rest =>
        todo := rest
        if !seen.contains n then
          seen := seen.insert n
          if let some info := env.find? n then
            let mut exprs := [info.type]
            if let some v := info.value? true then
              exprs := v :: exprs
            for e in exprs do
              for c in e.getUsedConstants do
                if !seen.contains c then
                  todo := c :: todo
  pure seen.toList

#eval show MetaM Unit from do
  let env ← getEnv
  let cs ← collectConstants env `B31PlaneAssembly.b31PlaneLeafEndpoint
  IO.println s!"count {cs.length}"
  for c in cs do
    let modName :=
      match env.getModuleIdxFor? c with
      | some idx =>
          match env.header.modules[idx.toNat]? with
          | some m => m.module
          | none => `missing
      | none => `local
    IO.println s!"{modName}\t{c}"
