import LeanExport.Basic
import Lean

/-!
Export all public WavePLC theorems and their dependencies. Proof data
goes to standard output and the count goes to standard error.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `WavePLC}] {}
  let mut roots : Array Name := #[]
  for (name, info) in env.constants.toList do
    if !(`WavePLC).isPrefixOf name || name.isInternal || !info.isTheorem then continue
    let some idx := env.getModuleIdxFor? name | continue
    if (`WavePLC).isPrefixOf env.header.moduleNames[idx.toNat]! then
      roots := roots.push name
  if roots.isEmpty then throw <| IO.userError "No WavePLC theorems found"
  IO.eprintln s!"Exporting {roots.size} named WavePLC theorems with their dependencies."
  LeanExport.dumpEnv env (some (roots.qsort Name.lt).toList)
