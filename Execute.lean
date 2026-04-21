import Cs263project.Expr
import Cs263project.Parser

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] => do
    let src ← IO.FS.readFile path
    match Expr.parse src with
    | .ok e => do
      IO.println (Instr.execute [] (Instr.compile e))
      return 0
    | .error m => do
      IO.eprintln s!"parse error: {m}"
      return 1
  | _ => do
    IO.eprintln "usage: execute <file.vsl>"
    return 1
