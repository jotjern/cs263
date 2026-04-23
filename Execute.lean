import Cs263project.Expr
import Cs263project.Parser

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] => do
    let src ← IO.FS.readFile path
    match Expr.parse src with
    | .ok e => do
      match Instr.execute [] (Instr.compile [] e) with
      | [n] => do IO.println n; return 0
      | s   => do IO.eprintln s!"execution error, final stack: {s}"; return 1
    | .error m => do
      IO.eprintln s!"parse error: {m}"
      return 1
  | _ => do
    IO.eprintln "usage: execute <file.vsl>"
    return 1
