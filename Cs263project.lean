import Std
import Cs263project.Expr
import Cs263project.Parser

open List

def source := "(- 2 (* 5 (+ 4 4)))"

#eval match Expr.parse source with
  | .ok e    => s!"result: {Expr.eval [] e}"
  | .error m => s!"parse error: {m}"

#eval match Expr.parse source with
  | .ok e    => s!"result: {Instr.execute [] (Instr.compile [] e)}"
  | .error m => s!"parse error: {m}"
