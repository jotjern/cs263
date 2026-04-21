import Std
import Cs263project.Expr
import Cs263project.Parser

open List

#eval Expr.eval (Expr.binop Binop.Add (Expr.int 3) (Expr.int 4))

#eval Expr.parse "(- 2 (* 5 (+ 4 4)))"

#eval match Expr.parse "(- 2 (* 5 (+ 4 4)))" with
  | .ok e    => s!"result: {Expr.eval e}"
  | .error m => s!"parse error: {m}"

#eval Instr.execute [] (Instr.compile (Expr.binop Binop.Add (Expr.int 3) (Expr.int 4)))
