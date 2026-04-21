inductive Expr : Type
  | int : Int → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  deriving Repr

namespace Expr

def eval : Expr → Int
  | .int n     => n
  | .add a b   => eval a + eval b
  | .sub a b   => eval a - eval b
  | .mul a b   => eval a * eval b

end Expr

abbrev Stack := List Int

inductive Instr : Type
  | Const : Int -> Instr
  | Add : Instr
  | Sub : Instr
  | Mul : Instr
  deriving Repr

namespace Instr
def compile : Expr -> List Instr
  | Expr.int n => [Instr.Const n]
  | Expr.add a b => ((List.concat (List.append (compile a) (compile b)) Instr.Add))
  | Expr.sub a b => ((List.concat (List.append (compile a) (compile b)) Instr.Sub))
  | Expr.mul a b => ((List.concat (List.append (compile a) (compile b)) Instr.Mul))

def step (s : Stack) : Instr → Stack
  | Instr.Const n => s ++ [n]
  | Instr.Add =>
      match s with
      | x :: y :: rest => (x + y) :: rest
      | _ => s
  | Instr.Sub =>
      match s with
      | x :: y :: rest => (x - y) :: rest
      | _ => s
  | Instr.Mul =>
      match s with
      | x :: y :: rest => (x * y) :: rest
      | _ => s

def execute : Stack → List Instr → Int
  | [n], [] => n
  | s, inst :: rest => execute (step s inst) rest
  | _, [] => 0

end Instr
