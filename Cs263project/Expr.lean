inductive Binop : Type
  | Add : Binop
  | Sub : Binop
  | Mul : Binop
  deriving Repr

inductive Instr : Type
  | Const : Int -> Instr
  | Binop : Binop -> Instr
  deriving Repr

inductive Expr : Type
  | int : Int → Expr
  | binop : Binop -> Expr → Expr → Expr
  deriving Repr

abbrev Stack := List Int
abbrev Program := List Instr
namespace Expr
def eval : Expr → Int
  | .int n     => n
  | .binop o a b =>
    match o with
      | .Add => eval a + eval b
      | .Sub => eval a - eval b
      | .Mul => eval a * eval b

end Expr
namespace Instr
def compile : Expr -> List Instr
  | Expr.int n => [Instr.Const n]
  | Expr.binop o a b => ((List.concat (List.append (compile a) (compile b)) (Instr.Binop o)))

def step (s : Stack) : Instr → Stack
  | Instr.Const n => n :: s
  | Instr.Binop o =>
      match s with
      | y :: x :: rest =>
          (match o with
           | .Add => x + y
           | .Sub => x - y
           | .Mul => x * y) :: rest
      | _ => s

def execute : Stack → List Instr → Stack
  | s, inst :: rest => execute (step s inst) rest
  | s, [] => s

end Instr

theorem compile_correct' (e : Expr) (s : Stack) (p : Program) :
    Instr.execute s (Instr.compile e ++ p) = Instr.execute (Expr.eval e :: s) p := by
  induction e generalizing s p with
  | int n => rfl
  | binop o a b iha ihb =>
    show Instr.execute s
        (((Instr.compile a ++ Instr.compile b).concat (Instr.Binop o)) ++ p) = _
    rw [List.concat_eq_append, List.append_assoc, List.append_assoc, iha, ihb]
    cases o <;> rfl

theorem compile_correct (e : Expr) :
    Instr.execute [] (Instr.compile e) = [Expr.eval e] := by
  have h := compile_correct' e [] []
  simpa using h
