inductive Binop : Type
  | Add : Binop
  | Sub : Binop
  | Mul : Binop
  | Lt : Binop
  | Gt : Binop
  deriving Repr

inductive Value : Type
  | int : Int -> Value
  | bool : Bool -> Value
  deriving Repr

instance : ToString Value where
  toString
    | .int n => toString n
    | .bool b => toString b

inductive Instr : Type
  | Const : Value -> Instr
  | Binop : Binop -> Instr
  deriving Repr

inductive Expr : Type
  | int : Int → Expr
  | bool : Bool -> Expr
  | binop : Binop -> Expr → Expr → Expr
  deriving Repr

abbrev Stack := List Value
abbrev Program := List Instr

def applyBinop : Binop → Value → Value → Value
  | .Add, .int x, .int y => .int (x + y)
  | .Sub, .int x, .int y => .int (x - y)
  | .Mul, .int x, .int y => .int (x * y)
  | .Lt, .int x, .int y => .bool (x < y)
  | .Gt, .int x, .int y => .bool (x > y)
  | _,    _,      _      => .int 0

namespace Expr
def eval : Expr → Value
  | .int n      => .int n
  | .bool b     => .bool b
  | .binop o a b => applyBinop o (eval a) (eval b)

end Expr

namespace Instr
def compile : Expr -> List Instr
  | Expr.int n       => [Instr.Const (.int n)]
  | Expr.bool b      => [Instr.Const (.bool b)]
  | Expr.binop o a b =>
      ((List.concat (List.append (compile a) (compile b)) (Instr.Binop o)))

def step (s : Stack) : Instr → Stack
  | Instr.Const v => v :: s
  | Instr.Binop o =>
      match s with
      | b :: a :: rest => applyBinop o a b :: rest
      | _ => s

def execute : Stack → List Instr → Stack
  | s, inst :: rest => execute (step s inst) rest
  | s, [] => s

end Instr

theorem compile_correct' (e : Expr) (s : Stack) (p : Program) :
    Instr.execute s (Instr.compile e ++ p) = Instr.execute (Expr.eval e :: s) p := by
  induction e generalizing s p with
  | int n => rfl
  | bool b => rfl
  | binop o a b iha ihb =>
    show Instr.execute s
        (((Instr.compile a ++ Instr.compile b).concat (Instr.Binop o)) ++ p) = _
    rw [List.concat_eq_append, List.append_assoc, List.append_assoc, iha, ihb]
    rfl

theorem compile_correct (e : Expr) :
    Instr.execute [] (Instr.compile e) = [Expr.eval e] := by
  simpa using compile_correct' e [] []
