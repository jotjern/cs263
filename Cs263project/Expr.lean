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
