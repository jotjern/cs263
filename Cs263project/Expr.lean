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
  | Var : Nat -> Instr
  | Slide : Instr
  deriving Repr

inductive Expr : Type
  | int : Int → Expr
  | bool : Bool -> Expr
  | var : String -> Expr
  | binop : Binop -> Expr → Expr → Expr
  | letexpr : String -> Expr -> Expr -> Expr
  deriving Repr

abbrev Stack := List Value
abbrev Program := List Instr
abbrev EvalEnv := List (String × Value)
abbrev CompEnv := List (Option String)

def applyBinop : Binop → Value → Value → Value
  | .Add, .int x, .int y => .int (x + y)
  | .Sub, .int x, .int y => .int (x - y)
  | .Mul, .int x, .int y => .int (x * y)
  | .Lt, .int x, .int y => .bool (x < y)
  | .Gt, .int x, .int y => .bool (x > y)
  | _,    _,      _      => .int 0

namespace Expr

def lookupVar : EvalEnv → String → Value
  | [], _ => .int 0
  | (y, v) :: rest, x => if x = y then v else lookupVar rest x

def eval : EvalEnv → Expr → Value
  | _,   .int n             => .int n
  | _,   .bool b            => .bool b
  | env, .var x             => lookupVar env x
  | env, .binop o a b       => applyBinop o (eval env a) (eval env b)
  | env, .letexpr x v body  => eval ((x, eval env v) :: env) body

end Expr

namespace Instr

def indexOf : CompEnv → String → Nat
  | [], _ => 0
  | Option.some y :: rest, x => if x = y then 0 else indexOf rest x + 1
  | Option.none   :: rest, x => indexOf rest x + 1

def compile : CompEnv → Expr → List Instr
  | _,   .int n             => [Instr.Const (.int n)]
  | _,   .bool b            => [Instr.Const (.bool b)]
  | env, .var x             => [Instr.Var (indexOf env x)]
  | env, .binop o a b       =>
      compile env a ++ compile (Option.none :: env) b ++ [Instr.Binop o]
  | env, .letexpr x v body  =>
      compile env v ++ compile (Option.some x :: env) body ++ [Instr.Slide]

def step (s : Stack) : Instr → Stack
  | Instr.Const v => v :: s
  | Instr.Binop o =>
      match s with
      | b :: a :: rest => applyBinop o a b :: rest
      | _ => s
  | Instr.Var n => (s[n]?).getD (.int 0) :: s
  | Instr.Slide =>
      match s with
      | top :: _ :: rest => top :: rest
      | _ => s

def execute : Stack → List Instr → Stack
  | s, inst :: rest => execute (step s inst) rest
  | s, [] => s

end Instr

/-- The compile env, runtime stack, and eval env agree slot-by-slot:
    a `none` slot in the compile env corresponds to an unnamed stack
    value (an intermediate from binop), while a `some x` slot pairs the
    name `x` with the stack value `v` and also appears in the eval env. -/
inductive Coherent : CompEnv → Stack → EvalEnv → Prop
  | nil  : Coherent [] [] []
  | skip {ce s env v} :
      Coherent ce s env → Coherent (Option.none :: ce) (v :: s) env
  | bind {ce s env x v} :
      Coherent ce s env → Coherent (Option.some x :: ce) (v :: s) ((x, v) :: env)

namespace Instr

theorem execute_append (s : Stack) (p q : Program) :
    Instr.execute s (p ++ q) = Instr.execute (Instr.execute s p) q := by
  induction p generalizing s with
  | nil => rfl
  | cons i p' ih =>
    simp only [List.cons_append, Instr.execute, ih]

theorem coherent_lookup {cenv : CompEnv} {s : Stack} {env : EvalEnv}
    (h : Coherent cenv s env) (x : String) :
    (s[Instr.indexOf cenv x]?).getD (.int 0) = Expr.lookupVar env x := by
  induction h with
  | nil => rfl
  | @skip ce s' env' v h' ih =>
    show ((v :: s')[Instr.indexOf (Option.none :: ce) x]?).getD (.int 0)
         = Expr.lookupVar env' x
    simp only [Instr.indexOf, List.getElem?_cons_succ]
    exact ih
  | @bind ce s' env' y v h' ih =>
    show ((v :: s')[Instr.indexOf (Option.some y :: ce) x]?).getD (.int 0)
         = Expr.lookupVar ((y, v) :: env') x
    simp only [Instr.indexOf, Expr.lookupVar]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
      exact ih

theorem compile_step (e : Expr) :
    ∀ (cenv : CompEnv) (s : Stack) (env : EvalEnv),
      Coherent cenv s env →
      Instr.execute s (Instr.compile cenv e) = Expr.eval env e :: s := by
  induction e with
  | int n =>
    intros cenv s env _
    rfl
  | bool b =>
    intros cenv s env _
    rfl
  | var x =>
    intro cenv s env h
    show Instr.execute s [Instr.Var (Instr.indexOf cenv x)] = _
    simp only [Instr.execute, Instr.step, Expr.eval]
    rw [coherent_lookup h x]
  | binop o a b iha ihb =>
    intro cenv s env h
    show Instr.execute s
        (Instr.compile cenv a ++ Instr.compile (Option.none :: cenv) b
          ++ [Instr.Binop o]) = _
    rw [execute_append, execute_append]
    rw [iha cenv s env h]
    rw [ihb (Option.none :: cenv) (Expr.eval env a :: s) env (.skip h)]
    rfl
  | letexpr x v body ihv ihbody =>
    intro cenv s env h
    show Instr.execute s
        (Instr.compile cenv v ++ Instr.compile (Option.some x :: cenv) body
          ++ [Instr.Slide]) = _
    rw [execute_append, execute_append]
    rw [ihv cenv s env h]
    rw [ihbody (Option.some x :: cenv) (Expr.eval env v :: s)
        ((x, Expr.eval env v) :: env) (.bind h)]
    rfl

theorem compile_correct (e : Expr) :
    Instr.execute [] (Instr.compile [] e) = [Expr.eval [] e] :=
  compile_step e [] [] [] .nil

end Instr
