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
  | If : List Instr -> List Instr -> Instr
  deriving Repr

inductive Expr : Type
  | int : Int → Expr
  | bool : Bool -> Expr
  | var : String -> Expr
  | binop : Binop -> Expr → Expr → Expr
  | letexpr : String -> Expr -> Expr -> Expr
  | ifexpr : Expr -> Expr -> Expr -> Expr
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
  | env, .ifexpr c t e      =>
      match eval env c with
      | .bool true => eval env t
      | _          => eval env e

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
  | env, .ifexpr c t e      =>
      compile env c ++ [Instr.If (compile env t) (compile env e)]

mutual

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
  | Instr.If pt pf =>
      match s with
      | .bool true :: s' => execute s' pt
      | _ :: s'          => execute s' pf
      | []               => s

def execute : Stack → List Instr → Stack
  | s, inst :: rest => execute (step s inst) rest
  | s, [] => s

end

end Instr

abbrev RegFile := Nat → Value
abbrev RegState := RegFile × EvalEnv

def RegFile.empty : RegFile := fun _ => .int 0

def RegFile.write (rs : RegFile) (r : Nat) (v : Value) : RegFile :=
  fun i => if i = r then v else rs i

inductive RegInstr : Type
  | Const : Nat → Value → RegInstr
  | Load : Nat → String → RegInstr
  | Binop : Nat → Binop → Nat → Nat → RegInstr
  | Let : String → Nat → List RegInstr → RegInstr
  | If : Nat → List RegInstr → List RegInstr → RegInstr
  deriving Repr

abbrev RegProgram := List RegInstr

namespace RegInstr

def compileAt : Nat → Expr → RegProgram
  | dst, .int n => [RegInstr.Const dst (.int n)]
  | dst, .bool b => [RegInstr.Const dst (.bool b)]
  | dst, .var x => [RegInstr.Load dst x]
  | dst, .binop o a b =>
      compileAt dst a ++ compileAt (dst + 1) b ++
        [RegInstr.Binop dst o dst (dst + 1)]
  | dst, .letexpr x v body =>
      compileAt dst v ++ [RegInstr.Let x dst (compileAt dst body)]
  | dst, .ifexpr c t e =>
      compileAt dst c ++ [RegInstr.If dst (compileAt dst t) (compileAt dst e)]

def compile (e : Expr) : RegProgram :=
  compileAt 0 e

mutual

def step : RegState → RegInstr → RegState
  | (rs, env), RegInstr.Const dst v =>
      (RegFile.write rs dst v, env)
  | (rs, env), RegInstr.Load dst x =>
      (RegFile.write rs dst (Expr.lookupVar env x), env)
  | (rs, env), RegInstr.Binop dst o r₁ r₂ =>
      (RegFile.write rs dst (applyBinop o (rs r₁) (rs r₂)), env)
  | (rs, env), RegInstr.Let x r body =>
      let (rs', _) := execute (rs, (x, rs r) :: env) body
      (rs', env)
  | (rs, env), RegInstr.If r pt pf =>
      match rs r with
      | .bool true => execute (rs, env) pt
      | _          => execute (rs, env) pf

def execute : RegState → RegProgram → RegState
  | st, inst :: rest => execute (step st inst) rest
  | st, [] => st

end

theorem execute_append (st : RegState) (p q : RegProgram) :
    RegInstr.execute st (p ++ q) = RegInstr.execute (RegInstr.execute st p) q := by
  induction p generalizing st with
  | nil => rfl
  | cons i p' ih =>
    simp only [List.cons_append, RegInstr.execute, ih]

theorem write_lt {rs : RegFile} {dst r : Nat} {v : Value} (h : r < dst) :
    RegFile.write rs dst v r = rs r := by
  unfold RegFile.write
  have hne : r ≠ dst := Nat.ne_of_lt h
  simp [hne]

theorem compile_preserves_lt (e : Expr) :
    ∀ (dst r : Nat) (rs : RegFile) (env : EvalEnv),
      r < dst →
      (RegInstr.execute (rs, env) (RegInstr.compileAt dst e)).1 r = rs r := by
  induction e with
  | int n =>
    intro dst r rs env h
    simp [RegInstr.compileAt, RegInstr.execute, RegInstr.step, write_lt h]
  | bool b =>
    intro dst r rs env h
    simp [RegInstr.compileAt, RegInstr.execute, RegInstr.step, write_lt h]
  | var x =>
    intro dst r rs env h
    simp [RegInstr.compileAt, RegInstr.execute, RegInstr.step, write_lt h]
  | binop o a b iha ihb =>
    intro dst r rs env h
    simp only [RegInstr.compileAt, execute_append]
    let st₁ := RegInstr.execute (rs, env) (RegInstr.compileAt dst a)
    let st₂ := RegInstr.execute st₁ (RegInstr.compileAt (dst + 1) b)
    have h₁ : st₁.1 r = rs r := iha dst r rs env h
    have h₂ : st₂.1 r = st₁.1 r := ihb (dst + 1) r st₁.1 st₁.2 (Nat.lt_trans h (Nat.lt_succ_self dst))
    simp only [RegInstr.execute, RegInstr.step]
    rw [write_lt h, h₂, h₁]
  | letexpr x v body ihv ihbody =>
    intro dst r rs env h
    simp only [RegInstr.compileAt, execute_append]
    let st₁ := RegInstr.execute (rs, env) (RegInstr.compileAt dst v)
    have h₁ : st₁.1 r = rs r := ihv dst r rs env h
    have hbody : (RegInstr.execute (st₁.1, (x, st₁.1 dst) :: st₁.2)
        (RegInstr.compileAt dst body)).1 r = st₁.1 r :=
      ihbody dst r st₁.1 ((x, st₁.1 dst) :: st₁.2) h
    simp only [RegInstr.execute, RegInstr.step]
    rw [hbody, h₁]
  | ifexpr c t e ihc iht ihe =>
    intro dst r rs env h
    simp only [RegInstr.compileAt, execute_append]
    let st₁ := RegInstr.execute (rs, env) (RegInstr.compileAt dst c)
    have h₁ : st₁.1 r = rs r := ihc dst r rs env h
    simp only [RegInstr.execute, RegInstr.step]
    cases hv : st₁.1 dst with
    | int n =>
      have hbranch : (RegInstr.execute st₁ (RegInstr.compileAt dst e)).1 r = st₁.1 r :=
        ihe dst r st₁.1 st₁.2 h
      rw [hbranch, h₁]
    | bool b =>
      cases b
      · have hbranch : (RegInstr.execute st₁ (RegInstr.compileAt dst e)).1 r = st₁.1 r :=
          ihe dst r st₁.1 st₁.2 h
        rw [hbranch, h₁]
      · have hbranch : (RegInstr.execute st₁ (RegInstr.compileAt dst t)).1 r = st₁.1 r :=
          iht dst r st₁.1 st₁.2 h
        rw [hbranch, h₁]

theorem compileAt_correct (e : Expr) :
    ∀ (dst : Nat) (rs : RegFile) (env : EvalEnv),
      let st' := RegInstr.execute (rs, env) (RegInstr.compileAt dst e)
      st'.1 dst = Expr.eval env e ∧ st'.2 = env := by
  induction e with
  | int n =>
    intro dst rs env
    simp [RegInstr.compileAt, RegInstr.execute, RegInstr.step, RegFile.write, Expr.eval]
  | bool b =>
    intro dst rs env
    simp [RegInstr.compileAt, RegInstr.execute, RegInstr.step, RegFile.write, Expr.eval]
  | var x =>
    intro dst rs env
    simp [RegInstr.compileAt, RegInstr.execute, RegInstr.step, RegFile.write, Expr.eval]
  | binop o a b iha ihb =>
    intro dst rs env
    simp only [RegInstr.compileAt, execute_append]
    let st₁ := RegInstr.execute (rs, env) (RegInstr.compileAt dst a)
    have h₁ := iha dst rs env
    have h₂ := ihb (dst + 1) st₁.1 st₁.2
    have hpres : (RegInstr.execute st₁ (RegInstr.compileAt (dst + 1) b)).1 dst = st₁.1 dst :=
      compile_preserves_lt b (dst + 1) dst st₁.1 st₁.2 (Nat.lt_succ_self dst)
    simp only at h₁ h₂
    simp only [RegInstr.execute, RegInstr.step]
    constructor
    · rw [hpres, h₁.1, h₂.1, h₁.2]
      simp [RegFile.write, Expr.eval]
    · exact Eq.trans h₂.2 h₁.2
  | letexpr x v body ihv ihbody =>
    intro dst rs env
    simp only [RegInstr.compileAt, execute_append]
    let st₁ := RegInstr.execute (rs, env) (RegInstr.compileAt dst v)
    have h₁ := ihv dst rs env
    have hbody := ihbody dst st₁.1 ((x, st₁.1 dst) :: st₁.2)
    simp only at h₁ hbody
    simp only [RegInstr.execute, RegInstr.step]
    rw [hbody.1, h₁.1, h₁.2]
    exact ⟨rfl, rfl⟩
  | ifexpr c t e ihc iht ihe =>
    intro dst rs env
    simp only [RegInstr.compileAt, execute_append]
    let st₁ := RegInstr.execute (rs, env) (RegInstr.compileAt dst c)
    have h₁ := ihc dst rs env
    simp only at h₁
    simp only [RegInstr.execute, RegInstr.step]
    match heq : Expr.eval env c with
    | .bool true =>
      rw [h₁.1, h₁.2, heq]
      simpa [Expr.eval, heq] using iht dst st₁.1 env
    | .bool false =>
      rw [h₁.1, h₁.2, heq]
      simpa [Expr.eval, heq] using ihe dst st₁.1 env
    | .int n =>
      rw [h₁.1, h₁.2, heq]
      simpa [Expr.eval, heq] using ihe dst st₁.1 env

theorem compile_correct (e : Expr) :
    (RegInstr.execute (RegFile.empty, []) (RegInstr.compile e)).1 0 = Expr.eval [] e := by
  exact (compileAt_correct e 0 RegFile.empty []).1

end RegInstr

/-- The compile env, runtime stack, and eval env agree slot-by-slot. -/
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
  | ifexpr c t e ihc iht ihe =>
    intro cenv s env h
    show Instr.execute s
        (Instr.compile cenv c ++ [Instr.If (Instr.compile cenv t) (Instr.compile cenv e)])
        = _
    rw [execute_append, ihc cenv s env h]
    show Instr.execute (Expr.eval env c :: s)
        [Instr.If (Instr.compile cenv t) (Instr.compile cenv e)]
        = Expr.eval env (.ifexpr c t e) :: s
    match heq : Expr.eval env c with
    | .bool true =>
      simp only [Instr.execute, Instr.step, Expr.eval, heq]
      exact iht cenv s env h
    | .bool false =>
      simp only [Instr.execute, Instr.step, Expr.eval, heq]
      exact ihe cenv s env h
    | .int n =>
      simp only [Instr.execute, Instr.step, Expr.eval, heq]
      exact ihe cenv s env h

theorem compile_correct (e : Expr) :
    Instr.execute [] (Instr.compile [] e) = [Expr.eval [] e] :=
  compile_step e [] [] [] .nil

end Instr
