# Verified Compilation for a Small Expression Language in Lean

Jo Gramnaes Tjernshaugen  
CS 263, Spring 2026

Project repository: <https://github.com/jotjern/cs263>

I wanted to understand compiler verification by building a small compiler in Lean and proving it correct end to end. The project is inspired by larger verified compilers such as CompCert, but I kept the language small enough that I could write both the implementation and the proofs myself. The main question was not how to build a realistic compiler, but what a compiler-correctness proof actually has to keep track of.

The implementation has a small source language, two target-machine designs, compilers from the source language to each target, execution semantics for the languages involved, and correctness theorems relating source evaluation to target execution. The source language includes integers, booleans, variables, `let` bindings, binary operations, and conditionals. I first verified a stack-machine compiler, then added a structured register-machine compiler so I could compare how the target design changes the proof.

I also added a parser and two command-line tools for running source programs directly or through the compiled stack-machine backend. These tools are separate from the proof, but they helped me check examples while developing the definitions.

## Source Language

The source language is represented by the Lean inductive type `Expr`. Its syntax includes:

- integer constants
- boolean constants
- variables
- binary operations
- `let` bindings
- conditionals

The binary operations are:

- addition
- subtraction
- multiplication
- less-than comparison
- greater-than comparison

Values are either integers or booleans:

```lean
inductive Value : Type
  | int : Int -> Value
  | bool : Bool -> Value
```

The source evaluator has type:

```lean
Expr.eval : EvalEnv -> Expr -> Value
```

## Stack-Machine Target

The first target language is a small stack machine. Its instructions are:

```lean
inductive Instr : Type
  | Const : Value -> Instr
  | Binop : Binop -> Instr
  | Var : Nat -> Instr
  | Slide : Instr
  | If : List Instr -> List Instr -> Instr
```

The stack machine uses a list of values as its runtime stack. `Const` pushes a value. `Binop` pops two values, applies a binary operation, and pushes the result. `Var n` reads the `n`th stack slot and pushes a copy of it. `Slide` removes the second stack element while preserving the top element; this is used to discard a let-bound value after evaluating the body. `If` is a structured branch instruction containing two subprograms.

The compiler maps expressions to stack-machine programs. A binary operation compiles the left subexpression, then the right subexpression, and then emits the binary operator:

```lean
compile env a ++ compile (Option.none :: env) b ++ [Instr.Binop o]
```

The `Option.none` in the compile-time environment records that evaluating the left subexpression has pushed an unnamed intermediate value onto the stack. Since variables are compiled to stack offsets, the compiler has to account for that temporary stack slot before compiling the right subexpression.

## Stack Compiler Correctness

The main stack-machine theorem is:

```lean
theorem compile_correct (e : Expr) :
    Instr.execute [] (Instr.compile [] e) = [Expr.eval [] e]
```

In other words, if a closed expression is compiled and run from an empty stack, the stack machine ends with exactly the source result on the stack.

The stronger induction theorem is:

```lean
theorem compile_step (e : Expr) :
    forall (cenv : CompEnv) (s : Stack) (env : EvalEnv),
      Coherent cenv s env ->
      Instr.execute s (Instr.compile cenv e) = Expr.eval env e :: s
```

The key proof invariant is `Coherent`, which relates three things:

- the compile-time environment
- the runtime stack
- the source evaluation environment

The compile-time environment is a list of `Option String`. A `some x` entry means that the corresponding stack slot stores the source variable `x`. A `none` entry means that the stack slot contains an unnamed intermediate value.

I needed this invariant because source evaluation uses variable names, while target execution uses numeric stack offsets. The lemma `coherent_lookup` is the point where those two views of the environment are connected.

After setting up `Coherent`, most compiler cases follow by structural induction over the source expression. The binary-operation case also needs an append lemma for target execution:

```lean
execute_append :
  Instr.execute s (p ++ q) = Instr.execute (Instr.execute s p) q
```

In the `let` case, the proof extends the invariant with a new named stack slot. In the conditional case, it first runs the compiled condition and then applies the induction hypothesis to the branch selected by the source evaluator.

## Register-Machine Target

To better match the proposal's goal of exploring design choices, I added a second backend: a small structured register machine.

The register-machine instructions are:

```lean
inductive RegInstr : Type
  | Const : Nat -> Value -> RegInstr
  | Load : Nat -> String -> RegInstr
  | Binop : Nat -> Binop -> Nat -> Nat -> RegInstr
  | Let : String -> Nat -> List RegInstr -> RegInstr
  | If : Nat -> List RegInstr -> List RegInstr -> RegInstr
```

A register file is modeled as a function:

```lean
abbrev RegFile := Nat -> Value
```

The register machine is structured rather than fully assembly-like. In particular, `Let` and `If` contain nested programs instead of being encoded with jumps. I chose this as a compromise: it still forced a different compiler proof from the stack backend, without making the project mostly about program counters.

The register compiler is destination-register based:

```lean
RegInstr.compileAt : Nat -> Expr -> RegProgram
```

The intended meaning is that `compileAt dst e` produces code that stores the value of `e` in register `dst`. For a binary operation, the compiler puts the left subexpression in `dst`, puts the right subexpression in `dst + 1`, and then writes the binary-operation result back to `dst`.

This differs from the stack compiler, which relies on implicit stack growth and stack offsets. In the register compiler, the destination of each result is explicit.

## Register Compiler Correctness

The main register-machine theorem is:

```lean
theorem RegInstr.compile_correct (e : Expr) :
    (RegInstr.execute (RegFile.empty, []) (RegInstr.compile e)).1 0 =
      Expr.eval [] e
```

The stronger theorem is:

```lean
theorem RegInstr.compileAt_correct (e : Expr) :
    forall (dst : Nat) (rs : RegFile) (env : EvalEnv),
      let st' := RegInstr.execute (rs, env) (RegInstr.compileAt dst e)
      st'.1 dst = Expr.eval env e ∧ st'.2 = env
```

This theorem is the register-machine version of the stronger stack theorem: after the compiled code runs, register `dst` contains the source value, and the source environment has been restored.

The key supporting lemma is:

```lean
compile_preserves_lt :
  forall dst r rs env,
    r < dst ->
    (RegInstr.execute (rs, env) (RegInstr.compileAt dst e)).1 r = rs r
```

This lemma says that compiling into register `dst` does not modify registers below `dst`. It is especially important for binary operations. After compiling the left operand into `dst`, the compiler compiles the right operand into `dst + 1`. The final `Binop` instruction still needs the left operand, so the proof has to show that the right-operand code did not overwrite `dst`.

This plays the same role in the register proof that `Coherent` plays in the stack proof. The stack proof is mostly about relating names to stack positions. The register proof is mostly about showing that temporary-register allocation does not destroy values that are still needed.

## Comparison of the Two Backends

The two backends led to different proof obligations.

The stack machine is compact and close to the usual compilation strategy for expression languages. It does not need explicit register allocation. However, the proof requires careful bookkeeping about the relationship between source variables and runtime stack slots. This led to the `Coherent` invariant.

The register machine makes intermediate storage explicit. In some ways this makes the generated code easier to read, since each expression is compiled into a known destination register. The tradeoff is that the proof needs a different kind of invariant: compiling into higher-numbered registers must preserve lower-numbered registers.

The stack machine's proof felt more like proving an environment-layout invariant. The register machine's proof felt more like proving a simple register-allocation discipline. This was one of the main things I wanted to see: changing the target machine changes not just the compiler, but also the proof that has to be written.

Neither target is a fully realistic assembly language. Both use structured conditionals, and the register machine also uses a structured `Let` instruction. I considered using a lower-level jump-based target, with explicit program counters and branch offsets. That design would be closer to real assembly, but it would require a significantly more complex execution semantics and correctness proof. In particular, the proof would likely need to reason about control-flow positions and instruction-address arithmetic. Given the scope of the project, I chose structured control flow so that I could complete two verified backends rather than only partially implement a more realistic one.

## Parser and Executables

I wrote a simple parser for a small concrete syntax. Example programs include:

```scheme
(> 1 2)
```

```scheme
let (x 5) let (y 3) (+ x (* y y))
```

```scheme
let (x 10) if (> x 5) (* x 2) (- x 1)
```

There are two executable entry points:

- `interpret`, which parses and evaluates a source file directly
- `execute`, which parses, compiles to the stack machine, and executes the compiled program

For the current examples, both paths produce the same results. This does not replace the proof, but it was a good sanity check while developing the definitions.

## Things Tried and Design Decisions

Several parts of the final design came from trying simpler versions first.

At first, the source language only needed arithmetic expressions. This made compilation straightforward, because every expression just pushed a value onto the stack. Adding variables made the proof more interesting. Source variables are name-based, but the stack machine accesses values by numeric offset. This forced the introduction of a compile-time environment and the `Coherent` invariant.

The `let` construct also forced a choice about stack cleanup. One option was to leave let-bound values on the stack forever. That would make compilation simpler, but it would make the generated stack grow unnecessarily and make the correctness statement less clean. Instead, I added the `Slide` instruction, which keeps the body result while removing the let-bound value underneath it.

For conditionals, I considered a lower-level jump-based design. That would have been more assembly-like, but it would also have changed the target semantics from simple list execution to a program-counter semantics. I chose a structured `If` instruction instead. This was less realistic, but it made the branch proof fit naturally into the existing structural induction.

For the second backend, I considered making a very low-level register machine with explicit labels or jumps. I again chose a structured version because the goal was to compare proof structures, not to spend most of the project on control-flow machinery. The resulting register backend still differs from the stack backend because it uses destination registers and requires a register-preservation lemma.

I also considered adding a type system. I decided to leave this for future work because of time constraints. 

## Limitations

The first extension I would add is a type system. That would fit naturally with the current language, but the compiler-correctness proofs and the second backend took priority within the available time. The current semantics is therefore intentionally total: programs always evaluate to some value, even in cases that a typed language would reject. A typed version could add a `HasType` relation and prove compiler correctness for well-typed expressions, or change evaluation to return errors explicitly.

I also left lower-level control flow for future work. Both current targets use structured control flow, which kept the semantics and proofs focused on compiler correctness. A later version could replace these structured branches with jumps, labels, program counters, and control-flow graphs.

The source language could also be extended beyond expressions. It currently does not include mutation, loops, a heap, function calls, or recursion. I kept these out of scope because the smaller language was already enough to make the compiler proofs interesting.

Another direction would be to verify more of the front end. The current correctness theorems apply to the Lean AST and compiler. The parser and command-line tools are there to make the examples easier to run, and they could be connected more directly to the verified core later.

## Conclusion

This project gave me a concrete way to work through the main pieces of a compiler-correctness proof. I implemented a small expression language, wrote two different compilers for it, and proved that both targets preserve the behavior of the source evaluator. The stack-machine proof centered on relating source variables to stack positions, while the register-machine proof centered on preserving registers that still hold needed values.

The main takeaway is that the target machine design matters a lot for the proof. Even for a small language, different backends lead to different invariants and different proof obligations. Keeping the language small made it possible to finish the full verified path, while still showing the basic pattern of verified compilation: define the source and target semantics precisely, write the compiler, identify the right invariant, and prove that compiled code behaves like the source program.
