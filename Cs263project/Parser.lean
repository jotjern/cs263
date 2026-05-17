import Cs263project.Expr
import Std.Internal.Parsec
import Std.Internal.Parsec.String

open Std.Internal.Parsec
open Std.Internal.Parsec.String

namespace Expr

def identP : Parser String := do
  let c ← satisfy (fun c => c.isAlpha || c = '_')
  let rest ← manyChars (satisfy (fun c => c.isAlphanum || c = '_'))
  return s!"{c}{rest}"

partial def exprP : Parser Expr := do
  ws
  (attempt do
    skipChar '('
    ws
    let op ← pchar '+' <|> pchar '-' <|> pchar '*' <|> pchar '>' <|> pchar '<'
    let e1 ← exprP
    let e2 ← exprP
    ws
    skipChar ')'
    match op with
    | '+' => return .binop Binop.Add e1 e2
    | '-' => return .binop Binop.Sub e1 e2
    | '*' => return .binop Binop.Mul e1 e2
    | '>' => return .binop Binop.Gt e1 e2
    | '<' => return .binop Binop.Lt e1 e2
    | _   => fail "unknown operator")
  <|> (do
    let n ← digits
    return .int (Int.ofNat n))
  <|> (attempt do
        skipString "let"
        ws
        skipChar '('
        ws
        let x ← identP
        let v ← exprP
        ws
        skipChar ')'
        let body ← exprP
        return .letexpr x v body)
  <|> (attempt do
        skipString "if"
        ws
        let c ← exprP
        let t ← exprP
        let e ← exprP
        return .ifexpr c t e)
  <|> (do
        let s ← identP
        match s with
        | "true"  => return .bool true
        | "false" => return .bool false
        | "let"   => fail "unexpected keyword 'let'"
        | "if"    => fail "unexpected keyword 'if'"
        | _       => return .var s)

def parse (s : String) : Except String Expr :=
  Parser.run (do let e ← exprP; ws; eof; return e) s

end Expr
