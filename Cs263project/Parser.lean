import Cs263project.Expr
import Std.Internal.Parsec
import Std.Internal.Parsec.String

open Std.Internal.Parsec
open Std.Internal.Parsec.String

namespace Expr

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
  <|> (do
    skipString "false"
    return .bool false
  )<|> (do
    skipString "true"
    return .bool true
  )

def parse (s : String) : Except String Expr :=
  Parser.run (do let e ← exprP; ws; eof; return e) s

end Expr
