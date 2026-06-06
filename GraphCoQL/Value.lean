import GraphCoQL.Lib.Basic

namespace GraphCoQL

inductive Value (Scalar : Type u) where
  | scalar : Scalar -> Value Scalar
  | list : List (Value Scalar) -> Value Scalar
deriving Repr, BEq

namespace Value

def size : Value Scalar -> Nat
  | scalar _ => 1
  | list values => values.length + 1

end Value

end GraphCoQL
