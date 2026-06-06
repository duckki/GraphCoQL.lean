import GraphCoQL.Lib.Basic
import GraphCoQL.Schema

namespace GraphCoQL

inductive ResponseValue (Scalar : Type u) where
  | leaf : Option Scalar -> ResponseValue Scalar
  | object : List (Name × ResponseValue Scalar) -> ResponseValue Scalar
  | array : List (ResponseValue Scalar) -> ResponseValue Scalar
deriving Repr, BEq

abbrev GraphQLResponse (Scalar : Type u) := List (Name × ResponseValue Scalar)

namespace ResponseValue

def size : ResponseValue Scalar -> Nat
  | leaf _ => 1
  | object fields => fields.length + 1
  | array values => values.length + 1

partial def isNonRedundant : ResponseValue Scalar -> Bool
  | leaf _ => true
  | object fields =>
      fields.all (fun field => isNonRedundant field.2)
        && List.uniqueBy Prod.fst fields
  | array values => values.all isNonRedundant

end ResponseValue

end GraphCoQL
