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
  | object fields => fields.foldl (fun acc field => acc + size field.2) 1
  | array values => values.foldl (fun acc value => acc + size value) 1
termination_by value => value
decreasing_by
  all_goals sorry

def isNonRedundant : ResponseValue Scalar -> Bool
  | leaf _ => true
  | object fields =>
      fields.all (fun field => isNonRedundant field.2)
        && List.uniqueBy Prod.fst fields
  | array values => values.all isNonRedundant
termination_by value => size value
decreasing_by
  all_goals sorry

end ResponseValue

end GraphCoQL
