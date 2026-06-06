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
  · simp_wf
    rename_i hmem
    cases field with
    | mk name value =>
        have hpair : sizeOf value < sizeOf (name, value) := by
          simp
          simpa [Nat.add_comm] using Nat.succ_pos (sizeOf name)
        exact Nat.lt_trans hpair
          (by
            simpa [Nat.add_comm] using
              Nat.lt_trans (List.sizeOf_lt_of_mem hmem) (Nat.lt_succ_self (sizeOf fields)))
  · simp_wf
    rename_i hmem
    simpa [Nat.add_comm] using
      Nat.lt_trans (List.sizeOf_lt_of_mem hmem) (Nat.lt_succ_self (sizeOf values))

mutual

def isNonRedundant : ResponseValue Scalar -> Bool
  | leaf _ => true
  | object fields => fieldsAreNonRedundant fields && List.uniqueBy Prod.fst fields
  | array values => valuesAreNonRedundant values

def fieldsAreNonRedundant : List (Name × ResponseValue Scalar) -> Bool
  | [] => true
  | field :: rest => isNonRedundant field.2 && fieldsAreNonRedundant rest

def valuesAreNonRedundant : List (ResponseValue Scalar) -> Bool
  | [] => true
  | value :: rest => isNonRedundant value && valuesAreNonRedundant rest

end

end ResponseValue

end GraphCoQL
