import GraphCoQL.Schema
import GraphCoQL.Value

namespace GraphCoQL

inductive Selection (Scalar : Type u) where
  | singleField : Name -> List (Name × Value Scalar) -> Selection Scalar
  | singleAliasedField : Name -> Name -> List (Name × Value Scalar) -> Selection Scalar
  | nestedField : Name -> List (Name × Value Scalar) -> List (Selection Scalar) -> Selection Scalar
  | nestedAliasedField : Name -> Name -> List (Name × Value Scalar) -> List (Selection Scalar) -> Selection Scalar
  | inlineFragment : Name -> List (Selection Scalar) -> Selection Scalar
deriving Repr, BEq

structure Query (Scalar : Type u) where
  name : Option Name
  selectionSet : List (Selection Scalar)
deriving Repr, BEq

end GraphCoQL
