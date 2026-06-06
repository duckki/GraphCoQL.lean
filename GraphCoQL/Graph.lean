import GraphCoQL.Schema
import GraphCoQL.Value

namespace GraphCoQL

structure Label (Scalar : Type u) where
  name : Name
  args : List (Name × Value Scalar)
deriving Repr, BEq

structure Node (Scalar : Type u) where
  type : Name
  props : List (Label Scalar × Value Scalar)
deriving Repr, BEq

structure GraphQLGraph (Scalar : Type u) where
  root : Node Scalar
  edges : List (Node Scalar × Label Scalar × Node Scalar)
deriving Repr, BEq

end GraphCoQL
