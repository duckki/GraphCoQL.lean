import GraphCoQL.Schema
import GraphCoQL.Value

namespace GraphCoQL

structure Label (Scalar : Type u) where
  name : Name
  args : List (Name × Value Scalar)
deriving Repr

structure Node (Scalar : Type u) where
  type : Name
  props : List (Label Scalar × Value Scalar)
deriving Repr

structure GraphQLGraph (Scalar : Type u) where
  root : Node Scalar
  edges : List (Node Scalar × Label Scalar × Node Scalar)
deriving Repr

instance [BEq Scalar] : BEq (Label Scalar) where
  beq left right := left.name == right.name && left.args == right.args

instance [BEq Scalar] : BEq (Node Scalar) where
  beq left right := left.type == right.type && left.props == right.props

instance [BEq Scalar] : BEq (GraphQLGraph Scalar) where
  beq left right := left.root == right.root && left.edges == right.edges

end GraphCoQL
