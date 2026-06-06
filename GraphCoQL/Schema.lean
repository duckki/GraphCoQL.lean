import GraphCoQL.Lib.Basic

namespace GraphCoQL

abbrev Name := String
abbrev EnumValue := String

inductive GType where
  | named : Name -> GType
  | list : GType -> GType
deriving Repr, BEq, DecidableEq

namespace GType

def name : GType -> Name
  | named n => n
  | list ty => ty.name

def isList : GType -> Bool
  | list _ => true
  | named _ => false

end GType

structure FieldArgumentDefinition where
  name : Name
  type : GType
deriving Repr, BEq, DecidableEq

structure FieldDefinition where
  name : Name
  args : List FieldArgumentDefinition
  type : GType
deriving Repr, BEq, DecidableEq

inductive TypeDefinition where
  | scalar : Name -> TypeDefinition
  | object : Name -> List Name -> List FieldDefinition -> TypeDefinition
  | interface : Name -> List FieldDefinition -> TypeDefinition
  | union : Name -> List Name -> TypeDefinition
  | enum : Name -> List EnumValue -> TypeDefinition
deriving Repr, BEq, DecidableEq

structure GraphQLSchema where
  queryType : Name
  typeDefinitions : List TypeDefinition
deriving Repr, BEq, DecidableEq

end GraphCoQL
