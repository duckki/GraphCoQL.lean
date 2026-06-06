import GraphCoQL.QuerySemantics

namespace GraphCoQL
namespace Examples
namespace OtherExamples

inductive Scalar where
  | string : String -> Scalar
  | int : Nat -> Scalar
deriving Repr, BEq, DecidableEq

def coerce : Scalar -> Scalar := id

def checkScalar (_schema : GraphQLSchema) (typeName : Name) : Scalar -> Bool
  | .string _ => typeName == "String"
  | .int _ => typeName == "Int"

def schema : GraphQLSchema :=
  { queryType := "Query"
    typeDefinitions :=
      [ .scalar "String"
      , .scalar "Int"
      , .object "User" []
          [ { name := "name", args := [], type := .named "String" }
          , { name := "age", args := [], type := .named "Int" }
          ]
      , .object "Query" []
          [ { name := "user", args := [{ name := "id", type := .named "String" }], type := .named "User" } ]
      ] }

def checkScalarType (schema : GraphQLSchema) (typeName : Name) (value : Scalar) : Bool :=
  checkScalar schema typeName value

def wfSchema : WfGraphQLSchema :=
  { schema := schema, isWf := by native_decide }

def user : Node Scalar :=
  { type := "User"
    props :=
      [ ({ name := "name", args := [] }, .scalar (.string "Ada"))
      , ({ name := "age", args := [] }, .scalar (.int 36))
      ] }

def root : Node Scalar := { type := "Query", props := [] }

def graph : GraphQLGraph Scalar :=
  { root := root
    edges := [(root, { name := "user", args := [("id", .scalar (.string "1"))] }, user)] }

def conformedGraph : GraphQLGraph.ConformedGraph wfSchema checkScalarType :=
  { graph := graph, conforms := by native_decide }

def query : Query Scalar :=
  { name := some "user"
    selectionSet :=
      [ .nestedField "user" [("id", .scalar (.string "1"))]
          [ .singleField "name" []
          , .singleField "age" []
          ]
      ] }

def response : GraphQLResponse Scalar :=
  [("user", .object [("name", .leaf (some (.string "Ada"))), ("age", .leaf (some (.int 36)))])]

def badEdgeGraph : GraphQLGraph Scalar :=
  { root := root
    edges := [(root, { name := "user", args := [("wrongArg", .scalar (.string "1"))] }, user)] }

def nonConformingEdges : badEdgeGraph.conforms schema checkScalarType = false :=
  by native_decide

#guard schema.isDeclared "User"

end OtherExamples
end Examples
end GraphCoQL
