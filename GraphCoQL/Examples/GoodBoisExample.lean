import GraphCoQL.QuerySemantics

namespace GraphCoQL
namespace Examples
namespace GoodBoisExample

inductive Scalar where
  | int : Nat -> Scalar
  | string : String -> Scalar
  | float : Nat -> Nat -> Scalar
deriving Repr, BEq, DecidableEq

def coerce : Scalar -> Scalar := id

def checkScalar (schema : GraphQLSchema) (typeName : Name) : Scalar -> Bool
  | .int _ => typeName == "Int"
  | .string value =>
      (typeName == "String")
        || (match schema.lookupType typeName with
          | some (.enum _ members) => members.any (· == value)
          | _ => false)
  | .float _ _ => typeName == "Float"

def schema : GraphQLSchema :=
  { queryType := "Query"
    typeDefinitions :=
      [ .scalar "Int"
      , .scalar "String"
      , .scalar "Float"
      , .interface "Animal"
          [ { name := "name", args := [], type := .named "String" }
          , { name := "age", args := [], type := .named "Int" }
          , { name := "friends", args := [], type := .list (.named "Animal") }
          ]
      , .object "Dog" ["Animal"]
          [ { name := "name", args := [], type := .named "String" }
          , { name := "age", args := [], type := .named "Int" }
          , { name := "friends", args := [], type := .list (.named "Animal") }
          , { name := "favoriteToy", args := [], type := .named "Toy" }
          ]
      , .object "Pig" ["Animal"]
          [ { name := "name", args := [], type := .named "String" }
          , { name := "age", args := [], type := .named "Int" }
          , { name := "friends", args := [], type := .list (.named "Animal") }
          , { name := "oink", args := [], type := .named "Int" }
          ]
      , .object "Toy" [] [{ name := "chewiness", args := [], type := .named "Float" }]
      , .enum "Good" ["BESTBOI", "GOODBOI", "OKBOI", "BADBOI"]
      , .union "Search" ["Dog", "Pig", "Toy"]
      , .object "Query" []
          [ { name := "goodboi", args := [{ name := "goodness", type := .named "Good" }], type := .named "Animal" }
          , { name := "search", args := [{ name := "text", type := .named "String" }], type := .list (.named "Search") }
          ]
      ] }

def checkScalarType (schema : GraphQLSchema) (typeName : Name) (value : Scalar) : Bool :=
  checkScalar schema typeName value

def wfSchema : WfGraphQLSchema :=
  { schema := schema, isWf := by native_decide }

def dog : Node Scalar :=
  { type := "Dog"
    props :=
      [ ({ name := "name", args := [] }, .scalar (.string "Rex"))
      , ({ name := "age", args := [] }, .scalar (.int 4))
      ] }

def toy : Node Scalar :=
  { type := "Toy"
    props := [({ name := "chewiness", args := [] }, .scalar (.float 1 2))] }

def root : Node Scalar := { type := "Query", props := [] }

def graph : GraphQLGraph Scalar :=
  { root := root
    edges :=
      [ (root, { name := "goodboi", args := [("goodness", .scalar (.string "BESTBOI"))] }, dog)
      , (dog, { name := "favoriteToy", args := [] }, toy)
      ] }

def conformedGraph : GraphQLGraph.ConformedGraph wfSchema checkScalarType :=
  { graph := graph, conforms := by native_decide }

def query : Query Scalar :=
  { name := some "goodboi"
    selectionSet :=
      [ .nestedField "goodboi" [("goodness", .scalar (.string "BESTBOI"))]
          [ .singleField "name" []
          , .nestedField "favoriteToy" [] [.singleField "chewiness" []]
          ]
      ] }

def response : GraphQLResponse Scalar :=
  [ ("goodboi",
      .object
        [ ("name", .leaf (some (.string "Rex")))
        , ("favoriteToy", .object [("chewiness", .leaf (some (.float 1 2)))])
        ])
  ]

#guard schema.isDeclared "Animal"

end GoodBoisExample
end Examples
end GraphCoQL
