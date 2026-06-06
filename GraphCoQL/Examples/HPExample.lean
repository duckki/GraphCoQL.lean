import GraphCoQL.QuerySemantics

namespace GraphCoQL
namespace Examples
namespace HPExample

inductive Scalar where
  | int : Nat -> Scalar
  | string : String -> Scalar
  | float : Nat -> Nat -> Scalar
deriving Repr, BEq, DecidableEq

def coerce : Scalar -> Scalar := id

def checkScalar (schema : GraphQLSchema) (typeName : Name) : Scalar -> Bool
  | .int _ => typeName == "ID"
  | .string value =>
      (typeName == "String")
        || (match schema.lookupType typeName with
          | some (.enum _ members) => members.any (· == value)
          | _ => false)
  | .float _ _ => typeName == "Float"

def schema : GraphQLSchema :=
  { queryType := "Query"
    typeDefinitions :=
      [ .scalar "ID"
      , .scalar "String"
      , .scalar "Float"
      , .object "Starship" []
          [ { name := "id", args := [], type := .named "ID" }
          , { name := "name", args := [], type := .named "String" }
          , { name := "length", args := [], type := .named "Float" }
          ]
      , .interface "Character"
          [ { name := "id", args := [], type := .named "ID" }
          , { name := "name", args := [], type := .named "String" }
          , { name := "friends", args := [], type := .list (.named "Character") }
          ]
      , .object "Droid" ["Character"]
          [ { name := "id", args := [], type := .named "ID" }
          , { name := "name", args := [], type := .named "String" }
          , { name := "friends", args := [], type := .list (.named "Character") }
          , { name := "primaryFunction", args := [], type := .named "String" }
          ]
      , .object "Human" ["Character"]
          [ { name := "id", args := [], type := .named "ID" }
          , { name := "name", args := [], type := .named "String" }
          , { name := "friends", args := [], type := .list (.named "Character") }
          , { name := "starships", args := [], type := .list (.named "Starship") }
          ]
      , .enum "Episode" ["NEWHOPE", "EMPIRE", "JEDI"]
      , .union "SearchResult" ["Human", "Droid", "Starship"]
      , .object "Query" []
          [ { name := "hero", args := [{ name := "episode", type := .named "Episode" }], type := .named "Character" }
          , { name := "search", args := [{ name := "text", type := .named "String" }], type := .list (.named "SearchResult") }
          ]
      ] }

def checkScalarType (schema : GraphQLSchema) (typeName : Name) (value : Scalar) : Bool :=
  checkScalar schema typeName value

def wfSchema : WfGraphQLSchema :=
  { schema := schema, isWf := by native_decide }

def r2d2 : Node Scalar :=
  { type := "Droid"
    props :=
      [ ({ name := "id", args := [] }, .scalar (.int 2001))
      , ({ name := "name", args := [] }, .scalar (.string "R2-D2"))
      , ({ name := "primaryFunction", args := [] }, .scalar (.string "Astromech"))
      ] }

def luke : Node Scalar :=
  { type := "Human"
    props :=
      [ ({ name := "id", args := [] }, .scalar (.int 1000))
      , ({ name := "name", args := [] }, .scalar (.string "Luke Skywalker"))
      ] }

def root : Node Scalar := { type := "Query", props := [] }

def graph : GraphQLGraph Scalar :=
  { root := root
    edges :=
      [ (root, { name := "hero", args := [("episode", .scalar (.string "NEWHOPE"))] }, r2d2)
      , (r2d2, { name := "friends", args := [] }, luke)
      ] }

def conformedGraph : GraphQLGraph.ConformedGraph wfSchema checkScalarType :=
  { graph := graph, conforms := by native_decide }

def query : Query Scalar :=
  { name := some "hero"
    selectionSet :=
      [ .nestedField "hero" [("episode", .scalar (.string "NEWHOPE"))]
          [ .singleField "name" []
          , .nestedField "friends" [] [.singleField "name" []]
          ]
      ] }

def response : GraphQLResponse Scalar :=
  [ ("hero",
      .object
        [ ("name", .leaf (some (.string "R2-D2")))
        , ("friends", .array [.object [("name", .leaf (some (.string "Luke Skywalker")))]] )
        ])
  ]

#guard schema.isDeclared "Character"

end HPExample
end Examples
end GraphCoQL
