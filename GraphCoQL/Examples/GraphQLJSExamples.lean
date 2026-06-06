import GraphCoQL.QuerySemantics

namespace GraphCoQL
namespace Examples
namespace GraphQLJSExamples

abbrev Scalar := String

def coerce : Scalar -> Scalar := id

def checkScalar (schema : GraphQLSchema) (typeName : Name) (value : Scalar) : Bool :=
  (typeName == "String")
    || (match schema.lookupType typeName with
      | some (.enum _ members) => members.any (· == value)
      | _ => false)

def schema : GraphQLSchema :=
  { queryType := "Query"
    typeDefinitions :=
      [ .scalar "String"
      , .enum "Episode" ["NEWHOPE", "EMPIRE", "JEDI"]
      , .interface "Character"
          [ { name := "id", args := [], type := .named "String" }
          , { name := "name", args := [], type := .named "String" }
          , { name := "friends", args := [], type := .list (.named "Character") }
          , { name := "appearsIn", args := [], type := .list (.named "Episode") }
          ]
      , .object "Human" ["Character"]
          [ { name := "id", args := [], type := .named "String" }
          , { name := "name", args := [], type := .named "String" }
          , { name := "friends", args := [], type := .list (.named "Character") }
          , { name := "appearsIn", args := [], type := .list (.named "Episode") }
          , { name := "homePlanet", args := [], type := .named "String" }
          ]
      , .object "Droid" ["Character"]
          [ { name := "id", args := [], type := .named "String" }
          , { name := "name", args := [], type := .named "String" }
          , { name := "friends", args := [], type := .list (.named "Character") }
          , { name := "appearsIn", args := [], type := .list (.named "Episode") }
          , { name := "primaryFunction", args := [], type := .named "String" }
          ]
      , .object "Query" []
          [ { name := "hero", args := [{ name := "episode", type := .named "Episode" }], type := .named "Character" }
          , { name := "human", args := [{ name := "id", type := .named "String" }], type := .named "Human" }
          , { name := "droid", args := [{ name := "id", type := .named "String" }], type := .named "Droid" }
          ]
      ] }

def checkScalarType (schema : GraphQLSchema) (typeName : Name) (value : Scalar) : Bool :=
  checkScalar schema typeName value

def wfSchema : WfGraphQLSchema :=
  { schema := schema, isWf := by native_decide }

def r2d2 : Node Scalar :=
  { type := "Droid"
    props :=
      [ ({ name := "id", args := [] }, .scalar "2001")
      , ({ name := "name", args := [] }, .scalar "R2-D2")
      , ({ name := "primaryFunction", args := [] }, .scalar "Astromech")
      ] }

def root : Node Scalar := { type := "Query", props := [] }

def graph : GraphQLGraph Scalar :=
  { root := root
    edges := [(root, { name := "hero", args := [("episode", .scalar "NEWHOPE")] }, r2d2)] }

def conformedGraph : GraphQLGraph.ConformedGraph wfSchema checkScalarType :=
  { graph := graph, conforms := by native_decide }

def heroNameQuery : Query Scalar :=
  { name := some "HeroName"
    selectionSet := [.nestedField "hero" [("episode", .scalar "NEWHOPE")] [.singleField "name" []]] }

def heroNameResponse : GraphQLResponse Scalar :=
  [("hero", .object [("name", .leaf (some "R2-D2"))])]

#guard schema.isDeclared "Episode"

end GraphQLJSExamples
end Examples
end GraphCoQL
