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
      typeName == "String"
        || (match schema.lookupType typeName with
          | some (.enum _ members) => members.any (· == value)
          | _ => false)
  | .float _ _ => typeName == "Float"

def idField (value : Nat) : Label Scalar × Value Scalar :=
  ({ name := "id", args := [] }, .scalar (.int value))

def nameField (value : String) : Label Scalar × Value Scalar :=
  ({ name := "name", args := [] }, .scalar (.string value))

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

def root : Node Scalar := { type := "Query", props := [] }

def falcon : Node Scalar :=
  { type := "Starship"
    props :=
      [ idField 3000
      , nameField "Falcon"
      , ({ name := "length", args := [] }, .scalar (.float 34 37))
      ] }

def luke : Node Scalar :=
  { type := "Human"
    props :=
      [ idField 1000
      , nameField "Luke"
      ] }

def han : Node Scalar :=
  { type := "Human"
    props :=
      [ idField 1002
      , nameField "Han"
      ] }

def artoo : Node Scalar :=
  { type := "Droid"
    props :=
      [ idField 2001
      , nameField "R2-D2"
      , ({ name := "primaryFunction", args := [] }, .scalar (.string "Astromech"))
      ] }

def searchLabel : Label Scalar :=
  { name := "search", args := [("text", .scalar (.string "L"))] }

def heroLabel (value : String) : Label Scalar :=
  { name := "hero", args := [("episode", .scalar (.string value))] }

def friendsLabel : Label Scalar := { name := "friends", args := [] }
def starshipsLabel : Label Scalar := { name := "starships", args := [] }

def edges : List (Node Scalar × Label Scalar × Node Scalar) :=
  [ (root, searchLabel, falcon)
  , (root, searchLabel, luke)
  , (root, heroLabel "EMPIRE", luke)
  , (root, heroLabel "NEWHOPE", artoo)
  , (luke, friendsLabel, artoo)
  , (luke, friendsLabel, han)
  , (artoo, friendsLabel, luke)
  , (han, friendsLabel, luke)
  , (han, starshipsLabel, falcon)
  ]

def starWarsGraph : GraphQLGraph Scalar :=
  { root := root, edges := edges }

def graph : GraphQLGraph Scalar := starWarsGraph

def conformedGraph : GraphQLGraph.ConformedGraph wfSchema checkScalarType :=
  { graph := starWarsGraph, conforms := by native_decide }

def exampleQuery : Query Scalar :=
  { name := none
    selectionSet :=
      [ .nestedField "hero" [("episode", .scalar (.string "EMPIRE"))]
          [ .singleField "name" []
          , .nestedField "friends" []
              [ .inlineFragment "Human"
                  [ .singleAliasedField "humanFriend" "name" []
                  , .nestedField "starships" []
                      [ .singleAliasedField "starship" "name" []
                      , .singleField "length" []
                      ]
                  ]
              , .inlineFragment "Droid"
                  [ .singleAliasedField "droidFriend" "name" []
                  , .singleField "primaryFunction" []
                  ]
              ]
          ]
      ] }

def query : Query Scalar := exampleQuery

def expectedResponse : GraphQLResponse Scalar :=
  [ ( "hero"
    , .object
        [ ("name", .leaf (some (.string "Luke")))
        , ( "friends"
          , .array
              [ .object
                  [ ("droidFriend", .leaf (some (.string "R2-D2")))
                  , ("primaryFunction", .leaf (some (.string "Astromech")))
                  ]
              , .object
                  [ ("humanFriend", .leaf (some (.string "Han")))
                  , ( "starships"
                    , .array
                        [ .object
                            [ ("starship", .leaf (some (.string "Falcon")))
                            , ("length", .leaf (some (.float 34 37)))
                            ]
                        ]
                    )
                  ]
              ]
          )
        ]
    )
  ]

def response : GraphQLResponse Scalar := expectedResponse

#guard schema.isDeclared "Character"
#guard starWarsGraph.conforms schema checkScalarType
#guard schema.queryConforms checkScalarType exampleQuery
#guard GraphQLGraph.executeConformedQuery wfSchema checkScalarType coerce conformedGraph exampleQuery == expectedResponse

end HPExample
end Examples
end GraphCoQL
