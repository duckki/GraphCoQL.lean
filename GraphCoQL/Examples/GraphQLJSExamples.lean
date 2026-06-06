import GraphCoQL.QuerySemantics

namespace GraphCoQL
namespace Examples
namespace GraphQLJSExamples

abbrev Scalar := String

def coerce : Scalar -> Scalar := id

def checkScalar (schema : GraphQLSchema) (typeName : Name) (value : Scalar) : Bool :=
  typeName == "String"
    || (match schema.lookupType typeName with
      | some (.enum _ members) => members.any (· == value)
      | _ => false)

def scalarValue (value : String) : Value Scalar := .scalar value

def val (value : String) : ResponseValue Scalar := .leaf (some value)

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

def prop (name : Name) (value : Value Scalar) : Label Scalar × Value Scalar :=
  ({ name := name, args := [] }, value)

def idProp (value : String) : Label Scalar × Value Scalar := prop "id" (scalarValue value)
def nameProp (value : String) : Label Scalar × Value Scalar := prop "name" (scalarValue value)

def appearsInProp (values : List String) : Label Scalar × Value Scalar :=
  prop "appearsIn" (.list (values.map scalarValue))

def homePlanetProp (value : String) : Label Scalar × Value Scalar :=
  prop "homePlanet" (scalarValue value)

def primaryFunctionProp (value : String) : Label Scalar × Value Scalar :=
  prop "primaryFunction" (scalarValue value)

def luke : Node Scalar :=
  { type := "Human"
    props :=
      [ idProp "1000"
      , nameProp "Luke Skywalker"
      , appearsInProp ["NEWHOPE", "EMPIRE", "JEDI"]
      , homePlanetProp "Tatooine"
      ] }

def vader : Node Scalar :=
  { type := "Human"
    props :=
      [ idProp "1001"
      , nameProp "Darth Vader"
      , appearsInProp ["NEWHOPE", "EMPIRE", "JEDI"]
      , homePlanetProp "Tatooine"
      ] }

def han : Node Scalar :=
  { type := "Human"
    props :=
      [ idProp "1002"
      , nameProp "Han Solo"
      , appearsInProp ["NEWHOPE", "EMPIRE", "JEDI"]
      ] }

def leia : Node Scalar :=
  { type := "Human"
    props :=
      [ idProp "1003"
      , nameProp "Leia Organa"
      , appearsInProp ["NEWHOPE", "EMPIRE", "JEDI"]
      , homePlanetProp "Alderaan"
      ] }

def tarkin : Node Scalar :=
  { type := "Human"
    props :=
      [ idProp "1004"
      , nameProp "Wilhuff Tarkin"
      , appearsInProp ["NEWHOPE"]
      ] }

def threepio : Node Scalar :=
  { type := "Droid"
    props :=
      [ idProp "2000"
      , nameProp "C3-PO"
      , appearsInProp ["NEWHOPE", "EMPIRE", "JEDI"]
      , primaryFunctionProp "Protocol"
      ] }

def artoo : Node Scalar :=
  { type := "Droid"
    props :=
      [ idProp "2001"
      , nameProp "R2-D2"
      , appearsInProp ["NEWHOPE", "EMPIRE", "JEDI"]
      , primaryFunctionProp "Astromech"
      ] }

def r2d2 : Node Scalar := artoo

def root : Node Scalar := { type := "Query", props := [] }

def humanLabel (id : String) : Label Scalar :=
  { name := "human", args := [("id", scalarValue id)] }

def droidLabel (id : String) : Label Scalar :=
  { name := "droid", args := [("id", scalarValue id)] }

def heroLabel (episode : String) : Label Scalar :=
  { name := "hero", args := [("episode", scalarValue episode)] }

def heroNoEpisodeLabel : Label Scalar := { name := "hero", args := [] }
def friendsLabel : Label Scalar := { name := "friends", args := [] }

def edges : List (Node Scalar × Label Scalar × Node Scalar) :=
  [ (root, heroLabel "EMPIRE", luke)
  , (root, heroNoEpisodeLabel, artoo)
  , (root, heroLabel "NEWHOPE", artoo)
  , (root, heroLabel "JEDI", artoo)
  , (root, humanLabel "1000", luke)
  , (root, humanLabel "1001", vader)
  , (root, humanLabel "1002", han)
  , (root, humanLabel "1003", leia)
  , (root, humanLabel "1000", tarkin)
  , (root, droidLabel "2000", threepio)
  , (root, droidLabel "2001", artoo)
  , (luke, friendsLabel, han)
  , (luke, friendsLabel, leia)
  , (luke, friendsLabel, threepio)
  , (luke, friendsLabel, artoo)
  , (vader, friendsLabel, tarkin)
  , (han, friendsLabel, luke)
  , (han, friendsLabel, leia)
  , (han, friendsLabel, artoo)
  , (leia, friendsLabel, luke)
  , (leia, friendsLabel, han)
  , (leia, friendsLabel, threepio)
  , (leia, friendsLabel, artoo)
  , (tarkin, friendsLabel, vader)
  , (threepio, friendsLabel, luke)
  , (threepio, friendsLabel, han)
  , (threepio, friendsLabel, leia)
  , (threepio, friendsLabel, artoo)
  , (artoo, friendsLabel, luke)
  , (artoo, friendsLabel, han)
  , (artoo, friendsLabel, leia)
  ]

def starWarsGraph : GraphQLGraph Scalar :=
  { root := root, edges := edges }

def graph : GraphQLGraph Scalar := starWarsGraph

def conformedGraph : GraphQLGraph.ConformedGraph wfSchema checkScalarType :=
  { graph := starWarsGraph, conforms := by native_decide }

def q1 : Query Scalar :=
  { name := some "HeroNameQuery"
    selectionSet :=
      [ .nestedField "hero" []
          [ .singleField "name" []
          ]
      ] }

def result1 : GraphQLResponse Scalar :=
  [ ("hero", .object [("name", val "R2-D2")])
  ]

def q2 : Query Scalar :=
  { name := some "HeroNameAndFriendsQuery"
    selectionSet :=
      [ .nestedField "hero" []
          [ .singleField "id" []
          , .singleField "name" []
          , .nestedField "friends" []
              [ .singleField "name" []
              ]
          ]
      ] }

def result2 : GraphQLResponse Scalar :=
  [ ( "hero"
    , .object
        [ ("id", val "2001")
        , ("name", val "R2-D2")
        , ( "friends"
          , .array
              [ .object [("name", val "Luke Skywalker")]
              , .object [("name", val "Han Solo")]
              , .object [("name", val "Leia Organa")]
              ]
          )
        ]
    )
  ]

def q3 : Query Scalar :=
  { name := some "HeroNameAndFriendsQuery"
    selectionSet :=
      [ .nestedField "hero" []
          [ .singleField "name" []
          , .nestedField "friends" []
              [ .singleField "name" []
              , .singleField "appearsIn" []
              , .nestedField "friends" []
                  [ .singleField "name" []
                  ]
              ]
          ]
      ] }

def result3 : GraphQLResponse Scalar :=
  [ ( "hero"
    , .object
        [ ("name", val "R2-D2")
        , ( "friends"
          , .array
              [ .object
                  [ ("name", val "Luke Skywalker")
                  , ("appearsIn", .array [val "NEWHOPE", val "EMPIRE", val "JEDI"])
                  , ( "friends"
                    , .array
                        [ .object [("name", val "Han Solo")]
                        , .object [("name", val "Leia Organa")]
                        , .object [("name", val "C3-PO")]
                        , .object [("name", val "R2-D2")]
                        ]
                    )
                  ]
              , .object
                  [ ("name", val "Han Solo")
                  , ("appearsIn", .array [val "NEWHOPE", val "EMPIRE", val "JEDI"])
                  , ( "friends"
                    , .array
                        [ .object [("name", val "Luke Skywalker")]
                        , .object [("name", val "Leia Organa")]
                        , .object [("name", val "R2-D2")]
                        ]
                    )
                  ]
              , .object
                  [ ("name", val "Leia Organa")
                  , ("appearsIn", .array [val "NEWHOPE", val "EMPIRE", val "JEDI"])
                  , ( "friends"
                    , .array
                        [ .object [("name", val "Luke Skywalker")]
                        , .object [("name", val "Han Solo")]
                        , .object [("name", val "C3-PO")]
                        , .object [("name", val "R2-D2")]
                        ]
                    )
                  ]
              ]
          )
        ]
    )
  ]

def q4 : Query Scalar :=
  { name := some "FetchLukeQuery"
    selectionSet :=
      [ .nestedField "human" [("id", scalarValue "1000")]
          [ .singleField "name" []
          ]
      ] }

def result4 : GraphQLResponse Scalar :=
  [ ("human", .object [("name", val "Luke Skywalker")])
  ]

def q5 : Query Scalar :=
  { name := some "humanQuery"
    selectionSet :=
      [ .nestedField "human" [("id", scalarValue "not a valid id")]
          [ .singleField "name" []
          ]
      ] }

def result5 : GraphQLResponse Scalar :=
  [ ("human", .leaf none)
  ]

def q6 : Query Scalar :=
  { name := some "FetchLukeAliased"
    selectionSet :=
      [ .nestedAliasedField "luke" "human" [("id", scalarValue "1000")]
          [ .singleField "name" []
          ]
      ] }

def result6 : GraphQLResponse Scalar :=
  [ ("luke", .object [("name", val "Luke Skywalker")])
  ]

def q7 : Query Scalar :=
  { name := some "FetchLukeAndLeiaAliased"
    selectionSet :=
      [ .nestedAliasedField "luke" "human" [("id", scalarValue "1000")]
          [ .singleField "name" []
          ]
      , .nestedAliasedField "leia" "human" [("id", scalarValue "1003")]
          [ .singleField "name" []
          ]
      ] }

def result7 : GraphQLResponse Scalar :=
  [ ("luke", .object [("name", val "Luke Skywalker")])
  , ("leia", .object [("name", val "Leia Organa")])
  ]

def q8 : Query Scalar :=
  { name := some "DuplicateFields"
    selectionSet :=
      [ .nestedAliasedField "luke" "human" [("id", scalarValue "1000")]
          [ .singleField "name" []
          , .singleField "homePlanet" []
          ]
      , .nestedAliasedField "leia" "human" [("id", scalarValue "1003")]
          [ .singleField "name" []
          , .singleField "homePlanet" []
          ]
      ] }

def result8 : GraphQLResponse Scalar :=
  [ ( "luke"
    , .object
        [ ("name", val "Luke Skywalker")
        , ("homePlanet", val "Tatooine")
        ]
    )
  , ( "leia"
    , .object
        [ ("name", val "Leia Organa")
        , ("homePlanet", val "Alderaan")
        ]
    )
  ]

def q9 : Query Scalar :=
  { name := some "DuplicateFields"
    selectionSet :=
      [ .nestedAliasedField "luke" "human" [("id", scalarValue "1000")]
          [ .inlineFragment "Human"
              [ .singleField "name" []
              , .singleField "homePlanet" []
              ]
          ]
      , .nestedAliasedField "leia" "human" [("id", scalarValue "1003")]
          [ .inlineFragment "Human"
              [ .singleField "name" []
              , .singleField "homePlanet" []
              ]
          ]
      ] }

def result9 : GraphQLResponse Scalar := result8

def heroNameQuery : Query Scalar := q1
def heroNameResponse : GraphQLResponse Scalar := result1

#guard schema.isDeclared "Episode"
#guard starWarsGraph.conforms schema checkScalarType
#guard schema.queryConforms checkScalarType q1
#guard schema.queryConforms checkScalarType q2
#guard schema.queryConforms checkScalarType q3
#guard schema.queryConforms checkScalarType q4
#guard schema.queryConforms checkScalarType q5
#guard schema.queryConforms checkScalarType q6
#guard schema.queryConforms checkScalarType q7
#guard schema.queryConforms checkScalarType q8
#guard schema.queryConforms checkScalarType q9
#guard GraphQLGraph.executeConformedQuery wfSchema checkScalarType coerce conformedGraph q1 == result1
#guard GraphQLGraph.executeConformedQuery wfSchema checkScalarType coerce conformedGraph q2 == result2
#guard GraphQLGraph.executeConformedQuery wfSchema checkScalarType coerce conformedGraph q3 == result3
#guard GraphQLGraph.executeConformedQuery wfSchema checkScalarType coerce conformedGraph q4 == result4
#guard GraphQLGraph.executeConformedQuery wfSchema checkScalarType coerce conformedGraph q5 == result5
#guard GraphQLGraph.executeConformedQuery wfSchema checkScalarType coerce conformedGraph q6 == result6
#guard GraphQLGraph.executeConformedQuery wfSchema checkScalarType coerce conformedGraph q7 == result7
#guard GraphQLGraph.executeConformedQuery wfSchema checkScalarType coerce conformedGraph q8 == result8
#guard GraphQLGraph.executeConformedQuery wfSchema checkScalarType coerce conformedGraph q9 == result9

end GraphQLJSExamples
end Examples
end GraphCoQL
