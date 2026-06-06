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
      typeName == "String"
        || (match schema.lookupType typeName with
          | some (.enum _ members) => members.any (· == value)
          | _ => false)
  | .float _ _ => typeName == "Float"

def nameField (value : String) : Label Scalar × Value Scalar :=
  ({ name := "name", args := [] }, .scalar (.string value))

def ageField (value : Nat) : Label Scalar × Value Scalar :=
  ({ name := "age", args := [] }, .scalar (.int value))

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
      , .object "Toy" []
          [ { name := "chewiness", args := [], type := .named "Float" }
          ]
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

def root : Node Scalar := { type := "Query", props := [] }

def casel : Node Scalar :=
  { type := "Dog"
    props :=
      [ nameField "Casel"
      , ageField 10
      ] }

def chrisPBacon : Node Scalar :=
  { type := "Pig"
    props :=
      [ nameField "Chris P. Bacon"
      , ageField 18
      , ({ name := "oink", args := [] }, .scalar (.int 9000))
      ] }

def marle : Node Scalar :=
  { type := "Dog"
    props :=
      [ nameField "Marle"
      , ageField 4
      ] }

def marlesToy : Node Scalar :=
  { type := "Toy"
    props :=
      [ ({ name := "chewiness", args := [] }, .scalar (.float 23 0))
      ] }

def goodboiLabel (value : String) : Label Scalar :=
  { name := "goodboi", args := [("goodness", .scalar (.string value))] }

def friendsLabel : Label Scalar := { name := "friends", args := [] }
def favoriteToyLabel : Label Scalar := { name := "favoriteToy", args := [] }

def edges : List (Node Scalar × Label Scalar × Node Scalar) :=
  [ (root, goodboiLabel "BESTBOI", casel)
  , (root, goodboiLabel "BADBOI", chrisPBacon)
  , (casel, friendsLabel, marle)
  , (marle, friendsLabel, casel)
  , (casel, friendsLabel, chrisPBacon)
  , (chrisPBacon, friendsLabel, casel)
  , (marle, favoriteToyLabel, marlesToy)
  ]

def goodBoisGraph : GraphQLGraph Scalar :=
  { root := root, edges := edges }

def graph : GraphQLGraph Scalar := goodBoisGraph

def conformedGraph : GraphQLGraph.ConformedGraph wfSchema checkScalarType :=
  { graph := goodBoisGraph, conforms := by native_decide }

def exampleQuery : Query Scalar :=
  { name := none
    selectionSet :=
      [ .nestedField "goodboi" [("goodness", .scalar (.string "BESTBOI"))]
          [ .singleField "name" []
          , .nestedField "friends" []
              [ .singleField "name" []
              , .inlineFragment "Dog"
                  [ .nestedField "favoriteToy" []
                      [ .singleField "chewiness" []
                      ]
                  ]
              , .inlineFragment "Pig"
                  [ .singleAliasedField "loudness" "oink" []
                  ]
              ]
          ]
      ] }

def query : Query Scalar := exampleQuery

def expectedResponse : GraphQLResponse Scalar :=
  [ ( "goodboi"
    , .object
        [ ("name", .leaf (some (.string "Casel")))
        , ( "friends"
          , .array
              [ .object
                  [ ("name", .leaf (some (.string "Marle")))
                  , ( "favoriteToy"
                    , .object
                        [ ("chewiness", .leaf (some (.float 23 0)))
                        ]
                    )
                  ]
              , .object
                  [ ("name", .leaf (some (.string "Chris P. Bacon")))
                  , ("loudness", .leaf (some (.int 9000)))
                  ]
              ]
          )
        ]
    )
  ]

def response : GraphQLResponse Scalar := expectedResponse

#guard schema.isDeclared "Animal"
#guard goodBoisGraph.conforms schema checkScalarType
#guard schema.queryConforms checkScalarType exampleQuery
#guard GraphQLGraph.executeConformedQuery wfSchema checkScalarType coerce conformedGraph exampleQuery == expectedResponse

end GoodBoisExample
end Examples
end GraphCoQL
