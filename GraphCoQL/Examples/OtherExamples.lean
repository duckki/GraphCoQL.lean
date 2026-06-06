import GraphCoQL.QuerySemantics

namespace GraphCoQL
namespace Examples
namespace OtherExamples

inductive Scalar where
  | int : Nat -> Scalar
  | bool : Bool -> Scalar
  | string : String -> Scalar
  | float : Nat -> Nat -> Scalar
deriving Repr, BEq, DecidableEq

def coerce : Scalar -> Scalar := id

def checkScalar (schema : GraphQLSchema) (typeName : Name) : Scalar -> Bool
  | .int _ => typeName == "Int" || typeName == "ID"
  | .bool _ => typeName == "Boolean"
  | .string value =>
      typeName == "String"
        || (match schema.lookupType typeName with
          | some (.enum _ members) => members.any (· == value)
          | _ => false)
  | .float _ _ => typeName == "Float"

def checkScalarType (schema : GraphQLSchema) (typeName : Name) (value : Scalar) : Bool :=
  checkScalar schema typeName value

def label (name : Name) (args : List (Name × Value Scalar) := []) : Label Scalar :=
  { name := name, args := args }

def scalarInt (value : Nat) : Value Scalar := .scalar (.int value)
def scalarString (value : String) : Value Scalar := .scalar (.string value)
def scalarFloat (whole fractional : Nat) : Value Scalar := .scalar (.float whole fractional)

def prop (name : Name) (value : Value Scalar) : Label Scalar × Value Scalar :=
  (label name, value)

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

def wfSchema : WfGraphQLSchema :=
  { schema := schema, isWf := by native_decide }

def root : Node Scalar := { type := "Query", props := [] }

def rootWrongType : Node Scalar := { type := "Human", props := [] }

def rootTypeMismatchGraph : GraphQLGraph Scalar :=
  { root := rootWrongType, edges := [] }

def starshipFalcon : Node Scalar :=
  { type := "Starship"
    props :=
      [ prop "id" (scalarInt 3000)
      , prop "name" (scalarString "Falcon")
      , prop "length" (scalarFloat 34 37)
      ] }

def queryNode : Node Scalar := { type := "Query", props := [] }

def wrongSearchLabel : Label Scalar :=
  label "search" [("wrong_Arg", scalarString "L")]

def edges2 : List (Node Scalar × Label Scalar × Node Scalar) :=
  [ (queryNode, wrongSearchLabel, starshipFalcon)
  ]

def g2 : GraphQLGraph Scalar :=
  { root := root, edges := edges2 }

def humanLuke : Node Scalar :=
  { type := "Human"
    props :=
      [ prop "id" (scalarInt 1000)
      , prop "name" (scalarString "Luke")
      ] }

def malformedStarshipAsFriend : Node Scalar :=
  { type := "Starship"
    props :=
      [ prop "id" (scalarInt 2001)
      , prop "name" (scalarString "R2-)D2")
      , prop "primaryFunction" (scalarString "Astromech")
      ] }

def edges3 : List (Node Scalar × Label Scalar × Node Scalar) :=
  [ (humanLuke, label "friends", malformedStarshipAsFriend)
  ]

def g3 : GraphQLGraph Scalar :=
  { root := root, edges := edges3 }

def otherNode : Node Scalar :=
  { type := "Other"
    props :=
      [ prop "id" (scalarInt 3000)
      , prop "name" (scalarString "Falcon")
      , prop "length" (scalarFloat 34 37)
      ] }

def edges4 : List (Node Scalar × Label Scalar × Node Scalar) :=
  [ (queryNode, wrongSearchLabel, otherNode)
  ]

def g4 : GraphQLGraph Scalar :=
  { root := root, edges := edges4 }

def starshipWithBadLabel : Node Scalar :=
  { type := "Starship"
    props :=
      [ prop "id" (scalarInt 3000)
      , (label "name" [("wrong", scalarString "arg")], scalarString "Falcon")
      , prop "length" (scalarFloat 34 37)
      ] }

def edges5 : List (Node Scalar × Label Scalar × Node Scalar) :=
  [ (queryNode, wrongSearchLabel, starshipWithBadLabel)
  ]

def g5 : GraphQLGraph Scalar :=
  { root := root, edges := edges5 }

def eRootMismatch : Bool :=
  !rootTypeMismatchGraph.conforms schema checkScalarType

def eNc : Bool :=
  !GraphQLGraph.edgesConform schema checkScalarType g2

def eNc3 : Bool :=
  !GraphQLGraph.edgesConform schema checkScalarType g3

def eNc4 : Bool :=
  !GraphQLGraph.edgesConform schema checkScalarType g4

def fNc : Bool :=
  !GraphQLGraph.nodesConform schema checkScalarType g5

#guard schema.isDeclared "Starship"
#guard eRootMismatch
#guard eNc
#guard eNc3
#guard eNc4
#guard fNc

end OtherExamples
end Examples
end GraphCoQL
