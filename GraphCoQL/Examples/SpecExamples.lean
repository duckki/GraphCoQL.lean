import GraphCoQL.QuerySemantics

namespace GraphCoQL
namespace Examples
namespace SpecExamples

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

def stringType : TypeDefinition := .scalar "String"
def booleanType : TypeDefinition := .scalar "Boolean"
def intType : TypeDefinition := .scalar "Int"
def floatType : TypeDefinition := .scalar "Float"

def queryType : TypeDefinition :=
  .object "Query" [] [{ name := "dog", args := [], type := .named "Dog" }]

def dogCommandEnum : TypeDefinition :=
  .enum "DogCommand" ["SIT", "DOWN", "HEEL"]

def catCommandEnum : TypeDefinition :=
  .enum "CatCommand" ["JUMP"]

def dogType : TypeDefinition :=
  .object "Dog" ["Pet"]
    [ { name := "name", args := [], type := .named "String" }
    , { name := "nickname", args := [], type := .named "String" }
    , { name := "barkVolume", args := [], type := .named "Int" }
    , { name := "doesKnowCommand"
        , args := [{ name := "dogCommand", type := .named "DogCommand" }]
        , type := .named "Boolean" }
    , { name := "isHousetrained"
        , args := [{ name := "atOtherHomes", type := .named "Boolean" }]
        , type := .named "Boolean" }
    , { name := "owner", args := [], type := .named "Human" }
    ]

def sentientInterface : TypeDefinition :=
  .interface "Sentient" [{ name := "name", args := [], type := .named "String" }]

def petInterface : TypeDefinition :=
  .interface "Pet" [{ name := "name", args := [], type := .named "String" }]

def alienType : TypeDefinition :=
  .object "Alien" ["Sentient"]
    [ { name := "name", args := [], type := .named "String" }
    , { name := "homePlanet", args := [], type := .named "String" }
    ]

def humanType : TypeDefinition :=
  .object "Human" ["Sentient"] [{ name := "name", args := [], type := .named "String" }]

def catType : TypeDefinition :=
  .object "Cat" ["Pet"]
    [ { name := "name", args := [], type := .named "String" }
    , { name := "nickname", args := [], type := .named "String" }
    , { name := "doesKnowCommand"
        , args := [{ name := "catCommand", type := .named "CatCommand" }]
        , type := .named "Boolean" }
    , { name := "meowVolume", args := [], type := .named "Int" }
    ]

def catOrDogUnion : TypeDefinition := .union "CatOrDog" ["Cat", "Dog"]
def dogOrHumanUnion : TypeDefinition := .union "DogOrHuman" ["Dog", "Human"]
def humanOrAlienUnion : TypeDefinition := .union "HumanOrAlien" ["Human", "Alien"]

def typeDefinitions : List TypeDefinition :=
  [ stringType
  , booleanType
  , intType
  , floatType
  , queryType
  , dogCommandEnum
  , dogType
  , sentientInterface
  , petInterface
  , alienType
  , humanType
  , catCommandEnum
  , catType
  , catOrDogUnion
  , dogOrHumanUnion
  , humanOrAlienUnion
  ]

def schema : GraphQLSchema :=
  { queryType := "Query", typeDefinitions := typeDefinitions }

def wfSchema : WfGraphQLSchema :=
  { schema := schema, isWf := by native_decide }

def scopedRenamingConsistent (typeScope : Name) (selections : List (Selection Scalar)) : Bool :=
  schema.areRenamingConsistent (selections.map fun selection => (typeScope, selection))

def scopedTypeCompatible (typeScope : Name) (selections : List (Selection Scalar)) : Bool :=
  schema.areTypeCompatible (selections.map fun selection => (typeScope, selection))

def example102 : Selection Scalar := .singleField "meowVolume" []
def example102' : Selection Scalar := .singleAliasedField "barkVolume" "kawVolume" []
def e102 : Bool :=
  !(schema.isConsistent checkScalar "Dog" example102
    || schema.isConsistent checkScalar "Dog" example102')

def example103 : Selection Scalar := .singleField "name" []
def e103 : Bool := schema.isConsistent checkScalar "Pet" example103

def example104 : Selection Scalar := .singleField "nickname" []
def e104 : Bool := !schema.isConsistent checkScalar "Pet" example104
def e104' : Bool :=
  (schema.getPossibleTypes "Pet").all fun implementor =>
    schema.isConsistent checkScalar implementor example104

def example105 : List (Selection Scalar) :=
  [ .inlineFragment "Pet" [.singleField "name" []]
  , .inlineFragment "Dog" [.singleField "barkVolume" []]
  ]
def e105 : Bool := schema.selectionsConform checkScalar "CatOrDog" example105

def example106 : List (Selection Scalar) :=
  [.singleField "name" [], .singleField "barkVolume" []]
def e106 : Bool := !schema.selectionsConform checkScalar "CatOrDog" example106

def example107_1 : List (Selection Scalar) :=
  [.singleField "name" [], .singleField "name" []]
def e107_1 : Bool := scopedRenamingConsistent "Dog" example107_1

def example107_2 : List (Selection Scalar) :=
  [.singleAliasedField "otherName" "name" [], .singleAliasedField "otherName" "name" []]
def e107_2 : Bool := scopedRenamingConsistent "Dog" example107_2

def example108 : List (Selection Scalar) :=
  [.singleAliasedField "name" "nickname" [], .singleField "name" []]
def e108 : Bool := !scopedRenamingConsistent "Dog" example108

def example109 : List (Selection Scalar) :=
  [ .singleField "doesKnowCommand" [("dogCommand", .scalar (.string "SIT"))]
  , .singleField "doesKnowCommand" [("dogCommand", .scalar (.string "SIT"))]
  ]
def e109 : Bool := scopedRenamingConsistent "Dog" example109

def example110_1 : List (Selection Scalar) :=
  [ .singleField "doesKnowCommand" [("dogCommand", .scalar (.string "SIT"))]
  , .singleField "doesKnowCommand" [("dogCommand", .scalar (.string "HEEL"))]
  ]
def e110_1 : Bool := !scopedRenamingConsistent "Dog" example110_1

def example110_2 : List (Selection Scalar) :=
  [ .singleField "doesKnowCommand" [("dogCommand", .scalar (.string "SIT"))]
  , .singleField "doesKnowCommand" []
  ]
def e110_2 : Bool := !scopedRenamingConsistent "Dog" example110_2

def example111_1 : List (Selection Scalar) :=
  [ .inlineFragment "Dog" [.singleAliasedField "volume" "barkVolume" []]
  , .inlineFragment "Cat" [.singleAliasedField "volume" "meowVolume" []]
  ]
def e111_1 : Bool := scopedRenamingConsistent "Pet" example111_1

def example111_2 : List (Selection Scalar) :=
  [ .inlineFragment "Dog"
      [.singleField "doesKnowCommand" [("dogCommand", .scalar (.string "SIT"))]]
  , .inlineFragment "Cat"
      [.singleField "doesKnowCommand" [("catCommand", .scalar (.string "JUMP"))]]
  ]
def e111_2 : Bool := scopedRenamingConsistent "Pet" example111_2

def example112 : List (Selection Scalar) :=
  [ .inlineFragment "Dog" [.singleAliasedField "someValue" "nickname" []]
  , .inlineFragment "Cat" [.singleAliasedField "someValue" "meowVolume" []]
  ]
def e112 : Bool := !scopedTypeCompatible "Pet" example112
def e112' : Bool := !schema.selectionsConform checkScalar "Pet" example112

def example113 : Selection Scalar := .singleField "barkVolume" []
def e113 : Bool := schema.isConsistent checkScalar "Dog" example113

def example114 : Selection Scalar :=
  .nestedField "barkVolume" [] [.singleField "sinceWhen" []]
def e114 : Bool := !schema.isConsistent checkScalar "Dog" example114

def extendedQueryType : TypeDefinition :=
  .object "ExtendedQuery" []
    [ { name := "dog", args := [], type := .named "Dog" }
    , { name := "human", args := [], type := .named "Human" }
    , { name := "pet", args := [], type := .named "Pet" }
    , { name := "catOrDog", args := [], type := .named "CatOrDog" }
    ]

def extendedSchema : GraphQLSchema :=
  { queryType := "ExtendedQuery"
    typeDefinitions := extendedQueryType :: typeDefinitions.erase queryType }

def extendedWfSchema : WfGraphQLSchema :=
  { schema := extendedSchema, isWf := by native_decide }

def e116_1 : Bool :=
  !extendedSchema.isConsistent checkScalar "ExtendedQuery" (.singleField "human" [])
def e116_2 : Bool :=
  !extendedSchema.isConsistent checkScalar "ExtendedQuery" (.singleField "pet" [])
def e116_3 : Bool :=
  !extendedSchema.isConsistent checkScalar "ExtendedQuery" (.singleField "catOrDog" [])

def example117_1 : Selection Scalar :=
  .singleField "doesKnowCommand" [("dogCommand", .scalar (.string "SIT"))]
def e117_1 : Bool := schema.isConsistent checkScalar "Dog" example117_1

def example117_2 : Selection Scalar :=
  .singleField "isHousetrained" [("atOtherHomes", .scalar (.bool true))]
def e117_2 : Bool := schema.isConsistent checkScalar "Dog" example117_2

def example118 : Selection Scalar :=
  .singleField "doesKnowCommand" [("command", .scalar (.string "CLEAN_UP_HOUSE"))]
def e118 : Bool := !schema.isConsistent checkScalar "Dog" example118

def argumentsType : TypeDefinition :=
  .object "Arguments" []
    [ { name := "multipleReqs"
        , args :=
            [ { name := "x", type := .named "Int" }
            , { name := "y", type := .named "Int" }
            ]
        , type := .named "Boolean" }
    , { name := "booleanListArgField"
        , args := [{ name := "booleanListArg", type := .list (.named "Boolean") }]
        , type := .list (.named "Boolean") }
    ]

def argumentsQueryType : TypeDefinition :=
  .object "ExtendedQuery" []
    [ { name := "dog", args := [], type := .named "Dog" }
    , { name := "arguments", args := [], type := .named "Arguments" }
    ]

def argumentsSchema : GraphQLSchema :=
  { queryType := "ExtendedQuery"
    typeDefinitions := argumentsQueryType :: argumentsType :: typeDefinitions.erase queryType }

def argumentsWfSchema : WfGraphQLSchema :=
  { schema := argumentsSchema, isWf := by native_decide }

def example121_1 : Selection Scalar :=
  .singleField "multipleReqs" [("x", .scalar (.int 1)), ("y", .scalar (.int 2))]
def e121_1 : Bool := argumentsSchema.isConsistent checkScalar "Arguments" example121_1

def example121_2 : Selection Scalar :=
  .singleField "multipleReqs" [("y", .scalar (.int 1)), ("x", .scalar (.int 2))]
def e121_2 : Bool := argumentsSchema.isConsistent checkScalar "Arguments" example121_2

def example128 : List (Selection Scalar) :=
  [.inlineFragment "Dog" [.singleField "name" []]]
def e128 : Bool :=
  schema.selectionsConform checkScalar "Dog" example128
    && schema.selectionsConform checkScalar "Pet" example128

def example129 : List (Selection Scalar) :=
  [.inlineFragment "NotInSchema" [.singleField "name" []]]
def e129 : Bool := !schema.selectionsConform checkScalar "Dog" example129
def e129' : Bool :=
  schema.typeNames.all fun typeName =>
    !schema.selectionsConform checkScalar typeName example129

def example130_1 : Selection Scalar :=
  .inlineFragment "Dog" [.singleField "name" []]
def e130_1 : Bool :=
  schema.isConsistent checkScalar "Dog" example130_1
    && schema.isConsistent checkScalar "Pet" example130_1

def example130_2 : Selection Scalar :=
  .inlineFragment "Pet" [.singleField "name" []]
def e130_2 : Bool :=
  schema.isConsistent checkScalar "Dog" example130_2
    && schema.isConsistent checkScalar "Pet" example130_2

def example130_3 : Selection Scalar :=
  .inlineFragment "CatOrDog" [.inlineFragment "Dog" [.singleField "name" []]]
def e130_3 : Bool := schema.isConsistent checkScalar "CatOrDog" example130_3

def example131_1 : Selection Scalar :=
  .inlineFragment "Int" [.singleField "something" []]
def e131_1 : Bool :=
  schema.typeNames.all fun typeName =>
    !schema.isConsistent checkScalar typeName example131_1

def example131_2 : Selection Scalar :=
  .inlineFragment "Dog" [.inlineFragment "Boolean" [.singleField "somethingElse" []]]
def e131_2 : Bool :=
  schema.typeNames.all fun typeName =>
    !schema.isConsistent checkScalar typeName example131_2

def example137 : Selection Scalar :=
  .inlineFragment "Dog" [.singleField "barkVolume" []]
def e137' : Bool := Selection.isFragmentSpreadPossible schema "Dog" "Dog"
def e137 : Bool := schema.isConsistent checkScalar "Dog" example137

def example138 : Selection Scalar :=
  .inlineFragment "Cat" [.singleField "meowVolume" []]
def e138' : Bool := !Selection.isFragmentSpreadPossible schema "Cat" "Dog"
def e138 : Bool := !schema.isConsistent checkScalar "Dog" example138

def example139 : Selection Scalar :=
  .inlineFragment "Pet" [.singleField "name" []]
def e139' : Bool := Selection.isFragmentSpreadPossible schema "Pet" "Dog"
def e139 : Bool := schema.isConsistent checkScalar "Dog" example139

def example140 : Selection Scalar :=
  .inlineFragment "CatOrDog" [.inlineFragment "Cat" [.singleField "meowVolume" []]]
def e140' : Bool := Selection.isFragmentSpreadPossible schema "CatOrDog" "Dog"
def e140 : Bool := schema.isConsistent checkScalar "Dog" example140

def example141_1 : List (Selection Scalar) :=
  [.singleField "name" [], .inlineFragment "Dog" [.singleField "barkVolume" []]]
def e141_1' : Bool := Selection.isFragmentSpreadPossible schema "Dog" "Pet"
def e141_1 : Bool := schema.selectionsConform checkScalar "Pet" example141_1

def example141_2 : List (Selection Scalar) :=
  [.inlineFragment "Cat" [.singleField "meowVolume" []]]
def e141_2' : Bool := Selection.isFragmentSpreadPossible schema "Cat" "CatOrDog"
def e141_2 : Bool := schema.selectionsConform checkScalar "CatOrDog" example141_2

def example142_1 : Selection Scalar :=
  .inlineFragment "Dog" [.singleField "barkVolume" []]
def e142_1' : Bool := !Selection.isFragmentSpreadPossible schema "Dog" "Sentient"
def e142_1 : Bool := !schema.isConsistent checkScalar "Sentient" example142_1

def example142_2 : Selection Scalar :=
  .inlineFragment "Cat" [.singleField "meowVolume" []]
def e142_2' : Bool := !Selection.isFragmentSpreadPossible schema "Cat" "HumanOrAlien"
def e142_2 : Bool := !schema.isConsistent checkScalar "HumanOrAlien" example142_2

def example143 : List (Selection Scalar) :=
  [.inlineFragment "DogOrHuman" [.inlineFragment "Dog" [.singleField "barkVolume" []]]]
def e143' : Bool := Selection.isFragmentSpreadPossible schema "DogOrHuman" "Pet"
def e143 : Bool := schema.selectionsConform checkScalar "Pet" example143

def example144 : Selection Scalar :=
  .inlineFragment "Sentient" [.singleField "name" []]
def e144' : Bool := !Selection.isFragmentSpreadPossible schema "Sentient" "Pet"
def e144 : Bool := !schema.isConsistent checkScalar "Pet" example144

#guard e102
#guard e103
#guard e104
#guard e104'
#guard e105
#guard e106
#guard e107_1
#guard e107_2
#guard e108
#guard e109
#guard e110_1
#guard e110_2
#guard e111_1
#guard e111_2
#guard e112
#guard e112'
#guard e113
#guard e114
#guard e116_1
#guard e116_2
#guard e116_3
#guard e117_1
#guard e117_2
#guard e118
#guard e121_1
#guard e121_2
#guard e128
#guard e129
#guard e129'
#guard e130_1
#guard e130_2
#guard e130_3
#guard e131_1
#guard e131_2
#guard e137'
#guard e137
#guard e138'
#guard e138
#guard e139'
#guard e139
#guard e140'
#guard e140
#guard e141_1'
#guard e141_1
#guard e141_2'
#guard e141_2
#guard e142_1'
#guard e142_1
#guard e142_2'
#guard e142_2
#guard e143'
#guard e143
#guard e144'
#guard e144

end SpecExamples
end Examples
end GraphCoQL
