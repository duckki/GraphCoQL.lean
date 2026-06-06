import GraphCoQL
import GraphCoQL.Examples.HPExample
import GraphCoQL.Examples.SpecExamples
import GraphCoQL.Examples.GraphQLJSExamples
import GraphCoQL.Examples.GoodBoisExample
import GraphCoQL.Examples.OtherExamples
import GraphCoQL.Theory.SchemaLemmas
import GraphCoQL.Theory.QueryAuxLemmas
import GraphCoQL.Theory.QueryConformanceLemmas
import GraphCoQL.Theory.QueryNormalFormLemmas
import GraphCoQL.Theory.GraphLemmas
import GraphCoQL.Theory.QuerySemanticsLemmas

open GraphCoQL

namespace GraphCoQLTests

inductive TestScalar where
  | string : String -> TestScalar
  | int : Nat -> TestScalar
deriving Repr, BEq, DecidableEq

def sampleValue : Value TestScalar :=
  Value.list [Value.scalar (.string "Leia"), Value.scalar (.int 19)]

def sampleSchema : GraphQLSchema :=
  { queryType := "Query"
    typeDefinitions :=
      [ TypeDefinition.scalar "String"
      , TypeDefinition.scalar "Int"
      , TypeDefinition.enum "Episode" ["NEWHOPE"]
      , TypeDefinition.object "Query" []
          [ { name := "hero", args := [{ name := "episode", type := GType.named "Episode" }], type := GType.named "Character" }
          , { name := "name", args := [], type := GType.named "String" }
          , { name := "age", args := [], type := GType.named "Int" }
          ]
      , TypeDefinition.object "Character" []
          [ { name := "name", args := [], type := GType.named "String" }
          , { name := "friends", args := [], type := GType.list (GType.named "Character") }
          ]
      ] }

def checkScalar (_schema : GraphQLSchema) (typeName : Name) : TestScalar -> Bool
  | .string _ => typeName == "String"
  | .int _ => typeName == "Int"

def checkScalarType (schema : GraphQLSchema) (typeName : Name) (value : TestScalar) : Bool :=
  checkScalar schema typeName value

def coerceScalar : TestScalar -> TestScalar := id

def sampleWfSchema : WfGraphQLSchema :=
  { schema := sampleSchema, isWf := by native_decide }

def nameLabel : Label TestScalar := { name := "name", args := [] }

def heroLabel : Label TestScalar := { name := "hero", args := [] }

def rootNode : Node TestScalar :=
  { type := "Query", props := [] }

def heroNode : Node TestScalar :=
  { type := "Character", props := [(nameLabel, Value.scalar (.string "Leia"))] }

def sampleGraph : GraphQLGraph TestScalar :=
  { root := rootNode
    edges := [(rootNode, heroLabel, heroNode)] }

def sampleConformedGraph : GraphQLGraph.ConformedGraph sampleWfSchema checkScalarType :=
  { graph := sampleGraph, conforms := by native_decide }

def heroQuery : Query TestScalar :=
  { name := some "HeroName"
    selectionSet :=
      [ Selection.nestedAliasedField "mainHero" "hero" [] [
          Selection.singleField "name" []
        ]
      ] }

def duplicateArgumentQuery : Query TestScalar :=
  { name := some "DuplicateArgument"
    selectionSet :=
      [ Selection.nestedField "hero"
          [ ("episode", .scalar (.string "NEWHOPE"))
          , ("episode", .scalar (.string "NEWHOPE"))
          ]
          [Selection.singleField "name" []]
      ] }

def emptyNestedQuery : Query TestScalar :=
  { name := some "EmptyNested"
    selectionSet := [Selection.nestedField "hero" [] []] }

def conflictingAliasQuery : Query TestScalar :=
  { name := some "ConflictingAlias"
    selectionSet :=
      [ Selection.singleAliasedField "value" "name" []
      , Selection.singleAliasedField "value" "age" []
      ] }

def emptyObjectSchema : GraphQLSchema :=
  { queryType := "Query"
    typeDefinitions := [TypeDefinition.object "Query" [] []] }

def objectArgumentSchema : GraphQLSchema :=
  { queryType := "Query"
    typeDefinitions :=
      [ TypeDefinition.scalar "String"
      , TypeDefinition.object "Character" [] [{ name := "name", args := [], type := GType.named "String" }]
      , TypeDefinition.object "Query" []
          [{ name := "hero", args := [{ name := "input", type := GType.named "Character" }], type := GType.named "Character" }]
      ] }

def duplicateEdgeGraph : GraphQLGraph TestScalar :=
  { root := rootNode
    edges := [(rootNode, heroLabel, heroNode), (rootNode, heroLabel, heroNode)] }

#guard sampleSchema.isDeclared "Query"
#guard (sampleSchema.lookupType "Character").isSome
#guard (sampleSchema.lookupFieldInType "Character" "name").isSome
#guard (sampleSchema.lookupArgumentInTypeAndField "Character" "name" "unused") == none
#guard sampleSchema.isValidValue checkScalarType (GType.named "String") (Value.scalar (.string "Leia"))
#guard !sampleSchema.isValidValue checkScalarType (GType.named "Episode") (Value.scalar (.string "BOGUS"))
#guard sampleSchema.isSubtype (GType.named "Character") (GType.named "Character")
#guard !emptyObjectSchema.isWfSchema
#guard !objectArgumentSchema.isWfSchema
#guard !sampleSchema.queryConforms checkScalarType duplicateArgumentQuery
#guard !sampleSchema.queryConforms checkScalarType emptyNestedQuery
#guard !sampleSchema.queryConforms checkScalarType conflictingAliasQuery
#guard !duplicateEdgeGraph.conforms sampleSchema checkScalarType
#guard sampleValue == Value.list [Value.scalar (.string "Leia"), Value.scalar (.int 19)]
#guard Selection.findFieldsWithResponseName "name" heroQuery.selectionSet == []
#guard Selection.findFieldsWithResponseName "mainHero" heroQuery.selectionSet == heroQuery.selectionSet
#guard Selection.filterFieldsWithResponseName "mainHero" heroQuery.selectionSet == []
#guard Selection.mergeSelectionSets heroQuery.selectionSet == [Selection.singleField "name" []]
#guard heroQuery.size == Selection.selectionsSize heroQuery.selectionSet
#guard Selection.selectionPermEq
  (Selection.singleField "hero"
    [ ("episode", Value.scalar (TestScalar.string "NEWHOPE"))
    , ("unused", Value.scalar (TestScalar.int 1))
    ])
  (Selection.singleField "hero"
    [ ("unused", Value.scalar (TestScalar.int 1))
    , ("episode", Value.scalar (TestScalar.string "NEWHOPE"))
    ])
#guard GraphQLGraph.neighborsWithLabel rootNode heroLabel sampleGraph.edges == [heroNode]
#guard ResponseValue.isNonRedundant
  (ResponseValue.object [("hero", ResponseValue.leaf (none : Option TestScalar))])
#guard GraphQLGraph.executeQuery sampleSchema checkScalar coerceScalar sampleGraph heroQuery ==
  [("mainHero", ResponseValue.object [("name", ResponseValue.leaf (some (.string "Leia")))])]
#guard GraphQLGraph.executeConformedQuery sampleWfSchema checkScalarType coerceScalar sampleConformedGraph heroQuery ==
  GraphQLGraph.executeQuery sampleSchema checkScalar coerceScalar sampleGraph heroQuery

end GraphCoQLTests
