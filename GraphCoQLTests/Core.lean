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
      , TypeDefinition.object "Query" []
          [ { name := "hero", args := [], type := GType.named "Character" }
          , { name := "name", args := [], type := GType.named "String" }
          ]
      , TypeDefinition.object "Character" []
          [ { name := "name", args := [], type := GType.named "String" }
          , { name := "friends", args := [], type := GType.list (GType.named "Character") }
          ]
      ] }

def checkScalar (_schema : GraphQLSchema) (typeName : Name) : TestScalar -> Bool
  | .string _ => typeName == "String"
  | .int _ => typeName == "Int"

def checkScalarType (_type : GType) : TestScalar -> Bool
  | .string _ => true
  | .int _ => true

def coerceScalar : TestScalar -> TestScalar := id

def nameLabel : Label TestScalar := { name := "name", args := [] }

def heroLabel : Label TestScalar := { name := "hero", args := [] }

def rootNode : Node TestScalar :=
  { type := "Query", props := [] }

def heroNode : Node TestScalar :=
  { type := "Character", props := [(nameLabel, Value.scalar (.string "Leia"))] }

def sampleGraph : GraphQLGraph TestScalar :=
  { root := rootNode
    edges := [(rootNode, heroLabel, heroNode)] }

def heroQuery : Query TestScalar :=
  { name := some "HeroName"
    selectionSet :=
      [ Selection.nestedAliasedField "mainHero" "hero" [] [
          Selection.singleField "name" []
        ]
      ] }

#guard sampleSchema.isDeclared "Query"
#guard (sampleSchema.lookupType "Character").isSome
#guard (sampleSchema.lookupFieldInType "Character" "name").isSome
#guard (sampleSchema.lookupArgumentInTypeAndField "Character" "name" "unused") == none
#guard sampleSchema.isValidValue checkScalarType (GType.named "String") (Value.scalar (.string "Leia"))
#guard sampleSchema.isSubtype (GType.named "Character") (GType.named "Character")
#guard sampleValue == Value.list [Value.scalar (.string "Leia"), Value.scalar (.int 19)]
#guard Selection.findFieldsWithResponseName "name" heroQuery.selectionSet == []
#guard Selection.findFieldsWithResponseName "mainHero" heroQuery.selectionSet == heroQuery.selectionSet
#guard Selection.filterFieldsWithResponseName "mainHero" heroQuery.selectionSet == []
#guard Selection.mergeSelectionSets heroQuery.selectionSet == [Selection.singleField "name" []]
#guard GraphQLGraph.neighborsWithLabel rootNode heroLabel sampleGraph.edges == [heroNode]
#guard ResponseValue.isNonRedundant
  (ResponseValue.object [("hero", ResponseValue.leaf (none : Option TestScalar))])
#guard GraphQLGraph.executeQuery sampleSchema checkScalar coerceScalar sampleGraph heroQuery ==
  [("mainHero", ResponseValue.object [("name", ResponseValue.leaf (some (.string "Leia")))])]

end GraphCoQLTests
