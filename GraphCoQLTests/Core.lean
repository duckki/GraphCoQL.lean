import GraphCoQL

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
      , TypeDefinition.object "Query" [] [{ name := "hero", args := [], type := GType.named "String" }]
      ] }

#guard sampleSchema.isDeclared "Query"
#guard sampleValue == Value.list [Value.scalar (.string "Leia"), Value.scalar (.int 19)]

end GraphCoQLTests
