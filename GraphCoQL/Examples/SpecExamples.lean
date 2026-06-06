import GraphCoQL.QuerySemantics

namespace GraphCoQL
namespace Examples
namespace SpecExamples

inductive Scalar where
  | string : String -> Scalar
  | int : Nat -> Scalar
deriving Repr, BEq, DecidableEq

def coerce : Scalar -> Scalar := id

def checkScalar (schema : GraphQLSchema) (typeName : Name) : Scalar -> Bool
  | .string value =>
      (typeName == "String")
        || (match schema.lookupType typeName with
          | some (.enum _ members) => members.any (· == value)
          | _ => false)
  | .int _ => typeName == "Int"

def schema : GraphQLSchema :=
  { queryType := "Query"
    typeDefinitions :=
      [ .scalar "String"
      , .scalar "Int"
      , .interface "Pet"
          [ { name := "name", args := [], type := .named "String" } ]
      , .object "Dog" ["Pet"]
          [ { name := "name", args := [], type := .named "String" }
          , { name := "barkVolume", args := [], type := .named "Int" }
          ]
      , .object "Cat" ["Pet"]
          [ { name := "name", args := [], type := .named "String" }
          , { name := "meowVolume", args := [], type := .named "Int" }
          ]
      , .union "CatOrDog" ["Cat", "Dog"]
      , .object "Query" []
          [ { name := "pet", args := [], type := .named "Pet" }
          , { name := "catOrDog", args := [], type := .named "CatOrDog" }
          ]
      ] }

def wfSchema : WfGraphQLSchema :=
  { schema := schema, isWf := by native_decide }

def validFragmentQuery : Query Scalar :=
  { name := some "validFragment"
    selectionSet :=
      [ .nestedField "pet" []
          [ .inlineFragment "Dog" [.singleField "barkVolume" []]
          , .inlineFragment "Cat" [.singleField "meowVolume" []]
          ]
      ] }

def invalidFieldQuery : Query Scalar :=
  { name := some "invalidField"
    selectionSet := [.nestedField "pet" [] [.singleField "unknown" []]] }

def validFragmentConforms : schema.queryConforms (fun ty value => checkScalar schema ty.name value) validFragmentQuery = true :=
  by native_decide

def invalidFieldRejected : schema.queryConforms (fun ty value => checkScalar schema ty.name value) invalidFieldQuery = false :=
  by native_decide

#guard Selection.isFragmentSpreadPossible schema "Pet" "Dog"

end SpecExamples
end Examples
end GraphCoQL
