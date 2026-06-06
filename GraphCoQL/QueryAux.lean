import GraphCoQL.Query
import GraphCoQL.SchemaWellFormedness

namespace GraphCoQL

namespace Selection

def isField : Selection Scalar -> Bool
  | inlineFragment _ _ => false
  | _ => true

def isInlineFragment : Selection Scalar -> Bool
  | inlineFragment _ _ => true
  | _ => false

def name? : Selection Scalar -> Option Name
  | singleField name _ => some name
  | singleAliasedField _ name _ => some name
  | nestedField name _ _ => some name
  | nestedAliasedField _ name _ _ => some name
  | inlineFragment _ _ => none

def responseName? : Selection Scalar -> Option Name
  | singleField name _ => some name
  | singleAliasedField alias _ _ => some alias
  | nestedField name _ _ => some name
  | nestedAliasedField alias _ _ _ => some alias
  | inlineFragment _ _ => none

def subselections : Selection Scalar -> List (Selection Scalar)
  | nestedField _ _ selections => selections
  | nestedAliasedField _ _ _ selections => selections
  | inlineFragment _ selections => selections
  | _ => []

def args? : Selection Scalar -> Option (List (Name × Value Scalar))
  | singleField _ args => some args
  | singleAliasedField _ _ args => some args
  | nestedField _ args _ => some args
  | nestedAliasedField _ _ args _ => some args
  | inlineFragment _ _ => none

def typeCondition? : Selection Scalar -> Option Name
  | inlineFragment ty _ => some ty
  | _ => none

def isSimpleFieldSelection : Selection Scalar -> Bool
  | singleField _ _ => true
  | singleAliasedField _ _ _ => true
  | _ => false

def isNestedFieldSelection : Selection Scalar -> Bool
  | nestedField _ _ _ => true
  | nestedAliasedField _ _ _ _ => true
  | _ => false

def selectionSize : Selection Scalar -> Nat
  | singleField _ _ => 1
  | singleAliasedField _ _ _ => 1
  | nestedField _ _ selections => selections.length + 1
  | nestedAliasedField _ _ _ selections => selections.length + 1
  | inlineFragment _ selections => selections.length + 1

def selectionsSize (selections : List (Selection Scalar)) : Nat :=
  List.listSize selectionSize selections

def haveSameName [BEq Scalar] (left right : Selection Scalar) : Bool :=
  match left.name?, right.name? with
  | some l, some r => l == r
  | _, _ => false

def haveSameArguments [BEq Scalar] (left right : Selection Scalar) : Bool :=
  match left.args?, right.args? with
  | some l, some r => l == r
  | _, _ => false

def equivalent [BEq Scalar] (left right : Selection Scalar) : Bool :=
  haveSameName left right && haveSameArguments left right

def doesFragmentTypeApply (schema : GraphQLSchema) (objectType fragmentType : Name) : Bool :=
  (objectType == fragmentType)
    || (schema.implementation fragmentType).any (· == objectType)
    || (schema.unionMembers fragmentType).any (· == objectType)

def isFragmentSpreadPossible (schema : GraphQLSchema) (parentType fragmentType : Name) : Bool :=
  (schema.getPossibleTypes parentType).any fun parentPossible =>
    (schema.getPossibleTypes fragmentType).any fun fragmentPossible =>
      parentPossible == fragmentPossible

def findFieldsWithResponseName (responseName : Name) : List (Selection Scalar) -> List (Selection Scalar)
  | [] => []
  | selection :: rest =>
      let tail := findFieldsWithResponseName responseName rest
      match selection.responseName? with
      | some rname => if rname == responseName then selection :: tail else tail
      | none => tail

def filterFieldsWithResponseName (responseName : Name) (selections : List (Selection Scalar)) :
    List (Selection Scalar) :=
  selections.filter fun selection =>
    match selection.responseName? with
    | some rname => rname == responseName
    | none => false

def mergeSelectionSets (selections : List (Selection Scalar)) : List (Selection Scalar) :=
  selections.flatMap subselections

end Selection

namespace Query

def size (query : Query Scalar) : Nat :=
  Selection.selectionsSize query.selectionSet + 1

end Query

end GraphCoQL
