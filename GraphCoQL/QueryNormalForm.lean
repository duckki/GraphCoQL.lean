import GraphCoQL.QueryConformance

namespace GraphCoQL

namespace Selection

partial def isInGroundTypedNF : Selection Scalar -> Bool
  | singleField _ _ => true
  | singleAliasedField _ _ _ => true
  | nestedField _ _ selections => selections.all isInGroundTypedNF
  | nestedAliasedField _ _ _ selections => selections.all isInGroundTypedNF
  | inlineFragment _ _ => false

def areInGroundTypedNF (selections : List (Selection Scalar)) : Bool :=
  selections.all isInGroundTypedNF

def areNonRedundant (selections : List (Selection Scalar)) : Bool :=
  List.uniqueBy responseName? selections

def areInNormalForm (selections : List (Selection Scalar)) : Bool :=
  areInGroundTypedNF selections && areNonRedundant selections

def normalizeSelection : Selection Scalar -> Selection Scalar
  | nestedField name args selections => nestedField name args selections
  | nestedAliasedField alias name args selections => nestedAliasedField alias name args selections
  | inlineFragment _ selections => nestedField "" [] selections
  | selection => selection

def normalizeSelections (selections : List (Selection Scalar)) : List (Selection Scalar) :=
  selections.map normalizeSelection

end Selection

namespace Query

def isGroundTypedNF (query : Query Scalar) : Bool :=
  Selection.areInGroundTypedNF query.selectionSet

def isNonRedundant (query : Query Scalar) : Bool :=
  Selection.areNonRedundant query.selectionSet

def isInNormalForm (query : Query Scalar) : Bool :=
  Selection.areInNormalForm query.selectionSet

def normalize (query : Query Scalar) : Query Scalar :=
  { query with selectionSet := Selection.normalizeSelections query.selectionSet }

end Query

end GraphCoQL
