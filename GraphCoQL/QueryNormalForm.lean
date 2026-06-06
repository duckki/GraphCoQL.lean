import GraphCoQL.QueryConformance

namespace GraphCoQL

namespace Selection

mutual

def isInGroundTypedNF (schema : GraphQLSchema) : Selection Scalar -> Bool
  | singleField _ _ => true
  | singleAliasedField _ _ _ => true
  | nestedField _ _ selections
  | nestedAliasedField _ _ _ selections =>
      (selections.all isField || selections.all isInlineFragment)
        && selectionsAreInGroundTypedNF schema selections
  | inlineFragment typeCondition selections =>
      schema.isObjectType typeCondition
        && fieldSelectionsAreInGroundTypedNF schema selections

def selectionsAreInGroundTypedNF (schema : GraphQLSchema) :
    List (Selection Scalar) -> Bool
  | [] => true
  | selection :: rest =>
      isInGroundTypedNF schema selection && selectionsAreInGroundTypedNF schema rest

def fieldSelectionsAreInGroundTypedNF (schema : GraphQLSchema) :
    List (Selection Scalar) -> Bool
  | [] => true
  | selection :: rest =>
      (selection.isField && isInGroundTypedNF schema selection)
        && fieldSelectionsAreInGroundTypedNF schema rest

end

def areInGroundTypedNF (schema : GraphQLSchema) (selections : List (Selection Scalar)) : Bool :=
  (selections.all isField || selections.all isInlineFragment)
    && selections.all (isInGroundTypedNF schema)

def areNonRedundant [BEq Scalar] : List (Selection Scalar) -> Bool
  | [] => true
  | inlineFragment typeCondition selections :: rest =>
      findFragmentWithTypeCondition typeCondition rest == []
        && areNonRedundant selections
        && areNonRedundant rest
  | selection :: rest =>
      match selection.responseName? with
      | some responseName =>
          findFieldsWithResponseName responseName rest == []
            && areNonRedundant selection.subselections
            && areNonRedundant rest
      | none => areNonRedundant rest
termination_by selections => selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    try exact subselectionsSize_lt_cons selection rest
    try exact selectionsSize_inline_lt_cons typeCondition selections rest
    try exact selectionsSize_tail_lt_cons selection rest
    try exact selectionsSize_tail_lt_cons (inlineFragment typeCondition selections) rest

def areInNormalForm [BEq Scalar]
    (schema : GraphQLSchema) (selections : List (Selection Scalar)) : Bool :=
  areInGroundTypedNF schema selections && areNonRedundant selections

def normalizeSelections (schema : GraphQLSchema) (typeInScope : Name) :
    List (Selection Scalar) -> List (Selection Scalar)
  | [] => []
  | singleField fieldName args :: rest =>
      match schema.lookupFieldInType typeInScope fieldName with
      | some _ =>
          singleField fieldName args ::
            normalizeSelections schema typeInScope (filterFieldsWithResponseName fieldName rest)
      | none => normalizeSelections schema typeInScope rest
  | singleAliasedField alias fieldName args :: rest =>
      match schema.lookupFieldInType typeInScope fieldName with
      | some _ =>
          singleAliasedField alias fieldName args ::
            normalizeSelections schema typeInScope (filterFieldsWithResponseName alias rest)
      | none => normalizeSelections schema typeInScope rest
  | nestedField fieldName args selections :: rest =>
      match schema.lookupFieldInType typeInScope fieldName with
      | some field =>
          let fieldsWithName := findValidFieldsWithResponseName schema fieldName typeInScope rest
          let merged := selections ++ mergeSelectionSets fieldsWithName
          let normalizedSubselections :=
            if schema.isObjectType field.type.name then
              normalizeSelections schema field.type.name merged
            else
              (schema.getPossibleTypes field.type.name).map fun ty =>
                inlineFragment ty (normalizeSelections schema ty merged)
          nestedField fieldName args normalizedSubselections ::
            normalizeSelections schema typeInScope (filterFieldsWithResponseName fieldName rest)
      | none => normalizeSelections schema typeInScope rest
  | nestedAliasedField alias fieldName args selections :: rest =>
      match schema.lookupFieldInType typeInScope fieldName with
      | some field =>
          let fieldsWithName := findValidFieldsWithResponseName schema alias typeInScope rest
          let merged := selections ++ mergeSelectionSets fieldsWithName
          let normalizedSubselections :=
            if schema.isObjectType field.type.name then
              normalizeSelections schema field.type.name merged
            else
              (schema.getPossibleTypes field.type.name).map fun ty =>
                inlineFragment ty (normalizeSelections schema ty merged)
          nestedAliasedField alias fieldName args normalizedSubselections ::
            normalizeSelections schema typeInScope (filterFieldsWithResponseName alias rest)
      | none => normalizeSelections schema typeInScope rest
  | inlineFragment typeCondition selections :: rest =>
      if doesFragmentTypeApply schema typeInScope typeCondition then
        normalizeSelections schema typeInScope (selections ++ rest)
      else
        normalizeSelections schema typeInScope rest
termination_by selections => selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    first
    | apply filterFieldsWithResponseName_lt_cons
    | apply mergeSelectionSets_bound_append_lt_nestedField
      exact findValidFieldsWithResponseName_le_size _ _ _ _
    | apply mergeSelectionSets_bound_append_lt_nestedAliasedField
      exact findValidFieldsWithResponseName_le_size _ _ _ _
    | apply selectionsSize_append_lt_inline_cons
    | apply selectionsSize_tail_lt_cons
    | omega

end Selection

namespace Query

def isGroundTypedNF (schema : GraphQLSchema) (query : Query Scalar) : Bool :=
  Selection.areInGroundTypedNF schema query.selectionSet

def isNonRedundant [BEq Scalar] (query : Query Scalar) : Bool :=
  Selection.areNonRedundant query.selectionSet

def isInNormalForm [BEq Scalar] (schema : GraphQLSchema) (query : Query Scalar) : Bool :=
  Selection.areInNormalForm schema query.selectionSet

def normalize (schema : GraphQLSchema) (query : Query Scalar) : Query Scalar :=
  { query with selectionSet := Selection.normalizeSelections schema schema.queryType query.selectionSet }

end Query

end GraphCoQL
