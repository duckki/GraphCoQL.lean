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

mutual

def selectionPermEq [BEq Scalar] : Selection Scalar -> Selection Scalar -> Bool
  | singleField leftName leftArgs, singleField rightName rightArgs =>
      leftName == rightName && List.permEq leftArgs rightArgs
  | singleAliasedField leftAlias leftName leftArgs, singleAliasedField rightAlias rightName rightArgs =>
      leftAlias == rightAlias && leftName == rightName && List.permEq leftArgs rightArgs
  | nestedField leftName leftArgs leftSelections, nestedField rightName rightArgs rightSelections =>
      leftName == rightName && List.permEq leftArgs rightArgs && selectionsPermEq leftSelections rightSelections
  | nestedAliasedField leftAlias leftName leftArgs leftSelections,
      nestedAliasedField rightAlias rightName rightArgs rightSelections =>
      leftAlias == rightAlias && leftName == rightName && List.permEq leftArgs rightArgs
        && selectionsPermEq leftSelections rightSelections
  | inlineFragment leftType leftSelections, inlineFragment rightType rightSelections =>
      leftType == rightType && selectionsPermEq leftSelections rightSelections
  | _, _ => false

def selectionsPermEq [BEq Scalar] : List (Selection Scalar) -> List (Selection Scalar) -> Bool
  | [], [] => true
  | left :: lefts, right :: rights => selectionPermEq left right && selectionsPermEq lefts rights
  | _, _ => false

end

mutual

def selectionSize : Selection Scalar -> Nat
  | singleField _ _ => 1
  | singleAliasedField _ _ _ => 1
  | nestedField _ _ selections => selectionsSize selections + 1
  | nestedAliasedField _ _ _ selections => selectionsSize selections + 1
  | inlineFragment _ selections => selectionsSize selections + 1

def selectionsSize : List (Selection Scalar) -> Nat
  | [] => 0
  | selection :: selections => selectionSize selection + selectionsSize selections

end

theorem selectionSize_pos (selection : Selection Scalar) :
    0 < selectionSize selection := by
  cases selection <;> simp [selectionSize]

theorem selectionsSize_inline_lt_cons
    (typeCondition : Name) (selections rest : List (Selection Scalar)) :
    selectionsSize selections < selectionsSize (inlineFragment typeCondition selections :: rest) := by
  simp [selectionsSize, selectionSize, Nat.add_assoc]
  simpa [Nat.add_comm] using Nat.succ_pos (selectionsSize rest)

def selectionsSizeAux (scopedSelections : List (Name × Selection Scalar)) : Nat :=
  selectionsSize (scopedSelections.map Prod.snd)

theorem selectionsSizeAux_scoped_map
    (typeScope : Name) (selections : List (Selection Scalar)) :
    selectionsSizeAux (selections.map fun selection => (typeScope, selection)) =
      selectionsSize selections := by
  simp [selectionsSizeAux, Function.comp_def]

def haveSameName [BEq Scalar] (left right : Selection Scalar) : Bool :=
  match left.name?, right.name? with
  | some l, some r => l == r
  | _, _ => false

def haveSameArguments [BEq Scalar] (left right : Selection Scalar) : Bool :=
  match left.args?, right.args? with
  | some l, some r => l == r
  | _, _ => false

def equivalent [BEq Scalar] (left right : Selection Scalar) : Bool :=
  ((left.isSimpleFieldSelection && right.isSimpleFieldSelection)
      || (left.isNestedFieldSelection && right.isNestedFieldSelection))
    && haveSameName left right
    && haveSameArguments left right

def doesFragmentTypeApply (schema : GraphQLSchema) (objectType fragmentType : Name) : Bool :=
  match schema.lookupType objectType, schema.lookupType fragmentType with
  | some (.object _ _ _), some (.object name _ _) => objectType == name
  | some (.object _ interfaces _), some (.interface name _) => interfaces.any (· == name)
  | some (.object objectName _ _), some (.union _ members) => members.any (· == objectName)
  | _, _ => false

def isFragmentSpreadPossible (schema : GraphQLSchema) (parentType fragmentType : Name) : Bool :=
  (schema.getPossibleTypes parentType).any fun parentPossible =>
    (schema.getPossibleTypes fragmentType).any fun fragmentPossible =>
      parentPossible == fragmentPossible

def findValidFieldsWithResponseName
    (schema : GraphQLSchema) (responseName objectType : Name) : List (Selection Scalar) -> List (Selection Scalar)
  | [] => []
  | inlineFragment typeCondition selections :: rest =>
      if doesFragmentTypeApply schema objectType typeCondition then
        findValidFieldsWithResponseName schema responseName objectType selections
          ++ findValidFieldsWithResponseName schema responseName objectType rest
      else
        findValidFieldsWithResponseName schema responseName objectType rest
  | selection :: rest =>
      let tail := findValidFieldsWithResponseName schema responseName objectType rest
      match selection.responseName? with
      | some rname => if rname == responseName then selection :: tail else tail
      | none => tail
termination_by selections => selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    simp [selectionSize, selectionsSize]
    try exact selectionSize_pos _
    try exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)

def findValidPairsWithResponseName
    (schema : GraphQLSchema) (typeScope responseName : Name) :
    List (Name × Selection Scalar) -> List (Name × Selection Scalar)
  | [] => []
  | (_, inlineFragment typeCondition selections) :: rest =>
      if doesFragmentTypeApply schema typeScope typeCondition then
        findValidPairsWithResponseName schema typeCondition responseName
            (selections.map fun selection => (typeCondition, selection))
          ++ findValidPairsWithResponseName schema typeScope responseName rest
      else
        findValidPairsWithResponseName schema typeScope responseName rest
  | (ty, selection) :: rest =>
      let tail := findValidPairsWithResponseName schema typeScope responseName rest
      match selection.responseName? with
      | some rname => if rname == responseName then (ty, selection) :: tail else tail
      | none => tail
termination_by scopedSelections => selectionsSizeAux scopedSelections
decreasing_by
  all_goals
    simp_wf
    simp [selectionSize, selectionsSize, selectionsSizeAux, Function.comp_def]
    try exact selectionSize_pos _
    try exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)

def findFieldsWithResponseName (responseName : Name) : List (Selection Scalar) -> List (Selection Scalar)
  | [] => []
  | inlineFragment _ selections :: rest =>
      findFieldsWithResponseName responseName selections ++ findFieldsWithResponseName responseName rest
  | selection :: rest =>
      let tail := findFieldsWithResponseName responseName rest
      match selection.responseName? with
      | some rname => if rname == responseName then selection :: tail else tail
      | none => tail
termination_by selections => selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    simp [selectionSize, selectionsSize]
    try exact selectionSize_pos _
    try exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)

def findPairsWithResponseName
    (responseName : Name) : List (Name × Selection Scalar) -> List (Name × Selection Scalar)
  | [] => []
  | (_, inlineFragment typeCondition selections) :: rest =>
      findPairsWithResponseName responseName (selections.map fun selection => (typeCondition, selection))
        ++ findPairsWithResponseName responseName rest
  | (ty, selection) :: rest =>
      let tail := findPairsWithResponseName responseName rest
      match selection.responseName? with
      | some rname => if rname == responseName then (ty, selection) :: tail else tail
      | none => tail
termination_by scopedSelections => selectionsSizeAux scopedSelections
decreasing_by
  all_goals
    simp_wf
    simp [selectionSize, selectionsSize, selectionsSizeAux, Function.comp_def]
    try exact selectionSize_pos _
    try exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)

def findFragmentWithTypeCondition (typeCondition : Name) : List (Selection Scalar) -> List (Selection Scalar)
  | [] => []
  | inlineFragment condition selections :: rest =>
      if condition == typeCondition then
        inlineFragment condition selections :: findFragmentWithTypeCondition typeCondition rest
      else
        findFragmentWithTypeCondition typeCondition rest
  | _ :: rest => findFragmentWithTypeCondition typeCondition rest

def filterFieldsWithResponseNameAux (responseName : Name) : List (Selection Scalar) -> List (Selection Scalar)
  | [] => []
  | inlineFragment typeCondition subselections :: rest =>
      inlineFragment typeCondition (filterFieldsWithResponseNameAux responseName subselections)
        :: filterFieldsWithResponseNameAux responseName rest
  | selection :: rest =>
      match selection.responseName? with
      | some rname =>
          if rname != responseName then
            selection :: filterFieldsWithResponseNameAux responseName rest
          else
            filterFieldsWithResponseNameAux responseName rest
      | none => filterFieldsWithResponseNameAux responseName rest

def filterFieldsWithResponseName (responseName : Name) (selections : List (Selection Scalar)) :
    List (Selection Scalar) :=
  filterFieldsWithResponseNameAux responseName selections

def filterPairsWithResponseName
    (responseName : Name) (scopedSelections : List (Name × Selection Scalar)) :
    List (Name × Selection Scalar) :=
  let rec loop : List (Name × Selection Scalar) -> List (Name × Selection Scalar)
    | [] => []
    | (ty, inlineFragment typeCondition subselections) :: rest =>
        (ty, inlineFragment typeCondition (filterFieldsWithResponseName responseName subselections)) :: loop rest
    | (ty, selection) :: rest =>
        match selection.responseName? with
        | some rname => if rname != responseName then (ty, selection) :: loop rest else loop rest
        | none => loop rest
  loop scopedSelections

def mergeSelectionSets (selections : List (Selection Scalar)) : List (Selection Scalar) :=
  selections.flatMap subselections

def mergePairsSelectionSets
    (schema : GraphQLSchema) : List (Name × Selection Scalar) -> List (Name × Selection Scalar)
  | [] => []
  | (ty, nestedField fieldName _ selections) :: rest =>
      let mergedRest := mergePairsSelectionSets schema rest
      match schema.lookupFieldInType ty fieldName with
      | some field => selections.map (fun selection => (field.type.name, selection)) ++ mergedRest
      | none => mergedRest
  | (ty, nestedAliasedField _ fieldName _ selections) :: rest =>
      let mergedRest := mergePairsSelectionSets schema rest
      match schema.lookupFieldInType ty fieldName with
      | some field => selections.map (fun selection => (field.type.name, selection)) ++ mergedRest
      | none => mergedRest
  | (_, inlineFragment typeCondition selections) :: rest =>
      selections.map (fun selection => (typeCondition, selection)) ++ mergePairsSelectionSets schema rest
  | _ :: rest => mergePairsSelectionSets schema rest

end Selection

namespace Query

def size (query : Query Scalar) : Nat :=
  Selection.selectionsSize query.selectionSet

end Query

end GraphCoQL
