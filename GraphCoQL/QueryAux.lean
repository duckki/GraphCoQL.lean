import GraphCoQL.Query
import GraphCoQL.SchemaWellFormedness
import Init.Omega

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

theorem selectionsSize_append
    (left right : List (Selection Scalar)) :
    selectionsSize (left ++ right) = selectionsSize left + selectionsSize right := by
  induction left with
  | nil => simp [selectionsSize]
  | cons selection rest ih =>
      simp [selectionsSize, ih, Nat.add_assoc]

theorem selectionsSize_append_lt_inline_cons
    (typeCondition : Name) (selections rest : List (Selection Scalar)) :
  selectionsSize (selections ++ rest) <
      selectionsSize (inlineFragment typeCondition selections :: rest) := by
  simp [selectionsSize_append, selectionsSize, selectionSize]
  try omega

theorem subselectionsSize_lt_cons
    (selection : Selection Scalar) (rest : List (Selection Scalar)) :
    selectionsSize selection.subselections < selectionsSize (selection :: rest) := by
  cases selection <;> simp [subselections, selectionsSize, selectionSize]
  all_goals
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)

theorem selectionsSize_lt_nestedField_cons
    (fieldName : Name) (args : List (Name × Value Scalar))
    (selections rest : List (Selection Scalar)) :
    selectionsSize selections < selectionsSize (nestedField fieldName args selections :: rest) := by
  simpa [subselections] using
    subselectionsSize_lt_cons (Scalar := Scalar) (nestedField fieldName args selections) rest

theorem selectionsSize_lt_nestedAliasedField_cons
    (alias fieldName : Name) (args : List (Name × Value Scalar))
    (selections rest : List (Selection Scalar)) :
    selectionsSize selections <
      selectionsSize (nestedAliasedField alias fieldName args selections :: rest) := by
  simpa [subselections] using
    subselectionsSize_lt_cons (Scalar := Scalar)
      (nestedAliasedField alias fieldName args selections) rest

theorem selectionsSize_tail_lt_cons
    (selection : Selection Scalar) (rest : List (Selection Scalar)) :
    selectionsSize rest < selectionsSize (selection :: rest) := by
  simp [selectionsSize]
  exact Nat.lt_add_of_pos_left (selectionSize_pos selection)

def selectionsSizeAux (scopedSelections : List (Name × Selection Scalar)) : Nat :=
  selectionsSize (scopedSelections.map Prod.snd)

theorem selectionsSizeAux_scoped_map
    (typeScope : Name) (selections : List (Selection Scalar)) :
    selectionsSizeAux (selections.map fun selection => (typeScope, selection)) =
      selectionsSize selections := by
  simp [selectionsSizeAux, Function.comp_def]

theorem selectionsSizeAux_append
    (left right : List (Name × Selection Scalar)) :
    selectionsSizeAux (left ++ right) =
      selectionsSizeAux left + selectionsSizeAux right := by
  simp [selectionsSizeAux, List.map_append, selectionsSize_append]

theorem selectionsSizeAux_tail_lt_cons
    (scopedSelection : Name × Selection Scalar) (rest : List (Name × Selection Scalar)) :
    selectionsSizeAux rest < selectionsSizeAux (scopedSelection :: rest) := by
  rcases scopedSelection with ⟨typeScope, selection⟩
  simp [selectionsSizeAux, selectionsSize]
  exact Nat.lt_add_of_pos_left (selectionSize_pos selection)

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
    (responseName : Name) : List (Name × Selection Scalar) -> List (Name × Selection Scalar)
  | [] => []
  | (ty, inlineFragment typeCondition subselections) :: rest =>
      (ty, inlineFragment typeCondition (filterFieldsWithResponseName responseName subselections)) ::
        filterPairsWithResponseName responseName rest
  | (ty, selection) :: rest =>
      match selection.responseName? with
      | some rname =>
          if rname != responseName then
            (ty, selection) :: filterPairsWithResponseName responseName rest
          else
            filterPairsWithResponseName responseName rest
      | none => filterPairsWithResponseName responseName rest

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

theorem filterFieldsWithResponseNameAux_le_size
    (responseName : Name) :
    (selections : List (Selection Scalar)) ->
    selectionsSize (filterFieldsWithResponseNameAux responseName selections) <=
      selectionsSize selections
  | [] => by
      simp [filterFieldsWithResponseNameAux, selectionsSize]
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          have hRest := filterFieldsWithResponseNameAux_le_size responseName rest
          by_cases h : fieldName = responseName <;>
            simp [filterFieldsWithResponseNameAux, responseName?, selectionsSize, selectionSize, h] <;>
            omega
      | singleAliasedField alias fieldName args =>
          have hRest := filterFieldsWithResponseNameAux_le_size responseName rest
          by_cases h : alias = responseName <;>
            simp [filterFieldsWithResponseNameAux, responseName?, selectionsSize, selectionSize, h] <;>
            omega
      | nestedField fieldName args subselections =>
          have hRest := filterFieldsWithResponseNameAux_le_size responseName rest
          by_cases h : fieldName = responseName <;>
            simp [filterFieldsWithResponseNameAux, responseName?, selectionsSize, selectionSize, h] <;>
            omega
      | nestedAliasedField alias fieldName args subselections =>
          have hRest := filterFieldsWithResponseNameAux_le_size responseName rest
          by_cases h : alias = responseName <;>
            simp [filterFieldsWithResponseNameAux, responseName?, selectionsSize, selectionSize, h] <;>
            omega
      | inlineFragment typeCondition subselections =>
        have hSub := filterFieldsWithResponseNameAux_le_size responseName subselections
        have hRest := filterFieldsWithResponseNameAux_le_size responseName rest
        simp [filterFieldsWithResponseNameAux, selectionsSize, selectionSize]
        omega
termination_by selections => selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    simp [selectionsSize, selectionSize]
    try omega

theorem filterFieldsWithResponseName_le_size
    (responseName : Name) (selections : List (Selection Scalar)) :
    selectionsSize (filterFieldsWithResponseName responseName selections) <=
      selectionsSize selections := by
  simpa [filterFieldsWithResponseName] using
    filterFieldsWithResponseNameAux_le_size (Scalar := Scalar) responseName selections

theorem filterFieldsWithResponseName_lt_cons
    (responseName : Name) (selection : Selection Scalar) (rest : List (Selection Scalar)) :
    selectionsSize (filterFieldsWithResponseName responseName rest) <
      selectionsSize (selection :: rest) := by
  apply Nat.lt_of_le_of_lt
  · exact filterFieldsWithResponseName_le_size (Scalar := Scalar) responseName rest
  · exact selectionsSize_tail_lt_cons selection rest

theorem filterPairsWithResponseName_le_size
    (responseName : Name) (scopedSelections : List (Name × Selection Scalar)) :
    selectionsSizeAux (filterPairsWithResponseName responseName scopedSelections) <=
      selectionsSizeAux scopedSelections := by
  induction scopedSelections with
  | nil =>
      simp [filterPairsWithResponseName, selectionsSizeAux]
  | cons scopedSelection rest ih =>
      rcases scopedSelection with ⟨ty, selection⟩
      cases selection with
      | singleField fieldName args =>
          by_cases h : fieldName = responseName <;>
            simp [filterPairsWithResponseName, selectionsSizeAux,
              responseName?, selectionsSize, selectionSize, h] at * <;>
            omega
      | singleAliasedField alias fieldName args =>
          by_cases h : alias = responseName <;>
            simp [filterPairsWithResponseName, selectionsSizeAux,
              responseName?, selectionsSize, selectionSize, h] at * <;>
            omega
      | nestedField fieldName args subselections =>
          by_cases h : fieldName = responseName <;>
            simp [filterPairsWithResponseName, selectionsSizeAux,
              responseName?, selectionsSize, selectionSize, h] at * <;>
            omega
      | nestedAliasedField alias fieldName args subselections =>
          by_cases h : alias = responseName <;>
            simp [filterPairsWithResponseName, selectionsSizeAux,
              responseName?, selectionsSize, selectionSize, h] at * <;>
            omega
      | inlineFragment typeCondition subselections =>
          have hSub :=
            filterFieldsWithResponseName_le_size (Scalar := Scalar) responseName subselections
          simp [filterPairsWithResponseName, selectionsSizeAux,
            selectionsSize, selectionSize] at *
          omega

theorem findFieldsWithResponseName_le_size
    (responseName : Name) :
    (selections : List (Selection Scalar)) ->
    selectionsSize (findFieldsWithResponseName responseName selections) <=
      selectionsSize selections
  | [] => by
      simp [findFieldsWithResponseName, selectionsSize]
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          have hRest := findFieldsWithResponseName_le_size responseName rest
          by_cases h : fieldName = responseName <;>
            simp [findFieldsWithResponseName, responseName?, selectionsSize, selectionSize, h] <;>
            omega
      | singleAliasedField alias fieldName args =>
          have hRest := findFieldsWithResponseName_le_size responseName rest
          by_cases h : alias = responseName <;>
            simp [findFieldsWithResponseName, responseName?, selectionsSize, selectionSize, h] <;>
            omega
      | nestedField fieldName args subselections =>
          have hRest := findFieldsWithResponseName_le_size responseName rest
          by_cases h : fieldName = responseName <;>
            simp [findFieldsWithResponseName, responseName?, selectionsSize, selectionSize, h] <;>
            omega
      | nestedAliasedField alias fieldName args subselections =>
          have hRest := findFieldsWithResponseName_le_size responseName rest
          by_cases h : alias = responseName <;>
            simp [findFieldsWithResponseName, responseName?, selectionsSize, selectionSize, h] <;>
            omega
      | inlineFragment typeCondition subselections =>
          have hSub := findFieldsWithResponseName_le_size responseName subselections
          have hRest := findFieldsWithResponseName_le_size responseName rest
          simp [findFieldsWithResponseName, selectionsSize, selectionSize, selectionsSize_append]
          omega
termination_by selections => selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    simp [selectionsSize, selectionSize]
    try omega

theorem findValidFieldsWithResponseName_le_size
    (schema : GraphQLSchema) (responseName objectType : Name) :
    (selections : List (Selection Scalar)) ->
    selectionsSize (findValidFieldsWithResponseName schema responseName objectType selections) <=
      selectionsSize selections
  | [] => by
      simp [findValidFieldsWithResponseName, selectionsSize]
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          have hRest := findValidFieldsWithResponseName_le_size schema responseName objectType rest
          by_cases h : fieldName = responseName <;>
            simp [findValidFieldsWithResponseName, responseName?, selectionsSize, selectionSize, h] <;>
            omega
      | singleAliasedField alias fieldName args =>
          have hRest := findValidFieldsWithResponseName_le_size schema responseName objectType rest
          by_cases h : alias = responseName <;>
            simp [findValidFieldsWithResponseName, responseName?, selectionsSize, selectionSize, h] <;>
            omega
      | nestedField fieldName args subselections =>
          have hRest := findValidFieldsWithResponseName_le_size schema responseName objectType rest
          by_cases h : fieldName = responseName <;>
            simp [findValidFieldsWithResponseName, responseName?, selectionsSize, selectionSize, h] <;>
            omega
      | nestedAliasedField alias fieldName args subselections =>
          have hRest := findValidFieldsWithResponseName_le_size schema responseName objectType rest
          by_cases h : alias = responseName <;>
            simp [findValidFieldsWithResponseName, responseName?, selectionsSize, selectionSize, h] <;>
            omega
      | inlineFragment typeCondition subselections =>
          cases hApply : doesFragmentTypeApply schema objectType typeCondition
          · have hRest := findValidFieldsWithResponseName_le_size schema responseName objectType rest
            simp [findValidFieldsWithResponseName, hApply, selectionsSize, selectionSize]
            omega
          · have hSub := findValidFieldsWithResponseName_le_size schema responseName objectType subselections
            have hRest := findValidFieldsWithResponseName_le_size schema responseName objectType rest
            simp [findValidFieldsWithResponseName, hApply, selectionsSize, selectionSize,
              selectionsSize_append]
            omega
termination_by selections => selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    simp [selectionsSize, selectionSize]
    try omega

theorem mergeSelectionSets_le_size
    (selections : List (Selection Scalar)) :
    selectionsSize (mergeSelectionSets selections) <= selectionsSize selections := by
  induction selections with
  | nil =>
      simp [mergeSelectionSets, selectionsSize]
  | cons selection rest ih =>
      change selectionsSize (selection.subselections ++ mergeSelectionSets rest) <=
        selectionsSize (selection :: rest)
      cases selection <;>
        simp [subselections, selectionsSize, selectionSize, selectionsSize_append] <;>
        omega

theorem mergeSelectionSets_bound_append_lt_nestedField
    (fieldName : Name) (args : List (Name × Value Scalar))
    (selections similar rest : List (Selection Scalar))
    (hSimilar : selectionsSize similar <= selectionsSize rest) :
    selectionsSize (selections ++ mergeSelectionSets similar) <
      selectionsSize (nestedField fieldName args selections :: rest) := by
  rw [selectionsSize_append]
  apply Nat.lt_of_le_of_lt
  · apply Nat.add_le_add_left
    exact Nat.le_trans (mergeSelectionSets_le_size similar) hSimilar
  · simp [selectionsSize, selectionSize]
    try omega

theorem mergeSelectionSets_bound_append_lt_nestedAliasedField
    (alias fieldName : Name) (args : List (Name × Value Scalar))
    (selections similar rest : List (Selection Scalar))
    (hSimilar : selectionsSize similar <= selectionsSize rest) :
    selectionsSize (selections ++ mergeSelectionSets similar) <
      selectionsSize (nestedAliasedField alias fieldName args selections :: rest) := by
  rw [selectionsSize_append]
  apply Nat.lt_of_le_of_lt
  · apply Nat.add_le_add_left
    exact Nat.le_trans (mergeSelectionSets_le_size similar) hSimilar
  · simp [selectionsSize, selectionSize]
    try omega

theorem findPairsWithResponseName_le_size
    (responseName : Name) :
    (scopedSelections : List (Name × Selection Scalar)) ->
    selectionsSizeAux (findPairsWithResponseName responseName scopedSelections) <=
      selectionsSizeAux scopedSelections
  | [] => by
      simp [findPairsWithResponseName, selectionsSizeAux]
  | (ty, selection) :: rest => by
      cases selection with
      | singleField fieldName args =>
          have hRest := findPairsWithResponseName_le_size responseName rest
          have hRest' :
              selectionsSize (List.map Prod.snd (findPairsWithResponseName responseName rest)) <=
                selectionsSize (List.map Prod.snd rest) := by
            simpa [selectionsSizeAux] using hRest
          by_cases h : fieldName = responseName <;>
            simp [findPairsWithResponseName, responseName?, selectionsSizeAux, selectionsSize,
              selectionSize, h] <;>
            omega
      | singleAliasedField alias fieldName args =>
          have hRest := findPairsWithResponseName_le_size responseName rest
          have hRest' :
              selectionsSize (List.map Prod.snd (findPairsWithResponseName responseName rest)) <=
                selectionsSize (List.map Prod.snd rest) := by
            simpa [selectionsSizeAux] using hRest
          by_cases h : alias = responseName <;>
            simp [findPairsWithResponseName, responseName?, selectionsSizeAux, selectionsSize,
              selectionSize, h] <;>
            omega
      | nestedField fieldName args subselections =>
          have hRest := findPairsWithResponseName_le_size responseName rest
          have hRest' :
              selectionsSize (List.map Prod.snd (findPairsWithResponseName responseName rest)) <=
                selectionsSize (List.map Prod.snd rest) := by
            simpa [selectionsSizeAux] using hRest
          by_cases h : fieldName = responseName <;>
            simp [findPairsWithResponseName, responseName?, selectionsSizeAux, selectionsSize,
              selectionSize, h] <;>
            omega
      | nestedAliasedField alias fieldName args subselections =>
          have hRest := findPairsWithResponseName_le_size responseName rest
          have hRest' :
              selectionsSize (List.map Prod.snd (findPairsWithResponseName responseName rest)) <=
                selectionsSize (List.map Prod.snd rest) := by
            simpa [selectionsSizeAux] using hRest
          by_cases h : alias = responseName <;>
            simp [findPairsWithResponseName, responseName?, selectionsSizeAux, selectionsSize,
              selectionSize, h] <;>
            omega
      | inlineFragment typeCondition subselections =>
          have hSub :=
            findPairsWithResponseName_le_size responseName
              (subselections.map fun selection => (typeCondition, selection))
          have hRest := findPairsWithResponseName_le_size responseName rest
          have hSub' :
              selectionsSize
                  (List.map Prod.snd
                    (findPairsWithResponseName responseName
                      (subselections.map fun selection => (typeCondition, selection)))) <=
                selectionsSize subselections := by
            simpa [selectionsSizeAux, selectionsSizeAux_scoped_map, Function.comp_def] using hSub
          have hRest' :
              selectionsSize (List.map Prod.snd (findPairsWithResponseName responseName rest)) <=
                selectionsSize (List.map Prod.snd rest) := by
            simpa [selectionsSizeAux] using hRest
          simp [findPairsWithResponseName, selectionsSizeAux, selectionsSize,
            selectionSize, List.map_append, selectionsSize_append]
          omega
termination_by scopedSelections => selectionsSizeAux scopedSelections
decreasing_by
  all_goals
    simp_wf
    simp [selectionsSizeAux, selectionsSize, selectionSize, Function.comp_def]
    try omega

theorem findValidPairsWithResponseName_le_size
    (schema : GraphQLSchema) (typeScope responseName : Name) :
    (scopedSelections : List (Name × Selection Scalar)) ->
    selectionsSizeAux (findValidPairsWithResponseName schema typeScope responseName scopedSelections) <=
      selectionsSizeAux scopedSelections
  | [] => by
      simp [findValidPairsWithResponseName, selectionsSizeAux]
  | (ty, selection) :: rest => by
      cases selection with
      | singleField fieldName args =>
          have hRest := findValidPairsWithResponseName_le_size schema typeScope responseName rest
          have hRest' :
              selectionsSize
                  (List.map Prod.snd
                    (findValidPairsWithResponseName schema typeScope responseName rest)) <=
                selectionsSize (List.map Prod.snd rest) := by
            simpa [selectionsSizeAux] using hRest
          by_cases h : fieldName = responseName <;>
            simp [findValidPairsWithResponseName, responseName?, selectionsSizeAux, selectionsSize,
              selectionSize, h] <;>
            omega
      | singleAliasedField alias fieldName args =>
          have hRest := findValidPairsWithResponseName_le_size schema typeScope responseName rest
          have hRest' :
              selectionsSize
                  (List.map Prod.snd
                    (findValidPairsWithResponseName schema typeScope responseName rest)) <=
                selectionsSize (List.map Prod.snd rest) := by
            simpa [selectionsSizeAux] using hRest
          by_cases h : alias = responseName <;>
            simp [findValidPairsWithResponseName, responseName?, selectionsSizeAux, selectionsSize,
              selectionSize, h] <;>
            omega
      | nestedField fieldName args subselections =>
          have hRest := findValidPairsWithResponseName_le_size schema typeScope responseName rest
          have hRest' :
              selectionsSize
                  (List.map Prod.snd
                    (findValidPairsWithResponseName schema typeScope responseName rest)) <=
                selectionsSize (List.map Prod.snd rest) := by
            simpa [selectionsSizeAux] using hRest
          by_cases h : fieldName = responseName <;>
            simp [findValidPairsWithResponseName, responseName?, selectionsSizeAux, selectionsSize,
              selectionSize, h] <;>
            omega
      | nestedAliasedField alias fieldName args subselections =>
          have hRest := findValidPairsWithResponseName_le_size schema typeScope responseName rest
          have hRest' :
              selectionsSize
                  (List.map Prod.snd
                    (findValidPairsWithResponseName schema typeScope responseName rest)) <=
                selectionsSize (List.map Prod.snd rest) := by
            simpa [selectionsSizeAux] using hRest
          by_cases h : alias = responseName <;>
            simp [findValidPairsWithResponseName, responseName?, selectionsSizeAux, selectionsSize,
              selectionSize, h] <;>
            omega
      | inlineFragment typeCondition subselections =>
          cases hApply : doesFragmentTypeApply schema typeScope typeCondition
          · have hRest := findValidPairsWithResponseName_le_size schema typeScope responseName rest
            have hRest' :
                selectionsSize
                    (List.map Prod.snd
                      (findValidPairsWithResponseName schema typeScope responseName rest)) <=
                  selectionsSize (List.map Prod.snd rest) := by
              simpa [selectionsSizeAux] using hRest
            simp [findValidPairsWithResponseName, hApply, selectionsSizeAux, selectionsSize,
              selectionSize]
            omega
          · have hSub :=
              findValidPairsWithResponseName_le_size schema typeCondition responseName
                (subselections.map fun selection => (typeCondition, selection))
            have hRest := findValidPairsWithResponseName_le_size schema typeScope responseName rest
            have hSub' :
                selectionsSize
                    (List.map Prod.snd
                      (findValidPairsWithResponseName schema typeCondition responseName
                        (subselections.map fun selection => (typeCondition, selection)))) <=
                  selectionsSize subselections := by
              simpa [selectionsSizeAux, selectionsSizeAux_scoped_map, Function.comp_def] using hSub
            have hRest' :
                selectionsSize
                    (List.map Prod.snd
                      (findValidPairsWithResponseName schema typeScope responseName rest)) <=
                  selectionsSize (List.map Prod.snd rest) := by
              simpa [selectionsSizeAux] using hRest
            simp [findValidPairsWithResponseName, hApply, selectionsSizeAux, selectionsSize,
              selectionSize, List.map_append, selectionsSize_append]
            omega
termination_by scopedSelections => selectionsSizeAux scopedSelections
decreasing_by
  all_goals
    simp_wf
    simp [selectionsSizeAux, selectionsSize, selectionSize, Function.comp_def]
    try omega

theorem mergePairsSelectionSets_le_size
    (schema : GraphQLSchema) (scopedSelections : List (Name × Selection Scalar)) :
    selectionsSizeAux (mergePairsSelectionSets schema scopedSelections) <=
      selectionsSizeAux scopedSelections := by
  induction scopedSelections with
  | nil =>
      simp [mergePairsSelectionSets, selectionsSizeAux]
  | cons scopedSelection rest ih =>
      rcases scopedSelection with ⟨ty, selection⟩
      have ih' :
          selectionsSize (List.map Prod.snd (mergePairsSelectionSets schema rest)) <=
            selectionsSize (List.map Prod.snd rest) := by
        simpa [selectionsSizeAux] using ih
      cases selection with
      | singleField fieldName args =>
          simp [mergePairsSelectionSets, selectionsSizeAux, selectionsSize, selectionSize] at *
          omega
      | singleAliasedField alias fieldName args =>
          simp [mergePairsSelectionSets, selectionsSizeAux, selectionsSize, selectionSize] at *
          omega
      | nestedField fieldName args subselections =>
          cases hLookup : schema.lookupFieldInType ty fieldName
          · simp [mergePairsSelectionSets, hLookup, selectionsSizeAux, selectionsSize,
              selectionSize] at *
            omega
          · simp [mergePairsSelectionSets, hLookup, selectionsSizeAux, selectionsSize,
              selectionSize, List.map_append, selectionsSize_append, Function.comp_def]
            omega
      | nestedAliasedField alias fieldName args subselections =>
          cases hLookup : schema.lookupFieldInType ty fieldName
          · simp [mergePairsSelectionSets, hLookup, selectionsSizeAux, selectionsSize,
              selectionSize] at *
            omega
          · simp [mergePairsSelectionSets, hLookup, selectionsSizeAux, selectionsSize,
              selectionSize, List.map_append, selectionsSize_append, Function.comp_def]
            omega
      | inlineFragment typeCondition subselections =>
          simp [mergePairsSelectionSets, selectionsSizeAux, selectionsSize, selectionSize,
            List.map_append, selectionsSize_append, Function.comp_def]
          omega

theorem filterPairsWithResponseName_lt_cons
    (responseName : Name) (scopedSelection : Name × Selection Scalar)
    (rest : List (Name × Selection Scalar)) :
    selectionsSizeAux (filterPairsWithResponseName responseName rest) <
      selectionsSizeAux (scopedSelection :: rest) := by
  apply Nat.lt_of_le_of_lt
  · exact filterPairsWithResponseName_le_size (Scalar := Scalar) responseName rest
  · rcases scopedSelection with ⟨ty, selection⟩
    simp [selectionsSizeAux, selectionsSize]
    exact Nat.lt_add_of_pos_left (selectionSize_pos selection)

theorem selectionsSizeAux_scoped_append_lt_inline
    (typeScope typeCondition : Name) (selections : List (Selection Scalar))
    (rest : List (Name × Selection Scalar)) :
    selectionsSizeAux (selections.map (fun selection => (typeCondition, selection)) ++ rest) <
      selectionsSizeAux ((typeScope, inlineFragment typeCondition selections) :: rest) := by
  simp [selectionsSizeAux,
    selectionsSize, selectionSize, List.map_append, selectionsSize_append, Function.comp_def]
  try omega

theorem mergePairsSelectionSets_bound_append_lt_nestedField
    (schema : GraphQLSchema) (fieldTypeName typeScope fieldName : Name)
    (args : List (Name × Value Scalar)) (selections : List (Selection Scalar))
    (similar rest : List (Name × Selection Scalar))
    (hSimilar : selectionsSizeAux similar <= selectionsSizeAux rest) :
    selectionsSizeAux
        (selections.map (fun selection => (fieldTypeName, selection)) ++
          mergePairsSelectionSets schema similar) <
      selectionsSizeAux ((typeScope, nestedField fieldName args selections) :: rest) := by
  rw [selectionsSizeAux_append, selectionsSizeAux_scoped_map]
  apply Nat.lt_of_le_of_lt
  · apply Nat.add_le_add_left
    exact Nat.le_trans (mergePairsSelectionSets_le_size schema similar) hSimilar
  · simp [selectionsSizeAux, selectionsSize, selectionSize]
    try omega

theorem mergePairsSelectionSets_bound_append_lt_nestedAliasedField
    (schema : GraphQLSchema) (fieldTypeName typeScope alias fieldName : Name)
    (args : List (Name × Value Scalar)) (selections : List (Selection Scalar))
    (similar rest : List (Name × Selection Scalar))
    (hSimilar : selectionsSizeAux similar <= selectionsSizeAux rest) :
    selectionsSizeAux
        (selections.map (fun selection => (fieldTypeName, selection)) ++
          mergePairsSelectionSets schema similar) <
      selectionsSizeAux ((typeScope, nestedAliasedField alias fieldName args selections) :: rest) := by
  rw [selectionsSizeAux_append, selectionsSizeAux_scoped_map]
  apply Nat.lt_of_le_of_lt
  · apply Nat.add_le_add_left
    exact Nat.le_trans (mergePairsSelectionSets_le_size schema similar) hSimilar
  · simp [selectionsSizeAux, selectionsSize, selectionSize]
    try omega

end Selection

namespace Query

def size (query : Query Scalar) : Nat :=
  Selection.selectionsSize query.selectionSet

end Query

end GraphCoQL
