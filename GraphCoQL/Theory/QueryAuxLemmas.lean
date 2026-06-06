import GraphCoQL.QueryAux
import GraphCoQL.Theory.SchemaLemmas

namespace GraphCoQL
namespace Theory
namespace QueryAuxLemmas

theorem object_applies_to_itself (schema : WfGraphQLSchema) (ty : Name) :
    schema.schema.isObjectType ty = true ->
      Selection.doesFragmentTypeApply schema.schema ty ty = true := by
  intro hobj
  rw [SchemaLemmas.is_object_type_wfP schema ty] at hobj
  rcases hobj with ⟨interfaces, fields, hlookup⟩
  simp [Selection.doesFragmentTypeApply, hlookup]

theorem object_diff_name_N_applies (schema : WfGraphQLSchema) (ty ty' : Name) :
    schema.schema.isObjectType ty' = true ->
      ty' != ty ->
        Selection.doesFragmentTypeApply schema.schema ty ty' = false := by
  intro hobj hne
  rw [SchemaLemmas.is_object_type_wfP schema ty'] at hobj
  rcases hobj with ⟨interfaces, fields, hlookupFrag⟩
  unfold Selection.doesFragmentTypeApply
  cases hlookupObj : schema.schema.lookupType ty with
  | none =>
      simp
  | some tdef =>
      cases tdef with
      | object name objectInterfaces objectFields =>
          have hname := SchemaLemmas.lookup_type_name_wf
            schema.schema ty (.object name objectInterfaces objectFields) hlookupObj
          have hname' : ty = name := by simpa [TypeDefinition.name] using hname
          subst name
          have hne' : ty ≠ ty' := by
            intro heq
            subst ty
            simp at hne
          simp [hlookupFrag, hne']
      | scalar name =>
          simp
      | interface name fields =>
          simp
      | union name members =>
          simp
      | enum name members =>
          simp

theorem selections_size_sumn (selections : List (Selection Scalar)) :
    Selection.selectionsSize selections =
      List.listSize Selection.selectionSize selections := by
  induction selections with
  | nil =>
      simp [Selection.selectionsSize, List.listSize]
  | cons selection rest ih =>
      simp [Selection.selectionsSize, List.listSize, ih]

theorem selections_size_cat (left right : List (Selection Scalar)) :
    Selection.selectionsSize (left ++ right) =
      Selection.selectionsSize left + Selection.selectionsSize right := by
  induction left with
  | nil =>
      simp [Selection.selectionsSize]
  | cons selection rest ih =>
      simp [Selection.selectionsSize, ih, Nat.add_assoc]

theorem selections_size_0_nil (selections : List (Selection Scalar)) :
    Selection.selectionsSize selections = 0 -> selections = [] := by
  cases selections with
  | nil =>
      intro _
      rfl
  | cons selection rest =>
      intro h
      cases selection <;> simp [Selection.selectionsSize, Selection.selectionSize] at h

theorem selections_size_aux_0_nil (scopedSelections : List (Name × Selection Scalar)) :
    Selection.selectionsSizeAux scopedSelections = 0 -> scopedSelections = [] := by
  intro h
  unfold Selection.selectionsSizeAux at h
  have hmap : scopedSelections.map Prod.snd = [] :=
    selections_size_0_nil (scopedSelections.map Prod.snd) h
  cases scopedSelections with
  | nil =>
      rfl
  | cons head tail =>
      simp at hmap

theorem selections_size_aux_cat
    (left right : List (Name × Selection Scalar)) :
    Selection.selectionsSizeAux (left ++ right) =
      Selection.selectionsSizeAux left + Selection.selectionsSizeAux right := by
  unfold Selection.selectionsSizeAux
  simp [List.map_append, selections_size_cat]

theorem selections_size_aux_tr
    (selections : List (Selection Scalar)) (typeScope : Name) (n : Nat) :
  Selection.selectionsSize selections <= n ->
      Selection.selectionsSizeAux (selections.map fun selection => (typeScope, selection)) <= n := by
  intro hle
  simpa [Selection.selectionsSizeAux, Function.comp_def] using hle

theorem found_queries_leq_size
    (schema : WfGraphQLSchema) (responseName objectType : Name)
    (selections : List (Selection Scalar)) :
    Selection.selectionsSize
        (Selection.findValidFieldsWithResponseName schema.schema responseName objectType selections)
      <= Selection.selectionsSize selections := by
  sorry

theorem found_valid_pairs_leq_size
    (schema : WfGraphQLSchema) (typeScope responseName : Name)
    (scopedSelections : List (Name × Selection Scalar)) :
    Selection.selectionsSizeAux
        (Selection.findValidPairsWithResponseName schema.schema typeScope responseName scopedSelections)
      <= Selection.selectionsSizeAux scopedSelections := by
  sorry

theorem find_valid_fields_with_response_name_cat
    (schema : WfGraphQLSchema) (responseName typeScope : Name)
    (left right : List (Selection Scalar)) :
    Selection.findValidFieldsWithResponseName schema.schema responseName typeScope (left ++ right) =
      Selection.findValidFieldsWithResponseName schema.schema responseName typeScope left
        ++ Selection.findValidFieldsWithResponseName schema.schema responseName typeScope right := by
  sorry

theorem found_fields_leq_size
    (responseName : Name) (selections : List (Selection Scalar)) :
    Selection.selectionsSize (Selection.findFieldsWithResponseName responseName selections)
      <= Selection.selectionsSize selections := by
  sorry

theorem found_pairs_with_response_name_leq
    (responseName : Name) (scopedSelections : List (Name × Selection Scalar)) :
    Selection.selectionsSizeAux (Selection.findPairsWithResponseName responseName scopedSelections)
      <= Selection.selectionsSizeAux scopedSelections := by
  sorry

theorem find_map_inline_nil_func
    (schema : WfGraphQLSchema)
    (f : Name -> List (Selection Scalar) -> List (Selection Scalar))
    (responseName objectType : Name) (possibleTypes : List Name) (selections : List (Selection Scalar)) :
    List.uniqueBy id possibleTypes = true ->
      possibleTypes.all schema.schema.isObjectType = true ->
        objectType ∉ possibleTypes ->
          Selection.findValidFieldsWithResponseName schema.schema responseName objectType
              (possibleTypes.map fun ty => Selection.inlineFragment ty (f ty selections)) = [] := by
  sorry

theorem find_map_inline_nil
    (schema : WfGraphQLSchema) (responseName objectType : Name)
    (possibleTypes : List Name) (selections : List (Selection Scalar)) :
    List.uniqueBy id possibleTypes = true ->
      possibleTypes.all schema.schema.isObjectType = true ->
        objectType ∉ possibleTypes ->
          Selection.findValidFieldsWithResponseName schema.schema responseName objectType
              (possibleTypes.map fun ty => Selection.inlineFragment ty selections) = [] := by
  exact find_map_inline_nil_func schema (fun _ selections => selections) responseName objectType
    possibleTypes selections

theorem find_filter_swap
    (schema : WfGraphQLSchema) (responseName filteredName typeScope : Name)
    (selections : List (Selection Scalar)) :
    responseName != filteredName ->
      Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
          (Selection.filterFieldsWithResponseName filteredName selections) =
        Selection.findValidFieldsWithResponseName schema.schema responseName typeScope selections := by
  sorry

theorem find_queries_filter_nil
    (schema : WfGraphQLSchema) (responseName typeScope : Name)
    (selections : List (Selection Scalar)) :
    Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
        (Selection.filterFieldsWithResponseName responseName selections) = [] := by
  sorry

theorem find_fields_filter_nil
    (responseName : Name) (selections : List (Selection Scalar)) :
    Selection.findFieldsWithResponseName responseName
        (Selection.filterFieldsWithResponseName responseName selections) = [] := by
  sorry

theorem find_queries_subseq_find_fields
    (schema : WfGraphQLSchema) (typeScope responseName : Name)
    (selections : List (Selection Scalar)) :
    ∀ selection,
      selection ∈ Selection.findValidFieldsWithResponseName schema.schema responseName typeScope selections ->
        selection ∈ Selection.findFieldsWithResponseName responseName selections := by
  sorry

theorem find_queries_nil_if_find_fields_nil
    (schema : WfGraphQLSchema) (typeScope responseName : Name)
    (selections : List (Selection Scalar)) :
    Selection.findFieldsWithResponseName responseName selections = [] ->
      Selection.findValidFieldsWithResponseName schema.schema responseName typeScope selections = [] := by
  sorry

theorem find_pairs_spec
    (responseName : Name) (scopedSelections : List (Name × Selection Scalar)) :
    (Selection.findPairsWithResponseName responseName scopedSelections).map Prod.snd =
      Selection.findFieldsWithResponseName responseName (scopedSelections.map Prod.snd) := by
  sorry

theorem find_fragment_inlined_nil_func
    (typeCondition : Name) (possibleTypes : List Name)
    (f : Name -> List (Selection Scalar) -> List (Selection Scalar))
    (selections : List (Selection Scalar)) :
    typeCondition ∉ possibleTypes ->
      Selection.findFragmentWithTypeCondition typeCondition
          (possibleTypes.map fun ty => Selection.inlineFragment ty (f ty selections)) = [] := by
  intro hnot
  induction possibleTypes with
  | nil =>
      simp [Selection.findFragmentWithTypeCondition]
  | cons ty rest ih =>
      simp at hnot
      rcases hnot with ⟨hneq, hnotRest⟩
      have hneq' : ty ≠ typeCondition := by
        intro h
        exact hneq h.symm
      simp [Selection.findFragmentWithTypeCondition, hneq', ih hnotRest]

theorem find_fragment_not_applies_is_nil
    (schema : WfGraphQLSchema) (responseName typeScope : Name)
    (selections : List (Selection Scalar)) :
    selections.all Selection.isInlineFragment = true ->
      selections.all
          (fun selection =>
            match selection with
            | Selection.inlineFragment typeCondition _ =>
                !Selection.doesFragmentTypeApply schema.schema typeScope typeCondition
            | _ => true) = true ->
        Selection.findValidFieldsWithResponseName schema.schema responseName typeScope selections = [] := by
  sorry

theorem filter_pairs_spec
    (responseName : Name) (scopedSelections : List (Name × Selection Scalar)) :
    (Selection.filterPairsWithResponseName responseName scopedSelections).map Prod.snd =
      Selection.filterFieldsWithResponseName responseName (scopedSelections.map Prod.snd) := by
  induction scopedSelections with
  | nil =>
      simp [Selection.filterPairsWithResponseName, Selection.filterFieldsWithResponseName,
        Selection.filterFieldsWithResponseNameAux]
  | cons scopedSelection rest ih =>
      rcases scopedSelection with ⟨ty, selection⟩
      cases selection with
      | singleField fieldName args =>
          by_cases h : fieldName = responseName <;>
            simp [Selection.filterPairsWithResponseName, Selection.filterFieldsWithResponseName,
              Selection.filterFieldsWithResponseNameAux, Selection.responseName?, h, ih]
      | singleAliasedField alias fieldName args =>
          by_cases h : alias = responseName <;>
            simp [Selection.filterPairsWithResponseName, Selection.filterFieldsWithResponseName,
              Selection.filterFieldsWithResponseNameAux, Selection.responseName?, h, ih]
      | nestedField fieldName args selections =>
          by_cases h : fieldName = responseName <;>
            simp [Selection.filterPairsWithResponseName, Selection.filterFieldsWithResponseName,
              Selection.filterFieldsWithResponseNameAux, Selection.responseName?, h, ih]
      | nestedAliasedField alias fieldName args selections =>
          by_cases h : alias = responseName <;>
            simp [Selection.filterPairsWithResponseName, Selection.filterFieldsWithResponseName,
              Selection.filterFieldsWithResponseNameAux, Selection.responseName?, h, ih]
      | inlineFragment typeCondition selections =>
          simp [Selection.filterPairsWithResponseName, Selection.filterFieldsWithResponseName,
            Selection.filterFieldsWithResponseNameAux, ih]

theorem filter_fields_with_response_name_leq_size
    (responseName : Name) (selections : List (Selection Scalar)) :
    Selection.selectionsSize (Selection.filterFieldsWithResponseName responseName selections)
      <= Selection.selectionsSize selections := by
  sorry

theorem filter_pairs_with_response_name_leq
    (responseName : Name) (scopedSelections : List (Name × Selection Scalar)) :
    Selection.selectionsSizeAux (Selection.filterPairsWithResponseName responseName scopedSelections)
      <= Selection.selectionsSizeAux scopedSelections := by
  sorry

theorem filter_fields_with_response_name_cat
    (responseName : Name) (left right : List (Selection Scalar)) :
    Selection.filterFieldsWithResponseName responseName (left ++ right) =
      Selection.filterFieldsWithResponseName responseName left
        ++ Selection.filterFieldsWithResponseName responseName right := by
  induction left with
  | nil =>
      simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux]
  | cons selection rest ih =>
      have ihAux :
          Selection.filterFieldsWithResponseNameAux responseName (rest ++ right) =
            Selection.filterFieldsWithResponseNameAux responseName rest ++
              Selection.filterFieldsWithResponseNameAux responseName right := by
        simpa [Selection.filterFieldsWithResponseName] using ih
      cases selection <;> simp [Selection.filterFieldsWithResponseName,
        Selection.filterFieldsWithResponseNameAux, Selection.responseName?, ihAux] <;>
        try (split <;> simp)

theorem filter_swap
    (responseName1 responseName2 : Name) (selections : List (Selection Scalar)) :
    Selection.filterFieldsWithResponseName responseName1
        (Selection.filterFieldsWithResponseName responseName2 selections) =
      Selection.filterFieldsWithResponseName responseName2
        (Selection.filterFieldsWithResponseName responseName1 selections) := by
  sorry

theorem filter_filter_absorb
    (responseName : Name) (selections : List (Selection Scalar)) :
    Selection.filterFieldsWithResponseName responseName
        (Selection.filterFieldsWithResponseName responseName selections) =
      Selection.filterFieldsWithResponseName responseName selections := by
  sorry

theorem filter_map_inline_func
    (f : Name -> List (Selection Scalar) -> List (Selection Scalar))
    (responseName : Name) (selections : List (Selection Scalar)) (possibleTypes : List Name) :
    Selection.filterFieldsWithResponseName responseName
        (possibleTypes.map fun ty => Selection.inlineFragment ty (f ty selections)) =
      possibleTypes.map fun ty =>
        Selection.inlineFragment ty
          (Selection.filterFieldsWithResponseName responseName (f ty selections)) := by
  induction possibleTypes with
  | nil =>
      change Selection.filterFieldsWithResponseNameAux responseName [] = []
      simp [Selection.filterFieldsWithResponseNameAux]
  | cons ty rest ih =>
      have ihLoop :
          Selection.filterFieldsWithResponseNameAux responseName
              (rest.map fun ty => Selection.inlineFragment ty (f ty selections)) =
            rest.map fun ty =>
              Selection.inlineFragment ty
                (Selection.filterFieldsWithResponseNameAux responseName (f ty selections)) := by
        simpa [Selection.filterFieldsWithResponseName] using ih
      change Selection.filterFieldsWithResponseNameAux responseName
          (Selection.inlineFragment ty (f ty selections) ::
            rest.map fun ty => Selection.inlineFragment ty (f ty selections)) =
        Selection.inlineFragment ty (Selection.filterFieldsWithResponseNameAux responseName (f ty selections)) ::
          rest.map fun ty =>
            Selection.inlineFragment ty
              (Selection.filterFieldsWithResponseNameAux responseName (f ty selections))
      simp [Selection.filterFieldsWithResponseNameAux, ihLoop]

theorem filter_map_inline
    (responseName : Name) (selections : List (Selection Scalar)) (possibleTypes : List Name) :
    Selection.filterFieldsWithResponseName responseName
        (possibleTypes.map fun ty => Selection.inlineFragment ty selections) =
      possibleTypes.map fun ty =>
        Selection.inlineFragment ty
          (Selection.filterFieldsWithResponseName responseName selections) := by
  exact filter_map_inline_func (fun _ selections => selections) responseName selections possibleTypes

theorem filter_find_fields_nil_is_nil
    (responseName : Name) (selections : List (Selection Scalar)) :
    selections.all Selection.isField = true ->
      Selection.findFieldsWithResponseName responseName selections = [] ->
        Selection.filterFieldsWithResponseName responseName selections = selections := by
  sorry

theorem filter_preserves_inlines
    (responseName : Name) (selections : List (Selection Scalar)) :
    selections.all Selection.isInlineFragment = true ->
      (Selection.filterFieldsWithResponseName responseName selections).all Selection.isInlineFragment = true := by
  induction selections with
  | nil =>
      intro _
      simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux]
  | cons selection rest ih =>
      intro hall
      cases selection with
      | singleField name args =>
          simp [Selection.isInlineFragment] at hall
      | singleAliasedField alias name args =>
          simp [Selection.isInlineFragment] at hall
      | nestedField name args subselections =>
          simp [Selection.isInlineFragment] at hall
      | nestedAliasedField alias name args subselections =>
          simp [Selection.isInlineFragment] at hall
      | inlineFragment typeCondition subselections =>
          simp [Selection.isInlineFragment] at hall
          have hrest : rest.all Selection.isInlineFragment = true := by
            simpa [List.all_eq_true] using hall
          have hfiltered := ih hrest
          simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
            Selection.isInlineFragment, List.all_eq_true] using hfiltered

theorem filter_preserves_fragment_not_applies
    (schema : WfGraphQLSchema) (typeScope responseName : Name)
    (selections : List (Selection Scalar)) :
    selections.all
        (fun selection =>
          match selection with
          | Selection.inlineFragment typeCondition _ =>
              !Selection.doesFragmentTypeApply schema.schema typeScope typeCondition
          | _ => true) = true ->
      (Selection.filterFieldsWithResponseName responseName selections).all
        (fun selection =>
          match selection with
          | Selection.inlineFragment typeCondition _ =>
              !Selection.doesFragmentTypeApply schema.schema typeScope typeCondition
          | _ => true) = true := by
  let p : Selection Scalar -> Bool := fun selection =>
    match selection with
    | Selection.inlineFragment typeCondition _ =>
        !Selection.doesFragmentTypeApply schema.schema typeScope typeCondition
    | _ => true
  change selections.all p = true ->
    (Selection.filterFieldsWithResponseName responseName selections).all p = true
  induction selections with
  | nil =>
      intro _
      simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux]
  | cons selection rest ih =>
      intro hall
      have hallMem : ∀ selection', selection' ∈ selection :: rest -> p selection' = true := by
        simpa [List.all_eq_true] using hall
      have hrest : rest.all p = true := by
        rw [List.all_eq_true]
        intro selection' hmem
        exact hallMem selection' (List.mem_cons_of_mem selection hmem)
      have hfiltered := ih hrest
      have hfilteredAux :
          (Selection.filterFieldsWithResponseNameAux responseName rest).all p = true := by
        simpa [Selection.filterFieldsWithResponseName] using hfiltered
      cases selection with
      | singleField name args =>
          by_cases h : name != responseName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, p, hfilteredAux]
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, p, hfilteredAux]
      | singleAliasedField alias name args =>
          by_cases h : alias != responseName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, p, hfilteredAux]
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, p, hfilteredAux]
      | nestedField name args subselections =>
          by_cases h : name != responseName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, p, hfilteredAux]
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, p, hfilteredAux]
      | nestedAliasedField alias name args subselections =>
          by_cases h : alias != responseName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, p, hfilteredAux]
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, p, hfilteredAux]
      | inlineFragment typeCondition subselections =>
          have hhead : p (Selection.inlineFragment typeCondition subselections) = true :=
            hallMem (Selection.inlineFragment typeCondition subselections) (by simp)
          simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
            p, hhead, List.all_eq_true] using hfiltered

theorem filter_preserves_find_fields_nil
    (responseName1 responseName2 : Name) (selections : List (Selection Scalar)) :
    Selection.findFieldsWithResponseName responseName1 selections = [] ->
      Selection.findFieldsWithResponseName responseName1
        (Selection.filterFieldsWithResponseName responseName2 selections) = [] := by
  sorry

theorem filter_preserves_find_frags_nil
    (responseName typeCondition : Name) (selections : List (Selection Scalar)) :
    Selection.findFragmentWithTypeCondition typeCondition selections = [] ->
      Selection.findFragmentWithTypeCondition typeCondition
        (Selection.filterFieldsWithResponseName responseName selections) = [] := by
  induction selections with
  | nil =>
      intro _
      simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
        Selection.findFragmentWithTypeCondition]
  | cons selection rest ih =>
      intro hfind
      cases selection with
      | singleField name args =>
          simp [Selection.findFragmentWithTypeCondition] at hfind
          have hfilteredAux :
              Selection.findFragmentWithTypeCondition typeCondition
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using ih hfind
          by_cases h : name != responseName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, Selection.findFragmentWithTypeCondition, h, hfilteredAux]
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, hfilteredAux]
      | singleAliasedField alias name args =>
          simp [Selection.findFragmentWithTypeCondition] at hfind
          have hfilteredAux :
              Selection.findFragmentWithTypeCondition typeCondition
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using ih hfind
          by_cases h : alias != responseName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, Selection.findFragmentWithTypeCondition, h, hfilteredAux]
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, hfilteredAux]
      | nestedField name args subselections =>
          simp [Selection.findFragmentWithTypeCondition] at hfind
          have hfilteredAux :
              Selection.findFragmentWithTypeCondition typeCondition
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using ih hfind
          by_cases h : name != responseName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, Selection.findFragmentWithTypeCondition, h, hfilteredAux]
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, hfilteredAux]
      | nestedAliasedField alias name args subselections =>
          simp [Selection.findFragmentWithTypeCondition] at hfind
          have hfilteredAux :
              Selection.findFragmentWithTypeCondition typeCondition
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using ih hfind
          by_cases h : alias != responseName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, Selection.findFragmentWithTypeCondition, h, hfilteredAux]
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, hfilteredAux]
      | inlineFragment condition subselections =>
          by_cases hcond : condition == typeCondition
          · simp [Selection.findFragmentWithTypeCondition, hcond] at hfind
          · simp [Selection.findFragmentWithTypeCondition, hcond] at hfind
            have hfilteredAux :
                Selection.findFragmentWithTypeCondition typeCondition
                    (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
              simpa [Selection.filterFieldsWithResponseName] using ih hfind
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findFragmentWithTypeCondition, hcond, hfilteredAux]

theorem merge_selection_sets_cat
    (left right : List (Selection Scalar)) :
    Selection.mergeSelectionSets (left ++ right) =
      Selection.mergeSelectionSets left ++ Selection.mergeSelectionSets right := by
  simp [Selection.mergeSelectionSets, List.flatMap_append]

theorem merged_selections_leq (selections : List (Selection Scalar)) :
    Selection.selectionsSize (Selection.mergeSelectionSets selections)
      <= Selection.selectionsSize selections := by
  induction selections with
  | nil =>
      simp [Selection.mergeSelectionSets, Selection.selectionsSize]
  | cons selection rest ih =>
      have ihFlat :
          Selection.selectionsSize (List.flatMap Selection.subselections rest)
            <= Selection.selectionsSize rest := by
        simpa [Selection.mergeSelectionSets] using ih
      cases selection <;>
        simp [Selection.mergeSelectionSets, Selection.subselections, Selection.selectionsSize,
          Selection.selectionSize, selections_size_cat, Nat.add_comm, Nat.add_left_comm]
      · exact Nat.le_trans ihFlat (by simp)
      · exact Nat.le_trans ihFlat (by simp)
      · exact Nat.le_trans (Nat.add_le_add_left ihFlat _)
          (by simp [Nat.add_comm])
      · exact Nat.le_trans (Nat.add_le_add_left ihFlat _)
          (by simp [Nat.add_comm])
      · exact Nat.le_trans (Nat.add_le_add_left ihFlat _)
          (by simp [Nat.add_comm])

theorem merge_pair_selections_leq
    (schema : WfGraphQLSchema) (scopedSelections : List (Name × Selection Scalar)) :
    Selection.selectionsSizeAux (Selection.mergePairsSelectionSets schema.schema scopedSelections)
      <= Selection.selectionsSizeAux scopedSelections := by
  sorry

end QueryAuxLemmas
end Theory
end GraphCoQL
