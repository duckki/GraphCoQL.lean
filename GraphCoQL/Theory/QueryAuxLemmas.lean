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
  exact Selection.findValidFieldsWithResponseName_le_size schema.schema responseName objectType selections

theorem found_valid_pairs_leq_size
    (schema : WfGraphQLSchema) (typeScope responseName : Name)
    (scopedSelections : List (Name × Selection Scalar)) :
    Selection.selectionsSizeAux
        (Selection.findValidPairsWithResponseName schema.schema typeScope responseName scopedSelections)
      <= Selection.selectionsSizeAux scopedSelections := by
  exact Selection.findValidPairsWithResponseName_le_size schema.schema typeScope responseName scopedSelections

theorem find_valid_fields_with_response_name_cat
    (schema : WfGraphQLSchema) (responseName typeScope : Name)
    (left right : List (Selection Scalar)) :
    Selection.findValidFieldsWithResponseName schema.schema responseName typeScope (left ++ right) =
      Selection.findValidFieldsWithResponseName schema.schema responseName typeScope left
        ++ Selection.findValidFieldsWithResponseName schema.schema responseName typeScope right := by
  induction left with
  | nil =>
      simp [Selection.findValidFieldsWithResponseName]
  | cons selection rest ih =>
      cases selection with
      | singleField fieldName args =>
          by_cases h : fieldName = responseName <;>
            simp [Selection.findValidFieldsWithResponseName, Selection.responseName?, h, ih]
      | singleAliasedField alias fieldName args =>
          by_cases h : alias = responseName <;>
            simp [Selection.findValidFieldsWithResponseName, Selection.responseName?, h, ih]
      | nestedField fieldName args selections =>
          by_cases h : fieldName = responseName <;>
            simp [Selection.findValidFieldsWithResponseName, Selection.responseName?, h, ih]
      | nestedAliasedField alias fieldName args selections =>
          by_cases h : alias = responseName <;>
            simp [Selection.findValidFieldsWithResponseName, Selection.responseName?, h, ih]
      | inlineFragment typeCondition selections =>
          cases hApply :
            Selection.doesFragmentTypeApply schema.schema typeScope typeCondition <;>
            simp [Selection.findValidFieldsWithResponseName, hApply, ih, List.append_assoc]

theorem found_fields_leq_size
    (responseName : Name) (selections : List (Selection Scalar)) :
    Selection.selectionsSize (Selection.findFieldsWithResponseName responseName selections)
      <= Selection.selectionsSize selections := by
  exact Selection.findFieldsWithResponseName_le_size responseName selections

theorem found_pairs_with_response_name_leq
    (responseName : Name) (scopedSelections : List (Name × Selection Scalar)) :
    Selection.selectionsSizeAux (Selection.findPairsWithResponseName responseName scopedSelections)
      <= Selection.selectionsSizeAux scopedSelections := by
  exact Selection.findPairsWithResponseName_le_size responseName scopedSelections

theorem find_map_inline_nil_func
    (schema : WfGraphQLSchema)
    (f : Name -> List (Selection Scalar) -> List (Selection Scalar))
    (responseName objectType : Name) (possibleTypes : List Name) (selections : List (Selection Scalar)) :
    List.uniqueBy id possibleTypes = true ->
      possibleTypes.all schema.schema.isObjectType = true ->
        objectType ∉ possibleTypes ->
          Selection.findValidFieldsWithResponseName schema.schema responseName objectType
              (possibleTypes.map fun ty => Selection.inlineFragment ty (f ty selections)) = [] := by
  induction possibleTypes with
  | nil =>
      intro _ _ _
      simp [Selection.findValidFieldsWithResponseName]
  | cons ty rest ih =>
      intro huniq hall hnot
      have huniqRest : List.uniqueBy id rest = true := by
        simp [List.uniqueBy] at huniq
        exact huniq.2
      have hallMem :
          ∀ ty', ty' ∈ ty :: rest -> schema.schema.isObjectType ty' = true := by
        simpa [List.all_eq_true] using hall
      have htyObj : schema.schema.isObjectType ty = true :=
        hallMem ty (by simp)
      have hallRest : rest.all schema.schema.isObjectType = true := by
        rw [List.all_eq_true]
        intro ty' hmem
        exact hallMem ty' (List.mem_cons_of_mem ty hmem)
      have hnotRest : objectType ∉ rest := by
        intro hmem
        exact hnot (List.mem_cons_of_mem ty hmem)
      have hneq : ty ≠ objectType := by
        intro heq
        subst ty
        exact hnot (by simp)
      have hneqBool : (ty != objectType) = true := by
        by_cases h : ty = objectType
        · contradiction
        · simp [h]
      have hnotApply :
          Selection.doesFragmentTypeApply schema.schema objectType ty = false :=
        object_diff_name_N_applies schema objectType ty htyObj hneqBool
      have hRest := ih huniqRest hallRest hnotRest
      simp [Selection.findValidFieldsWithResponseName, hnotApply, hRest]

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
    :
    (selections : List (Selection Scalar)) ->
    responseName != filteredName ->
      Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
          (Selection.filterFieldsWithResponseName filteredName selections) =
        Selection.findValidFieldsWithResponseName schema.schema responseName typeScope selections
  | [] => by
      intro _
      simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
        Selection.findValidFieldsWithResponseName]
  | selection :: rest => by
      intro hdiff
      have hdiffNe : responseName ≠ filteredName := by
        intro h
        subst filteredName
        simp at hdiff
      have hdiffNeSymm : filteredName ≠ responseName := by
        intro h
        exact hdiffNe h.symm
      cases selection with
      | singleField fieldName args =>
          have ih := find_filter_swap schema responseName filteredName typeScope rest hdiff
          have ihAux :
              Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
                  (Selection.filterFieldsWithResponseNameAux filteredName rest) =
                Selection.findValidFieldsWithResponseName schema.schema responseName typeScope rest := by
            simpa [Selection.filterFieldsWithResponseName] using ih
          by_cases hfilter : fieldName = filteredName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findValidFieldsWithResponseName, Selection.responseName?, hfilter,
              hdiffNeSymm, ihAux]
          · by_cases hresponse : fieldName = responseName <;>
              simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
                Selection.findValidFieldsWithResponseName, Selection.responseName?, hfilter,
                hresponse, hdiffNe, ihAux]
      | singleAliasedField alias fieldName args =>
          have ih := find_filter_swap schema responseName filteredName typeScope rest hdiff
          have ihAux :
              Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
                  (Selection.filterFieldsWithResponseNameAux filteredName rest) =
                Selection.findValidFieldsWithResponseName schema.schema responseName typeScope rest := by
            simpa [Selection.filterFieldsWithResponseName] using ih
          by_cases hfilter : alias = filteredName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findValidFieldsWithResponseName, Selection.responseName?, hfilter,
              hdiffNeSymm, ihAux]
          · by_cases hresponse : alias = responseName <;>
              simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
                Selection.findValidFieldsWithResponseName, Selection.responseName?, hfilter,
                hresponse, hdiffNe, ihAux]
      | nestedField fieldName args subselections =>
          have ih := find_filter_swap schema responseName filteredName typeScope rest hdiff
          have ihAux :
              Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
                  (Selection.filterFieldsWithResponseNameAux filteredName rest) =
                Selection.findValidFieldsWithResponseName schema.schema responseName typeScope rest := by
            simpa [Selection.filterFieldsWithResponseName] using ih
          by_cases hfilter : fieldName = filteredName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findValidFieldsWithResponseName, Selection.responseName?, hfilter,
              hdiffNeSymm, ihAux]
          · by_cases hresponse : fieldName = responseName <;>
              simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
                Selection.findValidFieldsWithResponseName, Selection.responseName?, hfilter,
                hresponse, hdiffNe, ihAux]
      | nestedAliasedField alias fieldName args subselections =>
          have ih := find_filter_swap schema responseName filteredName typeScope rest hdiff
          have ihAux :
              Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
                  (Selection.filterFieldsWithResponseNameAux filteredName rest) =
                Selection.findValidFieldsWithResponseName schema.schema responseName typeScope rest := by
            simpa [Selection.filterFieldsWithResponseName] using ih
          by_cases hfilter : alias = filteredName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findValidFieldsWithResponseName, Selection.responseName?, hfilter,
              hdiffNeSymm, ihAux]
          · by_cases hresponse : alias = responseName <;>
              simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
                Selection.findValidFieldsWithResponseName, Selection.responseName?, hfilter,
                hresponse, hdiffNe, ihAux]
      | inlineFragment typeCondition subselections =>
          have hSub := find_filter_swap schema responseName filteredName typeScope subselections hdiff
          have hRest := find_filter_swap schema responseName filteredName typeScope rest hdiff
          have hSubAux :
              Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
                  (Selection.filterFieldsWithResponseNameAux filteredName subselections) =
                Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
                  subselections := by
            simpa [Selection.filterFieldsWithResponseName] using hSub
          have hRestAux :
              Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
                  (Selection.filterFieldsWithResponseNameAux filteredName rest) =
                Selection.findValidFieldsWithResponseName schema.schema responseName typeScope rest := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          cases hApply : Selection.doesFragmentTypeApply schema.schema typeScope typeCondition <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findValidFieldsWithResponseName, hApply, hSubAux, hRestAux]
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    simp [Selection.selectionsSize, Selection.selectionSize]
    try omega

theorem find_queries_filter_nil
    (schema : WfGraphQLSchema) (responseName typeScope : Name)
    :
    (selections : List (Selection Scalar)) ->
    Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
        (Selection.filterFieldsWithResponseName responseName selections) = []
  | [] => by
      simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
        Selection.findValidFieldsWithResponseName]
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          have hRest := find_queries_filter_nil schema responseName typeScope rest
          have hRestAux :
              Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h : fieldName = responseName <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findValidFieldsWithResponseName, Selection.responseName?, h, hRestAux]
      | singleAliasedField alias fieldName args =>
          have hRest := find_queries_filter_nil schema responseName typeScope rest
          have hRestAux :
              Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h : alias = responseName <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findValidFieldsWithResponseName, Selection.responseName?, h, hRestAux]
      | nestedField fieldName args subselections =>
          have hRest := find_queries_filter_nil schema responseName typeScope rest
          have hRestAux :
              Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h : fieldName = responseName <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findValidFieldsWithResponseName, Selection.responseName?, h, hRestAux]
      | nestedAliasedField alias fieldName args subselections =>
          have hRest := find_queries_filter_nil schema responseName typeScope rest
          have hRestAux :
              Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h : alias = responseName <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findValidFieldsWithResponseName, Selection.responseName?, h, hRestAux]
      | inlineFragment typeCondition subselections =>
          have hSub := find_queries_filter_nil schema responseName typeScope subselections
          have hRest := find_queries_filter_nil schema responseName typeScope rest
          have hSubAux :
              Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
                  (Selection.filterFieldsWithResponseNameAux responseName subselections) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hSub
          have hRestAux :
              Selection.findValidFieldsWithResponseName schema.schema responseName typeScope
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          cases hApply : Selection.doesFragmentTypeApply schema.schema typeScope typeCondition <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findValidFieldsWithResponseName, hApply, hSubAux, hRestAux]
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    simp [Selection.selectionsSize, Selection.selectionSize]
    try omega

theorem find_fields_filter_nil
    (responseName : Name) :
    (selections : List (Selection Scalar)) ->
    Selection.findFieldsWithResponseName responseName
        (Selection.filterFieldsWithResponseName responseName selections) = []
  | [] => by
      simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
        Selection.findFieldsWithResponseName]
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          have hRest := find_fields_filter_nil responseName rest
          have hRestAux :
              Selection.findFieldsWithResponseName responseName
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h : fieldName = responseName <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findFieldsWithResponseName, Selection.responseName?, h, hRestAux]
      | singleAliasedField alias fieldName args =>
          have hRest := find_fields_filter_nil responseName rest
          have hRestAux :
              Selection.findFieldsWithResponseName responseName
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h : alias = responseName <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findFieldsWithResponseName, Selection.responseName?, h, hRestAux]
      | nestedField fieldName args subselections =>
          have hRest := find_fields_filter_nil responseName rest
          have hRestAux :
              Selection.findFieldsWithResponseName responseName
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h : fieldName = responseName <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findFieldsWithResponseName, Selection.responseName?, h, hRestAux]
      | nestedAliasedField alias fieldName args subselections =>
          have hRest := find_fields_filter_nil responseName rest
          have hRestAux :
              Selection.findFieldsWithResponseName responseName
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h : alias = responseName <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findFieldsWithResponseName, Selection.responseName?, h, hRestAux]
      | inlineFragment typeCondition subselections =>
          have hSub := find_fields_filter_nil responseName subselections
          have hRest := find_fields_filter_nil responseName rest
          have hSubAux :
              Selection.findFieldsWithResponseName responseName
                  (Selection.filterFieldsWithResponseNameAux responseName subselections) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hSub
          have hRestAux :
              Selection.findFieldsWithResponseName responseName
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
            Selection.findFieldsWithResponseName, hSubAux, hRestAux]
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    simp [Selection.selectionsSize, Selection.selectionSize]
    try omega

theorem find_queries_subseq_find_fields
    (schema : WfGraphQLSchema) (typeScope responseName : Name)
    :
    (selections : List (Selection Scalar)) ->
    ∀ selection,
      selection ∈ Selection.findValidFieldsWithResponseName schema.schema responseName typeScope selections ->
        selection ∈ Selection.findFieldsWithResponseName responseName selections
  | [] => by
      intro selection hmem
      simp [Selection.findValidFieldsWithResponseName] at hmem
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          intro selected hmem
          have hRest := find_queries_subseq_find_fields schema typeScope responseName rest
          by_cases h : fieldName = responseName
          · simp [Selection.findValidFieldsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h] at hmem ⊢
            rcases hmem with hmem | hmem
            · exact Or.inl hmem
            · exact Or.inr (hRest selected hmem)
          · simp [Selection.findValidFieldsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h] at hmem ⊢
            exact hRest selected hmem
      | singleAliasedField alias fieldName args =>
          intro selected hmem
          have hRest := find_queries_subseq_find_fields schema typeScope responseName rest
          by_cases h : alias = responseName
          · simp [Selection.findValidFieldsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h] at hmem ⊢
            rcases hmem with hmem | hmem
            · exact Or.inl hmem
            · exact Or.inr (hRest selected hmem)
          · simp [Selection.findValidFieldsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h] at hmem ⊢
            exact hRest selected hmem
      | nestedField fieldName args subselections =>
          intro selected hmem
          have hRest := find_queries_subseq_find_fields schema typeScope responseName rest
          by_cases h : fieldName = responseName
          · simp [Selection.findValidFieldsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h] at hmem ⊢
            rcases hmem with hmem | hmem
            · exact Or.inl hmem
            · exact Or.inr (hRest selected hmem)
          · simp [Selection.findValidFieldsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h] at hmem ⊢
            exact hRest selected hmem
      | nestedAliasedField alias fieldName args subselections =>
          intro selected hmem
          have hRest := find_queries_subseq_find_fields schema typeScope responseName rest
          by_cases h : alias = responseName
          · simp [Selection.findValidFieldsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h] at hmem ⊢
            rcases hmem with hmem | hmem
            · exact Or.inl hmem
            · exact Or.inr (hRest selected hmem)
          · simp [Selection.findValidFieldsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h] at hmem ⊢
            exact hRest selected hmem
      | inlineFragment typeCondition subselections =>
          intro selected hmem
          have hSub :=
            find_queries_subseq_find_fields schema typeScope responseName subselections
          have hRest := find_queries_subseq_find_fields schema typeScope responseName rest
          cases hApply : Selection.doesFragmentTypeApply schema.schema typeScope typeCondition
          · simp [Selection.findValidFieldsWithResponseName, Selection.findFieldsWithResponseName,
              hApply] at hmem ⊢
            exact Or.inr (hRest selected hmem)
          · simp [Selection.findValidFieldsWithResponseName, Selection.findFieldsWithResponseName,
              hApply] at hmem ⊢
            rcases hmem with hmem | hmem
            · exact Or.inl (hSub selected hmem)
            · exact Or.inr (hRest selected hmem)
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    simp [Selection.selectionsSize, Selection.selectionSize]
    try omega

theorem find_queries_nil_if_find_fields_nil
    (schema : WfGraphQLSchema) (typeScope responseName : Name)
    :
    (selections : List (Selection Scalar)) ->
    Selection.findFieldsWithResponseName responseName selections = [] ->
      Selection.findValidFieldsWithResponseName schema.schema responseName typeScope selections = []
  | [] => by
      intro _
      simp [Selection.findValidFieldsWithResponseName]
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          intro hfind
          have hRest : Selection.findFieldsWithResponseName responseName rest = [] := by
            by_cases h : fieldName = responseName
            · simp [Selection.findFieldsWithResponseName, Selection.responseName?, h] at hfind
            · simpa [Selection.findFieldsWithResponseName, Selection.responseName?, h] using hfind
          have ih := find_queries_nil_if_find_fields_nil schema typeScope responseName rest hRest
          by_cases h : fieldName = responseName <;>
            simp [Selection.findValidFieldsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h, ih] at hfind ⊢
      | singleAliasedField alias fieldName args =>
          intro hfind
          have hRest : Selection.findFieldsWithResponseName responseName rest = [] := by
            by_cases h : alias = responseName
            · simp [Selection.findFieldsWithResponseName, Selection.responseName?, h] at hfind
            · simpa [Selection.findFieldsWithResponseName, Selection.responseName?, h] using hfind
          have ih := find_queries_nil_if_find_fields_nil schema typeScope responseName rest hRest
          by_cases h : alias = responseName <;>
            simp [Selection.findValidFieldsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h, ih] at hfind ⊢
      | nestedField fieldName args subselections =>
          intro hfind
          have hRest : Selection.findFieldsWithResponseName responseName rest = [] := by
            by_cases h : fieldName = responseName
            · simp [Selection.findFieldsWithResponseName, Selection.responseName?, h] at hfind
            · simpa [Selection.findFieldsWithResponseName, Selection.responseName?, h] using hfind
          have ih := find_queries_nil_if_find_fields_nil schema typeScope responseName rest hRest
          by_cases h : fieldName = responseName <;>
            simp [Selection.findValidFieldsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h, ih] at hfind ⊢
      | nestedAliasedField alias fieldName args subselections =>
          intro hfind
          have hRest : Selection.findFieldsWithResponseName responseName rest = [] := by
            by_cases h : alias = responseName
            · simp [Selection.findFieldsWithResponseName, Selection.responseName?, h] at hfind
            · simpa [Selection.findFieldsWithResponseName, Selection.responseName?, h] using hfind
          have ih := find_queries_nil_if_find_fields_nil schema typeScope responseName rest hRest
          by_cases h : alias = responseName <;>
            simp [Selection.findValidFieldsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h, ih] at hfind ⊢
      | inlineFragment typeCondition subselections =>
          intro hfind
          have hboth :
              Selection.findFieldsWithResponseName responseName subselections = [] ∧
                Selection.findFieldsWithResponseName responseName rest = [] := by
            simpa [Selection.findFieldsWithResponseName] using hfind
          have hSub :=
            find_queries_nil_if_find_fields_nil schema typeScope responseName subselections hboth.1
          have hRest :=
            find_queries_nil_if_find_fields_nil schema typeScope responseName rest hboth.2
          cases hApply : Selection.doesFragmentTypeApply schema.schema typeScope typeCondition <;>
            simp [Selection.findValidFieldsWithResponseName, hApply, hSub, hRest]
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    simp [Selection.selectionsSize, Selection.selectionSize]
    try omega

theorem find_pairs_spec
    (responseName : Name) :
    (scopedSelections : List (Name × Selection Scalar)) ->
    (Selection.findPairsWithResponseName responseName scopedSelections).map Prod.snd =
      Selection.findFieldsWithResponseName responseName (scopedSelections.map Prod.snd)
  | [] => by
      simp [Selection.findPairsWithResponseName, Selection.findFieldsWithResponseName]
  | (ty, selection) :: rest => by
      cases selection with
      | singleField fieldName args =>
          have ih := find_pairs_spec responseName rest
          by_cases h : fieldName = responseName <;>
            simp [Selection.findPairsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h, ih]
      | singleAliasedField alias fieldName args =>
          have ih := find_pairs_spec responseName rest
          by_cases h : alias = responseName <;>
            simp [Selection.findPairsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h, ih]
      | nestedField fieldName args selections =>
          have ih := find_pairs_spec responseName rest
          by_cases h : fieldName = responseName <;>
            simp [Selection.findPairsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h, ih]
      | nestedAliasedField alias fieldName args selections =>
          have ih := find_pairs_spec responseName rest
          by_cases h : alias = responseName <;>
            simp [Selection.findPairsWithResponseName, Selection.findFieldsWithResponseName,
              Selection.responseName?, h, ih]
      | inlineFragment typeCondition selections =>
          have ih := find_pairs_spec responseName rest
          have hSub :=
            find_pairs_spec (Scalar := Scalar) responseName
              (selections.map fun selection => (typeCondition, selection))
          have hSub' :
              (Selection.findPairsWithResponseName responseName
                  (selections.map fun selection => (typeCondition, selection))).map Prod.snd =
                Selection.findFieldsWithResponseName responseName selections := by
            simpa [Function.comp_def] using hSub
          simp [Selection.findPairsWithResponseName, Selection.findFieldsWithResponseName,
            hSub', ih, List.map_append]
termination_by scopedSelections => Selection.selectionsSizeAux scopedSelections
decreasing_by
  all_goals
    simp_wf
    simp [Selection.selectionsSizeAux, Selection.selectionsSize, Selection.selectionSize,
      Function.comp_def]
    try omega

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
  let p : Selection Scalar -> Bool := fun selection =>
    match selection with
    | Selection.inlineFragment typeCondition _ =>
        !Selection.doesFragmentTypeApply schema.schema typeScope typeCondition
    | _ => true
  change selections.all Selection.isInlineFragment = true ->
    selections.all p = true ->
      Selection.findValidFieldsWithResponseName schema.schema responseName typeScope selections = []
  induction selections with
  | nil =>
      intro _ _
      simp [Selection.findValidFieldsWithResponseName]
  | cons selection rest ih =>
      intro hinlines happly
      have hinlinesMem :
          ∀ selection', selection' ∈ selection :: rest -> Selection.isInlineFragment selection' = true := by
        simpa [List.all_eq_true] using hinlines
      have happlyMem :
          ∀ selection', selection' ∈ selection :: rest -> p selection' = true := by
        simpa [List.all_eq_true] using happly
      have hinlinesRest : rest.all Selection.isInlineFragment = true := by
        rw [List.all_eq_true]
        intro selection' hmem
        exact hinlinesMem selection' (List.mem_cons_of_mem selection hmem)
      have happlyRest : rest.all p = true := by
        rw [List.all_eq_true]
        intro selection' hmem
        exact happlyMem selection' (List.mem_cons_of_mem selection hmem)
      cases selection with
      | singleField fieldName args =>
          have hbad := hinlinesMem (Selection.singleField fieldName args) (by simp)
          simp [Selection.isInlineFragment] at hbad
      | singleAliasedField alias fieldName args =>
          have hbad := hinlinesMem (Selection.singleAliasedField alias fieldName args) (by simp)
          simp [Selection.isInlineFragment] at hbad
      | nestedField fieldName args subselections =>
          have hbad := hinlinesMem (Selection.nestedField fieldName args subselections) (by simp)
          simp [Selection.isInlineFragment] at hbad
      | nestedAliasedField alias fieldName args subselections =>
          have hbad :=
            hinlinesMem (Selection.nestedAliasedField alias fieldName args subselections) (by simp)
          simp [Selection.isInlineFragment] at hbad
      | inlineFragment typeCondition subselections =>
          have hnotApply :
              Selection.doesFragmentTypeApply schema.schema typeScope typeCondition = false := by
            have hhead :=
              happlyMem (Selection.inlineFragment typeCondition subselections) (by simp)
            simpa [p] using hhead
          have hRest := ih hinlinesRest happlyRest
          simp [Selection.findValidFieldsWithResponseName, hnotApply, hRest]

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
  exact Selection.filterFieldsWithResponseName_le_size responseName selections

theorem filter_pairs_with_response_name_leq
    (responseName : Name) (scopedSelections : List (Name × Selection Scalar)) :
    Selection.selectionsSizeAux (Selection.filterPairsWithResponseName responseName scopedSelections)
      <= Selection.selectionsSizeAux scopedSelections := by
  exact Selection.filterPairsWithResponseName_le_size responseName scopedSelections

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
    (responseName1 responseName2 : Name) :
    (selections : List (Selection Scalar)) ->
    Selection.filterFieldsWithResponseName responseName1
        (Selection.filterFieldsWithResponseName responseName2 selections) =
      Selection.filterFieldsWithResponseName responseName2
        (Selection.filterFieldsWithResponseName responseName1 selections)
  | [] => by
      simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux]
  | selection :: rest => by
      by_cases h12 : responseName1 = responseName2
      · subst responseName2
        rfl
      have h21 : responseName2 ≠ responseName1 := by
        intro h
        exact h12 h.symm
      cases selection with
      | singleField fieldName args =>
          have ih := filter_swap responseName1 responseName2 rest
          have ihAux :
              Selection.filterFieldsWithResponseNameAux responseName1
                  (Selection.filterFieldsWithResponseNameAux responseName2 rest) =
                Selection.filterFieldsWithResponseNameAux responseName2
                  (Selection.filterFieldsWithResponseNameAux responseName1 rest) := by
            simpa [Selection.filterFieldsWithResponseName] using ih
          by_cases h1 : fieldName = responseName1 <;>
          by_cases h2 : fieldName = responseName2 <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h1, h2, h12, h21, ihAux]
      | singleAliasedField alias fieldName args =>
          have ih := filter_swap responseName1 responseName2 rest
          have ihAux :
              Selection.filterFieldsWithResponseNameAux responseName1
                  (Selection.filterFieldsWithResponseNameAux responseName2 rest) =
                Selection.filterFieldsWithResponseNameAux responseName2
                  (Selection.filterFieldsWithResponseNameAux responseName1 rest) := by
            simpa [Selection.filterFieldsWithResponseName] using ih
          by_cases h1 : alias = responseName1 <;>
          by_cases h2 : alias = responseName2 <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h1, h2, h12, h21, ihAux]
      | nestedField fieldName args subselections =>
          have ih := filter_swap responseName1 responseName2 rest
          have ihAux :
              Selection.filterFieldsWithResponseNameAux responseName1
                  (Selection.filterFieldsWithResponseNameAux responseName2 rest) =
                Selection.filterFieldsWithResponseNameAux responseName2
                  (Selection.filterFieldsWithResponseNameAux responseName1 rest) := by
            simpa [Selection.filterFieldsWithResponseName] using ih
          by_cases h1 : fieldName = responseName1 <;>
          by_cases h2 : fieldName = responseName2 <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h1, h2, h12, h21, ihAux]
      | nestedAliasedField alias fieldName args subselections =>
          have ih := filter_swap responseName1 responseName2 rest
          have ihAux :
              Selection.filterFieldsWithResponseNameAux responseName1
                  (Selection.filterFieldsWithResponseNameAux responseName2 rest) =
                Selection.filterFieldsWithResponseNameAux responseName2
                  (Selection.filterFieldsWithResponseNameAux responseName1 rest) := by
            simpa [Selection.filterFieldsWithResponseName] using ih
          by_cases h1 : alias = responseName1 <;>
          by_cases h2 : alias = responseName2 <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h1, h2, h12, h21, ihAux]
      | inlineFragment typeCondition subselections =>
          have hSub := filter_swap responseName1 responseName2 subselections
          have hRest := filter_swap responseName1 responseName2 rest
          have hSubAux :
              Selection.filterFieldsWithResponseNameAux responseName1
                  (Selection.filterFieldsWithResponseNameAux responseName2 subselections) =
                Selection.filterFieldsWithResponseNameAux responseName2
                  (Selection.filterFieldsWithResponseNameAux responseName1 subselections) := by
            simpa [Selection.filterFieldsWithResponseName] using hSub
          have hRestAux :
              Selection.filterFieldsWithResponseNameAux responseName1
                  (Selection.filterFieldsWithResponseNameAux responseName2 rest) =
                Selection.filterFieldsWithResponseNameAux responseName2
                  (Selection.filterFieldsWithResponseNameAux responseName1 rest) := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
            hSubAux, hRestAux]
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    simp [Selection.selectionsSize, Selection.selectionSize]
    try omega

theorem filter_filter_absorb
    (responseName : Name) :
    (selections : List (Selection Scalar)) ->
    Selection.filterFieldsWithResponseName responseName
        (Selection.filterFieldsWithResponseName responseName selections) =
      Selection.filterFieldsWithResponseName responseName selections
  | [] => by
      simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux]
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          have hRest := filter_filter_absorb responseName rest
          have hRestAux :
              Selection.filterFieldsWithResponseNameAux responseName
                  (Selection.filterFieldsWithResponseNameAux responseName rest) =
                Selection.filterFieldsWithResponseNameAux responseName rest := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h : fieldName = responseName <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, hRestAux]
      | singleAliasedField alias fieldName args =>
          have hRest := filter_filter_absorb responseName rest
          have hRestAux :
              Selection.filterFieldsWithResponseNameAux responseName
                  (Selection.filterFieldsWithResponseNameAux responseName rest) =
                Selection.filterFieldsWithResponseNameAux responseName rest := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h : alias = responseName <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, hRestAux]
      | nestedField fieldName args subselections =>
          have hRest := filter_filter_absorb responseName rest
          have hRestAux :
              Selection.filterFieldsWithResponseNameAux responseName
                  (Selection.filterFieldsWithResponseNameAux responseName rest) =
                Selection.filterFieldsWithResponseNameAux responseName rest := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h : fieldName = responseName <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, hRestAux]
      | nestedAliasedField alias fieldName args subselections =>
          have hRest := filter_filter_absorb responseName rest
          have hRestAux :
              Selection.filterFieldsWithResponseNameAux responseName
                  (Selection.filterFieldsWithResponseNameAux responseName rest) =
                Selection.filterFieldsWithResponseNameAux responseName rest := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h : alias = responseName <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h, hRestAux]
      | inlineFragment typeCondition subselections =>
          have hSub := filter_filter_absorb responseName subselections
          have hRest := filter_filter_absorb responseName rest
          have hSubAux :
              Selection.filterFieldsWithResponseNameAux responseName
                  (Selection.filterFieldsWithResponseNameAux responseName subselections) =
                Selection.filterFieldsWithResponseNameAux responseName subselections := by
            simpa [Selection.filterFieldsWithResponseName] using hSub
          have hRestAux :
              Selection.filterFieldsWithResponseNameAux responseName
                  (Selection.filterFieldsWithResponseNameAux responseName rest) =
                Selection.filterFieldsWithResponseNameAux responseName rest := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
            hSubAux, hRestAux]
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    simp [Selection.selectionsSize, Selection.selectionSize]
    try omega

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
  induction selections with
  | nil =>
      intro _ _
      simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux]
  | cons selection rest ih =>
      intro hall hfind
      have hallMem : ∀ selection', selection' ∈ selection :: rest -> Selection.isField selection' = true := by
        simpa [List.all_eq_true] using hall
      have hrestAll : rest.all Selection.isField = true := by
        rw [List.all_eq_true]
        intro selection' hmem
        exact hallMem selection' (List.mem_cons_of_mem selection hmem)
      cases selection with
      | singleField fieldName args =>
          by_cases h : fieldName = responseName
          · simp [Selection.findFieldsWithResponseName, Selection.responseName?, h] at hfind
          · have hrestFind : Selection.findFieldsWithResponseName responseName rest = [] := by
              simpa [Selection.findFieldsWithResponseName, Selection.responseName?, h] using hfind
            have ihRest := ih hrestAll hrestFind
            simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h] using ihRest
      | singleAliasedField alias fieldName args =>
          by_cases h : alias = responseName
          · simp [Selection.findFieldsWithResponseName, Selection.responseName?, h] at hfind
          · have hrestFind : Selection.findFieldsWithResponseName responseName rest = [] := by
              simpa [Selection.findFieldsWithResponseName, Selection.responseName?, h] using hfind
            have ihRest := ih hrestAll hrestFind
            simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h] using ihRest
      | nestedField fieldName args subselections =>
          by_cases h : fieldName = responseName
          · simp [Selection.findFieldsWithResponseName, Selection.responseName?, h] at hfind
          · have hrestFind : Selection.findFieldsWithResponseName responseName rest = [] := by
              simpa [Selection.findFieldsWithResponseName, Selection.responseName?, h] using hfind
            have ihRest := ih hrestAll hrestFind
            simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h] using ihRest
      | nestedAliasedField alias fieldName args subselections =>
          by_cases h : alias = responseName
          · simp [Selection.findFieldsWithResponseName, Selection.responseName?, h] at hfind
          · have hrestFind : Selection.findFieldsWithResponseName responseName rest = [] := by
              simpa [Selection.findFieldsWithResponseName, Selection.responseName?, h] using hfind
            have ihRest := ih hrestAll hrestFind
            simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, h] using ihRest
      | inlineFragment typeCondition subselections =>
          have hbad := hallMem (Selection.inlineFragment typeCondition subselections) (by simp)
          simp [Selection.isField] at hbad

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
    (responseName1 responseName2 : Name) :
    (selections : List (Selection Scalar)) ->
    Selection.findFieldsWithResponseName responseName1 selections = [] ->
      Selection.findFieldsWithResponseName responseName1
        (Selection.filterFieldsWithResponseName responseName2 selections) = []
  | [] => by
      intro _
      simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
        Selection.findFieldsWithResponseName]
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          intro hfind
          have hnot1 : fieldName ≠ responseName1 := by
            intro h
            simp [Selection.findFieldsWithResponseName, Selection.responseName?, h] at hfind
          have hrestFind : Selection.findFieldsWithResponseName responseName1 rest = [] := by
            simpa [Selection.findFieldsWithResponseName, Selection.responseName?, hnot1] using hfind
          have hRest := filter_preserves_find_fields_nil responseName1 responseName2 rest hrestFind
          have hRestAux :
              Selection.findFieldsWithResponseName responseName1
                  (Selection.filterFieldsWithResponseNameAux responseName2 rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h2 : fieldName = responseName2 <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findFieldsWithResponseName, Selection.responseName?, hnot1, h2, hRestAux]
      | singleAliasedField alias fieldName args =>
          intro hfind
          have hnot1 : alias ≠ responseName1 := by
            intro h
            simp [Selection.findFieldsWithResponseName, Selection.responseName?, h] at hfind
          have hrestFind : Selection.findFieldsWithResponseName responseName1 rest = [] := by
            simpa [Selection.findFieldsWithResponseName, Selection.responseName?, hnot1] using hfind
          have hRest := filter_preserves_find_fields_nil responseName1 responseName2 rest hrestFind
          have hRestAux :
              Selection.findFieldsWithResponseName responseName1
                  (Selection.filterFieldsWithResponseNameAux responseName2 rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h2 : alias = responseName2 <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findFieldsWithResponseName, Selection.responseName?, hnot1, h2, hRestAux]
      | nestedField fieldName args subselections =>
          intro hfind
          have hnot1 : fieldName ≠ responseName1 := by
            intro h
            simp [Selection.findFieldsWithResponseName, Selection.responseName?, h] at hfind
          have hrestFind : Selection.findFieldsWithResponseName responseName1 rest = [] := by
            simpa [Selection.findFieldsWithResponseName, Selection.responseName?, hnot1] using hfind
          have hRest := filter_preserves_find_fields_nil responseName1 responseName2 rest hrestFind
          have hRestAux :
              Selection.findFieldsWithResponseName responseName1
                  (Selection.filterFieldsWithResponseNameAux responseName2 rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h2 : fieldName = responseName2 <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findFieldsWithResponseName, Selection.responseName?, hnot1, h2, hRestAux]
      | nestedAliasedField alias fieldName args subselections =>
          intro hfind
          have hnot1 : alias ≠ responseName1 := by
            intro h
            simp [Selection.findFieldsWithResponseName, Selection.responseName?, h] at hfind
          have hrestFind : Selection.findFieldsWithResponseName responseName1 rest = [] := by
            simpa [Selection.findFieldsWithResponseName, Selection.responseName?, hnot1] using hfind
          have hRest := filter_preserves_find_fields_nil responseName1 responseName2 rest hrestFind
          have hRestAux :
              Selection.findFieldsWithResponseName responseName1
                  (Selection.filterFieldsWithResponseNameAux responseName2 rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases h2 : alias = responseName2 <;>
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.findFieldsWithResponseName, Selection.responseName?, hnot1, h2, hRestAux]
      | inlineFragment typeCondition subselections =>
          intro hfind
          have hboth :
              Selection.findFieldsWithResponseName responseName1 subselections = [] ∧
                Selection.findFieldsWithResponseName responseName1 rest = [] := by
            simpa [Selection.findFieldsWithResponseName] using hfind
          have hSub :=
            filter_preserves_find_fields_nil responseName1 responseName2 subselections hboth.1
          have hRest := filter_preserves_find_fields_nil responseName1 responseName2 rest hboth.2
          have hSubAux :
              Selection.findFieldsWithResponseName responseName1
                  (Selection.filterFieldsWithResponseNameAux responseName2 subselections) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hSub
          have hRestAux :
              Selection.findFieldsWithResponseName responseName1
                  (Selection.filterFieldsWithResponseNameAux responseName2 rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
            Selection.findFieldsWithResponseName, hSubAux, hRestAux]
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    simp [Selection.selectionsSize, Selection.selectionSize]
    try omega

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
  exact Selection.mergePairsSelectionSets_le_size schema.schema scopedSelections

end QueryAuxLemmas
end Theory
end GraphCoQL
