import GraphCoQL.QueryNormalForm
import GraphCoQL.Theory.QueryConformanceLemmas

namespace GraphCoQL
namespace Theory
namespace QueryNormalFormLemmas

theorem list_beq_nil_true_eq_nil [BEq α] (xs : List α) :
    (xs == []) = true -> xs = [] := by
  cases xs <;> simp

theorem filter_preserves_non_redundancy [BEq Scalar]
    (responseName : Name) :
    (selections : List (Selection Scalar)) ->
    Selection.areNonRedundant selections = true ->
      Selection.areNonRedundant (Selection.filterFieldsWithResponseName responseName selections) = true
  | [] => by
      intro _
      simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
        Selection.areNonRedundant]
  | selection :: rest => by
      intro hnr
      cases selection with
      | singleField fieldName args =>
          simp [Selection.areNonRedundant, Selection.responseName?, Selection.subselections] at hnr
          have hfind : Selection.findFieldsWithResponseName fieldName rest = [] := hnr.1
          have hRest := filter_preserves_non_redundancy responseName rest hnr.2
          have hRestAux :
              Selection.areNonRedundant
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = true := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases hfilter : fieldName = responseName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.areNonRedundant, Selection.responseName?, hfilter, hRestAux]
          · have hfindFiltered :
                Selection.findFieldsWithResponseName fieldName
                    (Selection.filterFieldsWithResponseName responseName rest) = [] :=
              QueryAuxLemmas.filter_preserves_find_fields_nil fieldName responseName rest hfind
            have hfindFilteredAux :
                Selection.findFieldsWithResponseName fieldName
                    (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
              simpa [Selection.filterFieldsWithResponseName] using hfindFiltered
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.areNonRedundant, Selection.responseName?, Selection.subselections, hfilter,
              hfindFilteredAux, hRestAux]
      | singleAliasedField alias fieldName args =>
          simp [Selection.areNonRedundant, Selection.responseName?, Selection.subselections] at hnr
          have hfind : Selection.findFieldsWithResponseName alias rest = [] := hnr.1
          have hRest := filter_preserves_non_redundancy responseName rest hnr.2
          have hRestAux :
              Selection.areNonRedundant
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = true := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases hfilter : alias = responseName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.areNonRedundant, Selection.responseName?, hfilter, hRestAux]
          · have hfindFiltered :
                Selection.findFieldsWithResponseName alias
                    (Selection.filterFieldsWithResponseName responseName rest) = [] :=
              QueryAuxLemmas.filter_preserves_find_fields_nil alias responseName rest hfind
            have hfindFilteredAux :
                Selection.findFieldsWithResponseName alias
                    (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
              simpa [Selection.filterFieldsWithResponseName] using hfindFiltered
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.areNonRedundant, Selection.responseName?, Selection.subselections, hfilter,
              hfindFilteredAux, hRestAux]
      | nestedField fieldName args subselections =>
          simp [Selection.areNonRedundant, Selection.responseName?, Selection.subselections] at hnr
          have hfind : Selection.findFieldsWithResponseName fieldName rest = [] := hnr.1.1
          have hSub := hnr.1.2
          have hRest := filter_preserves_non_redundancy responseName rest hnr.2
          have hRestAux :
              Selection.areNonRedundant
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = true := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases hfilter : fieldName = responseName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.areNonRedundant, Selection.responseName?, hfilter, hRestAux]
          · have hfindFiltered :
                Selection.findFieldsWithResponseName fieldName
                    (Selection.filterFieldsWithResponseName responseName rest) = [] :=
              QueryAuxLemmas.filter_preserves_find_fields_nil fieldName responseName rest hfind
            have hfindFilteredAux :
                Selection.findFieldsWithResponseName fieldName
                    (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
              simpa [Selection.filterFieldsWithResponseName] using hfindFiltered
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.areNonRedundant, Selection.responseName?, Selection.subselections, hfilter,
              hfindFilteredAux, hSub, hRestAux]
      | nestedAliasedField alias fieldName args subselections =>
          simp [Selection.areNonRedundant, Selection.responseName?, Selection.subselections] at hnr
          have hfind : Selection.findFieldsWithResponseName alias rest = [] := hnr.1.1
          have hSub := hnr.1.2
          have hRest := filter_preserves_non_redundancy responseName rest hnr.2
          have hRestAux :
              Selection.areNonRedundant
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = true := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          by_cases hfilter : alias = responseName
          · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.areNonRedundant, Selection.responseName?, hfilter, hRestAux]
          · have hfindFiltered :
                Selection.findFieldsWithResponseName alias
                    (Selection.filterFieldsWithResponseName responseName rest) = [] :=
              QueryAuxLemmas.filter_preserves_find_fields_nil alias responseName rest hfind
            have hfindFilteredAux :
                Selection.findFieldsWithResponseName alias
                    (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
              simpa [Selection.filterFieldsWithResponseName] using hfindFiltered
            simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.areNonRedundant, Selection.responseName?, Selection.subselections, hfilter,
              hfindFilteredAux, hSub, hRestAux]
      | inlineFragment typeCondition subselections =>
          simp [Selection.areNonRedundant] at hnr
          have hfrag : Selection.findFragmentWithTypeCondition typeCondition rest = [] := hnr.1.1
          have hSub := filter_preserves_non_redundancy responseName subselections hnr.1.2
          have hRest := filter_preserves_non_redundancy responseName rest hnr.2
          have hSubAux :
              Selection.areNonRedundant
                  (Selection.filterFieldsWithResponseNameAux responseName subselections) = true := by
            simpa [Selection.filterFieldsWithResponseName] using hSub
          have hRestAux :
              Selection.areNonRedundant
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = true := by
            simpa [Selection.filterFieldsWithResponseName] using hRest
          have hfragFiltered :
              Selection.findFragmentWithTypeCondition typeCondition
                  (Selection.filterFieldsWithResponseName responseName rest) = [] :=
            QueryAuxLemmas.filter_preserves_find_frags_nil responseName typeCondition rest hfrag
          have hfragFilteredAux :
              Selection.findFragmentWithTypeCondition typeCondition
                  (Selection.filterFieldsWithResponseNameAux responseName rest) = [] := by
            simpa [Selection.filterFieldsWithResponseName] using hfragFiltered
          simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
            Selection.areNonRedundant, hfragFilteredAux, hSubAux, hRestAux]
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    simp [Selection.selectionsSize, Selection.selectionSize]
    try omega

theorem filter_normalize_swap_aux
    (schema : WfGraphQLSchema) (responseName typeScope : Name) :
    (selections : List (Selection Scalar)) ->
    Selection.filterFieldsWithResponseNameAux responseName
        (Selection.normalizeSelections schema.schema typeScope selections) =
      Selection.normalizeSelections schema.schema typeScope
        (Selection.filterFieldsWithResponseNameAux responseName selections)
  | [] => by
      simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseNameAux]
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          have ihRest := filter_normalize_swap_aux schema responseName typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName with
          | none =>
              by_cases hfilter : fieldName = responseName
              · have hlookupResponse :
                    schema.schema.lookupFieldInType typeScope responseName = none := by
                  simpa [hfilter] using hlookup
                simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseNameAux,
                  Selection.responseName?, hlookup, hlookupResponse, hfilter, ihRest]
              · simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseNameAux,
                  Selection.responseName?, hlookup, hfilter, ihRest]
          | some field =>
              by_cases hfilter : fieldName = responseName
              · subst responseName
                have ihTail :=
                  filter_normalize_swap_aux schema fieldName typeScope
                    (Selection.filterFieldsWithResponseNameAux fieldName rest)
                have hAbsorb :
                    Selection.filterFieldsWithResponseNameAux fieldName
                        (Selection.filterFieldsWithResponseNameAux fieldName rest) =
                      Selection.filterFieldsWithResponseNameAux fieldName rest := by
                  simpa [Selection.filterFieldsWithResponseName] using
                    QueryAuxLemmas.filter_filter_absorb fieldName rest
                have hTail :
                    Selection.filterFieldsWithResponseNameAux fieldName
                        (Selection.normalizeSelections schema.schema typeScope
                          (Selection.filterFieldsWithResponseNameAux fieldName rest)) =
                      Selection.normalizeSelections schema.schema typeScope
                        (Selection.filterFieldsWithResponseNameAux fieldName rest) := by
                  simpa [hAbsorb] using ihTail
                simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseName,
                  Selection.filterFieldsWithResponseNameAux,
                  Selection.responseName?, hlookup, hTail]
              · have hfilterBool : (fieldName != responseName) = true := by
                  simp [hfilter]
                have ihTail :=
                  filter_normalize_swap_aux schema responseName typeScope
                    (Selection.filterFieldsWithResponseNameAux fieldName rest)
                have hSwap :
                    Selection.filterFieldsWithResponseNameAux responseName
                        (Selection.filterFieldsWithResponseNameAux fieldName rest) =
                      Selection.filterFieldsWithResponseNameAux fieldName
                        (Selection.filterFieldsWithResponseNameAux responseName rest) := by
                  simpa [Selection.filterFieldsWithResponseName] using
                    QueryAuxLemmas.filter_swap responseName fieldName rest
                have hTail :
                    Selection.filterFieldsWithResponseNameAux responseName
                        (Selection.normalizeSelections schema.schema typeScope
                          (Selection.filterFieldsWithResponseNameAux fieldName rest)) =
                      Selection.normalizeSelections schema.schema typeScope
                        (Selection.filterFieldsWithResponseNameAux fieldName
                          (Selection.filterFieldsWithResponseNameAux responseName rest)) := by
                  simpa [hSwap] using ihTail
                simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseName,
                  Selection.filterFieldsWithResponseNameAux,
                  Selection.responseName?, hlookup, hfilter, hfilterBool, hTail]
      | singleAliasedField alias fieldName args =>
          have ihRest := filter_normalize_swap_aux schema responseName typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName with
          | none =>
              by_cases hfilter : alias = responseName <;>
                simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseNameAux,
                  Selection.responseName?, hlookup, hfilter, ihRest]
          | some field =>
              by_cases hfilter : alias = responseName
              · subst responseName
                have ihTail :=
                  filter_normalize_swap_aux schema alias typeScope
                    (Selection.filterFieldsWithResponseNameAux alias rest)
                have hAbsorb :
                    Selection.filterFieldsWithResponseNameAux alias
                        (Selection.filterFieldsWithResponseNameAux alias rest) =
                      Selection.filterFieldsWithResponseNameAux alias rest := by
                  simpa [Selection.filterFieldsWithResponseName] using
                    QueryAuxLemmas.filter_filter_absorb alias rest
                have hTail :
                    Selection.filterFieldsWithResponseNameAux alias
                        (Selection.normalizeSelections schema.schema typeScope
                          (Selection.filterFieldsWithResponseNameAux alias rest)) =
                      Selection.normalizeSelections schema.schema typeScope
                        (Selection.filterFieldsWithResponseNameAux alias rest) := by
                  simpa [hAbsorb] using ihTail
                simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseName,
                  Selection.filterFieldsWithResponseNameAux,
                  Selection.responseName?, hlookup, hTail]
              · have hfilterBool : (alias != responseName) = true := by
                  simp [hfilter]
                have ihTail :=
                  filter_normalize_swap_aux schema responseName typeScope
                    (Selection.filterFieldsWithResponseNameAux alias rest)
                have hSwap :
                    Selection.filterFieldsWithResponseNameAux responseName
                        (Selection.filterFieldsWithResponseNameAux alias rest) =
                      Selection.filterFieldsWithResponseNameAux alias
                        (Selection.filterFieldsWithResponseNameAux responseName rest) := by
                  simpa [Selection.filterFieldsWithResponseName] using
                    QueryAuxLemmas.filter_swap responseName alias rest
                have hTail :
                    Selection.filterFieldsWithResponseNameAux responseName
                        (Selection.normalizeSelections schema.schema typeScope
                          (Selection.filterFieldsWithResponseNameAux alias rest)) =
                      Selection.normalizeSelections schema.schema typeScope
                        (Selection.filterFieldsWithResponseNameAux alias
                          (Selection.filterFieldsWithResponseNameAux responseName rest)) := by
                  simpa [hSwap] using ihTail
                simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseName,
                  Selection.filterFieldsWithResponseNameAux,
                  Selection.responseName?, hlookup, hfilter, hfilterBool, hTail]
      | nestedField fieldName args subselections =>
          have ihRest := filter_normalize_swap_aux schema responseName typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName with
          | none =>
              by_cases hfilter : fieldName = responseName
              · have hlookupResponse :
                    schema.schema.lookupFieldInType typeScope responseName = none := by
                  simpa [hfilter] using hlookup
                simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseNameAux,
                  Selection.responseName?, hlookup, hlookupResponse, hfilter, ihRest]
              · simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseNameAux,
                  Selection.responseName?, hlookup, hfilter, ihRest]
          | some field =>
              by_cases hfilter : fieldName = responseName
              · subst responseName
                have ihTail :=
                  filter_normalize_swap_aux schema fieldName typeScope
                    (Selection.filterFieldsWithResponseNameAux fieldName rest)
                have hAbsorb :
                    Selection.filterFieldsWithResponseNameAux fieldName
                        (Selection.filterFieldsWithResponseNameAux fieldName rest) =
                      Selection.filterFieldsWithResponseNameAux fieldName rest := by
                  simpa [Selection.filterFieldsWithResponseName] using
                    QueryAuxLemmas.filter_filter_absorb fieldName rest
                have hTail :
                    Selection.filterFieldsWithResponseNameAux fieldName
                        (Selection.normalizeSelections schema.schema typeScope
                          (Selection.filterFieldsWithResponseNameAux fieldName rest)) =
                      Selection.normalizeSelections schema.schema typeScope
                        (Selection.filterFieldsWithResponseNameAux fieldName rest) := by
                  simpa [hAbsorb] using ihTail
                simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseName,
                  Selection.filterFieldsWithResponseNameAux,
                  Selection.responseName?, hlookup, hTail]
              · have hfilterBool : (fieldName != responseName) = true := by
                  simp [hfilter]
                have hFind :=
                  QueryAuxLemmas.find_filter_swap schema fieldName responseName typeScope rest
                    hfilterBool
                have hFindAux :
                    Selection.findValidFieldsWithResponseName schema.schema fieldName typeScope
                        (Selection.filterFieldsWithResponseNameAux responseName rest) =
                      Selection.findValidFieldsWithResponseName schema.schema fieldName typeScope rest := by
                  simpa [Selection.filterFieldsWithResponseName] using hFind
                have ihTail :=
                  filter_normalize_swap_aux schema responseName typeScope
                    (Selection.filterFieldsWithResponseNameAux fieldName rest)
                have hSwap :
                    Selection.filterFieldsWithResponseNameAux responseName
                        (Selection.filterFieldsWithResponseNameAux fieldName rest) =
                      Selection.filterFieldsWithResponseNameAux fieldName
                        (Selection.filterFieldsWithResponseNameAux responseName rest) := by
                  simpa [Selection.filterFieldsWithResponseName] using
                    QueryAuxLemmas.filter_swap responseName fieldName rest
                have hTail :
                    Selection.filterFieldsWithResponseNameAux responseName
                        (Selection.normalizeSelections schema.schema typeScope
                          (Selection.filterFieldsWithResponseNameAux fieldName rest)) =
                      Selection.normalizeSelections schema.schema typeScope
                        (Selection.filterFieldsWithResponseNameAux fieldName
                          (Selection.filterFieldsWithResponseNameAux responseName rest)) := by
                  simpa [hSwap] using ihTail
                by_cases hObj : schema.schema.isObjectType field.type.name <;>
                  simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseName,
                    Selection.filterFieldsWithResponseNameAux,
                    Selection.responseName?, hlookup, hObj, hfilter, hfilterBool, hFindAux, hTail]
      | nestedAliasedField alias fieldName args subselections =>
          have ihRest := filter_normalize_swap_aux schema responseName typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName with
          | none =>
              by_cases hfilter : alias = responseName <;>
                simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseNameAux,
                  Selection.responseName?, hlookup, hfilter, ihRest]
          | some field =>
              by_cases hfilter : alias = responseName
              · subst responseName
                have ihTail :=
                  filter_normalize_swap_aux schema alias typeScope
                    (Selection.filterFieldsWithResponseNameAux alias rest)
                have hAbsorb :
                    Selection.filterFieldsWithResponseNameAux alias
                        (Selection.filterFieldsWithResponseNameAux alias rest) =
                      Selection.filterFieldsWithResponseNameAux alias rest := by
                  simpa [Selection.filterFieldsWithResponseName] using
                    QueryAuxLemmas.filter_filter_absorb alias rest
                have hTail :
                    Selection.filterFieldsWithResponseNameAux alias
                        (Selection.normalizeSelections schema.schema typeScope
                          (Selection.filterFieldsWithResponseNameAux alias rest)) =
                      Selection.normalizeSelections schema.schema typeScope
                        (Selection.filterFieldsWithResponseNameAux alias rest) := by
                  simpa [hAbsorb] using ihTail
                simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseName,
                  Selection.filterFieldsWithResponseNameAux,
                  Selection.responseName?, hlookup, hTail]
              · have hfilterBool : (alias != responseName) = true := by
                  simp [hfilter]
                have hFind :=
                  QueryAuxLemmas.find_filter_swap schema alias responseName typeScope rest
                    hfilterBool
                have hFindAux :
                    Selection.findValidFieldsWithResponseName schema.schema alias typeScope
                        (Selection.filterFieldsWithResponseNameAux responseName rest) =
                      Selection.findValidFieldsWithResponseName schema.schema alias typeScope rest := by
                  simpa [Selection.filterFieldsWithResponseName] using hFind
                have ihTail :=
                  filter_normalize_swap_aux schema responseName typeScope
                    (Selection.filterFieldsWithResponseNameAux alias rest)
                have hSwap :
                    Selection.filterFieldsWithResponseNameAux responseName
                        (Selection.filterFieldsWithResponseNameAux alias rest) =
                      Selection.filterFieldsWithResponseNameAux alias
                        (Selection.filterFieldsWithResponseNameAux responseName rest) := by
                  simpa [Selection.filterFieldsWithResponseName] using
                    QueryAuxLemmas.filter_swap responseName alias rest
                have hTail :
                    Selection.filterFieldsWithResponseNameAux responseName
                        (Selection.normalizeSelections schema.schema typeScope
                          (Selection.filterFieldsWithResponseNameAux alias rest)) =
                      Selection.normalizeSelections schema.schema typeScope
                        (Selection.filterFieldsWithResponseNameAux alias
                          (Selection.filterFieldsWithResponseNameAux responseName rest)) := by
                  simpa [hSwap] using ihTail
                by_cases hObj : schema.schema.isObjectType field.type.name <;>
                  simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseName,
                    Selection.filterFieldsWithResponseNameAux,
                    Selection.responseName?, hlookup, hObj, hfilter, hfilterBool, hFindAux, hTail]
      | inlineFragment typeCondition subselections =>
          have ihAppend := filter_normalize_swap_aux schema responseName typeScope (subselections ++ rest)
          have ihRest := filter_normalize_swap_aux schema responseName typeScope rest
          have hFilterAppend :=
            QueryAuxLemmas.filter_fields_with_response_name_cat responseName subselections rest
          have hFilterAppendAux :
              Selection.filterFieldsWithResponseNameAux responseName (subselections ++ rest) =
                Selection.filterFieldsWithResponseNameAux responseName subselections ++
                  Selection.filterFieldsWithResponseNameAux responseName rest := by
            simpa [Selection.filterFieldsWithResponseName] using hFilterAppend
          cases hApply : Selection.doesFragmentTypeApply schema.schema typeScope typeCondition
          · simp [Selection.normalizeSelections, Selection.filterFieldsWithResponseName,
              Selection.filterFieldsWithResponseNameAux, hApply, ihRest]
          · simpa [Selection.normalizeSelections, Selection.filterFieldsWithResponseNameAux,
              hApply, hFilterAppendAux] using ihAppend
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    first
    | apply Selection.filterFieldsWithResponseName_lt_cons
    | apply Selection.selectionsSize_append_lt_inline_cons
    | apply Selection.selectionsSize_tail_lt_cons
    | omega

theorem filter_normalize_swap
    (schema : WfGraphQLSchema) (responseName typeScope : Name)
    (selections : List (Selection Scalar)) :
    Selection.filterFieldsWithResponseName responseName
        (Selection.normalizeSelections schema.schema typeScope selections) =
      Selection.normalizeSelections schema.schema typeScope
        (Selection.filterFieldsWithResponseName responseName selections) := by
  simpa [Selection.filterFieldsWithResponseName] using
    filter_normalize_swap_aux schema responseName typeScope selections

theorem normalized_selections_are_fields
    (schema : WfGraphQLSchema) (typeScope : Name) :
    (selections : List (Selection Scalar)) ->
    (Selection.normalizeSelections schema.schema typeScope selections).all Selection.isField = true
  | [] => by
      simp [Selection.normalizeSelections]
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          have hRest :=
            normalized_selections_are_fields schema typeScope
              (Selection.filterFieldsWithResponseName fieldName rest)
          have hSkip := normalized_selections_are_fields schema typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName <;>
            simp [Selection.normalizeSelections, hlookup, Selection.isField, hRest, hSkip]
      | singleAliasedField alias fieldName args =>
          have hRest :=
            normalized_selections_are_fields schema typeScope
              (Selection.filterFieldsWithResponseName alias rest)
          have hSkip := normalized_selections_are_fields schema typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName <;>
            simp [Selection.normalizeSelections, hlookup, Selection.isField, hRest, hSkip]
      | nestedField fieldName args subselections =>
          have hRest :=
            normalized_selections_are_fields schema typeScope
              (Selection.filterFieldsWithResponseName fieldName rest)
          have hSkip := normalized_selections_are_fields schema typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName with
          | none =>
              simp [Selection.normalizeSelections, hlookup, hSkip]
          | some field =>
              by_cases hObj : schema.schema.isObjectType field.type.name <;>
                simp [Selection.normalizeSelections, hlookup, hObj, Selection.isField, hRest]
      | nestedAliasedField alias fieldName args subselections =>
          have hRest :=
            normalized_selections_are_fields schema typeScope
              (Selection.filterFieldsWithResponseName alias rest)
          have hSkip := normalized_selections_are_fields schema typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName with
          | none =>
              simp [Selection.normalizeSelections, hlookup, hSkip]
          | some field =>
              by_cases hObj : schema.schema.isObjectType field.type.name <;>
                simp [Selection.normalizeSelections, hlookup, hObj, Selection.isField, hRest]
      | inlineFragment typeCondition subselections =>
          have hAppend := normalized_selections_are_fields schema typeScope (subselections ++ rest)
          have hRest := normalized_selections_are_fields schema typeScope rest
          cases hApply : Selection.doesFragmentTypeApply schema.schema typeScope typeCondition <;>
            simp [Selection.normalizeSelections, hApply, hAppend, hRest]
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    first
    | apply Selection.filterFieldsWithResponseName_lt_cons
    | apply Selection.selectionsSize_append_lt_inline_cons
    | apply Selection.selectionsSize_tail_lt_cons
    | omega

theorem selectionsAreInGroundTypedNF_eq_all
    (schema : GraphQLSchema) :
    (selections : List (Selection Scalar)) ->
    Selection.selectionsAreInGroundTypedNF schema selections =
      selections.all (Selection.isInGroundTypedNF schema)
  | [] => by
      simp [Selection.selectionsAreInGroundTypedNF]
  | selection :: rest => by
      have ih := selectionsAreInGroundTypedNF_eq_all schema rest
      simp [Selection.selectionsAreInGroundTypedNF, ih]

theorem fieldSelectionsAreInGroundTypedNF_eq_all
    (schema : GraphQLSchema) :
    (selections : List (Selection Scalar)) ->
    Selection.fieldSelectionsAreInGroundTypedNF schema selections =
      (selections.all Selection.isField && selections.all (Selection.isInGroundTypedNF schema))
  | [] => by
      simp [Selection.fieldSelectionsAreInGroundTypedNF]
  | selection :: rest => by
      have ih := fieldSelectionsAreInGroundTypedNF_eq_all schema rest
      cases hField : Selection.isField selection <;>
      cases hGt : Selection.isInGroundTypedNF schema selection <;>
        simp [Selection.fieldSelectionsAreInGroundTypedNF, ih, hField, hGt]

theorem normalized_selections_are_in_gt_nf
    (schema : WfGraphQLSchema) (typeScope : Name) :
    (selections : List (Selection Scalar)) ->
    (Selection.normalizeSelections schema.schema typeScope selections).all
        (Selection.isInGroundTypedNF schema.schema) = true
  | [] => by
      simp [Selection.normalizeSelections]
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          have hRest :=
            normalized_selections_are_in_gt_nf schema typeScope
              (Selection.filterFieldsWithResponseName fieldName rest)
          have hSkip := normalized_selections_are_in_gt_nf schema typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName <;>
            simp [Selection.normalizeSelections, hlookup, Selection.isInGroundTypedNF, hRest, hSkip]
      | singleAliasedField alias fieldName args =>
          have hRest :=
            normalized_selections_are_in_gt_nf schema typeScope
              (Selection.filterFieldsWithResponseName alias rest)
          have hSkip := normalized_selections_are_in_gt_nf schema typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName <;>
            simp [Selection.normalizeSelections, hlookup, Selection.isInGroundTypedNF, hRest, hSkip]
      | nestedField fieldName args subselections =>
          have hRest :=
            normalized_selections_are_in_gt_nf schema typeScope
              (Selection.filterFieldsWithResponseName fieldName rest)
          have hSkip := normalized_selections_are_in_gt_nf schema typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName with
          | none =>
              simp [Selection.normalizeSelections, hlookup, hSkip]
          | some field =>
              let merged :=
                subselections ++
                  Selection.mergeSelectionSets
                    (Selection.findValidFieldsWithResponseName schema.schema fieldName typeScope rest)
              by_cases hObj : schema.schema.isObjectType field.type.name
              · have hSubFields := normalized_selections_are_fields schema field.type.name merged
                have hSubGt := normalized_selections_are_in_gt_nf schema field.type.name merged
                have hSubSelectionsGt :
                    Selection.selectionsAreInGroundTypedNF schema.schema
                        (Selection.normalizeSelections schema.schema field.type.name merged) = true := by
                  simpa [selectionsAreInGroundTypedNF_eq_all] using hSubGt
                simp [Selection.normalizeSelections, hlookup, hObj, Selection.isInGroundTypedNF,
                  hSubFields, hSubSelectionsGt, hRest, merged]
              · have hInlineGt :
                    ((schema.schema.getPossibleTypes field.type.name).map
                        (fun ty =>
                          Selection.inlineFragment ty
                            (Selection.normalizeSelections schema.schema ty merged))).all
                      (Selection.isInGroundTypedNF schema.schema) = true := by
                  rw [List.all_eq_true]
                  intro inlineSelection hmem
                  rcases List.mem_map.mp hmem with ⟨ty, hty, rfl⟩
                  have hTyObj :=
                    SchemaLemmas.in_possible_types_is_object schema field.type.name ty hty
                  have hTyFields := normalized_selections_are_fields schema ty merged
                  have hTyGt := normalized_selections_are_in_gt_nf schema ty merged
                  have hTyFieldSelections :
                      Selection.fieldSelectionsAreInGroundTypedNF schema.schema
                          (Selection.normalizeSelections schema.schema ty merged) = true := by
                    simpa [fieldSelectionsAreInGroundTypedNF_eq_all, hTyFields, hTyGt]
                  simp [Selection.isInGroundTypedNF, hTyObj, hTyFieldSelections]
                have hSubSelectionsGt :
                    Selection.selectionsAreInGroundTypedNF schema.schema
                        ((schema.schema.getPossibleTypes field.type.name).map
                          (fun ty =>
                            Selection.inlineFragment ty
                              (Selection.normalizeSelections schema.schema ty merged))) = true := by
                  simpa [selectionsAreInGroundTypedNF_eq_all] using hInlineGt
                simp [Selection.normalizeSelections, hlookup, hObj, Selection.isInGroundTypedNF,
                  Selection.isInlineFragment, hSubSelectionsGt, hRest, merged]
      | nestedAliasedField alias fieldName args subselections =>
          have hRest :=
            normalized_selections_are_in_gt_nf schema typeScope
              (Selection.filterFieldsWithResponseName alias rest)
          have hSkip := normalized_selections_are_in_gt_nf schema typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName with
          | none =>
              simp [Selection.normalizeSelections, hlookup, hSkip]
          | some field =>
              let merged :=
                subselections ++
                  Selection.mergeSelectionSets
                    (Selection.findValidFieldsWithResponseName schema.schema alias typeScope rest)
              by_cases hObj : schema.schema.isObjectType field.type.name
              · have hSubFields := normalized_selections_are_fields schema field.type.name merged
                have hSubGt := normalized_selections_are_in_gt_nf schema field.type.name merged
                have hSubSelectionsGt :
                    Selection.selectionsAreInGroundTypedNF schema.schema
                        (Selection.normalizeSelections schema.schema field.type.name merged) = true := by
                  simpa [selectionsAreInGroundTypedNF_eq_all] using hSubGt
                simp [Selection.normalizeSelections, hlookup, hObj, Selection.isInGroundTypedNF,
                  hSubFields, hSubSelectionsGt, hRest, merged]
              · have hInlineGt :
                    ((schema.schema.getPossibleTypes field.type.name).map
                        (fun ty =>
                          Selection.inlineFragment ty
                            (Selection.normalizeSelections schema.schema ty merged))).all
                      (Selection.isInGroundTypedNF schema.schema) = true := by
                  rw [List.all_eq_true]
                  intro inlineSelection hmem
                  rcases List.mem_map.mp hmem with ⟨ty, hty, rfl⟩
                  have hTyObj :=
                    SchemaLemmas.in_possible_types_is_object schema field.type.name ty hty
                  have hTyFields := normalized_selections_are_fields schema ty merged
                  have hTyGt := normalized_selections_are_in_gt_nf schema ty merged
                  have hTyFieldSelections :
                      Selection.fieldSelectionsAreInGroundTypedNF schema.schema
                          (Selection.normalizeSelections schema.schema ty merged) = true := by
                    simpa [fieldSelectionsAreInGroundTypedNF_eq_all, hTyFields, hTyGt]
                  simp [Selection.isInGroundTypedNF, hTyObj, hTyFieldSelections]
                have hSubSelectionsGt :
                    Selection.selectionsAreInGroundTypedNF schema.schema
                        ((schema.schema.getPossibleTypes field.type.name).map
                          (fun ty =>
                            Selection.inlineFragment ty
                              (Selection.normalizeSelections schema.schema ty merged))) = true := by
                  simpa [selectionsAreInGroundTypedNF_eq_all] using hInlineGt
                simp [Selection.normalizeSelections, hlookup, hObj, Selection.isInGroundTypedNF,
                  Selection.isInlineFragment, hSubSelectionsGt, hRest, merged]
      | inlineFragment typeCondition subselections =>
          have hAppend := normalized_selections_are_in_gt_nf schema typeScope (subselections ++ rest)
          have hRest := normalized_selections_are_in_gt_nf schema typeScope rest
          cases hApply : Selection.doesFragmentTypeApply schema.schema typeScope typeCondition <;>
            simp [Selection.normalizeSelections, hApply, hAppend, hRest]
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    first
    | apply Selection.filterFieldsWithResponseName_lt_cons
    | apply Selection.mergeSelectionSets_bound_append_lt_nestedField
      exact Selection.findValidFieldsWithResponseName_le_size _ _ _ _
    | apply Selection.mergeSelectionSets_bound_append_lt_nestedAliasedField
      exact Selection.findValidFieldsWithResponseName_le_size _ _ _ _
    | apply Selection.selectionsSize_append_lt_inline_cons
    | apply Selection.selectionsSize_tail_lt_cons
    | omega

theorem normalized_selections_are_grounded
    (schema : WfGraphQLSchema) (typeScope : Name) (selections : List (Selection Scalar)) :
    Selection.areInGroundTypedNF schema.schema
      (Selection.normalizeSelections schema.schema typeScope selections) = true := by
  unfold Selection.areInGroundTypedNF
  simp [normalized_selections_are_fields schema typeScope selections,
    normalized_selections_are_in_gt_nf schema typeScope selections]

theorem find_fields_normalized_filtered_nil
    (schema : WfGraphQLSchema) (responseName typeScope : Name)
    (selections : List (Selection Scalar)) :
    Selection.findFieldsWithResponseName responseName
        (Selection.normalizeSelections schema.schema typeScope
          (Selection.filterFieldsWithResponseName responseName selections)) = [] := by
  have hSwap :=
    filter_normalize_swap schema responseName typeScope
      (Selection.filterFieldsWithResponseName responseName selections)
  have hAbsorb := QueryAuxLemmas.filter_filter_absorb responseName selections
  have hFilterId :
      Selection.filterFieldsWithResponseName responseName
          (Selection.normalizeSelections schema.schema typeScope
            (Selection.filterFieldsWithResponseName responseName selections)) =
        Selection.normalizeSelections schema.schema typeScope
          (Selection.filterFieldsWithResponseName responseName selections) := by
    simpa [hAbsorb] using hSwap
  have hFind :=
    QueryAuxLemmas.find_fields_filter_nil responseName
      (Selection.normalizeSelections schema.schema typeScope
        (Selection.filterFieldsWithResponseName responseName selections))
  simpa [hFilterId] using hFind

theorem map_inline_non_redundant [BEq Scalar]
    (possibleTypes : List Name) (g : Name -> List (Selection Scalar)) :
    List.uniqueBy id possibleTypes = true ->
      (∀ ty, ty ∈ possibleTypes -> Selection.areNonRedundant (g ty) = true) ->
        Selection.areNonRedundant
          (possibleTypes.map fun ty => Selection.inlineFragment ty (g ty)) = true := by
  induction possibleTypes with
  | nil =>
      intro _ _
      simp [Selection.areNonRedundant]
  | cons ty rest ih =>
      intro huniq hall
      have hNoAny : (rest.any fun y => ty == y) = false := by
        cases h : rest.any (fun y => ty == y) <;>
          simp [List.uniqueBy, h] at huniq ⊢
      have huniqRest : List.uniqueBy id rest = true := by
        cases h : rest.any (fun y => ty == y)
        · simpa [List.uniqueBy, h] using huniq
        · simp [List.uniqueBy, h] at huniq
      have hnot : ty ∉ rest := by
        intro hmem
        have hany : (rest.any fun y => ty == y) = true :=
          SchemaLemmas.list_any_eq_true_of_mem hmem (by simp)
        rw [hNoAny] at hany
        simp at hany
      have hfind :
          Selection.findFragmentWithTypeCondition ty
              (rest.map fun ty => Selection.inlineFragment ty (g ty)) = [] := by
        simpa using
          QueryAuxLemmas.find_fragment_inlined_nil_func ty rest
            (fun ty (_ : List (Selection Scalar)) => g ty) [] hnot
      have hSub : Selection.areNonRedundant (g ty) = true :=
        hall ty (by simp)
      have hRest : Selection.areNonRedundant
          (rest.map fun ty => Selection.inlineFragment ty (g ty)) = true :=
        ih huniqRest (fun ty hmem => hall ty (List.mem_cons_of_mem _ hmem))
      simp [Selection.areNonRedundant, hfind, hSub, hRest]

theorem normalized_selections_are_non_redundant [BEq Scalar]
    (schema : WfGraphQLSchema) (typeScope : Name) :
    (selections : List (Selection Scalar)) ->
    Selection.areNonRedundant
      (Selection.normalizeSelections schema.schema typeScope selections) = true
  | [] => by
      simp [Selection.normalizeSelections, Selection.areNonRedundant]
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          have hRest :=
            normalized_selections_are_non_redundant schema typeScope
              (Selection.filterFieldsWithResponseName fieldName rest)
          have hSkip := normalized_selections_are_non_redundant schema typeScope rest
          have hFind := find_fields_normalized_filtered_nil schema fieldName typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName <;>
            simp [Selection.normalizeSelections, hlookup, Selection.areNonRedundant,
              Selection.responseName?, Selection.subselections, hFind, hRest, hSkip]
      | singleAliasedField alias fieldName args =>
          have hRest :=
            normalized_selections_are_non_redundant schema typeScope
              (Selection.filterFieldsWithResponseName alias rest)
          have hSkip := normalized_selections_are_non_redundant schema typeScope rest
          have hFind := find_fields_normalized_filtered_nil schema alias typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName <;>
            simp [Selection.normalizeSelections, hlookup, Selection.areNonRedundant,
              Selection.responseName?, Selection.subselections, hFind, hRest, hSkip]
      | nestedField fieldName args subselections =>
          have hRest :=
            normalized_selections_are_non_redundant schema typeScope
              (Selection.filterFieldsWithResponseName fieldName rest)
          have hSkip := normalized_selections_are_non_redundant schema typeScope rest
          have hFind := find_fields_normalized_filtered_nil schema fieldName typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName with
          | none =>
              simp [Selection.normalizeSelections, hlookup, hSkip]
          | some field =>
              let merged :=
                subselections ++
                  Selection.mergeSelectionSets
                    (Selection.findValidFieldsWithResponseName schema.schema fieldName typeScope rest)
              by_cases hObj : schema.schema.isObjectType field.type.name
              · have hSub := normalized_selections_are_non_redundant schema field.type.name merged
                simp [Selection.normalizeSelections, hlookup, hObj, Selection.areNonRedundant,
                  Selection.responseName?, Selection.subselections, hFind, hSub, hRest, merged]
              · have hSub :
                    Selection.areNonRedundant
                        ((schema.schema.getPossibleTypes field.type.name).map
                          (fun ty =>
                            Selection.inlineFragment ty
                              (Selection.normalizeSelections schema.schema ty merged))) = true := by
                  apply map_inline_non_redundant
                  · exact SchemaLemmas.uniq_get_possible_types schema field.type.name
                  · intro ty _
                    exact normalized_selections_are_non_redundant schema ty merged
                simp [Selection.normalizeSelections, hlookup, hObj, Selection.areNonRedundant,
                  Selection.responseName?, Selection.subselections, hFind, hSub, hRest, merged]
      | nestedAliasedField alias fieldName args subselections =>
          have hRest :=
            normalized_selections_are_non_redundant schema typeScope
              (Selection.filterFieldsWithResponseName alias rest)
          have hSkip := normalized_selections_are_non_redundant schema typeScope rest
          have hFind := find_fields_normalized_filtered_nil schema alias typeScope rest
          cases hlookup : schema.schema.lookupFieldInType typeScope fieldName with
          | none =>
              simp [Selection.normalizeSelections, hlookup, hSkip]
          | some field =>
              let merged :=
                subselections ++
                  Selection.mergeSelectionSets
                    (Selection.findValidFieldsWithResponseName schema.schema alias typeScope rest)
              by_cases hObj : schema.schema.isObjectType field.type.name
              · have hSub := normalized_selections_are_non_redundant schema field.type.name merged
                simp [Selection.normalizeSelections, hlookup, hObj, Selection.areNonRedundant,
                  Selection.responseName?, Selection.subselections, hFind, hSub, hRest, merged]
              · have hSub :
                    Selection.areNonRedundant
                        ((schema.schema.getPossibleTypes field.type.name).map
                          (fun ty =>
                            Selection.inlineFragment ty
                              (Selection.normalizeSelections schema.schema ty merged))) = true := by
                  apply map_inline_non_redundant
                  · exact SchemaLemmas.uniq_get_possible_types schema field.type.name
                  · intro ty _
                    exact normalized_selections_are_non_redundant schema ty merged
                simp [Selection.normalizeSelections, hlookup, hObj, Selection.areNonRedundant,
                  Selection.responseName?, Selection.subselections, hFind, hSub, hRest, merged]
      | inlineFragment typeCondition subselections =>
          have hAppend := normalized_selections_are_non_redundant schema typeScope (subselections ++ rest)
          have hRest := normalized_selections_are_non_redundant schema typeScope rest
          cases hApply : Selection.doesFragmentTypeApply schema.schema typeScope typeCondition <;>
            simp [Selection.normalizeSelections, hApply, hAppend, hRest]
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    first
    | apply Selection.filterFieldsWithResponseName_lt_cons
    | apply Selection.mergeSelectionSets_bound_append_lt_nestedField
      exact Selection.findValidFieldsWithResponseName_le_size _ _ _ _
    | apply Selection.mergeSelectionSets_bound_append_lt_nestedAliasedField
      exact Selection.findValidFieldsWithResponseName_le_size _ _ _ _
    | apply Selection.selectionsSize_append_lt_inline_cons
    | apply Selection.selectionsSize_tail_lt_cons
    | omega

theorem normalized_selections_are_in_nf [BEq Scalar]
    (schema : WfGraphQLSchema) (typeScope : Name) (selections : List (Selection Scalar)) :
    Selection.areInNormalForm schema.schema
      (Selection.normalizeSelections schema.schema typeScope selections) = true := by
  unfold Selection.areInNormalForm
  simp [normalized_selections_are_grounded schema typeScope selections,
    normalized_selections_are_non_redundant schema typeScope selections]

theorem normalized_query_is_in_nf [BEq Scalar]
    (schema : WfGraphQLSchema) (query : Query Scalar) :
    (query.normalize schema.schema).isInNormalForm schema.schema = true := by
  unfold Query.normalize Query.isInNormalForm
  exact normalized_selections_are_in_nf schema schema.schema.queryType query.selectionSet

end QueryNormalFormLemmas
end Theory
end GraphCoQL
