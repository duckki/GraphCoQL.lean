import GraphCoQL.QuerySemantics
import GraphCoQL.Theory.GraphLemmas
import GraphCoQL.Theory.QueryNormalFormLemmas

namespace GraphCoQL
namespace Theory
namespace QuerySemanticsLemmas

theorem exec_frags_nil_func [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    (f : Name -> List (Selection Scalar) -> List (Selection Scalar))
    (objectTypes : List Name) (selections : List (Selection Scalar)) :
    List.uniqueBy id objectTypes = true ->
      objectTypes.all schema.schema.isObjectType = true ->
        node.type ∉ objectTypes ->
          GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
            (objectTypes.map fun typeCondition =>
              Selection.inlineFragment typeCondition (f typeCondition selections)) = [] := by
  induction objectTypes with
  | nil =>
      intro _ _ _
      simp [GraphQLGraph.executeSelections]
  | cons typeCondition rest ih =>
      intro huniq hall hnot
      have huniqRest : List.uniqueBy id rest = true := by
        simp [List.uniqueBy] at huniq
        exact huniq.2
      have hallMem :
          ∀ ty, ty ∈ typeCondition :: rest -> schema.schema.isObjectType ty = true := by
        simpa [List.all_eq_true] using hall
      have htypeObj : schema.schema.isObjectType typeCondition = true :=
        hallMem typeCondition (by simp)
      have hallRest : rest.all schema.schema.isObjectType = true := by
        rw [List.all_eq_true]
        intro ty hmem
        exact hallMem ty (List.mem_cons_of_mem typeCondition hmem)
      have hnotRest : node.type ∉ rest := by
        intro hmem
        exact hnot (List.mem_cons_of_mem typeCondition hmem)
      have hneqBool : (typeCondition != node.type) = true := by
        by_cases h : typeCondition = node.type
        · subst typeCondition
          exact False.elim (hnot (by simp))
        · simp [h]
      have hnotApply :
          Selection.doesFragmentTypeApply schema.schema node.type typeCondition = false :=
        QueryAuxLemmas.object_diff_name_N_applies schema node.type typeCondition htypeObj hneqBool
      have hRest := ih huniqRest hallRest hnotRest
      simp [GraphQLGraph.executeSelections, hnotApply, hRest]

private theorem exec_cat_frags_func_go [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    (f : Name -> List (Selection Scalar) -> List (Selection Scalar))
    (objectTypes : List Name)
    :
    (left right : List (Selection Scalar)) ->
    (∀ responseName typeCondition selections,
      Selection.filterFieldsWithResponseName responseName (f typeCondition selections) =
        f typeCondition (Selection.filterFieldsWithResponseName responseName selections)) ->
      List.uniqueBy id objectTypes = true ->
        objectTypes.all schema.schema.isObjectType = true ->
          node.type ∉ objectTypes ->
            GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
              (left ++ objectTypes.map fun typeCondition =>
                Selection.inlineFragment typeCondition (f typeCondition right)) =
              GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node left
  | [], right => by
      intro _ huniq hall hnot
      simpa [GraphQLGraph.executeSelections] using
        exec_frags_nil_func schema checkScalar coerce graph node f objectTypes right huniq hall hnot
  | selection :: rest, right => by
      intro hswap huniq hall hnot
      cases selection with
      | singleField fieldName args =>
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              have hRest :=
                exec_cat_frags_func_go schema checkScalar coerce graph node f objectTypes
                  rest right hswap huniq hall hnot
              simpa [GraphQLGraph.executeSelections, hlookup] using hRest
          | some field =>
              have hTail :
                  Selection.filterFieldsWithResponseName fieldName
                      (rest ++ objectTypes.map fun typeCondition =>
                        Selection.inlineFragment typeCondition (f typeCondition right)) =
                    Selection.filterFieldsWithResponseName fieldName rest ++
                      objectTypes.map fun typeCondition =>
                        Selection.inlineFragment typeCondition
                          (f typeCondition
                            (Selection.filterFieldsWithResponseName fieldName right)) := by
                rw [QueryAuxLemmas.filter_fields_with_response_name_cat]
                rw [QueryAuxLemmas.filter_map_inline_func]
                simp [hswap fieldName]
              have hRest :=
                exec_cat_frags_func_go schema checkScalar coerce graph node f objectTypes
                  (Selection.filterFieldsWithResponseName fieldName rest)
                  (Selection.filterFieldsWithResponseName fieldName right)
                  hswap huniq hall hnot
              simp [GraphQLGraph.executeSelections, hlookup, hTail, hRest]
      | singleAliasedField alias fieldName args =>
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              have hRest :=
                exec_cat_frags_func_go schema checkScalar coerce graph node f objectTypes
                  rest right hswap huniq hall hnot
              simpa [GraphQLGraph.executeSelections, hlookup] using hRest
          | some field =>
              have hTail :
                  Selection.filterFieldsWithResponseName alias
                      (rest ++ objectTypes.map fun typeCondition =>
                        Selection.inlineFragment typeCondition (f typeCondition right)) =
                    Selection.filterFieldsWithResponseName alias rest ++
                      objectTypes.map fun typeCondition =>
                        Selection.inlineFragment typeCondition
                          (f typeCondition
                            (Selection.filterFieldsWithResponseName alias right)) := by
                rw [QueryAuxLemmas.filter_fields_with_response_name_cat]
                rw [QueryAuxLemmas.filter_map_inline_func]
                simp [hswap alias]
              have hRest :=
                exec_cat_frags_func_go schema checkScalar coerce graph node f objectTypes
                  (Selection.filterFieldsWithResponseName alias rest)
                  (Selection.filterFieldsWithResponseName alias right)
                  hswap huniq hall hnot
              simp [GraphQLGraph.executeSelections, hlookup, hTail, hRest]
      | nestedField fieldName args subselections =>
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              have hRest :=
                exec_cat_frags_func_go schema checkScalar coerce graph node f objectTypes
                  rest right hswap huniq hall hnot
              simpa [GraphQLGraph.executeSelections, hlookup] using hRest
          | some field =>
              have hFind :
                  Selection.findValidFieldsWithResponseName schema.schema fieldName node.type
                      (rest ++ objectTypes.map fun typeCondition =>
                        Selection.inlineFragment typeCondition (f typeCondition right)) =
                    Selection.findValidFieldsWithResponseName schema.schema fieldName node.type rest := by
                rw [QueryAuxLemmas.find_valid_fields_with_response_name_cat]
                have hNil :=
                  QueryAuxLemmas.find_map_inline_nil_func schema f fieldName node.type
                    objectTypes right huniq hall hnot
                simp [hNil]
              have hTail :
                  Selection.filterFieldsWithResponseName fieldName
                      (rest ++ objectTypes.map fun typeCondition =>
                        Selection.inlineFragment typeCondition (f typeCondition right)) =
                    Selection.filterFieldsWithResponseName fieldName rest ++
                      objectTypes.map fun typeCondition =>
                        Selection.inlineFragment typeCondition
                          (f typeCondition
                            (Selection.filterFieldsWithResponseName fieldName right)) := by
                rw [QueryAuxLemmas.filter_fields_with_response_name_cat]
                rw [QueryAuxLemmas.filter_map_inline_func]
                simp [hswap fieldName]
              have hRest :=
                exec_cat_frags_func_go schema checkScalar coerce graph node f objectTypes
                  (Selection.filterFieldsWithResponseName fieldName rest)
                  (Selection.filterFieldsWithResponseName fieldName right)
                  hswap huniq hall hnot
              simp [GraphQLGraph.executeSelections, hlookup, hFind, hTail, hRest]
      | nestedAliasedField alias fieldName args subselections =>
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              have hRest :=
                exec_cat_frags_func_go schema checkScalar coerce graph node f objectTypes
                  rest right hswap huniq hall hnot
              simpa [GraphQLGraph.executeSelections, hlookup] using hRest
          | some field =>
              have hFind :
                  Selection.findValidFieldsWithResponseName schema.schema alias node.type
                      (rest ++ objectTypes.map fun typeCondition =>
                        Selection.inlineFragment typeCondition (f typeCondition right)) =
                    Selection.findValidFieldsWithResponseName schema.schema alias node.type rest := by
                rw [QueryAuxLemmas.find_valid_fields_with_response_name_cat]
                have hNil :=
                  QueryAuxLemmas.find_map_inline_nil_func schema f alias node.type
                    objectTypes right huniq hall hnot
                simp [hNil]
              have hTail :
                  Selection.filterFieldsWithResponseName alias
                      (rest ++ objectTypes.map fun typeCondition =>
                        Selection.inlineFragment typeCondition (f typeCondition right)) =
                    Selection.filterFieldsWithResponseName alias rest ++
                      objectTypes.map fun typeCondition =>
                        Selection.inlineFragment typeCondition
                          (f typeCondition
                            (Selection.filterFieldsWithResponseName alias right)) := by
                rw [QueryAuxLemmas.filter_fields_with_response_name_cat]
                rw [QueryAuxLemmas.filter_map_inline_func]
                simp [hswap alias]
              have hRest :=
                exec_cat_frags_func_go schema checkScalar coerce graph node f objectTypes
                  (Selection.filterFieldsWithResponseName alias rest)
                  (Selection.filterFieldsWithResponseName alias right)
                  hswap huniq hall hnot
              simp [GraphQLGraph.executeSelections, hlookup, hFind, hTail, hRest]
      | inlineFragment typeCondition subselections =>
          have hRest :=
            exec_cat_frags_func_go schema checkScalar coerce graph node f objectTypes
              rest right hswap huniq hall hnot
          have hAppend :=
            exec_cat_frags_func_go schema checkScalar coerce graph node f objectTypes
              (subselections ++ rest) right hswap huniq hall hnot
          cases hApply : Selection.doesFragmentTypeApply schema.schema node.type typeCondition
          · simp [GraphQLGraph.executeSelections, hApply, hRest]
          · simpa [GraphQLGraph.executeSelections, hApply, List.append_assoc] using hAppend
termination_by left right => Selection.selectionsSize left
decreasing_by
  all_goals
    simp_wf
    first
    | apply Selection.filterFieldsWithResponseName_lt_cons
    | apply Selection.selectionsSize_append_lt_inline_cons
    | apply Selection.selectionsSize_tail_lt_cons
    | omega

theorem exec_cat_frags_func [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    (f : Name -> List (Selection Scalar) -> List (Selection Scalar))
    (objectTypes : List Name) (left right : List (Selection Scalar)) :
    (∀ responseName typeCondition selections,
      Selection.filterFieldsWithResponseName responseName (f typeCondition selections) =
        f typeCondition (Selection.filterFieldsWithResponseName responseName selections)) ->
      List.uniqueBy id objectTypes = true ->
        objectTypes.all schema.schema.isObjectType = true ->
          node.type ∉ objectTypes ->
            GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
              (left ++ objectTypes.map fun typeCondition =>
                Selection.inlineFragment typeCondition (f typeCondition right)) =
              GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node left := by
  exact exec_cat_frags_func_go schema checkScalar coerce graph node f objectTypes
    left right

theorem exec_inlined_func [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    (f : Name -> List (Selection Scalar) -> List (Selection Scalar))
    (objectTypes : List Name) (selections : List (Selection Scalar)) :
    (∀ responseName typeCondition selections,
      Selection.filterFieldsWithResponseName responseName (f typeCondition selections) =
        f typeCondition (Selection.filterFieldsWithResponseName responseName selections)) ->
      List.uniqueBy id objectTypes = true ->
        objectTypes.all schema.schema.isObjectType = true ->
          node.type ∈ objectTypes ->
            GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
              (objectTypes.map fun typeCondition =>
                Selection.inlineFragment typeCondition (f typeCondition selections)) =
              GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                [Selection.inlineFragment node.type (f node.type selections)] := by
  induction objectTypes with
  | nil =>
      intro _ _ _ hin
      simp at hin
  | cons typeCondition rest ih =>
      intro hswap huniq hall hin
      have hNoAny : (rest.any fun ty => typeCondition == ty) = false := by
        cases h : rest.any (fun ty => typeCondition == ty) <;>
          simp [List.uniqueBy, h] at huniq ⊢
      have huniqRest : List.uniqueBy id rest = true := by
        cases h : rest.any (fun ty => typeCondition == ty)
        · simpa [List.uniqueBy, h] using huniq
        · simp [List.uniqueBy, h] at huniq
      have hHeadNotRest : typeCondition ∉ rest := by
        intro hmem
        have hany : (rest.any fun ty => typeCondition == ty) = true :=
          SchemaLemmas.list_any_eq_true_of_mem hmem (by simp)
        rw [hNoAny] at hany
        simp at hany
      have hallMem :
          ∀ ty, ty ∈ typeCondition :: rest -> schema.schema.isObjectType ty = true := by
        simpa [List.all_eq_true] using hall
      have htypeObj : schema.schema.isObjectType typeCondition = true :=
        hallMem typeCondition (by simp)
      have hallRest : rest.all schema.schema.isObjectType = true := by
        rw [List.all_eq_true]
        intro ty hmem
        exact hallMem ty (List.mem_cons_of_mem typeCondition hmem)
      simp at hin
      rcases hin with hEq | hinRest
      · subst typeCondition
        have hnotRest : node.type ∉ rest := by
          simpa using hHeadNotRest
        have hApply :
            Selection.doesFragmentTypeApply schema.schema node.type node.type = true :=
          QueryAuxLemmas.object_applies_to_itself schema node.type htypeObj
        have hCat :=
          exec_cat_frags_func schema checkScalar coerce graph node f rest
            (f node.type selections) selections hswap huniqRest hallRest hnotRest
        simpa [GraphQLGraph.executeSelections, hApply] using hCat
      · have hneqBool : (typeCondition != node.type) = true := by
          by_cases h : typeCondition = node.type
          · subst typeCondition
            exact False.elim (hHeadNotRest hinRest)
          · simp [h]
        have hnotApply :
            Selection.doesFragmentTypeApply schema.schema node.type typeCondition = false :=
          QueryAuxLemmas.object_diff_name_N_applies schema node.type typeCondition
            htypeObj hneqBool
        have hRest := ih hswap huniqRest hallRest hinRest
        simpa [GraphQLGraph.executeSelections, hnotApply] using hRest

theorem exec_filter_no_repeat [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    (responseName : Name)
    :
    (selections : List (Selection Scalar)) ->
    (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
      (Selection.filterFieldsWithResponseName responseName selections)).all
        (fun field => field.1 != responseName) = true
  | [] => by
      simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
        GraphQLGraph.executeSelections]
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          by_cases hfilter : fieldName = responseName
          · have hRest := exec_filter_no_repeat schema checkScalar coerce graph node responseName rest
            have hRestAux :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux responseName rest)).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using hRest
            simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, hfilter] using hRestAux
          · have hName : (fieldName != responseName) = true := by
              simp [hfilter]
            have hRest := exec_filter_no_repeat schema checkScalar coerce graph node responseName rest
            have hRestAux :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux responseName rest)).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using hRest
            have hTail :=
              exec_filter_no_repeat schema checkScalar coerce graph node responseName
                (Selection.filterFieldsWithResponseName fieldName rest)
            have hSwap :
                Selection.filterFieldsWithResponseName fieldName
                    (Selection.filterFieldsWithResponseName responseName rest) =
                  Selection.filterFieldsWithResponseName responseName
                    (Selection.filterFieldsWithResponseName fieldName rest) := by
              exact QueryAuxLemmas.filter_swap fieldName responseName rest
            have hTailAux :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux responseName
                    (Selection.filterFieldsWithResponseNameAux fieldName rest))).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using hTail
            have hTailActual :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux fieldName
                    (Selection.filterFieldsWithResponseNameAux responseName rest))).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using
                (show
                  (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                    (Selection.filterFieldsWithResponseName fieldName
                      (Selection.filterFieldsWithResponseName responseName rest))).all
                      (fun field => field.1 != responseName) = true from by
                    simpa [hSwap] using hTail)
            cases hlookup : schema.schema.lookupFieldInType node.type fieldName
            · simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
                Selection.responseName?, GraphQLGraph.executeSelections, hfilter, hlookup] using hRestAux
            · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
                Selection.responseName?, GraphQLGraph.executeSelections, hfilter, hName, hlookup,
                hTailActual]
      | singleAliasedField alias fieldName args =>
          by_cases hfilter : alias = responseName
          · have hRest := exec_filter_no_repeat schema checkScalar coerce graph node responseName rest
            have hRestAux :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux responseName rest)).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using hRest
            simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, hfilter] using hRestAux
          · have hName : (alias != responseName) = true := by
              simp [hfilter]
            have hRest := exec_filter_no_repeat schema checkScalar coerce graph node responseName rest
            have hRestAux :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux responseName rest)).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using hRest
            have hTail :=
              exec_filter_no_repeat schema checkScalar coerce graph node responseName
                (Selection.filterFieldsWithResponseName alias rest)
            have hSwap :
                Selection.filterFieldsWithResponseName alias
                    (Selection.filterFieldsWithResponseName responseName rest) =
                  Selection.filterFieldsWithResponseName responseName
                    (Selection.filterFieldsWithResponseName alias rest) := by
              exact QueryAuxLemmas.filter_swap alias responseName rest
            have hTailActual :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux alias
                    (Selection.filterFieldsWithResponseNameAux responseName rest))).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using
                (show
                  (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                    (Selection.filterFieldsWithResponseName alias
                      (Selection.filterFieldsWithResponseName responseName rest))).all
                      (fun field => field.1 != responseName) = true from by
                    simpa [hSwap] using hTail)
            cases hlookup : schema.schema.lookupFieldInType node.type fieldName
            · simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
                Selection.responseName?, GraphQLGraph.executeSelections, hfilter, hlookup] using hRestAux
            · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
                Selection.responseName?, GraphQLGraph.executeSelections, hfilter, hName, hlookup,
                hTailActual]
      | nestedField fieldName args subselections =>
          by_cases hfilter : fieldName = responseName
          · have hRest := exec_filter_no_repeat schema checkScalar coerce graph node responseName rest
            have hRestAux :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux responseName rest)).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using hRest
            simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, hfilter] using hRestAux
          · have hName : (fieldName != responseName) = true := by
              simp [hfilter]
            have hRest := exec_filter_no_repeat schema checkScalar coerce graph node responseName rest
            have hRestAux :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux responseName rest)).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using hRest
            have hTail :=
              exec_filter_no_repeat schema checkScalar coerce graph node responseName
                (Selection.filterFieldsWithResponseName fieldName rest)
            have hSwap :
                Selection.filterFieldsWithResponseName fieldName
                    (Selection.filterFieldsWithResponseName responseName rest) =
                  Selection.filterFieldsWithResponseName responseName
                    (Selection.filterFieldsWithResponseName fieldName rest) := by
              exact QueryAuxLemmas.filter_swap fieldName responseName rest
            have hTailActual :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux fieldName
                    (Selection.filterFieldsWithResponseNameAux responseName rest))).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using
                (show
                  (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                    (Selection.filterFieldsWithResponseName fieldName
                      (Selection.filterFieldsWithResponseName responseName rest))).all
                      (fun field => field.1 != responseName) = true from by
                    simpa [hSwap] using hTail)
            cases hlookup : schema.schema.lookupFieldInType node.type fieldName
            · simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
                Selection.responseName?, GraphQLGraph.executeSelections, hfilter, hlookup] using hRestAux
            · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
                Selection.responseName?, GraphQLGraph.executeSelections, hfilter, hName, hlookup,
                hTailActual]
      | nestedAliasedField alias fieldName args subselections =>
          by_cases hfilter : alias = responseName
          · have hRest := exec_filter_no_repeat schema checkScalar coerce graph node responseName rest
            have hRestAux :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux responseName rest)).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using hRest
            simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              Selection.responseName?, hfilter] using hRestAux
          · have hName : (alias != responseName) = true := by
              simp [hfilter]
            have hRest := exec_filter_no_repeat schema checkScalar coerce graph node responseName rest
            have hRestAux :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux responseName rest)).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using hRest
            have hTail :=
              exec_filter_no_repeat schema checkScalar coerce graph node responseName
                (Selection.filterFieldsWithResponseName alias rest)
            have hSwap :
                Selection.filterFieldsWithResponseName alias
                    (Selection.filterFieldsWithResponseName responseName rest) =
                  Selection.filterFieldsWithResponseName responseName
                    (Selection.filterFieldsWithResponseName alias rest) := by
              exact QueryAuxLemmas.filter_swap alias responseName rest
            have hTailActual :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux alias
                    (Selection.filterFieldsWithResponseNameAux responseName rest))).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using
                (show
                  (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                    (Selection.filterFieldsWithResponseName alias
                      (Selection.filterFieldsWithResponseName responseName rest))).all
                      (fun field => field.1 != responseName) = true from by
                    simpa [hSwap] using hTail)
            cases hlookup : schema.schema.lookupFieldInType node.type fieldName
            · simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
                Selection.responseName?, GraphQLGraph.executeSelections, hfilter, hlookup] using hRestAux
            · simp [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
                Selection.responseName?, GraphQLGraph.executeSelections, hfilter, hName, hlookup,
                hTailActual]
      | inlineFragment typeCondition subselections =>
          have hRest := exec_filter_no_repeat schema checkScalar coerce graph node responseName rest
          have hAppend :=
            exec_filter_no_repeat schema checkScalar coerce graph node responseName
              (subselections ++ rest)
          have hFilterAppend :=
            QueryAuxLemmas.filter_fields_with_response_name_cat responseName subselections rest
          have hFilterAppendAux :
              Selection.filterFieldsWithResponseNameAux responseName (subselections ++ rest) =
                Selection.filterFieldsWithResponseNameAux responseName subselections ++
                  Selection.filterFieldsWithResponseNameAux responseName rest := by
            simpa [Selection.filterFieldsWithResponseName] using hFilterAppend
          cases hApply : Selection.doesFragmentTypeApply schema.schema node.type typeCondition
          · have hRestAux :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux responseName rest)).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using hRest
            simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              GraphQLGraph.executeSelections, hApply] using hRestAux
          · have hAppendAux :
                (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseNameAux responseName (subselections ++ rest))).all
                    (fun field => field.1 != responseName) = true := by
              simpa [Selection.filterFieldsWithResponseName] using hAppend
            simpa [Selection.filterFieldsWithResponseName, Selection.filterFieldsWithResponseNameAux,
              GraphQLGraph.executeSelections, hApply, hFilterAppendAux] using hAppendAux
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    first
    | apply Selection.filterFieldsWithResponseName_lt_cons
    | apply Selection.selectionsSize_append_lt_inline_cons
    | apply Selection.selectionsSize_tail_lt_cons
    | omega

theorem completed_value_are_non_redundant [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (fieldType : GType)
    (value : Option (Value Scalar)) :
    (GraphQLGraph.completeValue schema.schema checkScalar coerce fieldType value).isNonRedundant = true := by
  induction fieldType generalizing value with
  | named name =>
      cases value with
      | none =>
          simp [GraphQLGraph.completeValue, ResponseValue.isNonRedundant]
      | some value =>
          cases value with
          | scalar scalar =>
              by_cases hvalid : checkScalar schema.schema name (coerce scalar) <;>
                simp [GraphQLGraph.completeValue, hvalid, ResponseValue.isNonRedundant]
          | list values =>
              simp [GraphQLGraph.completeValue, ResponseValue.isNonRedundant]
  | list elemTy ih =>
      cases value with
      | none =>
          simp [GraphQLGraph.completeValue, ResponseValue.isNonRedundant]
      | some value =>
          cases value with
          | scalar scalar =>
              simp [GraphQLGraph.completeValue, ResponseValue.isNonRedundant]
          | list values =>
              induction values with
              | nil =>
                  simp [GraphQLGraph.completeValue, ResponseValue.isNonRedundant,
                    ResponseValue.valuesAreNonRedundant]
              | cons value rest ihRest =>
                  have hValue := ih (some value)
                  have hRestValues :
                      ResponseValue.valuesAreNonRedundant
                          (rest.map fun value =>
                            GraphQLGraph.completeValue schema.schema checkScalar coerce elemTy
                              (some value)) = true := by
                    simpa [GraphQLGraph.completeValue, ResponseValue.isNonRedundant] using ihRest
                  simp [GraphQLGraph.completeValue, ResponseValue.isNonRedundant,
                    ResponseValue.valuesAreNonRedundant, hValue, hRestValues]

theorem response_no_any_of_all_bne [BEq Scalar]
    (responseName : Name) :
    (fields : List (Name × ResponseValue Scalar)) ->
    fields.all (fun field => field.1 != responseName) = true ->
      (fields.any fun field => responseName == field.1) = false
  | [] => by
      intro _
      simp
  | (fieldName, value) :: rest => by
      intro hall
      simp at hall
      have hhead : (responseName == fieldName) = false := by
        by_cases h : responseName = fieldName
        · exact False.elim (hall.1 h.symm)
        · simp [h]
      have hrestAll : (rest.all fun field => field.1 != responseName) = true := by
        rw [List.all_eq_true]
        intro field hmem
        cases field with
        | mk restName restValue =>
            have hneq : restName ≠ responseName := hall.2 restName restValue hmem
            simpa [hneq]
      have hrest := response_no_any_of_all_bne responseName rest hrestAll
      simp [hhead, hrest]

theorem response_unique_cons [BEq Scalar]
    (responseName : Name) (value : ResponseValue Scalar)
    (fields : List (Name × ResponseValue Scalar)) :
    fields.all (fun field => field.1 != responseName) = true ->
      List.uniqueBy Prod.fst fields = true ->
        List.uniqueBy Prod.fst ((responseName, value) :: fields) = true := by
  intro hall huniq
  have hNoAny := response_no_any_of_all_bne responseName fields hall
  simp [List.uniqueBy, hNoAny, huniq]

theorem exec_non_redundant [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    :
    (selections : List (Selection Scalar)) ->
    ResponseValue.isNonRedundant
      (.object (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node selections)) = true
  | [] => by
      simp [GraphQLGraph.executeSelections, ResponseValue.isNonRedundant,
        ResponseValue.fieldsAreNonRedundant, List.uniqueBy]
  | selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          have hSkip := exec_non_redundant schema checkScalar coerce graph node rest
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              simpa [GraphQLGraph.executeSelections, hlookup] using hSkip
          | some field =>
              let tail :=
                GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseName fieldName rest)
              have hTailObj :=
                exec_non_redundant schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseName fieldName rest)
              have hTailParts :
                  ResponseValue.fieldsAreNonRedundant tail = true ∧
                    List.uniqueBy Prod.fst tail = true := by
                simpa [ResponseValue.isNonRedundant, tail] using hTailObj
              let response :=
                GraphQLGraph.completeValue schema.schema checkScalar coerce field.type
                  (GraphQLGraph.property node { name := fieldName, args := args })
              have hHead : response.isNonRedundant = true := by
                exact completed_value_are_non_redundant schema checkScalar coerce field.type
                  (GraphQLGraph.property node { name := fieldName, args := args })
              have hNoRepeat :=
                exec_filter_no_repeat schema checkScalar coerce graph node fieldName rest
              have hUnique : List.uniqueBy Prod.fst ((fieldName, response) :: tail) = true :=
                response_unique_cons fieldName response tail hNoRepeat hTailParts.2
              simp [GraphQLGraph.executeSelections, hlookup, ResponseValue.isNonRedundant,
                ResponseValue.fieldsAreNonRedundant, hHead, hTailParts.1, hUnique, response, tail]
      | singleAliasedField alias fieldName args =>
          have hSkip := exec_non_redundant schema checkScalar coerce graph node rest
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              simpa [GraphQLGraph.executeSelections, hlookup] using hSkip
          | some field =>
              let tail :=
                GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseName alias rest)
              have hTailObj :=
                exec_non_redundant schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseName alias rest)
              have hTailParts :
                  ResponseValue.fieldsAreNonRedundant tail = true ∧
                    List.uniqueBy Prod.fst tail = true := by
                simpa [ResponseValue.isNonRedundant, tail] using hTailObj
              let response :=
                GraphQLGraph.completeValue schema.schema checkScalar coerce field.type
                  (GraphQLGraph.property node { name := fieldName, args := args })
              have hHead : response.isNonRedundant = true := by
                exact completed_value_are_non_redundant schema checkScalar coerce field.type
                  (GraphQLGraph.property node { name := fieldName, args := args })
              have hNoRepeat :=
                exec_filter_no_repeat schema checkScalar coerce graph node alias rest
              have hUnique : List.uniqueBy Prod.fst ((alias, response) :: tail) = true :=
                response_unique_cons alias response tail hNoRepeat hTailParts.2
              simp [GraphQLGraph.executeSelections, hlookup, ResponseValue.isNonRedundant,
                ResponseValue.fieldsAreNonRedundant, hHead, hTailParts.1, hUnique, response, tail]
      | nestedField fieldName args subselections =>
          have hSkip := exec_non_redundant schema checkScalar coerce graph node rest
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              simpa [GraphQLGraph.executeSelections, hlookup] using hSkip
          | some field =>
              let fieldsWithName :=
                Selection.findValidFieldsWithResponseName schema.schema fieldName node.type rest
              let merged := subselections ++ Selection.mergeSelectionSets fieldsWithName
              let tail :=
                GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseName fieldName rest)
              have hTailObj :=
                exec_non_redundant schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseName fieldName rest)
              have hTailParts :
                  ResponseValue.fieldsAreNonRedundant tail = true ∧
                    List.uniqueBy Prod.fst tail = true := by
                simpa [ResponseValue.isNonRedundant, tail] using hTailObj
              have hNoRepeat :=
                exec_filter_no_repeat schema checkScalar coerce graph node fieldName rest
              cases htype : field.type with
              | named name =>
                  cases hhead : (GraphQLGraph.neighborsWithLabel node { name := fieldName, args := args } graph.edges).head? with
                  | none =>
                      let response : ResponseValue Scalar := .leaf none
                      have hHead : response.isNonRedundant = true := by
                        simp [response, ResponseValue.isNonRedundant]
                      have hUnique : List.uniqueBy Prod.fst ((fieldName, response) :: tail) = true :=
                        response_unique_cons fieldName response tail hNoRepeat hTailParts.2
                      simp [GraphQLGraph.executeSelections, hlookup, htype, hhead,
                        ResponseValue.isNonRedundant, ResponseValue.fieldsAreNonRedundant,
                        hHead, hTailParts.1, hUnique, fieldsWithName, merged, tail, response]
                  | some neighbor =>
                      let response : ResponseValue Scalar :=
                        .object (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph neighbor merged)
                      have hNeighbor :=
                        exec_non_redundant schema checkScalar coerce graph neighbor merged
                      have hNeighborParts :
                          ResponseValue.fieldsAreNonRedundant
                              (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph neighbor merged) =
                            true ∧
                            List.uniqueBy Prod.fst
                              (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph neighbor merged) =
                            true := by
                        simpa [ResponseValue.isNonRedundant] using hNeighbor
                      have hHead : response.isNonRedundant = true := by
                        simpa [response] using hNeighbor
                      have hUnique : List.uniqueBy Prod.fst ((fieldName, response) :: tail) = true :=
                        response_unique_cons fieldName response tail hNoRepeat hTailParts.2
                      simp [GraphQLGraph.executeSelections, hlookup, htype, hhead,
                        ResponseValue.isNonRedundant, ResponseValue.fieldsAreNonRedundant,
                        hHead, hNeighborParts.1, hNeighborParts.2, hTailParts.1, hUnique,
                        fieldsWithName, merged, tail, response]
              | list elemTy =>
                  let neighbors :=
                    GraphQLGraph.neighborsWithLabel node { name := fieldName, args := args } graph.edges
                  let response : ResponseValue Scalar :=
                    .array (neighbors.map fun neighbor =>
                      ResponseValue.object
                        (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph neighbor merged))
                  have hValues :
                      ResponseValue.valuesAreNonRedundant
                        (neighbors.map fun neighbor =>
                          ResponseValue.object
                            (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph neighbor merged)) =
                        true := by
                    induction neighbors with
                    | nil =>
                        simp [ResponseValue.valuesAreNonRedundant]
                    | cons neighbor restNeighbors ihNeighbors =>
                        have hNeighbor :=
                          exec_non_redundant schema checkScalar coerce graph neighbor merged
                        simp [ResponseValue.valuesAreNonRedundant, hNeighbor, ihNeighbors]
                  have hHead : response.isNonRedundant = true := by
                    simp [response, ResponseValue.isNonRedundant, hValues, neighbors]
                  have hValuesActual :
                      ResponseValue.valuesAreNonRedundant
                        ((GraphQLGraph.neighborsWithLabel node { name := fieldName, args := args } graph.edges).map
                          fun neighbor =>
                            ResponseValue.object
                              (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph neighbor
                                (subselections ++
                                  Selection.mergeSelectionSets
                                    (Selection.findValidFieldsWithResponseName schema.schema fieldName node.type rest)))) =
                        true := by
                    simpa [neighbors, merged, fieldsWithName] using hValues
                  have hUnique : List.uniqueBy Prod.fst ((fieldName, response) :: tail) = true :=
                    response_unique_cons fieldName response tail hNoRepeat hTailParts.2
                  simp [GraphQLGraph.executeSelections, hlookup, htype,
                    ResponseValue.isNonRedundant, ResponseValue.fieldsAreNonRedundant,
                    hHead, hValuesActual, hTailParts.1, hUnique, fieldsWithName, merged, tail,
                    response, neighbors]
      | nestedAliasedField alias fieldName args subselections =>
          have hSkip := exec_non_redundant schema checkScalar coerce graph node rest
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              simpa [GraphQLGraph.executeSelections, hlookup] using hSkip
          | some field =>
              let fieldsWithName :=
                Selection.findValidFieldsWithResponseName schema.schema alias node.type rest
              let merged := subselections ++ Selection.mergeSelectionSets fieldsWithName
              let tail :=
                GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseName alias rest)
              have hTailObj :=
                exec_non_redundant schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseName alias rest)
              have hTailParts :
                  ResponseValue.fieldsAreNonRedundant tail = true ∧
                    List.uniqueBy Prod.fst tail = true := by
                simpa [ResponseValue.isNonRedundant, tail] using hTailObj
              have hNoRepeat :=
                exec_filter_no_repeat schema checkScalar coerce graph node alias rest
              cases htype : field.type with
              | named name =>
                  cases hhead : (GraphQLGraph.neighborsWithLabel node { name := fieldName, args := args } graph.edges).head? with
                  | none =>
                      let response : ResponseValue Scalar := .leaf none
                      have hHead : response.isNonRedundant = true := by
                        simp [response, ResponseValue.isNonRedundant]
                      have hUnique : List.uniqueBy Prod.fst ((alias, response) :: tail) = true :=
                        response_unique_cons alias response tail hNoRepeat hTailParts.2
                      simp [GraphQLGraph.executeSelections, hlookup, htype, hhead,
                        ResponseValue.isNonRedundant, ResponseValue.fieldsAreNonRedundant,
                        hHead, hTailParts.1, hUnique, fieldsWithName, merged, tail, response]
                  | some neighbor =>
                      let response : ResponseValue Scalar :=
                        .object (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph neighbor merged)
                      have hNeighbor :=
                        exec_non_redundant schema checkScalar coerce graph neighbor merged
                      have hNeighborParts :
                          ResponseValue.fieldsAreNonRedundant
                              (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph neighbor merged) =
                            true ∧
                            List.uniqueBy Prod.fst
                              (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph neighbor merged) =
                            true := by
                        simpa [ResponseValue.isNonRedundant] using hNeighbor
                      have hHead : response.isNonRedundant = true := by
                        simpa [response] using hNeighbor
                      have hUnique : List.uniqueBy Prod.fst ((alias, response) :: tail) = true :=
                        response_unique_cons alias response tail hNoRepeat hTailParts.2
                      simp [GraphQLGraph.executeSelections, hlookup, htype, hhead,
                        ResponseValue.isNonRedundant, ResponseValue.fieldsAreNonRedundant,
                        hHead, hNeighborParts.1, hNeighborParts.2, hTailParts.1, hUnique,
                        fieldsWithName, merged, tail, response]
              | list elemTy =>
                  let neighbors :=
                    GraphQLGraph.neighborsWithLabel node { name := fieldName, args := args } graph.edges
                  let response : ResponseValue Scalar :=
                    .array (neighbors.map fun neighbor =>
                      ResponseValue.object
                        (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph neighbor merged))
                  have hValues :
                      ResponseValue.valuesAreNonRedundant
                        (neighbors.map fun neighbor =>
                          ResponseValue.object
                            (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph neighbor merged)) =
                        true := by
                    induction neighbors with
                    | nil =>
                        simp [ResponseValue.valuesAreNonRedundant]
                    | cons neighbor restNeighbors ihNeighbors =>
                        have hNeighbor :=
                          exec_non_redundant schema checkScalar coerce graph neighbor merged
                        simp [ResponseValue.valuesAreNonRedundant, hNeighbor, ihNeighbors]
                  have hHead : response.isNonRedundant = true := by
                    simp [response, ResponseValue.isNonRedundant, hValues, neighbors]
                  have hValuesActual :
                      ResponseValue.valuesAreNonRedundant
                        ((GraphQLGraph.neighborsWithLabel node { name := fieldName, args := args } graph.edges).map
                          fun neighbor =>
                            ResponseValue.object
                              (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph neighbor
                                (subselections ++
                                  Selection.mergeSelectionSets
                                    (Selection.findValidFieldsWithResponseName schema.schema alias node.type rest)))) =
                        true := by
                    simpa [neighbors, merged, fieldsWithName] using hValues
                  have hUnique : List.uniqueBy Prod.fst ((alias, response) :: tail) = true :=
                    response_unique_cons alias response tail hNoRepeat hTailParts.2
                  simp [GraphQLGraph.executeSelections, hlookup, htype,
                    ResponseValue.isNonRedundant, ResponseValue.fieldsAreNonRedundant,
                    hHead, hValuesActual, hTailParts.1, hUnique, fieldsWithName, merged, tail,
                    response, neighbors]
      | inlineFragment typeCondition subselections =>
          have hRest := exec_non_redundant schema checkScalar coerce graph node rest
          have hAppend := exec_non_redundant schema checkScalar coerce graph node (subselections ++ rest)
          cases hApply : Selection.doesFragmentTypeApply schema.schema node.type typeCondition
          · simpa [GraphQLGraph.executeSelections, hApply] using hRest
          · simpa [GraphQLGraph.executeSelections, hApply] using hAppend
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

private theorem possible_types_all_objects
    (schema : WfGraphQLSchema) (ty : Name) :
    (schema.schema.getPossibleTypes ty).all schema.schema.isObjectType = true := by
  rw [List.all_eq_true]
  intro possible hmem
  exact SchemaLemmas.in_possible_types_is_object schema ty possible hmem

private theorem normalize_selections_preserves_semantics_go [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (checkValue : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph.ConformedGraph schema checkValue)
    :
    (node : Node Scalar) ->
    (selections : List (Selection Scalar)) ->
      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph node
        (Selection.normalizeSelections schema.schema node.type selections) =
      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph node selections
  | node, [] => by
      simp [Selection.normalizeSelections, GraphQLGraph.executeSelections]
  | node, selection :: rest => by
      cases selection with
      | singleField fieldName args =>
          have hSkip :=
            normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph
              node rest
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              simpa [Selection.normalizeSelections, GraphQLGraph.executeSelections, hlookup] using hSkip
          | some field =>
              have hRest :=
                normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph
                  node (Selection.filterFieldsWithResponseName fieldName rest)
              have hTailNorm :
                  Selection.filterFieldsWithResponseName fieldName
                      (Selection.normalizeSelections schema.schema node.type
                        (Selection.filterFieldsWithResponseName fieldName rest)) =
                    Selection.normalizeSelections schema.schema node.type
                      (Selection.filterFieldsWithResponseName fieldName rest) := by
                have hSwap :=
                  QueryNormalFormLemmas.filter_normalize_swap schema fieldName node.type
                    (Selection.filterFieldsWithResponseName fieldName rest)
                have hAbsorb := QueryAuxLemmas.filter_filter_absorb fieldName rest
                simpa [hAbsorb] using hSwap
              simp [Selection.normalizeSelections, GraphQLGraph.executeSelections, hlookup,
                hTailNorm, hRest]
      | singleAliasedField alias fieldName args =>
          have hSkip :=
            normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph
              node rest
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              simpa [Selection.normalizeSelections, GraphQLGraph.executeSelections, hlookup] using hSkip
          | some field =>
              have hRest :=
                normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph
                  node (Selection.filterFieldsWithResponseName alias rest)
              have hTailNorm :
                  Selection.filterFieldsWithResponseName alias
                      (Selection.normalizeSelections schema.schema node.type
                        (Selection.filterFieldsWithResponseName alias rest)) =
                    Selection.normalizeSelections schema.schema node.type
                      (Selection.filterFieldsWithResponseName alias rest) := by
                have hSwap :=
                  QueryNormalFormLemmas.filter_normalize_swap schema alias node.type
                    (Selection.filterFieldsWithResponseName alias rest)
                have hAbsorb := QueryAuxLemmas.filter_filter_absorb alias rest
                simpa [hAbsorb] using hSwap
              simp [Selection.normalizeSelections, GraphQLGraph.executeSelections, hlookup,
                hTailNorm, hRest]
      | nestedField fieldName args subselections =>
          have hSkip :=
            normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph
              node rest
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              simpa [Selection.normalizeSelections, GraphQLGraph.executeSelections, hlookup] using hSkip
          | some field =>
              let label : Label Scalar := { name := fieldName, args := args }
              let fieldsWithName :=
                Selection.findValidFieldsWithResponseName schema.schema fieldName node.type rest
              let merged := subselections ++ Selection.mergeSelectionSets fieldsWithName
              have hRest :=
                normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph
                  node (Selection.filterFieldsWithResponseName fieldName rest)
              have hTailNorm :
                  Selection.filterFieldsWithResponseName fieldName
                      (Selection.normalizeSelections schema.schema node.type
                        (Selection.filterFieldsWithResponseName fieldName rest)) =
                    Selection.normalizeSelections schema.schema node.type
                      (Selection.filterFieldsWithResponseName fieldName rest) := by
                have hSwap :=
                  QueryNormalFormLemmas.filter_normalize_swap schema fieldName node.type
                    (Selection.filterFieldsWithResponseName fieldName rest)
                have hAbsorb := QueryAuxLemmas.filter_filter_absorb fieldName rest
                simpa [hAbsorb] using hSwap
              have hFindNormNil :
                  Selection.findValidFieldsWithResponseName schema.schema fieldName node.type
                      (Selection.normalizeSelections schema.schema node.type
                        (Selection.filterFieldsWithResponseName fieldName rest)) = [] := by
                have hFindFields :=
                  QueryNormalFormLemmas.find_fields_normalized_filtered_nil schema fieldName node.type rest
                exact QueryAuxLemmas.find_queries_nil_if_find_fields_nil schema node.type fieldName
                  (Selection.normalizeSelections schema.schema node.type
                    (Selection.filterFieldsWithResponseName fieldName rest)) hFindFields
              by_cases hObj : schema.schema.isObjectType field.type.name = true
              · have hNeighborObject
                    (neighbor : Node Scalar)
                    (hmem : neighbor ∈ GraphQLGraph.neighborsWithLabel node label graph.graph.edges) :
                    GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor
                        (Selection.normalizeSelections schema.schema field.type.name merged) =
                      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor merged := by
                  have hNeighborTypePossible :=
                    GraphLemmas.neighbors_are_subtype_of_field schema checkValue graph node label field
                      hlookup neighbor hmem
                  have hNeighborType : neighbor.type = field.type.name :=
                    SchemaLemmas.in_object_possible_types schema.schema neighbor.type field.type.name
                      hObj hNeighborTypePossible
                  have hSub :=
                    normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph
                      neighbor merged
                  simpa [hNeighborType] using hSub
                cases htype : field.type with
                | named name =>
                    have hObjName : schema.schema.isObjectType name = true := by
                      simpa [htype, GType.name] using hObj
                    cases hhead :
                        (GraphQLGraph.neighborsWithLabel node label graph.graph.edges).head? with
                    | none =>
                        simp [Selection.normalizeSelections, GraphQLGraph.executeSelections, hlookup,
                          hObj, htype, hhead, hTailNorm, hFindNormNil, hRest, fieldsWithName,
                          merged, label, Selection.mergeSelectionSets]
                    | some neighbor =>
                        have hNeighborMem :
                            neighbor ∈ GraphQLGraph.neighborsWithLabel node label graph.graph.edges := by
                          cases hs : GraphQLGraph.neighborsWithLabel node label graph.graph.edges with
                          | nil =>
                              simp [hs] at hhead
                          | cons head tail =>
                              simp [hs] at hhead
                              subst neighbor
                              simp [hs]
                        have hNeighbor := hNeighborObject neighbor hNeighborMem
                        simpa [Selection.normalizeSelections, GraphQLGraph.executeSelections,
                          hlookup, hObjName, htype, hhead, hTailNorm, hFindNormNil, hRest,
                          fieldsWithName, merged, label, GType.name, Selection.mergeSelectionSets]
                          using hNeighbor
                | list elemTy =>
                    have hObjList : schema.schema.isObjectType elemTy.name = true := by
                      simpa [htype, GType.name] using hObj
                    simp [Selection.normalizeSelections, GraphQLGraph.executeSelections, hlookup,
                      hObj, htype, hTailNorm, hFindNormNil, hRest, fieldsWithName, merged,
                      label, Selection.mergeSelectionSets]
                    intro neighbor hmem
                    simpa [htype, GType.name, hObjList, fieldsWithName, merged,
                      Selection.mergeSelectionSets] using hNeighborObject neighbor hmem
              · have hObjFalse : schema.schema.isObjectType field.type.name = false := by
                  cases h : schema.schema.isObjectType field.type.name <;> simp [h] at hObj ⊢
                have hNeighborInline
                    (neighbor : Node Scalar)
                    (hmem : neighbor ∈ GraphQLGraph.neighborsWithLabel node label graph.graph.edges) :
                    GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor
                        ((schema.schema.getPossibleTypes field.type.name).map fun ty =>
                          Selection.inlineFragment ty
                            (Selection.normalizeSelections schema.schema ty merged)) =
                      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor merged := by
                  have hNeighborTypePossible :=
                    GraphLemmas.neighbors_are_subtype_of_field schema checkValue graph node label field
                      hlookup neighbor hmem
                  have hNeighborObj :=
                    SchemaLemmas.in_possible_types_is_object schema field.type.name neighbor.type
                      hNeighborTypePossible
                  have hApplySelf :=
                    QueryAuxLemmas.object_applies_to_itself schema neighbor.type hNeighborObj
                  have hInlined :=
                    exec_inlined_func schema checkScalar coerce graph.graph neighbor
                      (fun ty selections => Selection.normalizeSelections schema.schema ty selections)
                      (schema.schema.getPossibleTypes field.type.name) merged
                      (by
                        intro responseName typeCondition selections
                        exact QueryNormalFormLemmas.filter_normalize_swap schema responseName
                          typeCondition selections)
                      (SchemaLemmas.uniq_get_possible_types schema field.type.name)
                      (possible_types_all_objects schema field.type.name)
                      hNeighborTypePossible
                  have hSub :=
                    normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph
                      neighbor merged
                  calc
                    GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor
                        ((schema.schema.getPossibleTypes field.type.name).map fun ty =>
                          Selection.inlineFragment ty
                            (Selection.normalizeSelections schema.schema ty merged)) =
                      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor
                        [Selection.inlineFragment neighbor.type
                          (Selection.normalizeSelections schema.schema neighbor.type merged)] := hInlined
                    _ =
                      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor
                        (Selection.normalizeSelections schema.schema neighbor.type merged) := by
                        simp [GraphQLGraph.executeSelections, hApplySelf]
                    _ =
                      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor
                        merged := hSub
                cases htype : field.type with
                | named name =>
                    have hObjNameFalse : schema.schema.isObjectType name = false := by
                      simpa [htype, GType.name] using hObjFalse
                    cases hhead :
                        (GraphQLGraph.neighborsWithLabel node label graph.graph.edges).head? with
                    | none =>
                        simp [Selection.normalizeSelections, GraphQLGraph.executeSelections, hlookup,
                          hObjFalse, htype, hhead, hTailNorm, hFindNormNil, hRest, fieldsWithName,
                          merged, label, Selection.mergeSelectionSets]
                    | some neighbor =>
                        have hNeighborMem :
                            neighbor ∈ GraphQLGraph.neighborsWithLabel node label graph.graph.edges := by
                          cases hs : GraphQLGraph.neighborsWithLabel node label graph.graph.edges with
                          | nil =>
                              simp [hs] at hhead
                          | cons head tail =>
                              simp [hs] at hhead
                              subst neighbor
                              simp [hs]
                        have hNeighbor := hNeighborInline neighbor hNeighborMem
                        simpa [Selection.normalizeSelections, GraphQLGraph.executeSelections,
                          hlookup, hObjNameFalse, htype, hhead, hTailNorm, hFindNormNil, hRest,
                          fieldsWithName, merged, label, GType.name, Selection.mergeSelectionSets]
                          using hNeighbor
                | list elemTy =>
                    have hObjListFalse : schema.schema.isObjectType elemTy.name = false := by
                      simpa [htype, GType.name] using hObjFalse
                    simp [Selection.normalizeSelections, GraphQLGraph.executeSelections, hlookup,
                      hObjFalse, htype, hTailNorm, hFindNormNil, hRest, fieldsWithName, merged,
                      label, Selection.mergeSelectionSets]
                    intro neighbor hmem
                    simpa [htype, GType.name, hObjListFalse, fieldsWithName, merged,
                      Selection.mergeSelectionSets] using hNeighborInline neighbor hmem
      | nestedAliasedField alias fieldName args subselections =>
          have hSkip :=
            normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph
              node rest
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              simpa [Selection.normalizeSelections, GraphQLGraph.executeSelections, hlookup] using hSkip
          | some field =>
              let label : Label Scalar := { name := fieldName, args := args }
              let fieldsWithName :=
                Selection.findValidFieldsWithResponseName schema.schema alias node.type rest
              let merged := subselections ++ Selection.mergeSelectionSets fieldsWithName
              have hRest :=
                normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph
                  node (Selection.filterFieldsWithResponseName alias rest)
              have hTailNorm :
                  Selection.filterFieldsWithResponseName alias
                      (Selection.normalizeSelections schema.schema node.type
                        (Selection.filterFieldsWithResponseName alias rest)) =
                    Selection.normalizeSelections schema.schema node.type
                      (Selection.filterFieldsWithResponseName alias rest) := by
                have hSwap :=
                  QueryNormalFormLemmas.filter_normalize_swap schema alias node.type
                    (Selection.filterFieldsWithResponseName alias rest)
                have hAbsorb := QueryAuxLemmas.filter_filter_absorb alias rest
                simpa [hAbsorb] using hSwap
              have hFindNormNil :
                  Selection.findValidFieldsWithResponseName schema.schema alias node.type
                      (Selection.normalizeSelections schema.schema node.type
                        (Selection.filterFieldsWithResponseName alias rest)) = [] := by
                have hFindFields :=
                  QueryNormalFormLemmas.find_fields_normalized_filtered_nil schema alias node.type rest
                exact QueryAuxLemmas.find_queries_nil_if_find_fields_nil schema node.type alias
                  (Selection.normalizeSelections schema.schema node.type
                    (Selection.filterFieldsWithResponseName alias rest)) hFindFields
              by_cases hObj : schema.schema.isObjectType field.type.name = true
              · have hNeighborObject
                    (neighbor : Node Scalar)
                    (hmem : neighbor ∈ GraphQLGraph.neighborsWithLabel node label graph.graph.edges) :
                    GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor
                        (Selection.normalizeSelections schema.schema field.type.name merged) =
                      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor merged := by
                  have hNeighborTypePossible :=
                    GraphLemmas.neighbors_are_subtype_of_field schema checkValue graph node label field
                      hlookup neighbor hmem
                  have hNeighborType : neighbor.type = field.type.name :=
                    SchemaLemmas.in_object_possible_types schema.schema neighbor.type field.type.name
                      hObj hNeighborTypePossible
                  have hSub :=
                    normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph
                      neighbor merged
                  simpa [hNeighborType] using hSub
                cases htype : field.type with
                | named name =>
                    have hObjName : schema.schema.isObjectType name = true := by
                      simpa [htype, GType.name] using hObj
                    cases hhead :
                        (GraphQLGraph.neighborsWithLabel node label graph.graph.edges).head? with
                    | none =>
                        simp [Selection.normalizeSelections, GraphQLGraph.executeSelections, hlookup,
                          hObj, htype, hhead, hTailNorm, hFindNormNil, hRest, fieldsWithName,
                          merged, label, Selection.mergeSelectionSets]
                    | some neighbor =>
                        have hNeighborMem :
                            neighbor ∈ GraphQLGraph.neighborsWithLabel node label graph.graph.edges := by
                          cases hs : GraphQLGraph.neighborsWithLabel node label graph.graph.edges with
                          | nil =>
                              simp [hs] at hhead
                          | cons head tail =>
                              simp [hs] at hhead
                              subst neighbor
                              simp [hs]
                        have hNeighbor := hNeighborObject neighbor hNeighborMem
                        simpa [Selection.normalizeSelections, GraphQLGraph.executeSelections,
                          hlookup, hObjName, htype, hhead, hTailNorm, hFindNormNil, hRest,
                          fieldsWithName, merged, label, GType.name, Selection.mergeSelectionSets]
                          using hNeighbor
                | list elemTy =>
                    have hObjList : schema.schema.isObjectType elemTy.name = true := by
                      simpa [htype, GType.name] using hObj
                    simp [Selection.normalizeSelections, GraphQLGraph.executeSelections, hlookup,
                      hObj, htype, hTailNorm, hFindNormNil, hRest, fieldsWithName, merged,
                      label, Selection.mergeSelectionSets]
                    intro neighbor hmem
                    simpa [htype, GType.name, hObjList, fieldsWithName, merged,
                      Selection.mergeSelectionSets] using hNeighborObject neighbor hmem
              · have hObjFalse : schema.schema.isObjectType field.type.name = false := by
                  cases h : schema.schema.isObjectType field.type.name <;> simp [h] at hObj ⊢
                have hNeighborInline
                    (neighbor : Node Scalar)
                    (hmem : neighbor ∈ GraphQLGraph.neighborsWithLabel node label graph.graph.edges) :
                    GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor
                        ((schema.schema.getPossibleTypes field.type.name).map fun ty =>
                          Selection.inlineFragment ty
                            (Selection.normalizeSelections schema.schema ty merged)) =
                      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor merged := by
                  have hNeighborTypePossible :=
                    GraphLemmas.neighbors_are_subtype_of_field schema checkValue graph node label field
                      hlookup neighbor hmem
                  have hNeighborObj :=
                    SchemaLemmas.in_possible_types_is_object schema field.type.name neighbor.type
                      hNeighborTypePossible
                  have hApplySelf :=
                    QueryAuxLemmas.object_applies_to_itself schema neighbor.type hNeighborObj
                  have hInlined :=
                    exec_inlined_func schema checkScalar coerce graph.graph neighbor
                      (fun ty selections => Selection.normalizeSelections schema.schema ty selections)
                      (schema.schema.getPossibleTypes field.type.name) merged
                      (by
                        intro responseName typeCondition selections
                        exact QueryNormalFormLemmas.filter_normalize_swap schema responseName
                          typeCondition selections)
                      (SchemaLemmas.uniq_get_possible_types schema field.type.name)
                      (possible_types_all_objects schema field.type.name)
                      hNeighborTypePossible
                  have hSub :=
                    normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph
                      neighbor merged
                  calc
                    GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor
                        ((schema.schema.getPossibleTypes field.type.name).map fun ty =>
                          Selection.inlineFragment ty
                            (Selection.normalizeSelections schema.schema ty merged)) =
                      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor
                        [Selection.inlineFragment neighbor.type
                          (Selection.normalizeSelections schema.schema neighbor.type merged)] := hInlined
                    _ =
                      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor
                        (Selection.normalizeSelections schema.schema neighbor.type merged) := by
                        simp [GraphQLGraph.executeSelections, hApplySelf]
                    _ =
                      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph neighbor
                        merged := hSub
                cases htype : field.type with
                | named name =>
                    have hObjNameFalse : schema.schema.isObjectType name = false := by
                      simpa [htype, GType.name] using hObjFalse
                    cases hhead :
                        (GraphQLGraph.neighborsWithLabel node label graph.graph.edges).head? with
                    | none =>
                        simp [Selection.normalizeSelections, GraphQLGraph.executeSelections, hlookup,
                          hObjFalse, htype, hhead, hTailNorm, hFindNormNil, hRest, fieldsWithName,
                          merged, label, Selection.mergeSelectionSets]
                    | some neighbor =>
                        have hNeighborMem :
                            neighbor ∈ GraphQLGraph.neighborsWithLabel node label graph.graph.edges := by
                          cases hs : GraphQLGraph.neighborsWithLabel node label graph.graph.edges with
                          | nil =>
                              simp [hs] at hhead
                          | cons head tail =>
                              simp [hs] at hhead
                              subst neighbor
                              simp [hs]
                        have hNeighbor := hNeighborInline neighbor hNeighborMem
                        simpa [Selection.normalizeSelections, GraphQLGraph.executeSelections,
                          hlookup, hObjNameFalse, htype, hhead, hTailNorm, hFindNormNil, hRest,
                          fieldsWithName, merged, label, GType.name, Selection.mergeSelectionSets]
                          using hNeighbor
                | list elemTy =>
                    have hObjListFalse : schema.schema.isObjectType elemTy.name = false := by
                      simpa [htype, GType.name] using hObjFalse
                    simp [Selection.normalizeSelections, GraphQLGraph.executeSelections, hlookup,
                      hObjFalse, htype, hTailNorm, hFindNormNil, hRest, fieldsWithName, merged,
                      label, Selection.mergeSelectionSets]
                    intro neighbor hmem
                    simpa [htype, GType.name, hObjListFalse, fieldsWithName, merged,
                      Selection.mergeSelectionSets] using hNeighborInline neighbor hmem
      | inlineFragment typeCondition subselections =>
          have hRest :=
            normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph
              node rest
          have hAppend :=
            normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph
              node (subselections ++ rest)
          cases hApply : Selection.doesFragmentTypeApply schema.schema node.type typeCondition
          · simpa [Selection.normalizeSelections, GraphQLGraph.executeSelections, hApply] using hRest
          · simpa [Selection.normalizeSelections, GraphQLGraph.executeSelections, hApply] using hAppend
termination_by node selections => Selection.selectionsSize selections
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

theorem normalize_selections_preserves_semantics [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (checkValue : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph.ConformedGraph schema checkValue)
    (node : Node Scalar)
    (selections : List (Selection Scalar)) :
    node ∈ graph.graph.nodes ->
      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph node
        (Selection.normalizeSelections schema.schema node.type selections) =
      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph.graph node selections := by
  intro _hnode
  exact normalize_selections_preserves_semantics_go schema checkScalar checkValue coerce graph node selections

theorem normalize_preserves_query_semantics [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (checkValue : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph.ConformedGraph schema checkValue)
    (query : Query Scalar) :
    GraphQLGraph.executeQuery schema.schema checkScalar coerce graph.graph (query.normalize schema.schema) =
      GraphQLGraph.executeQuery schema.schema checkScalar coerce graph.graph query := by
  unfold GraphQLGraph.executeQuery Query.normalize
  rw [← GraphLemmas.root_query_type schema checkValue graph]
  exact normalize_selections_preserves_semantics schema checkScalar checkValue coerce graph
    graph.graph.root query.selectionSet (GraphLemmas.root_in_nodes graph.graph)

theorem exec2_cat [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    :
    (left right : List (Selection Scalar)) ->
    GraphQLGraph.simplExecuteSelections schema.schema checkScalar coerce graph node (left ++ right) =
      GraphQLGraph.simplExecuteSelections schema.schema checkScalar coerce graph node left ++
        GraphQLGraph.simplExecuteSelections schema.schema checkScalar coerce graph node right
  | [], right => by
      simp [GraphQLGraph.simplExecuteSelections]
  | selection :: rest, right => by
      cases selection with
      | singleField fieldName args =>
          have ihRest := exec2_cat schema checkScalar coerce graph node rest right
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName <;>
            simp [GraphQLGraph.simplExecuteSelections, hlookup, ihRest]
      | singleAliasedField alias fieldName args =>
          have ihRest := exec2_cat schema checkScalar coerce graph node rest right
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName <;>
            simp [GraphQLGraph.simplExecuteSelections, hlookup, ihRest]
      | nestedField fieldName args subselections =>
          have ihRest := exec2_cat schema checkScalar coerce graph node rest right
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName <;>
            simp [GraphQLGraph.simplExecuteSelections, hlookup, ihRest]
      | nestedAliasedField alias fieldName args subselections =>
          have ihRest := exec2_cat schema checkScalar coerce graph node rest right
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName <;>
            simp [GraphQLGraph.simplExecuteSelections, hlookup, ihRest]
      | inlineFragment typeCondition subselections =>
          have ihRest := exec2_cat schema checkScalar coerce graph node rest right
          have ihAppend := exec2_cat schema checkScalar coerce graph node (subselections ++ rest) right
          cases hApply : Selection.doesFragmentTypeApply schema.schema node.type typeCondition
          · simp [GraphQLGraph.simplExecuteSelections, hApply, ihRest]
          · simpa [GraphQLGraph.simplExecuteSelections, hApply, List.append_assoc] using ihAppend
termination_by left right => Selection.selectionsSize left
decreasing_by
  all_goals
    simp_wf
    first
    | apply Selection.selectionsSize_append_lt_inline_cons
    | apply Selection.selectionsSize_tail_lt_cons
    | omega

theorem exec_inlines_nil [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    :
    (selections : List (Selection Scalar)) ->
    selections.all Selection.isInlineFragment = true ->
      selections.all
        (fun selection =>
          match selection with
          | .inlineFragment typeCondition _ =>
              !Selection.doesFragmentTypeApply schema.schema node.type typeCondition
          | _ => true) = true ->
        GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node selections = []
  | [] => by
      intro _ _
      simp [GraphQLGraph.executeSelections]
  | selection :: rest => by
      intro hinlines hnotApply
      let p : Selection Scalar -> Bool := fun selection =>
        match selection with
        | .inlineFragment typeCondition _ =>
            !Selection.doesFragmentTypeApply schema.schema node.type typeCondition
        | _ => true
      have hinlinesMem :
          ∀ selection', selection' ∈ selection :: rest -> Selection.isInlineFragment selection' = true := by
        simpa [List.all_eq_true] using hinlines
      have hnotApplyMem :
          ∀ selection', selection' ∈ selection :: rest -> p selection' = true := by
        simpa [List.all_eq_true, p] using hnotApply
      have hinlinesRest : rest.all Selection.isInlineFragment = true := by
        rw [List.all_eq_true]
        intro selection' hmem
        exact hinlinesMem selection' (List.mem_cons_of_mem selection hmem)
      have hnotApplyRest : rest.all p = true := by
        rw [List.all_eq_true]
        intro selection' hmem
        exact hnotApplyMem selection' (List.mem_cons_of_mem selection hmem)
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
          have hhead : p (Selection.inlineFragment typeCondition subselections) = true :=
            hnotApplyMem (Selection.inlineFragment typeCondition subselections) (by simp)
          have hApply :
              Selection.doesFragmentTypeApply schema.schema node.type typeCondition = false := by
            cases h : Selection.doesFragmentTypeApply schema.schema node.type typeCondition <;>
              simp [p, h] at hhead ⊢
          have hRest :=
            exec_inlines_nil schema checkScalar coerce graph node rest hinlinesRest hnotApplyRest
          simpa [GraphQLGraph.executeSelections, hApply, p] using hRest

theorem exec2_inlines_nil [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    :
    (selections : List (Selection Scalar)) ->
    selections.all Selection.isInlineFragment = true ->
      selections.all
        (fun selection =>
          match selection with
          | .inlineFragment typeCondition _ =>
              !Selection.doesFragmentTypeApply schema.schema node.type typeCondition
          | _ => true) = true ->
        GraphQLGraph.simplExecuteSelections schema.schema checkScalar coerce graph node selections = []
  | [] => by
      intro _ _
      simp [GraphQLGraph.simplExecuteSelections]
  | selection :: rest => by
      intro hinlines hnotApply
      let p : Selection Scalar -> Bool := fun selection =>
        match selection with
        | .inlineFragment typeCondition _ =>
            !Selection.doesFragmentTypeApply schema.schema node.type typeCondition
        | _ => true
      have hinlinesMem :
          ∀ selection', selection' ∈ selection :: rest -> Selection.isInlineFragment selection' = true := by
        simpa [List.all_eq_true] using hinlines
      have hnotApplyMem :
          ∀ selection', selection' ∈ selection :: rest -> p selection' = true := by
        simpa [List.all_eq_true, p] using hnotApply
      have hinlinesRest : rest.all Selection.isInlineFragment = true := by
        rw [List.all_eq_true]
        intro selection' hmem
        exact hinlinesMem selection' (List.mem_cons_of_mem selection hmem)
      have hnotApplyRest : rest.all p = true := by
        rw [List.all_eq_true]
        intro selection' hmem
        exact hnotApplyMem selection' (List.mem_cons_of_mem selection hmem)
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
          have hhead : p (Selection.inlineFragment typeCondition subselections) = true :=
            hnotApplyMem (Selection.inlineFragment typeCondition subselections) (by simp)
          have hApply :
              Selection.doesFragmentTypeApply schema.schema node.type typeCondition = false := by
            cases h : Selection.doesFragmentTypeApply schema.schema node.type typeCondition <;>
              simp [p, h] at hhead ⊢
          have hRest :=
            exec2_inlines_nil schema checkScalar coerce graph node rest hinlinesRest hnotApplyRest
          simpa [GraphQLGraph.simplExecuteSelections, hApply, p] using hRest

private theorem exec_inv_inlines_nil_go [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    :
    (left right : List (Selection Scalar)) ->
    right.all Selection.isInlineFragment = true ->
      right.all
        (fun selection =>
          match selection with
          | .inlineFragment typeCondition _ =>
              !Selection.doesFragmentTypeApply schema.schema node.type typeCondition
          | _ => true) = true ->
        GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node (left ++ right) =
          GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node left
  | [], right => by
      intro hinlines hnotApply
      simpa [GraphQLGraph.executeSelections] using
        exec_inlines_nil schema checkScalar coerce graph node right hinlines hnotApply
  | selection :: rest, right => by
      intro hinlines hnotApply
      cases selection with
      | singleField fieldName args =>
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              have hRest :=
                exec_inv_inlines_nil_go schema checkScalar coerce graph node rest right hinlines hnotApply
              simpa [GraphQLGraph.executeSelections, hlookup] using hRest
          | some field =>
              have hTail :
                  Selection.filterFieldsWithResponseName fieldName (rest ++ right) =
                    Selection.filterFieldsWithResponseName fieldName rest ++
                      Selection.filterFieldsWithResponseName fieldName right := by
                exact QueryAuxLemmas.filter_fields_with_response_name_cat fieldName rest right
              have hRightInlines :=
                QueryAuxLemmas.filter_preserves_inlines fieldName right hinlines
              have hRightNotApply :=
                QueryAuxLemmas.filter_preserves_fragment_not_applies schema node.type fieldName
                  right hnotApply
              have hRest :=
                exec_inv_inlines_nil_go schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseName fieldName rest)
                  (Selection.filterFieldsWithResponseName fieldName right)
                  hRightInlines hRightNotApply
              simp [GraphQLGraph.executeSelections, hlookup, hTail, hRest]
      | singleAliasedField alias fieldName args =>
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              have hRest :=
                exec_inv_inlines_nil_go schema checkScalar coerce graph node rest right hinlines hnotApply
              simpa [GraphQLGraph.executeSelections, hlookup] using hRest
          | some field =>
              have hTail :
                  Selection.filterFieldsWithResponseName alias (rest ++ right) =
                    Selection.filterFieldsWithResponseName alias rest ++
                      Selection.filterFieldsWithResponseName alias right := by
                exact QueryAuxLemmas.filter_fields_with_response_name_cat alias rest right
              have hRightInlines :=
                QueryAuxLemmas.filter_preserves_inlines alias right hinlines
              have hRightNotApply :=
                QueryAuxLemmas.filter_preserves_fragment_not_applies schema node.type alias
                  right hnotApply
              have hRest :=
                exec_inv_inlines_nil_go schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseName alias rest)
                  (Selection.filterFieldsWithResponseName alias right)
                  hRightInlines hRightNotApply
              simp [GraphQLGraph.executeSelections, hlookup, hTail, hRest]
      | nestedField fieldName args subselections =>
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              have hRest :=
                exec_inv_inlines_nil_go schema checkScalar coerce graph node rest right hinlines hnotApply
              simpa [GraphQLGraph.executeSelections, hlookup] using hRest
          | some field =>
              have hFind :
                  Selection.findValidFieldsWithResponseName schema.schema fieldName node.type
                      (rest ++ right) =
                    Selection.findValidFieldsWithResponseName schema.schema fieldName node.type rest := by
                rw [QueryAuxLemmas.find_valid_fields_with_response_name_cat]
                have hNil :=
                  QueryAuxLemmas.find_fragment_not_applies_is_nil schema fieldName node.type
                    right hinlines hnotApply
                simp [hNil]
              have hTail :
                  Selection.filterFieldsWithResponseName fieldName (rest ++ right) =
                    Selection.filterFieldsWithResponseName fieldName rest ++
                      Selection.filterFieldsWithResponseName fieldName right := by
                exact QueryAuxLemmas.filter_fields_with_response_name_cat fieldName rest right
              have hRightInlines :=
                QueryAuxLemmas.filter_preserves_inlines fieldName right hinlines
              have hRightNotApply :=
                QueryAuxLemmas.filter_preserves_fragment_not_applies schema node.type fieldName
                  right hnotApply
              have hRest :=
                exec_inv_inlines_nil_go schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseName fieldName rest)
                  (Selection.filterFieldsWithResponseName fieldName right)
                  hRightInlines hRightNotApply
              simp [GraphQLGraph.executeSelections, hlookup, hFind, hTail, hRest]
      | nestedAliasedField alias fieldName args subselections =>
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              have hRest :=
                exec_inv_inlines_nil_go schema checkScalar coerce graph node rest right hinlines hnotApply
              simpa [GraphQLGraph.executeSelections, hlookup] using hRest
          | some field =>
              have hFind :
                  Selection.findValidFieldsWithResponseName schema.schema alias node.type
                      (rest ++ right) =
                    Selection.findValidFieldsWithResponseName schema.schema alias node.type rest := by
                rw [QueryAuxLemmas.find_valid_fields_with_response_name_cat]
                have hNil :=
                  QueryAuxLemmas.find_fragment_not_applies_is_nil schema alias node.type
                    right hinlines hnotApply
                simp [hNil]
              have hTail :
                  Selection.filterFieldsWithResponseName alias (rest ++ right) =
                    Selection.filterFieldsWithResponseName alias rest ++
                      Selection.filterFieldsWithResponseName alias right := by
                exact QueryAuxLemmas.filter_fields_with_response_name_cat alias rest right
              have hRightInlines :=
                QueryAuxLemmas.filter_preserves_inlines alias right hinlines
              have hRightNotApply :=
                QueryAuxLemmas.filter_preserves_fragment_not_applies schema node.type alias
                  right hnotApply
              have hRest :=
                exec_inv_inlines_nil_go schema checkScalar coerce graph node
                  (Selection.filterFieldsWithResponseName alias rest)
                  (Selection.filterFieldsWithResponseName alias right)
                  hRightInlines hRightNotApply
              simp [GraphQLGraph.executeSelections, hlookup, hFind, hTail, hRest]
      | inlineFragment typeCondition subselections =>
          have hRest :=
            exec_inv_inlines_nil_go schema checkScalar coerce graph node rest right hinlines hnotApply
          have hAppend :=
            exec_inv_inlines_nil_go schema checkScalar coerce graph node
              (subselections ++ rest) right hinlines hnotApply
          cases hApply : Selection.doesFragmentTypeApply schema.schema node.type typeCondition
          · simp [GraphQLGraph.executeSelections, hApply, hRest]
          · simpa [GraphQLGraph.executeSelections, hApply, List.append_assoc] using hAppend
termination_by left right => Selection.selectionsSize left
decreasing_by
  all_goals
    simp_wf
    first
    | apply Selection.filterFieldsWithResponseName_lt_cons
    | apply Selection.selectionsSize_append_lt_inline_cons
    | apply Selection.selectionsSize_tail_lt_cons
    | omega

theorem exec_inv_inlines_nil [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    (left right : List (Selection Scalar)) :
    right.all Selection.isInlineFragment = true ->
      right.all
        (fun selection =>
          match selection with
          | .inlineFragment typeCondition _ =>
              !Selection.doesFragmentTypeApply schema.schema node.type typeCondition
          | _ => true) = true ->
        GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node (left ++ right) =
          GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node left := by
  exact exec_inv_inlines_nil_go schema checkScalar coerce graph node left right

theorem find_frags_nil_then_N_applies [BEq Scalar]
    (schema : WfGraphQLSchema)
    (selections : List (Selection Scalar))
    (typeCondition : Name) :
    Selection.findFragmentWithTypeCondition typeCondition selections = [] ->
      selections.all
        (fun selection =>
          match selection with
          | .inlineFragment fragmentType _ => schema.schema.isObjectType fragmentType
          | _ => false) = true ->
        selections.all
          (fun selection =>
            match selection with
            | .inlineFragment fragmentType _ =>
                !Selection.doesFragmentTypeApply schema.schema typeCondition fragmentType
            | _ => true) = true := by
  induction selections with
  | nil =>
      intro _ _
      simp
  | cons selection rest ih =>
      intro hfind hall
      have hallMem :
          ∀ selection', selection' ∈ selection :: rest ->
            (match selection' with
            | .inlineFragment fragmentType _ => schema.schema.isObjectType fragmentType
            | _ => false) = true := by
        simpa [List.all_eq_true] using hall
      have hallRest :
          rest.all
            (fun selection =>
              match selection with
              | .inlineFragment fragmentType _ => schema.schema.isObjectType fragmentType
              | _ => false) = true := by
        rw [List.all_eq_true]
        intro selection' hmem
        exact hallMem selection' (List.mem_cons_of_mem selection hmem)
      cases selection with
      | singleField fieldName args =>
          have hbad := hallMem (Selection.singleField fieldName args) (by simp)
          simp at hbad
      | singleAliasedField alias fieldName args =>
          have hbad := hallMem (Selection.singleAliasedField alias fieldName args) (by simp)
          simp at hbad
      | nestedField fieldName args subselections =>
          have hbad := hallMem (Selection.nestedField fieldName args subselections) (by simp)
          simp at hbad
      | nestedAliasedField alias fieldName args subselections =>
          have hbad :=
            hallMem (Selection.nestedAliasedField alias fieldName args subselections) (by simp)
          simp at hbad
      | inlineFragment fragmentType subselections =>
          by_cases hcond : fragmentType = typeCondition
          · simp [Selection.findFragmentWithTypeCondition, hcond] at hfind
          · have hfindRest :
                Selection.findFragmentWithTypeCondition typeCondition rest = [] := by
              simpa [Selection.findFragmentWithTypeCondition, hcond] using hfind
            have hobj : schema.schema.isObjectType fragmentType = true :=
              hallMem (Selection.inlineFragment fragmentType subselections) (by simp)
            have hneqBool : (fragmentType != typeCondition) = true := by
              simp [hcond]
            have hnotApply :
                Selection.doesFragmentTypeApply schema.schema typeCondition fragmentType = false :=
              QueryAuxLemmas.object_diff_name_N_applies schema typeCondition fragmentType
                hobj hneqBool
            have hRest := ih hfindRest hallRest
            simp [hnotApply, hRest]

private theorem object_fragment_apply_eq
    (schema : WfGraphQLSchema) (objectType fragmentType : Name) :
    schema.schema.isObjectType fragmentType = true ->
      Selection.doesFragmentTypeApply schema.schema objectType fragmentType = true ->
        objectType = fragmentType := by
  intro hobj happly
  rw [SchemaLemmas.is_object_type_wfP schema fragmentType] at hobj
  rcases hobj with ⟨interfaces, fields, hlookupFrag⟩
  unfold Selection.doesFragmentTypeApply at happly
  cases hlookupObj : schema.schema.lookupType objectType with
  | none =>
      simp [hlookupObj] at happly
  | some tdef =>
      cases tdef with
      | object objectName objectInterfaces objectFields =>
          have hname := SchemaLemmas.lookup_type_name_wf
            schema.schema objectType (.object objectName objectInterfaces objectFields) hlookupObj
          have hname' : objectType = objectName := by
            simpa [TypeDefinition.name] using hname
          subst objectName
          simpa [hlookupObj, hlookupFrag] using happly
      | scalar name =>
          simp [hlookupObj] at happly
      | interface name fields =>
          simp [hlookupObj] at happly
      | union name members =>
          simp [hlookupObj] at happly
      | enum name members =>
          simp [hlookupObj] at happly

private theorem exec_sel_eq_simpl_exec_go [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    :
    (selections : List (Selection Scalar)) ->
    Selection.areInNormalForm schema.schema selections = true ->
      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node selections =
        GraphQLGraph.simplExecuteSelections schema.schema checkScalar coerce graph node selections
  | [] => by
      intro _
      simp [GraphQLGraph.executeSelections, GraphQLGraph.simplExecuteSelections]
  | selection :: rest => by
      intro hnf
      have hParts :
          Selection.areInGroundTypedNF schema.schema (selection :: rest) = true ∧
            Selection.areNonRedundant (selection :: rest) = true := by
        simpa [Selection.areInNormalForm] using hnf
      cases selection with
      | singleField fieldName args =>
          have hground := hParts.1
          simp [Selection.areInGroundTypedNF, Selection.isField, Selection.isInlineFragment,
            Selection.isInGroundTypedNF] at hground
          have hnr := hParts.2
          simp [Selection.areNonRedundant, Selection.responseName?, Selection.subselections] at hnr
          have hRestFields : rest.all Selection.isField = true := by
            rw [List.all_eq_true]
            exact hground.1
          have hRestGt : rest.all (Selection.isInGroundTypedNF schema.schema) = true := by
            rw [List.all_eq_true]
            exact hground.2
          have hRestNF : Selection.areInNormalForm schema.schema rest = true := by
            simp [Selection.areInNormalForm, Selection.areInGroundTypedNF, hRestFields,
              hRestGt, hnr.2]
          have hFilter :
              Selection.filterFieldsWithResponseName fieldName rest = rest :=
            QueryAuxLemmas.filter_find_fields_nil_is_nil fieldName rest hRestFields hnr.1
          have hRestEq := exec_sel_eq_simpl_exec_go schema checkScalar coerce graph node rest hRestNF
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName <;>
            simp [GraphQLGraph.executeSelections, GraphQLGraph.simplExecuteSelections, hlookup,
              hFilter, hRestEq]
      | singleAliasedField alias fieldName args =>
          have hground := hParts.1
          simp [Selection.areInGroundTypedNF, Selection.isField, Selection.isInlineFragment,
            Selection.isInGroundTypedNF] at hground
          have hnr := hParts.2
          simp [Selection.areNonRedundant, Selection.responseName?, Selection.subselections] at hnr
          have hRestFields : rest.all Selection.isField = true := by
            rw [List.all_eq_true]
            exact hground.1
          have hRestGt : rest.all (Selection.isInGroundTypedNF schema.schema) = true := by
            rw [List.all_eq_true]
            exact hground.2
          have hRestNF : Selection.areInNormalForm schema.schema rest = true := by
            simp [Selection.areInNormalForm, Selection.areInGroundTypedNF, hRestFields,
              hRestGt, hnr.2]
          have hFilter :
              Selection.filterFieldsWithResponseName alias rest = rest :=
            QueryAuxLemmas.filter_find_fields_nil_is_nil alias rest hRestFields hnr.1
          have hRestEq := exec_sel_eq_simpl_exec_go schema checkScalar coerce graph node rest hRestNF
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName <;>
            simp [GraphQLGraph.executeSelections, GraphQLGraph.simplExecuteSelections, hlookup,
              hFilter, hRestEq]
      | nestedField fieldName args subselections =>
          have hground := hParts.1
          simp [Selection.areInGroundTypedNF, Selection.isField, Selection.isInlineFragment,
            Selection.isInGroundTypedNF, QueryNormalFormLemmas.selectionsAreInGroundTypedNF_eq_all] at hground
          have hnr := hParts.2
          simp [Selection.areNonRedundant, Selection.responseName?, Selection.subselections] at hnr
          have hRestFields : rest.all Selection.isField = true := by
            rw [List.all_eq_true]
            exact hground.1
          have hRestGt : rest.all (Selection.isInGroundTypedNF schema.schema) = true := by
            rw [List.all_eq_true]
            exact hground.2.2
          have hSubShape :
              (subselections.all Selection.isField || subselections.all Selection.isInlineFragment) = true := by
            rcases hground.2.1.1 with hSubFields | hSubInlines
            · have hSubFieldsBool : subselections.all Selection.isField = true := by
                rw [List.all_eq_true]
                exact hSubFields
              simp [hSubFieldsBool]
            · have hSubInlinesBool : subselections.all Selection.isInlineFragment = true := by
                rw [List.all_eq_true]
                exact hSubInlines
              simp [hSubInlinesBool]
          have hSubGt : subselections.all (Selection.isInGroundTypedNF schema.schema) = true := by
            rw [List.all_eq_true]
            exact hground.2.1.2
          have hRestNF : Selection.areInNormalForm schema.schema rest = true := by
            simp [Selection.areInNormalForm, Selection.areInGroundTypedNF, hRestFields,
              hRestGt, hnr.2]
          have hSubNF : Selection.areInNormalForm schema.schema subselections = true := by
            simp [Selection.areInNormalForm, Selection.areInGroundTypedNF, hSubShape,
              hSubGt, hnr.1.2]
          have hFilter :
              Selection.filterFieldsWithResponseName fieldName rest = rest :=
            QueryAuxLemmas.filter_find_fields_nil_is_nil fieldName rest hRestFields hnr.1.1
          have hFindValid :
              Selection.findValidFieldsWithResponseName schema.schema fieldName node.type rest = [] :=
            QueryAuxLemmas.find_queries_nil_if_find_fields_nil schema node.type fieldName rest hnr.1.1
          have hRestEq := exec_sel_eq_simpl_exec_go schema checkScalar coerce graph node rest hRestNF
          have hSubEq (neighbor : Node Scalar) :=
            exec_sel_eq_simpl_exec_go schema checkScalar coerce graph neighbor subselections hSubNF
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              simpa [GraphQLGraph.executeSelections, GraphQLGraph.simplExecuteSelections, hlookup]
                using hRestEq
          | some field =>
              cases htype : field.type with
              | named name =>
                  cases hhead :
                      (GraphQLGraph.neighborsWithLabel node { name := fieldName, args := args } graph.edges).head? with
                  | none =>
                      simp [GraphQLGraph.executeSelections, GraphQLGraph.simplExecuteSelections,
                        hlookup, htype, hhead, hFilter, hFindValid, hRestEq,
                        Selection.mergeSelectionSets]
                  | some neighbor =>
                      have hSubNeighbor := hSubEq neighbor
                      simp [GraphQLGraph.executeSelections, GraphQLGraph.simplExecuteSelections,
                        hlookup, htype, hhead, hFilter, hFindValid, hRestEq, hSubNeighbor,
                        Selection.mergeSelectionSets]
              | list elemTy =>
                  simp [GraphQLGraph.executeSelections, GraphQLGraph.simplExecuteSelections,
                    hlookup, htype, hFilter, hFindValid, hRestEq, hSubEq,
                    Selection.mergeSelectionSets]
      | nestedAliasedField alias fieldName args subselections =>
          have hground := hParts.1
          simp [Selection.areInGroundTypedNF, Selection.isField, Selection.isInlineFragment,
            Selection.isInGroundTypedNF, QueryNormalFormLemmas.selectionsAreInGroundTypedNF_eq_all] at hground
          have hnr := hParts.2
          simp [Selection.areNonRedundant, Selection.responseName?, Selection.subselections] at hnr
          have hRestFields : rest.all Selection.isField = true := by
            rw [List.all_eq_true]
            exact hground.1
          have hRestGt : rest.all (Selection.isInGroundTypedNF schema.schema) = true := by
            rw [List.all_eq_true]
            exact hground.2.2
          have hSubShape :
              (subselections.all Selection.isField || subselections.all Selection.isInlineFragment) = true := by
            rcases hground.2.1.1 with hSubFields | hSubInlines
            · have hSubFieldsBool : subselections.all Selection.isField = true := by
                rw [List.all_eq_true]
                exact hSubFields
              simp [hSubFieldsBool]
            · have hSubInlinesBool : subselections.all Selection.isInlineFragment = true := by
                rw [List.all_eq_true]
                exact hSubInlines
              simp [hSubInlinesBool]
          have hSubGt : subselections.all (Selection.isInGroundTypedNF schema.schema) = true := by
            rw [List.all_eq_true]
            exact hground.2.1.2
          have hRestNF : Selection.areInNormalForm schema.schema rest = true := by
            simp [Selection.areInNormalForm, Selection.areInGroundTypedNF, hRestFields,
              hRestGt, hnr.2]
          have hSubNF : Selection.areInNormalForm schema.schema subselections = true := by
            simp [Selection.areInNormalForm, Selection.areInGroundTypedNF, hSubShape,
              hSubGt, hnr.1.2]
          have hFilter :
              Selection.filterFieldsWithResponseName alias rest = rest :=
            QueryAuxLemmas.filter_find_fields_nil_is_nil alias rest hRestFields hnr.1.1
          have hFindValid :
              Selection.findValidFieldsWithResponseName schema.schema alias node.type rest = [] :=
            QueryAuxLemmas.find_queries_nil_if_find_fields_nil schema node.type alias rest hnr.1.1
          have hRestEq := exec_sel_eq_simpl_exec_go schema checkScalar coerce graph node rest hRestNF
          have hSubEq (neighbor : Node Scalar) :=
            exec_sel_eq_simpl_exec_go schema checkScalar coerce graph neighbor subselections hSubNF
          cases hlookup : schema.schema.lookupFieldInType node.type fieldName with
          | none =>
              simpa [GraphQLGraph.executeSelections, GraphQLGraph.simplExecuteSelections, hlookup]
                using hRestEq
          | some field =>
              cases htype : field.type with
              | named name =>
                  cases hhead :
                      (GraphQLGraph.neighborsWithLabel node { name := fieldName, args := args } graph.edges).head? with
                  | none =>
                      simp [GraphQLGraph.executeSelections, GraphQLGraph.simplExecuteSelections,
                        hlookup, htype, hhead, hFilter, hFindValid, hRestEq,
                        Selection.mergeSelectionSets]
                  | some neighbor =>
                      have hSubNeighbor := hSubEq neighbor
                      simp [GraphQLGraph.executeSelections, GraphQLGraph.simplExecuteSelections,
                        hlookup, htype, hhead, hFilter, hFindValid, hRestEq, hSubNeighbor,
                        Selection.mergeSelectionSets]
              | list elemTy =>
                  simp [GraphQLGraph.executeSelections, GraphQLGraph.simplExecuteSelections,
                    hlookup, htype, hFilter, hFindValid, hRestEq, hSubEq,
                    Selection.mergeSelectionSets]
      | inlineFragment typeCondition subselections =>
          have hground := hParts.1
          simp [Selection.areInGroundTypedNF, Selection.isField, Selection.isInlineFragment,
            Selection.isInGroundTypedNF, QueryNormalFormLemmas.fieldSelectionsAreInGroundTypedNF_eq_all] at hground
          have hnr := hParts.2
          simp [Selection.areNonRedundant] at hnr
          have hRestInlines : rest.all Selection.isInlineFragment = true := by
            rw [List.all_eq_true]
            exact hground.1
          have hRestGt : rest.all (Selection.isInGroundTypedNF schema.schema) = true := by
            rw [List.all_eq_true]
            exact hground.2.2
          have hSubFields : subselections.all Selection.isField = true := by
            rw [List.all_eq_true]
            exact hground.2.1.2.1
          have hSubGt : subselections.all (Selection.isInGroundTypedNF schema.schema) = true := by
            rw [List.all_eq_true]
            exact hground.2.1.2.2
          have hRestNF : Selection.areInNormalForm schema.schema rest = true := by
            simp [Selection.areInNormalForm, Selection.areInGroundTypedNF, hRestInlines,
              hRestGt, hnr.2]
          have hSubNF : Selection.areInNormalForm schema.schema subselections = true := by
            simp [Selection.areInNormalForm, Selection.areInGroundTypedNF, hSubFields,
              hSubGt, hnr.1.2]
          have hRestEq := exec_sel_eq_simpl_exec_go schema checkScalar coerce graph node rest hRestNF
          cases hApply : Selection.doesFragmentTypeApply schema.schema node.type typeCondition
          · simpa [GraphQLGraph.executeSelections, GraphQLGraph.simplExecuteSelections, hApply]
              using hRestEq
          · have hTyEq : node.type = typeCondition :=
              object_fragment_apply_eq schema node.type typeCondition hground.2.1.1 hApply
            have hRestNotApply :
                rest.all
                  (fun selection =>
                    match selection with
                    | .inlineFragment fragmentType _ =>
                        !Selection.doesFragmentTypeApply schema.schema node.type fragmentType
                    | _ => true) = true := by
              have hFindRest :
                  Selection.findFragmentWithTypeCondition node.type rest = [] := by
                simpa [hTyEq] using hnr.1.1
              have hRestObjects :
                  rest.all
                    (fun selection =>
                      match selection with
                      | .inlineFragment fragmentType _ => schema.schema.isObjectType fragmentType
                      | _ => false) = true := by
                rw [List.all_eq_true]
                intro selection hmem
                have hAllGtRest : rest.all (Selection.isInGroundTypedNF schema.schema) = true :=
                  hRestGt
                have hSelGt :
                    Selection.isInGroundTypedNF schema.schema selection = true := by
                  have hall : ∀ selection, selection ∈ rest ->
                      Selection.isInGroundTypedNF schema.schema selection = true := by
                    simpa [List.all_eq_true] using hAllGtRest
                  exact hall selection hmem
                have hInline : Selection.isInlineFragment selection = true := by
                  have hall : ∀ selection, selection ∈ rest ->
                      Selection.isInlineFragment selection = true := by
                    simpa [List.all_eq_true] using hground.1
                  exact hall selection hmem
                cases selection with
                | inlineFragment fragmentType selections =>
                    have hObjSel : schema.schema.isObjectType fragmentType = true := by
                      have h := hSelGt
                      simp [Selection.isInGroundTypedNF] at h
                      exact h.1
                    exact hObjSel
                | singleField fieldName args =>
                    simp [Selection.isInlineFragment] at hInline
                | singleAliasedField alias fieldName args =>
                    simp [Selection.isInlineFragment] at hInline
                | nestedField fieldName args selections =>
                    simp [Selection.isInlineFragment] at hInline
                | nestedAliasedField alias fieldName args selections =>
                    simp [Selection.isInlineFragment] at hInline
              have hNot :=
                find_frags_nil_then_N_applies schema rest node.type hFindRest hRestObjects
              simpa [hTyEq] using hNot
            have hExecDrop :=
              exec_inv_inlines_nil schema checkScalar coerce graph node subselections rest
                hRestInlines hRestNotApply
            have hSimplRestNil :=
              exec2_inlines_nil schema checkScalar coerce graph node rest hRestInlines hRestNotApply
            have hSubEq :=
              exec_sel_eq_simpl_exec_go schema checkScalar coerce graph node subselections hSubNF
            have hSimplCat :=
              exec2_cat schema checkScalar coerce graph node subselections rest
            simp [GraphQLGraph.executeSelections, GraphQLGraph.simplExecuteSelections, hApply,
              hExecDrop, hSimplCat, hSimplRestNil, hSubEq]
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    first
    | exact Selection.selectionsSize_lt_nestedField_cons _ _ _ _
    | exact Selection.selectionsSize_lt_nestedAliasedField_cons _ _ _ _ _
    | apply Selection.selectionsSize_inline_lt_cons
    | apply Selection.selectionsSize_append_lt_inline_cons
    | apply Selection.selectionsSize_tail_lt_cons
    | omega

theorem exec_sel_eq_simpl_exec [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    (selections : List (Selection Scalar)) :
    Selection.areInNormalForm schema.schema selections = true ->
      GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node selections =
        GraphQLGraph.simplExecuteSelections schema.schema checkScalar coerce graph node selections := by
  exact exec_sel_eq_simpl_exec_go schema checkScalar coerce graph node selections

theorem exec_query_eq_simpl_exec [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (query : Query Scalar) :
    query.isInNormalForm schema.schema = true ->
      GraphQLGraph.executeQuery schema.schema checkScalar coerce graph query =
        GraphQLGraph.simplExecuteQuery schema.schema checkScalar coerce graph query := by
  intro hnf
  unfold GraphQLGraph.executeQuery GraphQLGraph.simplExecuteQuery Query.isInNormalForm at *
  exact exec_sel_eq_simpl_exec schema checkScalar coerce graph graph.root query.selectionSet hnf

theorem exec_normalized_selections_eq_simpl_exec [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    (selections : List (Selection Scalar)) :
    GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
      (Selection.normalizeSelections schema.schema node.type selections) =
        GraphQLGraph.simplExecuteSelections schema.schema checkScalar coerce graph node
          (Selection.normalizeSelections schema.schema node.type selections) := by
  exact exec_sel_eq_simpl_exec schema checkScalar coerce graph node
    (Selection.normalizeSelections schema.schema node.type selections)
    (QueryNormalFormLemmas.normalized_selections_are_in_nf schema node.type selections)

theorem exec_normalized_query_eq_simpl_exec [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (query : Query Scalar) :
    GraphQLGraph.executeQuery schema.schema checkScalar coerce graph (query.normalize schema.schema) =
      GraphQLGraph.simplExecuteQuery schema.schema checkScalar coerce graph (query.normalize schema.schema) := by
  exact exec_query_eq_simpl_exec schema checkScalar coerce graph (query.normalize schema.schema)
    (QueryNormalFormLemmas.normalized_query_is_in_nf schema query)

end QuerySemanticsLemmas
end Theory
end GraphCoQL
