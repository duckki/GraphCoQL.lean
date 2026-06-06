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
  sorry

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
  sorry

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
  sorry

theorem exec_filter_no_repeat [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    (responseName : Name)
    (selections : List (Selection Scalar)) :
    (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node
      (Selection.filterFieldsWithResponseName responseName selections)).all
        (fun field => field.1 != responseName) = true := by
  sorry

theorem completed_value_are_non_redundant [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (fieldType : GType)
    (value : Option (Value Scalar)) :
    (GraphQLGraph.completeValue schema.schema checkScalar coerce fieldType value).isNonRedundant = true := by
  sorry

theorem exec_non_redundant [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    (selections : List (Selection Scalar)) :
    ResponseValue.isNonRedundant
      (.object (GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node selections)) = true := by
  sorry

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
  sorry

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
    (left right : List (Selection Scalar)) :
    GraphQLGraph.simplExecuteSelections schema.schema checkScalar coerce graph node (left ++ right) =
      GraphQLGraph.simplExecuteSelections schema.schema checkScalar coerce graph node left ++
        GraphQLGraph.simplExecuteSelections schema.schema checkScalar coerce graph node right := by
  sorry

theorem exec_inlines_nil [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    (selections : List (Selection Scalar)) :
    selections.all Selection.isInlineFragment = true ->
      selections.all
        (fun selection =>
          match selection with
          | .inlineFragment typeCondition _ =>
              !Selection.doesFragmentTypeApply schema.schema node.type typeCondition
          | _ => true) = true ->
        GraphQLGraph.executeSelections schema.schema checkScalar coerce graph node selections = [] := by
  sorry

theorem exec2_inlines_nil [BEq Scalar]
    (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar)
    (graph : GraphQLGraph Scalar)
    (node : Node Scalar)
    (selections : List (Selection Scalar)) :
    selections.all Selection.isInlineFragment = true ->
      selections.all
        (fun selection =>
          match selection with
          | .inlineFragment typeCondition _ =>
              !Selection.doesFragmentTypeApply schema.schema node.type typeCondition
          | _ => true) = true ->
        GraphQLGraph.simplExecuteSelections schema.schema checkScalar coerce graph node selections = [] := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
