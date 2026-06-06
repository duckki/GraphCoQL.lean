import GraphCoQL.QueryNormalForm
import GraphCoQL.Theory.QueryConformanceLemmas

namespace GraphCoQL
namespace Theory
namespace QueryNormalFormLemmas

theorem filter_preserves_non_redundancy [BEq Scalar]
    (responseName : Name) (selections : List (Selection Scalar)) :
    Selection.areNonRedundant selections = true ->
      Selection.areNonRedundant (Selection.filterFieldsWithResponseName responseName selections) = true := by
  sorry

theorem filter_normalize_swap
    (schema : WfGraphQLSchema) (responseName typeScope : Name)
    (selections : List (Selection Scalar)) :
    Selection.filterFieldsWithResponseName responseName
        (Selection.normalizeSelections schema.schema typeScope selections) =
      Selection.normalizeSelections schema.schema typeScope
        (Selection.filterFieldsWithResponseName responseName selections) := by
  sorry

theorem normalized_selections_are_fields
    (schema : WfGraphQLSchema) (typeScope : Name) (selections : List (Selection Scalar)) :
    (Selection.normalizeSelections schema.schema typeScope selections).all Selection.isField = true := by
  sorry

theorem normalized_selections_are_in_gt_nf
    (schema : WfGraphQLSchema) (typeScope : Name) (selections : List (Selection Scalar)) :
    (Selection.normalizeSelections schema.schema typeScope selections).all
        (Selection.isInGroundTypedNF schema.schema) = true := by
  sorry

theorem normalized_selections_are_grounded
    (schema : WfGraphQLSchema) (typeScope : Name) (selections : List (Selection Scalar)) :
    Selection.areInGroundTypedNF schema.schema
      (Selection.normalizeSelections schema.schema typeScope selections) = true := by
  unfold Selection.areInGroundTypedNF
  simp [normalized_selections_are_fields schema typeScope selections,
    normalized_selections_are_in_gt_nf schema typeScope selections]

theorem normalized_selections_are_non_redundant [BEq Scalar]
    (schema : WfGraphQLSchema) (typeScope : Name) (selections : List (Selection Scalar)) :
    Selection.areNonRedundant
      (Selection.normalizeSelections schema.schema typeScope selections) = true := by
  sorry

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
