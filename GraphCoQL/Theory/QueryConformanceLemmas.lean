import GraphCoQL.QueryConformance
import GraphCoQL.Theory.QueryAuxLemmas

namespace GraphCoQL
namespace Theory
namespace QueryConformanceLemmas

theorem object_spreads_in_object_scope
    (schema : WfGraphQLSchema) (typeInScope typeCondition : Name) :
    schema.schema.isObjectType typeInScope = true ->
      schema.schema.isObjectType typeCondition = true ->
        Selection.isFragmentSpreadPossible schema.schema typeInScope typeCondition = true ↔
          typeInScope = typeCondition := by
  sorry

theorem interface_spreads_in_object_scope
    (schema : WfGraphQLSchema) (typeInScope typeCondition : Name) :
    schema.schema.isObjectType typeInScope = true ->
      schema.schema.isInterfaceType typeCondition = true ->
        Selection.isFragmentSpreadPossible schema.schema typeInScope typeCondition = true ↔
          typeInScope ∈ schema.schema.implementation typeCondition := by
  sorry

theorem union_spreads_in_object_scope
    (schema : WfGraphQLSchema) (typeInScope typeCondition : Name) :
    schema.schema.isObjectType typeInScope = true ->
      schema.schema.isUnionType typeCondition = true ->
        Selection.isFragmentSpreadPossible schema.schema typeInScope typeCondition = true ↔
          typeInScope ∈ schema.schema.unionMembers typeCondition := by
  sorry

theorem object_spreads_in_interface_scope
    (schema : WfGraphQLSchema) (typeInScope typeCondition : Name) :
    schema.schema.isInterfaceType typeInScope = true ->
      schema.schema.isObjectType typeCondition = true ->
        Selection.isFragmentSpreadPossible schema.schema typeInScope typeCondition = true ↔
          typeCondition ∈ schema.schema.implementation typeInScope := by
  sorry

theorem object_spreads_in_union_scope
    (schema : WfGraphQLSchema) (typeInScope typeCondition : Name) :
    schema.schema.isUnionType typeInScope = true ->
      schema.schema.isObjectType typeCondition = true ->
        Selection.isFragmentSpreadPossible schema.schema typeInScope typeCondition = true ↔
          typeCondition ∈ schema.schema.unionMembers typeInScope := by
  sorry

end QueryConformanceLemmas
end Theory
end GraphCoQL
