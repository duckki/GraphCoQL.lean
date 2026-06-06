import GraphCoQL.QueryConformance
import GraphCoQL.Theory.QueryAuxLemmas

namespace GraphCoQL
namespace Theory
namespace QueryConformanceLemmas

theorem object_spreads_in_object_scope
    (schema : WfGraphQLSchema) (typeInScope typeCondition : Name)
    (hscope : schema.schema.isObjectType typeInScope = true)
    (hcondition : schema.schema.isObjectType typeCondition = true) :
    Selection.isFragmentSpreadPossible schema.schema typeInScope typeCondition = true ↔
      typeInScope = typeCondition := by
  unfold Selection.isFragmentSpreadPossible
  rw [SchemaLemmas.get_possible_types_objectE schema.schema typeInScope hscope]
  rw [SchemaLemmas.get_possible_types_objectE schema.schema typeCondition hcondition]
  simp

theorem interface_spreads_in_object_scope
    (schema : WfGraphQLSchema) (typeInScope typeCondition : Name)
    (hscope : schema.schema.isObjectType typeInScope = true)
    (hcondition : schema.schema.isInterfaceType typeCondition = true) :
    Selection.isFragmentSpreadPossible schema.schema typeInScope typeCondition = true ↔
      typeInScope ∈ schema.schema.implementation typeCondition := by
  unfold Selection.isFragmentSpreadPossible
  rw [SchemaLemmas.get_possible_types_objectE schema.schema typeInScope hscope]
  rw [SchemaLemmas.is_interface_type_wfP schema typeCondition] at hcondition
  rcases hcondition with ⟨fields, hlookup⟩
  simp [GraphQLSchema.getPossibleTypes, hlookup]

theorem union_spreads_in_object_scope
    (schema : WfGraphQLSchema) (typeInScope typeCondition : Name)
    (hscope : schema.schema.isObjectType typeInScope = true)
    (hcondition : schema.schema.isUnionType typeCondition = true) :
    Selection.isFragmentSpreadPossible schema.schema typeInScope typeCondition = true ↔
      typeInScope ∈ schema.schema.unionMembers typeCondition := by
  unfold Selection.isFragmentSpreadPossible
  rw [SchemaLemmas.get_possible_types_objectE schema.schema typeInScope hscope]
  rw [SchemaLemmas.is_union_type_wfP schema typeCondition] at hcondition
  rcases hcondition with ⟨members, hlookup⟩
  simp [GraphQLSchema.getPossibleTypes,
    GraphQLSchema.unionMembers, hlookup, TypeDefinition.unionMembers]

theorem object_spreads_in_interface_scope
    (schema : WfGraphQLSchema) (typeInScope typeCondition : Name)
    (hscope : schema.schema.isInterfaceType typeInScope = true)
    (hcondition : schema.schema.isObjectType typeCondition = true) :
    Selection.isFragmentSpreadPossible schema.schema typeInScope typeCondition = true ↔
      typeCondition ∈ schema.schema.implementation typeInScope := by
  unfold Selection.isFragmentSpreadPossible
  rw [SchemaLemmas.is_interface_type_wfP schema typeInScope] at hscope
  rcases hscope with ⟨fields, hlookup⟩
  rw [SchemaLemmas.get_possible_types_objectE schema.schema typeCondition hcondition]
  simp [GraphQLSchema.getPossibleTypes, hlookup]

theorem object_spreads_in_union_scope
    (schema : WfGraphQLSchema) (typeInScope typeCondition : Name)
    (hscope : schema.schema.isUnionType typeInScope = true)
    (hcondition : schema.schema.isObjectType typeCondition = true) :
    Selection.isFragmentSpreadPossible schema.schema typeInScope typeCondition = true ↔
      typeCondition ∈ schema.schema.unionMembers typeInScope := by
  unfold Selection.isFragmentSpreadPossible
  rw [SchemaLemmas.is_union_type_wfP schema typeInScope] at hscope
  rcases hscope with ⟨members, hlookup⟩
  rw [SchemaLemmas.get_possible_types_objectE schema.schema typeCondition hcondition]
  simp [GraphQLSchema.getPossibleTypes,
    GraphQLSchema.unionMembers, hlookup, TypeDefinition.unionMembers]

end QueryConformanceLemmas
end Theory
end GraphCoQL
