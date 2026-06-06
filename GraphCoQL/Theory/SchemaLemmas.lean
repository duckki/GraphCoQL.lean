import GraphCoQL.SchemaWellFormedness

namespace GraphCoQL
namespace Theory
namespace SchemaLemmas

theorem lookup_type_in_tdefs (schema : GraphQLSchema) (ty : Name) (tdef : TypeDefinition) :
    schema.lookupType ty = some tdef -> tdef ∈ schema.typeDefinitions := by
  sorry

theorem lookup_type_name_wf (schema : GraphQLSchema) (ty : Name) (tdef : TypeDefinition) :
    schema.lookupType ty = some tdef -> ty = tdef.name := by
  sorry

theorem get_possible_types_objectE (schema : GraphQLSchema) (ty : Name) :
    schema.isObjectType ty = true -> schema.getPossibleTypes ty = [ty] := by
  intro hobj
  unfold GraphQLSchema.isObjectType at hobj
  unfold GraphQLSchema.getPossibleTypes
  cases hlookup : schema.lookupType ty with
  | none =>
      simp [hlookup] at hobj
  | some tdef =>
      cases tdef with
      | object name interfaces fields =>
          have hname : ty = name := lookup_type_name_wf schema ty (.object name interfaces fields) hlookup
          simp [hname]
      | scalar name =>
          simp [hlookup] at hobj
      | interface name fields =>
          simp [hlookup] at hobj
      | union name members =>
          simp [hlookup] at hobj
      | enum name members =>
          simp [hlookup] at hobj

theorem in_object_possible_types (schema : GraphQLSchema) (t ty : Name) :
    schema.isObjectType ty = true -> t ∈ schema.getPossibleTypes ty -> t = ty := by
  intro hobj hin
  rw [get_possible_types_objectE schema ty hobj] at hin
  simpa using hin

theorem query_has_object_type (schema : WfGraphQLSchema) :
    schema.schema.isObjectType schema.schema.queryType = true := by
  have h := schema.isWf
  simp [GraphQLSchema.isWfSchema] at h
  exact h.1.1

theorem is_object_type_wfP (schema : WfGraphQLSchema) (ty : Name) :
    schema.schema.isObjectType ty = true ↔
      ∃ interfaces fields, schema.schema.lookupType ty = some (.object ty interfaces fields) := by
  sorry

theorem is_interface_type_wfP (schema : WfGraphQLSchema) (ty : Name) :
    schema.schema.isInterfaceType ty = true ↔
      ∃ fields, schema.schema.lookupType ty = some (.interface ty fields) := by
  sorry

theorem is_union_type_wfP (schema : WfGraphQLSchema) (ty : Name) :
    schema.schema.isUnionType ty = true ↔
      ∃ members, schema.schema.lookupType ty = some (.union ty members) := by
  sorry

theorem union_has_objects (schema : WfGraphQLSchema) (ty t : Name) :
    t ∈ schema.schema.unionMembers ty -> schema.schema.isObjectType t = true := by
  sorry

theorem in_tdefs_get_first (tdef : TypeDefinition) (tdefs : List TypeDefinition) :
    List.uniqueBy TypeDefinition.name tdefs = true ->
      tdef ∈ tdefs ->
        List.getFirst? (fun t => t.name == tdef.name) tdefs = some tdef := by
  sorry

theorem in_tdefs_lookup (schema : WfGraphQLSchema) (tdef : TypeDefinition) :
    tdef ∈ schema.schema.typeDefinitions ->
      schema.schema.lookupType tdef.name = some tdef := by
  sorry

theorem in_implementation_is_object (schema : WfGraphQLSchema) (ty t : Name) :
    t ∈ schema.schema.implementation ty -> schema.schema.isObjectType t = true := by
  sorry

theorem uniq_get_possible_types (schema : WfGraphQLSchema) (ty : Name) :
    List.uniqueBy id (schema.schema.getPossibleTypes ty) = true := by
  sorry

theorem in_possible_types_is_object (schema : WfGraphQLSchema) (ty t : Name) :
    t ∈ schema.schema.getPossibleTypes ty -> schema.schema.isObjectType t = true := by
  sorry

end SchemaLemmas
end Theory
end GraphCoQL
