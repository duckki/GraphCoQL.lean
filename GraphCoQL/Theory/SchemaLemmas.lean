import GraphCoQL.SchemaWellFormedness

namespace GraphCoQL
namespace Theory
namespace SchemaLemmas

theorem list_any_eq_true_of_mem {p : α -> Bool} {x : α} {xs : List α} :
    x ∈ xs -> p x = true -> xs.any p = true := by
  intro hmem hp
  simpa using ⟨x, hmem, hp⟩

theorem list_all_eq_true_of_mem {p : α -> Bool} {x : α} {xs : List α} :
    xs.all p = true -> x ∈ xs -> p x = true := by
  intro hall hmem
  have hall' : ∀ x, x ∈ xs -> p x = true := by simpa using hall
  exact hall' x hmem

theorem mem_undupAux_subset [BEq α] {x : α} (seen : List α) :
    ∀ {xs : List α}, x ∈ List.undupAux seen xs -> x ∈ xs := by
  intro xs hmem
  induction xs generalizing seen with
  | nil =>
      simp [List.undupAux] at hmem
  | cons head tail ih =>
      by_cases hseen : seen.any (· == head) = true
      · simp [List.undupAux, hseen] at hmem
        exact List.mem_cons_of_mem head (ih seen hmem)
      · have hseenFalse : seen.any (· == head) = false := by
          cases h : seen.any (· == head) <;> simp [h] at hseen ⊢
        simp [List.undupAux, hseenFalse] at hmem
        rcases hmem with hhead | htail
        · subst x
          simp
        · exact List.mem_cons_of_mem head (ih (head :: seen) htail)

theorem mem_undup_subset [BEq α] {x : α} {xs : List α} :
    x ∈ List.undup xs -> x ∈ xs := by
  intro hmem
  exact mem_undupAux_subset [] hmem

theorem mem_of_any_beq_true [BEq α] [LawfulBEq α] {x : α} {xs : List α} :
    (xs.any fun y => y == x) = true -> x ∈ xs := by
  intro h
  induction xs with
  | nil =>
      simp at h
  | cons head tail ih =>
      simp at h
      rcases h with hhead | htail
      · subst x
        simp
      · exact List.mem_cons_of_mem head htail

theorem mem_seen_or_undupAux_of_mem [BEq α] [LawfulBEq α] {x : α} (seen : List α) :
    ∀ {xs : List α}, x ∈ xs -> x ∈ seen ∨ x ∈ List.undupAux seen xs := by
  intro xs hmem
  induction xs generalizing seen with
  | nil =>
      simp at hmem
  | cons head tail ih =>
      simp at hmem
      by_cases hseen : seen.any (· == head) = true
      · simp [List.undupAux, hseen]
        rcases hmem with hhead | htail
        · subst x
          exact Or.inl (mem_of_any_beq_true hseen)
        · exact ih seen htail
      · have hseenFalse : seen.any (· == head) = false := by
          cases h : seen.any (· == head) <;> simp [h] at hseen ⊢
        simp [List.undupAux, hseenFalse]
        rcases hmem with hhead | htail
        · subst x
          exact Or.inr (by simp)
        · rcases ih (head :: seen) htail with hseen' | hundup
          · simp at hseen'
            rcases hseen' with hhead | hseenTail
            · subst x
              exact Or.inr (by simp)
            · exact Or.inl hseenTail
          · exact Or.inr (Or.inr hundup)

theorem mem_undup_of_mem [BEq α] [LawfulBEq α] {x : α} {xs : List α} :
    x ∈ xs -> x ∈ List.undup xs := by
  intro hmem
  rcases mem_seen_or_undupAux_of_mem ([] : List α) hmem with hseen | hundup
  · simp at hseen
  · exact hundup

theorem mem_undupAux_name_not_seen {x : Name} {seen xs : List Name} :
    x ∈ List.undupAux seen xs -> ∀ y, y ∈ seen -> y ≠ x := by
  intro hmem
  induction xs generalizing seen with
  | nil =>
      simp [List.undupAux] at hmem
  | cons head tail ih =>
      by_cases hseen : seen.any (· == head) = true
      · simp [List.undupAux, hseen] at hmem
        exact ih hmem
      · have hseenFalse : seen.any (· == head) = false := by
          cases h : seen.any (· == head) <;> simp [h] at hseen ⊢
        simp [List.undupAux, hseenFalse] at hmem
        rcases hmem with hhead | htail
        · subst x
          intro y hy heq
          subst y
          have hany : (seen.any fun z => z == head) = true :=
            list_any_eq_true_of_mem hy (by simp)
          simp [hany] at hseenFalse
        · intro y hy
          exact ih htail y (List.mem_cons_of_mem head hy)

theorem uniqueBy_id_undupAux_name (seen xs : List Name) :
    List.uniqueBy id (List.undupAux seen xs) = true := by
  induction xs generalizing seen with
  | nil =>
      simp [List.undupAux, List.uniqueBy]
  | cons head tail ih =>
      by_cases hseen : seen.any (· == head) = true
      · simp [List.undupAux, hseen, ih]
      · have hseenFalse : seen.any (· == head) = false := by
          cases h : seen.any (· == head) <;> simp [h] at hseen ⊢
        have hnoHead :
            ∀ y, y ∈ List.undupAux (head :: seen) tail -> head ≠ y := by
          intro y hy
          exact mem_undupAux_name_not_seen hy head (by simp)
        simp [List.undupAux, hseenFalse, List.uniqueBy, ih]
        exact hnoHead

theorem uniqueBy_id_undup_name (xs : List Name) :
    List.uniqueBy id (List.undup xs) = true := by
  exact uniqueBy_id_undupAux_name [] xs

theorem lookup_type_in_tdefs (schema : GraphQLSchema) (ty : Name) (tdef : TypeDefinition) :
    schema.lookupType ty = some tdef -> tdef ∈ schema.typeDefinitions := by
  cases schema with
  | mk queryType typeDefinitions =>
      dsimp [GraphQLSchema.lookupType]
      induction typeDefinitions with
      | nil =>
          intro h
          simp [List.getFirst?] at h
      | cons head tail ih =>
          intro h
          simp [List.getFirst?] at h
          split at h
          · cases h
            simp
          · exact List.mem_cons_of_mem head (ih h)

theorem lookup_type_name_wf (schema : GraphQLSchema) (ty : Name) (tdef : TypeDefinition) :
    schema.lookupType ty = some tdef -> ty = tdef.name := by
  cases schema with
  | mk queryType typeDefinitions =>
      dsimp [GraphQLSchema.lookupType]
      induction typeDefinitions with
      | nil =>
          intro h
          simp [List.getFirst?] at h
      | cons head tail ih =>
          intro h
          simp [List.getFirst?] at h
          split at h
          · cases h
            symm
            assumption
          ·
              exact ih h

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
  constructor
  · intro h
    unfold GraphQLSchema.isObjectType at h
    cases hlookup : schema.schema.lookupType ty with
    | none =>
        simp [hlookup] at h
    | some tdef =>
        cases tdef with
        | object name interfaces fields =>
            have hname := lookup_type_name_wf schema.schema ty (.object name interfaces fields) hlookup
            have hname' : ty = name := by simpa [TypeDefinition.name] using hname
            subst name
            exact ⟨interfaces, fields, rfl⟩
        | scalar name =>
            simp [hlookup] at h
        | interface name fields =>
            simp [hlookup] at h
        | union name members =>
            simp [hlookup] at h
        | enum name members =>
            simp [hlookup] at h
  · intro h
    rcases h with ⟨interfaces, fields, hlookup⟩
    simp [GraphQLSchema.isObjectType, hlookup]

theorem is_interface_type_wfP (schema : WfGraphQLSchema) (ty : Name) :
    schema.schema.isInterfaceType ty = true ↔
      ∃ fields, schema.schema.lookupType ty = some (.interface ty fields) := by
  constructor
  · intro h
    unfold GraphQLSchema.isInterfaceType at h
    cases hlookup : schema.schema.lookupType ty with
    | none =>
        simp [hlookup] at h
    | some tdef =>
        cases tdef with
        | interface name fields =>
            have hname := lookup_type_name_wf schema.schema ty (.interface name fields) hlookup
            have hname' : ty = name := by simpa [TypeDefinition.name] using hname
            subst name
            exact ⟨fields, rfl⟩
        | scalar name =>
            simp [hlookup] at h
        | object name interfaces fields =>
            simp [hlookup] at h
        | union name members =>
            simp [hlookup] at h
        | enum name members =>
            simp [hlookup] at h
  · intro h
    rcases h with ⟨fields, hlookup⟩
    simp [GraphQLSchema.isInterfaceType, hlookup]

theorem is_union_type_wfP (schema : WfGraphQLSchema) (ty : Name) :
    schema.schema.isUnionType ty = true ↔
      ∃ members, schema.schema.lookupType ty = some (.union ty members) := by
  constructor
  · intro h
    unfold GraphQLSchema.isUnionType at h
    cases hlookup : schema.schema.lookupType ty with
    | none =>
        simp [hlookup] at h
    | some tdef =>
        cases tdef with
        | union name members =>
            have hname := lookup_type_name_wf schema.schema ty (.union name members) hlookup
            have hname' : ty = name := by simpa [TypeDefinition.name] using hname
            subst name
            exact ⟨members, rfl⟩
        | scalar name =>
            simp [hlookup] at h
        | object name interfaces fields =>
            simp [hlookup] at h
        | interface name fields =>
            simp [hlookup] at h
        | enum name members =>
            simp [hlookup] at h
  · intro h
    rcases h with ⟨members, hlookup⟩
    simp [GraphQLSchema.isUnionType, hlookup]

theorem union_has_objects (schema : WfGraphQLSchema) (ty t : Name) :
    t ∈ schema.schema.unionMembers ty -> schema.schema.isObjectType t = true := by
  intro hin
  unfold GraphQLSchema.unionMembers at hin
  cases hlookup : schema.schema.lookupType ty with
  | none =>
      simp [hlookup] at hin
  | some tdef =>
      cases tdef with
      | union name members =>
          simp [hlookup] at hin
          have htdefMem :
              TypeDefinition.union name members ∈ schema.schema.typeDefinitions :=
            lookup_type_in_tdefs schema.schema ty (.union name members) hlookup
          have htdefWf :
              schema.schema.isWfTypeDef (.union name members) = true := by
            have h := schema.isWf
            simp [GraphQLSchema.isWfSchema] at h
            exact h.2 (.union name members) htdefMem
          simp [GraphQLSchema.isWfTypeDef] at htdefWf
          exact htdefWf.1.2 t hin
      | scalar name =>
          simp [hlookup, TypeDefinition.unionMembers] at hin
      | object name interfaces fields =>
          simp [hlookup, TypeDefinition.unionMembers] at hin
      | interface name fields =>
          simp [hlookup, TypeDefinition.unionMembers] at hin
      | enum name members =>
          simp [hlookup, TypeDefinition.unionMembers] at hin

theorem in_tdefs_get_first (tdef : TypeDefinition) (tdefs : List TypeDefinition) :
    List.uniqueBy TypeDefinition.name tdefs = true ->
      tdef ∈ tdefs ->
        List.getFirst? (fun t => t.name == tdef.name) tdefs = some tdef := by
  intro huniq hmem
  induction tdefs with
  | nil =>
      simp at hmem
  | cons head tail ih =>
      simp [List.getFirst?]
      simp [List.uniqueBy] at huniq
      rcases huniq with ⟨hheadUnique, htailUnique⟩
      simp at hmem
      rcases hmem with hhead | htail
      · subst tdef
        simp
      · have hnameNe : head.name ≠ tdef.name := by
          intro hname
          exact hheadUnique tdef htail hname
        simp [hnameNe, ih htailUnique htail]

theorem in_tdefs_lookup (schema : WfGraphQLSchema) (tdef : TypeDefinition) :
    tdef ∈ schema.schema.typeDefinitions ->
      schema.schema.lookupType tdef.name = some tdef := by
  intro hmem
  unfold GraphQLSchema.lookupType
  have huniq : List.uniqueBy TypeDefinition.name schema.schema.typeDefinitions = true := by
    have h := schema.isWf
    simp [GraphQLSchema.isWfSchema] at h
    exact h.1.2
  exact in_tdefs_get_first tdef schema.schema.typeDefinitions huniq hmem

theorem in_implementation_is_object (schema : WfGraphQLSchema) (ty t : Name) :
    t ∈ schema.schema.implementation ty -> schema.schema.isObjectType t = true := by
  intro hin
  unfold GraphQLSchema.implementation at hin
  have hfilter := mem_undup_subset hin
  simp at hfilter
  rcases hfilter with ⟨tdef, htdefMem, hmap⟩
  cases tdef with
  | object name interfaces fields =>
      simp at hmap
      rcases hmap with ⟨_, hname⟩
      subst name
      have hlookup := in_tdefs_lookup schema (.object t interfaces fields) htdefMem
      have hlookup' : schema.schema.lookupType t = some (.object t interfaces fields) := by
        simpa [TypeDefinition.name] using hlookup
      simp [GraphQLSchema.isObjectType, hlookup']
  | scalar name =>
      simp at hmap
  | interface name fields =>
      simp at hmap
  | union name members =>
      simp at hmap
  | enum name members =>
      simp at hmap

theorem uniq_get_possible_types (schema : WfGraphQLSchema) (ty : Name) :
    List.uniqueBy id (schema.schema.getPossibleTypes ty) = true := by
  unfold GraphQLSchema.getPossibleTypes
  cases hlookup : schema.schema.lookupType ty with
  | none =>
      simp [List.uniqueBy]
  | some tdef =>
      cases tdef with
      | object name interfaces fields =>
          simp [List.uniqueBy]
      | interface name fields =>
          simp [GraphQLSchema.implementation, uniqueBy_id_undup_name]
      | union name members =>
          simp
          have htdefMem :
              TypeDefinition.union name members ∈ schema.schema.typeDefinitions :=
            lookup_type_in_tdefs schema.schema ty (.union name members) hlookup
          have htdefWf :
              schema.schema.isWfTypeDef (.union name members) = true := by
            have h := schema.isWf
            simp [GraphQLSchema.isWfSchema] at h
            exact h.2 (.union name members) htdefMem
          simp [GraphQLSchema.isWfTypeDef] at htdefWf
          exact htdefWf.2
      | scalar name =>
          simp [List.uniqueBy]
      | enum name members =>
          simp [List.uniqueBy]

theorem in_possible_types_is_object (schema : WfGraphQLSchema) (ty t : Name) :
    t ∈ schema.schema.getPossibleTypes ty -> schema.schema.isObjectType t = true := by
  intro hin
  unfold GraphQLSchema.getPossibleTypes at hin
  cases hlookup : schema.schema.lookupType ty with
  | none =>
      simp [hlookup] at hin
  | some tdef =>
      cases tdef with
      | object name interfaces fields =>
          simp [hlookup] at hin
          subst t
          simp [GraphQLSchema.isObjectType, hlookup]
      | interface name fields =>
          simp [hlookup] at hin
          exact in_implementation_is_object schema ty t hin
      | union name members =>
          simp [hlookup] at hin
          have hinUnion : t ∈ schema.schema.unionMembers ty := by
            simp [GraphQLSchema.unionMembers, hlookup, TypeDefinition.unionMembers, hin]
          exact union_has_objects schema ty t hinUnion
      | scalar name =>
          simp [hlookup] at hin
      | enum name members =>
          simp [hlookup] at hin

end SchemaLemmas
end Theory
end GraphCoQL
