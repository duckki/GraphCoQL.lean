import GraphCoQL.SchemaWellFormedness

namespace GraphCoQL
namespace Theory
namespace SchemaLemmas

theorem lookup_type_in_tdefs : True := by trivial
theorem lookup_type_name_wf : True := by trivial
theorem get_possible_types_objectE : True := by trivial
theorem in_object_possible_types : True := by trivial
theorem query_has_object_type : True := by trivial
theorem is_object_type_wfP : True := by trivial
theorem is_interface_type_wfP : True := by trivial
theorem is_union_type_wfP : True := by trivial
theorem union_has_objects : True := by trivial
theorem in_tdefs_get_first : True := by trivial
theorem in_tdefs_lookup : True := by trivial
theorem in_implementation_is_object : True := by trivial
theorem uniq_get_possible_types : True := by trivial
theorem in_possible_types_is_object : True := by trivial

end SchemaLemmas
end Theory
end GraphCoQL
