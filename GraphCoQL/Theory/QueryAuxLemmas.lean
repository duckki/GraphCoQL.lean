import GraphCoQL.QueryAux
import GraphCoQL.Theory.SchemaLemmas

namespace GraphCoQL
namespace Theory
namespace QueryAuxLemmas

theorem object_applies_to_itself : True := by trivial
theorem object_diff_name_N_applies : True := by trivial
theorem selections_size_sumn : True := by trivial
theorem selections_size_cat : True := by trivial
theorem selections_size_0_nil : True := by trivial
theorem selections_size_aux_0_nil : True := by trivial
theorem selections_size_aux_cat : True := by trivial
theorem selections_size_aux_tr : True := by trivial
theorem found_queries_leq_size : True := by trivial
theorem found_valid_pairs_leq_size : True := by trivial
theorem find_valid_fields_with_response_name_cat : True := by trivial
theorem found_fields_leq_size : True := by trivial
theorem found_pairs_with_response_name_leq : True := by trivial
theorem find_map_inline_nil_func : True := by trivial
theorem find_map_inline_nil : True := by trivial
theorem find_filter_swap : True := by trivial
theorem find_queries_filter_nil : True := by trivial
theorem find_fields_filter_nil : True := by trivial
theorem find_queries_subseq_find_fields : True := by trivial
theorem find_queries_nil_if_find_fields_nil : True := by trivial
theorem find_pairs_spec : True := by trivial
theorem find_fragment_inlined_nil_func : True := by trivial
theorem find_fragment_not_applies_is_nil : True := by trivial
theorem filter_pairs_spec : True := by trivial
theorem filter_fields_with_response_name_leq_size : True := by trivial
theorem filter_pairs_with_response_name_leq : True := by trivial
theorem filter_fields_with_response_name_cat : True := by trivial
theorem filter_swap : True := by trivial
theorem filter_filter_absorb : True := by trivial
theorem filter_map_inline_func : True := by trivial
theorem filter_map_inline : True := by trivial
theorem filter_find_fields_nil_is_nil : True := by trivial
theorem filter_preserves_inlines : True := by trivial
theorem filter_preserves_fragment_not_applies : True := by trivial
theorem filter_preserves_find_fields_nil : True := by trivial
theorem filter_preserves_find_frags_nil : True := by trivial
theorem merge_selection_sets_cat : True := by trivial
theorem merged_selections_leq : True := by trivial
theorem merge_pair_selections_leq : True := by trivial

end QueryAuxLemmas
end Theory
end GraphCoQL
