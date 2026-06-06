import GraphCoQL.QueryAux
import GraphCoQL.Theory.SchemaLemmas

namespace GraphCoQL
namespace Theory
namespace QueryAuxLemmas

theorem object_applies_to_itself : True := by sorry
theorem object_diff_name_N_applies : True := by sorry
theorem selections_size_sumn : True := by sorry
theorem selections_size_cat : True := by sorry
theorem selections_size_0_nil : True := by sorry
theorem selections_size_aux_0_nil : True := by sorry
theorem selections_size_aux_cat : True := by sorry
theorem selections_size_aux_tr : True := by sorry
theorem found_queries_leq_size : True := by sorry
theorem found_valid_pairs_leq_size : True := by sorry
theorem find_valid_fields_with_response_name_cat : True := by sorry
theorem found_fields_leq_size : True := by sorry
theorem found_pairs_with_response_name_leq : True := by sorry
theorem find_map_inline_nil_func : True := by sorry
theorem find_map_inline_nil : True := by sorry
theorem find_filter_swap : True := by sorry
theorem find_queries_filter_nil : True := by sorry
theorem find_fields_filter_nil : True := by sorry
theorem find_queries_subseq_find_fields : True := by sorry
theorem find_queries_nil_if_find_fields_nil : True := by sorry
theorem find_pairs_spec : True := by sorry
theorem find_fragment_inlined_nil_func : True := by sorry
theorem find_fragment_not_applies_is_nil : True := by sorry
theorem filter_pairs_spec : True := by sorry
theorem filter_fields_with_response_name_leq_size : True := by sorry
theorem filter_pairs_with_response_name_leq : True := by sorry
theorem filter_fields_with_response_name_cat : True := by sorry
theorem filter_swap : True := by sorry
theorem filter_filter_absorb : True := by sorry
theorem filter_map_inline_func : True := by sorry
theorem filter_map_inline : True := by sorry
theorem filter_find_fields_nil_is_nil : True := by sorry
theorem filter_preserves_inlines : True := by sorry
theorem filter_preserves_fragment_not_applies : True := by sorry
theorem filter_preserves_find_fields_nil : True := by sorry
theorem filter_preserves_find_frags_nil : True := by sorry
theorem merge_selection_sets_cat : True := by sorry
theorem merged_selections_leq : True := by sorry
theorem merge_pair_selections_leq : True := by sorry

end QueryAuxLemmas
end Theory
end GraphCoQL
