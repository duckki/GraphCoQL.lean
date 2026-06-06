import GraphCoQL.QuerySemantics
import GraphCoQL.Theory.GraphLemmas
import GraphCoQL.Theory.QueryNormalFormLemmas

namespace GraphCoQL
namespace Theory
namespace QuerySemanticsLemmas

theorem exec_frags_nil_func : True := by sorry
theorem exec_cat_frags_func : True := by sorry
theorem exec_inlined_func : True := by sorry
theorem exec_filter_no_repeat : True := by sorry
theorem completed_value_are_non_redundant : True := by sorry
theorem exec_non_redundant : True := by sorry
theorem normalize_selections_preserves_semantics : True := by sorry
theorem normalize_preserves_query_semantics : True := by sorry
theorem exec2_cat : True := by sorry
theorem exec_inlines_nil : True := by sorry
theorem exec2_inlines_nil : True := by sorry
theorem exec_inv_inlines_nil : True := by sorry
theorem find_frags_nil_then_N_applies : True := by sorry
theorem exec_sel_eq_simpl_exec : True := by sorry
theorem exec_query_eq_simpl_exec : True := by sorry
theorem exec_normalized_selections_eq_simpl_exec : True := by sorry
theorem exec_normalized_query_eq_simpl_exec : True := by sorry

end QuerySemanticsLemmas
end Theory
end GraphCoQL
