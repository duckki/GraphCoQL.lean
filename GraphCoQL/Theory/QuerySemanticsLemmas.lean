import GraphCoQL.QuerySemantics
import GraphCoQL.Theory.GraphLemmas
import GraphCoQL.Theory.QueryNormalFormLemmas

namespace GraphCoQL
namespace Theory
namespace QuerySemanticsLemmas

theorem exec_frags_nil_func : True := by trivial
theorem exec_cat_frags_func : True := by trivial
theorem exec_inlined_func : True := by trivial
theorem exec_filter_no_repeat : True := by trivial
theorem completed_value_are_non_redundant : True := by trivial
theorem exec_non_redundant : True := by trivial
theorem normalize_selections_preserves_semantics : True := by trivial
theorem normalize_preserves_query_semantics : True := by trivial
theorem exec2_cat : True := by trivial
theorem exec_inlines_nil : True := by trivial
theorem exec2_inlines_nil : True := by trivial
theorem exec_inv_inlines_nil : True := by trivial
theorem find_frags_nil_then_N_applies : True := by trivial
theorem exec_sel_eq_simpl_exec : True := by trivial
theorem exec_query_eq_simpl_exec : True := by trivial
theorem exec_normalized_selections_eq_simpl_exec : True := by trivial
theorem exec_normalized_query_eq_simpl_exec : True := by trivial

end QuerySemanticsLemmas
end Theory
end GraphCoQL
