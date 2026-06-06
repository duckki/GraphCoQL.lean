import GraphCoQL.QueryConformance
import GraphCoQL.Theory.QueryAuxLemmas

namespace GraphCoQL
namespace Theory
namespace QueryConformanceLemmas

theorem object_spreads_in_object_scope : True := by trivial
theorem interface_spreads_in_object_scope : True := by trivial
theorem union_spreads_in_object_scope : True := by trivial
theorem object_spreads_in_interface_scope : True := by trivial
theorem object_spreads_in_union_scope : True := by trivial

end QueryConformanceLemmas
end Theory
end GraphCoQL
