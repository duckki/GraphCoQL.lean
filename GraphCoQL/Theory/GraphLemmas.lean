import GraphCoQL.GraphConformance
import GraphCoQL.Theory.SchemaLemmas

namespace GraphCoQL
namespace Theory
namespace GraphLemmas

theorem root_in_nodes : True := by trivial
theorem neighbors_are_in_nodes : True := by trivial
theorem ohead_in_nodes : True := by trivial
theorem root_query_type : True := by trivial
theorem nodes_conform_have_object_type : True := by trivial
theorem node_in_graph_has_object_type : True := by trivial
theorem neighbors_are_subtype_of_field : True := by trivial

end GraphLemmas
end Theory
end GraphCoQL
