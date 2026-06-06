import GraphCoQL.GraphConformance
import GraphCoQL.Theory.SchemaLemmas

namespace GraphCoQL
namespace Theory
namespace GraphLemmas

theorem root_in_nodes [BEq Scalar] (graph : GraphQLGraph Scalar) :
    graph.root ∈ graph.nodes := by
  sorry

theorem neighbors_are_in_nodes [BEq Scalar]
    (graph : GraphQLGraph Scalar) (node : Node Scalar) (label : Label Scalar) (x : Node Scalar) :
    x ∈ GraphQLGraph.neighborsWithLabel node label graph.edges -> x ∈ graph.nodes := by
  sorry

theorem ohead_in_nodes [BEq Scalar]
    (graph : GraphQLGraph Scalar) (nodes : List (Node Scalar)) (node : Node Scalar) :
    (∀ candidate, candidate ∈ nodes -> candidate ∈ graph.nodes) ->
      nodes.head? = some node ->
        node ∈ graph.nodes := by
  cases nodes with
  | nil =>
      intro _ h
      simp at h
  | cons head tail =>
      intro hmem hhead
      simp at hhead
      subst node
      exact hmem head (by simp)

theorem root_query_type [BEq Scalar]
    (schema : WfGraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (graph : GraphQLGraph.ConformedGraph schema checkScalar) :
    graph.graph.root.type = schema.schema.queryType := by
  have h := graph.conforms
  simp [GraphQLGraph.conforms, GraphQLGraph.rootTypeConforms] at h
  exact h.1.1

theorem nodes_conform_have_object_type [BEq Scalar]
    (schema : WfGraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (graph : GraphQLGraph Scalar) :
    graph.nodesConform schema.schema checkScalar = true ->
      ∀ node, node ∈ graph.nodes -> schema.schema.isObjectType node.type = true := by
  sorry

theorem node_in_graph_has_object_type [BEq Scalar]
    (schema : WfGraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (graph : GraphQLGraph.ConformedGraph schema checkScalar) :
    ∀ node, node ∈ graph.graph.nodes -> schema.schema.isObjectType node.type = true := by
  sorry

theorem neighbors_are_subtype_of_field [BEq Scalar]
    (schema : WfGraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (graph : GraphQLGraph.ConformedGraph schema checkScalar)
    (node : Node Scalar) (label : Label Scalar) (field : FieldDefinition) :
    schema.schema.lookupFieldInType node.type label.name = some field ->
      ∀ neighbor,
        neighbor ∈ GraphQLGraph.neighborsWithLabel node label graph.graph.edges ->
          neighbor.type ∈ schema.schema.getPossibleTypes field.type.name := by
  sorry

end GraphLemmas
end Theory
end GraphCoQL
