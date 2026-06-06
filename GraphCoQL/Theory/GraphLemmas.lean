import GraphCoQL.GraphConformance
import GraphCoQL.Theory.SchemaLemmas

namespace GraphCoQL
namespace Theory
namespace GraphLemmas

theorem node_beq_true_type_eq [BEq Scalar] {left right : Node Scalar} :
    (left == right) = true -> left.type = right.type := by
  cases left
  cases right
  intro h
  simp [BEq.beq] at h
  exact h.1

theorem label_beq_true_name_eq [BEq Scalar] {left right : Label Scalar} :
    (left == right) = true -> left.name = right.name := by
  cases left
  cases right
  intro h
  simp [BEq.beq] at h
  exact h.1

theorem root_in_nodes [BEq Scalar] (graph : GraphQLGraph Scalar) :
    graph.root ∈ graph.nodes := by
  simp [GraphQLGraph.nodes, List.undup, List.undupAux]

theorem neighbors_are_in_nodes [BEq Scalar] [LawfulBEq (Node Scalar)]
    (graph : GraphQLGraph Scalar) (node : Node Scalar) (label : Label Scalar) (x : Node Scalar) :
    x ∈ GraphQLGraph.neighborsWithLabel node label graph.edges -> x ∈ graph.nodes := by
  intro hx
  unfold GraphQLGraph.neighborsWithLabel at hx
  have hfilter := SchemaLemmas.mem_undup_subset hx
  simp at hfilter
  rcases hfilter with ⟨src, edgeLabel, target, hinfo⟩
  rcases hinfo with ⟨hedgeMem, _hmatches, htarget⟩
  subst x
  unfold GraphQLGraph.nodes
  apply SchemaLemmas.mem_undup_of_mem
  simp [GraphQLGraph.edgeNodes, GraphQLGraph.edgeSource, GraphQLGraph.edgeTarget]
  exact Or.inr ⟨src, edgeLabel, target, hedgeMem, Or.inr rfl⟩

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
  intro hnodes node hmem
  unfold GraphQLGraph.nodesConform at hnodes
  have hnodeConforms : GraphQLGraph.nodeConforms schema.schema checkScalar node = true :=
    SchemaLemmas.list_all_eq_true_of_mem hnodes hmem
  unfold GraphQLGraph.nodeConforms at hnodeConforms
  simp at hnodeConforms
  exact hnodeConforms.1

theorem node_in_graph_has_object_type [BEq Scalar]
    (schema : WfGraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (graph : GraphQLGraph.ConformedGraph schema checkScalar) :
    ∀ node, node ∈ graph.graph.nodes -> schema.schema.isObjectType node.type = true := by
  intro node hmem
  have h := graph.conforms
  simp [GraphQLGraph.conforms] at h
  exact nodes_conform_have_object_type schema checkScalar graph.graph h.2 node hmem

theorem neighbors_are_subtype_of_field [BEq Scalar]
    (schema : WfGraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (graph : GraphQLGraph.ConformedGraph schema checkScalar)
    (node : Node Scalar) (label : Label Scalar) (field : FieldDefinition) :
    schema.schema.lookupFieldInType node.type label.name = some field ->
      ∀ neighbor,
        neighbor ∈ GraphQLGraph.neighborsWithLabel node label graph.graph.edges ->
          neighbor.type ∈ schema.schema.getPossibleTypes field.type.name := by
  intro hfield neighbor hneighbor
  unfold GraphQLGraph.neighborsWithLabel at hneighbor
  have hfilter := SchemaLemmas.mem_undup_subset hneighbor
  simp at hfilter
  rcases hfilter with ⟨src, edgeLabel, target, hinfo⟩
  rcases hinfo with ⟨hedgeMem, hmatches, htarget⟩
  let edge : Node Scalar × Label Scalar × Node Scalar := (src, edgeLabel, target)
  have hsrcType : (GraphQLGraph.edgeSource edge).type = node.type := by
    exact node_beq_true_type_eq hmatches.1
  have hlabelName : (GraphQLGraph.edgeField edge).name = label.name := by
    exact label_beq_true_name_eq hmatches.2
  have htarget' : GraphQLGraph.edgeTarget edge = neighbor := by
    simpa [edge, GraphQLGraph.edgeTarget] using htarget
  have hconforms := graph.conforms
  simp [GraphQLGraph.conforms] at hconforms
  have hedges : GraphQLGraph.edgesConform schema.schema checkScalar graph.graph = true := hconforms.1.2
  unfold GraphQLGraph.edgesConform at hedges
  simp at hedges
  have hedgeConforms :
      GraphQLGraph.edgeConforms schema.schema checkScalar graph.graph edge = true :=
    hedges.2 src edgeLabel target hedgeMem
  unfold GraphQLGraph.edgeConforms at hedgeConforms
  simp [hsrcType, hlabelName, htarget', hfield] at hedgeConforms
  cases hlist : field.type.isList <;> simp [hlist] at hedgeConforms
  · exact hedgeConforms.1.1
  · exact hedgeConforms.1

end GraphLemmas
end Theory
end GraphCoQL
