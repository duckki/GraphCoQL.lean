import GraphCoQL.Graph
import GraphCoQL.QueryConformance

namespace GraphCoQL

namespace GraphQLGraph

def edgeSource (edge : Node Scalar × Label Scalar × Node Scalar) : Node Scalar :=
  edge.1

def edgeField (edge : Node Scalar × Label Scalar × Node Scalar) : Label Scalar :=
  edge.2.1

def edgeTarget (edge : Node Scalar × Label Scalar × Node Scalar) : Node Scalar :=
  edge.2.2

def edgeNodes (edge : Node Scalar × Label Scalar × Node Scalar) : List (Node Scalar) :=
  [edgeSource edge, edgeTarget edge]

def nodes [BEq Scalar] (graph : GraphQLGraph Scalar) : List (Node Scalar) :=
  List.undup (graph.root :: (graph.edges.flatMap edgeNodes))

def property [BEq Scalar] (node : Node Scalar) (label : Label Scalar) : Option (Value Scalar) :=
  match List.getFirst? (fun prop => prop.1 == label) node.props with
  | some (_, value) => some value
  | none => none

def neighbors [BEq Scalar]
    (node : Node Scalar) (edges : List (Node Scalar × Label Scalar × Node Scalar)) :
    List (Node Scalar) :=
  List.undup <| edges.filterMap fun edge =>
    if edgeSource edge == node then some (edgeTarget edge) else none

def neighborsWithLabel [BEq Scalar]
    (node : Node Scalar) (label : Label Scalar)
    (edges : List (Node Scalar × Label Scalar × Node Scalar)) : List (Node Scalar) :=
  List.undup <| edges.filterMap fun edge =>
    if edgeSource edge == node && edgeField edge == label then some (edgeTarget edge) else none

def rootTypeConforms (schema : GraphQLSchema) (root : Node Scalar) : Bool :=
  root.type == schema.queryType

def labelArgumentsConform [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (ty : Name) (label : Label Scalar) : Bool :=
  label.args.all fun (argName, value) =>
    match schema.lookupArgumentInTypeAndField ty label.name argName with
    | some arg => schema.isValidValue checkScalar arg.type value
    | none => false

def isFieldUniqueForSourceNode [BEq Scalar]
    (graph : GraphQLGraph Scalar) (srcNode : Node Scalar) (label : Label Scalar) : Bool :=
  List.uniqueBy id (graph.edges.filter fun edge => edgeSource edge == srcNode && edgeField edge == label)

def edgeConforms [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (graph : GraphQLGraph Scalar)
    (edge : Node Scalar × Label Scalar × Node Scalar) : Bool :=
  match schema.lookupFieldInType (edgeSource edge).type (edgeField edge).name with
  | some field =>
      if !field.type.isList then
        (edgeTarget edge).type ∈ schema.getPossibleTypes field.type.name
          && isFieldUniqueForSourceNode graph (edgeSource edge) (edgeField edge)
          && labelArgumentsConform schema checkScalar (edgeSource edge).type (edgeField edge)
      else
        (edgeTarget edge).type ∈ schema.getPossibleTypes field.type.name
          && labelArgumentsConform schema checkScalar (edgeSource edge).type (edgeField edge)
  | none => false

def edgesConform [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (graph : GraphQLGraph Scalar) : Bool :=
  List.uniqueBy id graph.edges && graph.edges.all (edgeConforms schema checkScalar graph)

def nodeConforms [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (node : Node Scalar) : Bool :=
  schema.isObjectType node.type
    && node.props.all (fun (label, value) =>
      match schema.lookupFieldType node.type label.name with
      | some fieldType =>
          labelArgumentsConform schema checkScalar node.type label
            && schema.isValidValue checkScalar fieldType value
      | none => false)

def nodesConform [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (graph : GraphQLGraph Scalar) : Bool :=
  graph.nodes.all (nodeConforms schema checkScalar)

def conforms [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (graph : GraphQLGraph Scalar) : Bool :=
  rootTypeConforms schema graph.root
    && edgesConform schema checkScalar graph
    && nodesConform schema checkScalar graph

structure ConformedGraph [BEq Scalar] (schema : WfGraphQLSchema)
    (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool) where
  graph : GraphQLGraph Scalar
  conforms : graph.conforms schema.schema checkScalar = true

end GraphQLGraph

end GraphCoQL
