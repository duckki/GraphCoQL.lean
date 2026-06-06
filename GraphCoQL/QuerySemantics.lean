import GraphCoQL.GraphConformance
import GraphCoQL.Response
import GraphCoQL.QueryNormalForm

namespace GraphCoQL

namespace GraphQLGraph

def completeValue [BEq Scalar] (fieldType : GType) (value : Option (Value Scalar)) :
    ResponseValue Scalar :=
  match fieldType, value with
  | .named _, some (.scalar scalar) => .leaf (some scalar)
  | .named _, none => .leaf none
  | .list elemTy, some (.list values) =>
      .array (values.map fun value => completeValue elemTy (some value))
  | .list _, none => .leaf none
  | _, _ => .leaf none

mutual

partial def executeSelection [BEq Scalar]
    (schema : GraphQLSchema) (graph : GraphQLGraph Scalar) (node : Node Scalar) :
    Selection Scalar -> Option (Name × ResponseValue Scalar)
  | .singleField fieldName args
  | .singleAliasedField _ fieldName args =>
      let label : Label Scalar := { name := fieldName, args := args }
      match schema.lookupFieldType node.type fieldName with
      | some fieldType => some (fieldName, completeValue fieldType (property node label))
      | none => none
  | .nestedField fieldName args selections
  | .nestedAliasedField _ fieldName args selections =>
      let label : Label Scalar := { name := fieldName, args := args }
      match schema.lookupFieldType node.type fieldName with
      | some (.list _) =>
          let values :=
            neighborsWithLabel node label graph.edges |>.map fun neighbor =>
              ResponseValue.object (executeSelections schema graph neighbor selections)
          some (fieldName, .array values)
      | some _ =>
          match (neighborsWithLabel node label graph.edges).head? with
          | some neighbor => some (fieldName, .object (executeSelections schema graph neighbor selections))
          | none => some (fieldName, .leaf none)
      | none => none
  | .inlineFragment typeCondition selections =>
      if Selection.doesFragmentTypeApply schema node.type typeCondition then
        some ("", .object (executeSelections schema graph node selections))
      else
        none

partial def executeSelections [BEq Scalar]
    (schema : GraphQLSchema) (graph : GraphQLGraph Scalar) (node : Node Scalar)
    (selections : List (Selection Scalar)) : GraphQLResponse Scalar :=
  selections.filterMap (executeSelection schema graph node)

end

def executeQuery [BEq Scalar]
    (schema : GraphQLSchema) (graph : GraphQLGraph Scalar) (query : Query Scalar) :
    GraphQLResponse Scalar :=
  executeSelections schema graph graph.root query.selectionSet

def simplExecuteQuery [BEq Scalar]
    (schema : GraphQLSchema) (graph : GraphQLGraph Scalar) (query : Query Scalar) :
    GraphQLResponse Scalar :=
  executeQuery schema graph query.normalize

end GraphQLGraph

end GraphCoQL
