import GraphCoQL.GraphConformance
import GraphCoQL.Response
import GraphCoQL.QueryNormalForm

namespace GraphCoQL

namespace GraphQLGraph

def completeValue {Scalar : Type u} [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar) (fieldType : GType) (value : Option (Value Scalar)) :
    ResponseValue Scalar :=
  match fieldType, value with
  | .named name, some (.scalar scalar) =>
      if checkScalar schema name (coerce scalar) then
        .leaf (some (coerce scalar))
      else
        .leaf none
  | .list elemTy, some (.list values) =>
      .array (values.map fun value => completeValue schema checkScalar coerce elemTy (some value))
  | _, _ => .leaf none

def executeSelections {Scalar : Type u} [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar) (graph : GraphQLGraph Scalar) (node : Node Scalar) :
    List (Selection Scalar) -> GraphQLResponse Scalar
  | [] => []
  | .singleField fieldName args :: rest =>
      match schema.lookupFieldInType node.type fieldName with
      | some field =>
          let label : Label Scalar := { name := fieldName, args := args }
          (fieldName, completeValue schema checkScalar coerce field.type (property node label)) ::
            executeSelections schema checkScalar coerce graph node
              (Selection.filterFieldsWithResponseName fieldName rest)
      | none => executeSelections schema checkScalar coerce graph node rest
  | .singleAliasedField alias fieldName args :: rest =>
      match schema.lookupFieldInType node.type fieldName with
      | some field =>
          let label : Label Scalar := { name := fieldName, args := args }
          (alias, completeValue schema checkScalar coerce field.type (property node label)) ::
            executeSelections schema checkScalar coerce graph node
              (Selection.filterFieldsWithResponseName alias rest)
      | none => executeSelections schema checkScalar coerce graph node rest
  | .nestedField fieldName args selections :: rest =>
      match schema.lookupFieldInType node.type fieldName with
      | some field =>
          let label : Label Scalar := { name := fieldName, args := args }
          let fieldsWithName := Selection.findValidFieldsWithResponseName schema fieldName node.type rest
          let merged := selections ++ Selection.mergeSelectionSets fieldsWithName
          let response :=
            match field.type with
            | .list _ =>
                .array ((neighborsWithLabel node label graph.edges).map fun neighbor =>
                  ResponseValue.object (executeSelections schema checkScalar coerce graph neighbor merged))
            | .named _ =>
                match (neighborsWithLabel node label graph.edges).head? with
                | some neighbor =>
                    .object (executeSelections schema checkScalar coerce graph neighbor merged)
                | none => .leaf none
          (fieldName, response) ::
            executeSelections schema checkScalar coerce graph node
              (Selection.filterFieldsWithResponseName fieldName rest)
      | none => executeSelections schema checkScalar coerce graph node rest
  | .nestedAliasedField alias fieldName args selections :: rest =>
      match schema.lookupFieldInType node.type fieldName with
      | some field =>
          let label : Label Scalar := { name := fieldName, args := args }
          let fieldsWithName := Selection.findValidFieldsWithResponseName schema alias node.type rest
          let merged := selections ++ Selection.mergeSelectionSets fieldsWithName
          let response :=
            match field.type with
            | .list _ =>
                .array ((neighborsWithLabel node label graph.edges).map fun neighbor =>
                  ResponseValue.object (executeSelections schema checkScalar coerce graph neighbor merged))
            | .named _ =>
                match (neighborsWithLabel node label graph.edges).head? with
                | some neighbor =>
                    .object (executeSelections schema checkScalar coerce graph neighbor merged)
                | none => .leaf none
          (alias, response) ::
            executeSelections schema checkScalar coerce graph node
              (Selection.filterFieldsWithResponseName alias rest)
      | none => executeSelections schema checkScalar coerce graph node rest
  | .inlineFragment typeCondition selections :: rest =>
      if Selection.doesFragmentTypeApply schema node.type typeCondition then
        executeSelections schema checkScalar coerce graph node (selections ++ rest)
      else
        executeSelections schema checkScalar coerce graph node rest
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    first
    | apply Selection.filterFieldsWithResponseName_lt_cons
    | apply Selection.mergeSelectionSets_bound_append_lt_nestedField
      exact Selection.findValidFieldsWithResponseName_le_size _ _ _ _
    | apply Selection.mergeSelectionSets_bound_append_lt_nestedAliasedField
      exact Selection.findValidFieldsWithResponseName_le_size _ _ _ _
    | apply Selection.selectionsSize_append_lt_inline_cons
    | apply Selection.selectionsSize_tail_lt_cons
    | omega

def simplExecuteSelections {Scalar : Type u} [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar) (graph : GraphQLGraph Scalar) (node : Node Scalar) :
    List (Selection Scalar) -> GraphQLResponse Scalar
  | [] => []
  | .singleField fieldName args :: rest =>
      match schema.lookupFieldInType node.type fieldName with
      | some field =>
          let label : Label Scalar := { name := fieldName, args := args }
          (fieldName, completeValue schema checkScalar coerce field.type (property node label)) ::
            simplExecuteSelections schema checkScalar coerce graph node rest
      | none => simplExecuteSelections schema checkScalar coerce graph node rest
  | .singleAliasedField alias fieldName args :: rest =>
      match schema.lookupFieldInType node.type fieldName with
      | some field =>
          let label : Label Scalar := { name := fieldName, args := args }
          (alias, completeValue schema checkScalar coerce field.type (property node label)) ::
            simplExecuteSelections schema checkScalar coerce graph node rest
      | none => simplExecuteSelections schema checkScalar coerce graph node rest
  | .nestedField fieldName args selections :: rest =>
      match schema.lookupFieldInType node.type fieldName with
      | some field =>
          let label : Label Scalar := { name := fieldName, args := args }
          let response :=
            match field.type with
            | .list _ =>
                .array ((neighborsWithLabel node label graph.edges).map fun neighbor =>
                  ResponseValue.object (simplExecuteSelections schema checkScalar coerce graph neighbor selections))
            | .named _ =>
                match (neighborsWithLabel node label graph.edges).head? with
                | some neighbor =>
                    .object (simplExecuteSelections schema checkScalar coerce graph neighbor selections)
                | none => .leaf none
          (fieldName, response) ::
            simplExecuteSelections schema checkScalar coerce graph node rest
      | none => simplExecuteSelections schema checkScalar coerce graph node rest
  | .nestedAliasedField alias fieldName args selections :: rest =>
      match schema.lookupFieldInType node.type fieldName with
      | some field =>
          let label : Label Scalar := { name := fieldName, args := args }
          let response :=
            match field.type with
            | .list _ =>
                .array ((neighborsWithLabel node label graph.edges).map fun neighbor =>
                  ResponseValue.object (simplExecuteSelections schema checkScalar coerce graph neighbor selections))
            | .named _ =>
                match (neighborsWithLabel node label graph.edges).head? with
                | some neighbor =>
                    .object (simplExecuteSelections schema checkScalar coerce graph neighbor selections)
                | none => .leaf none
          (alias, response) ::
            simplExecuteSelections schema checkScalar coerce graph node rest
      | none => simplExecuteSelections schema checkScalar coerce graph node rest
  | .inlineFragment typeCondition selections :: rest =>
      if Selection.doesFragmentTypeApply schema node.type typeCondition then
        simplExecuteSelections schema checkScalar coerce graph node (selections ++ rest)
      else
        simplExecuteSelections schema checkScalar coerce graph node rest
termination_by selections => Selection.selectionsSize selections
decreasing_by
  all_goals
    simp_wf
    first
    | exact Selection.selectionsSize_lt_nestedField_cons (Scalar := Scalar) _ _ _ _
    | exact Selection.selectionsSize_lt_nestedAliasedField_cons (Scalar := Scalar) _ _ _ _ _
    | apply Selection.selectionsSize_append_lt_inline_cons
    | apply Selection.selectionsSize_tail_lt_cons
    | omega

def executeQuery {Scalar : Type u} [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar) (graph : GraphQLGraph Scalar) (query : Query Scalar) :
    GraphQLResponse Scalar :=
  executeSelections schema checkScalar coerce graph graph.root query.selectionSet

def executeConformedSelections {Scalar : Type u} [BEq Scalar]
    (schema : WfGraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar) (graph : GraphQLGraph.ConformedGraph schema checkScalar)
    (node : Node Scalar) (selections : List (Selection Scalar)) :
    GraphQLResponse Scalar :=
  executeSelections schema.schema checkScalar coerce graph.graph node selections

def executeConformedQuery {Scalar : Type u} [BEq Scalar]
    (schema : WfGraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar) (graph : GraphQLGraph.ConformedGraph schema checkScalar)
    (query : Query Scalar) : GraphQLResponse Scalar :=
  executeQuery schema.schema checkScalar coerce graph.graph query

def simplExecuteQuery {Scalar : Type u} [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar) (graph : GraphQLGraph Scalar) (query : Query Scalar) :
    GraphQLResponse Scalar :=
  simplExecuteSelections schema checkScalar coerce graph graph.root query.selectionSet

def simplExecuteConformedSelections {Scalar : Type u} [BEq Scalar]
    (schema : WfGraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar) (graph : GraphQLGraph.ConformedGraph schema checkScalar)
    (node : Node Scalar) (selections : List (Selection Scalar)) :
    GraphQLResponse Scalar :=
  simplExecuteSelections schema.schema checkScalar coerce graph.graph node selections

def simplExecuteConformedQuery {Scalar : Type u} [BEq Scalar]
    (schema : WfGraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (coerce : Scalar -> Scalar) (graph : GraphQLGraph.ConformedGraph schema checkScalar)
    (query : Query Scalar) : GraphQLResponse Scalar :=
  simplExecuteQuery schema.schema checkScalar coerce graph.graph query

end GraphQLGraph

end GraphCoQL
