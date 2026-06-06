import GraphCoQL.QueryAux

namespace GraphCoQL

namespace GraphQLSchema

def argumentsConform [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GType -> Scalar -> Bool)
    (args : List FieldArgumentDefinition) (provided : List (Name × Value Scalar)) : Bool :=
  provided.all fun (name, value) =>
    match List.getFirst? (fun arg => arg.name == name) args with
    | some arg => schema.isValidValue checkScalar arg.type value
    | none => false

def areCompatibleTypes (schema : GraphQLSchema) (ty ty' : GType) : Bool :=
  schema.isSubtype ty ty' || schema.isSubtype ty' ty

def hasCompatibleType [BEq Scalar]
    (schema : GraphQLSchema) (parentType : GType) (scopedSelection : Name × Selection Scalar) : Bool :=
  match scopedSelection.2.name? with
  | none => true
  | some fieldName =>
      match schema.lookupFieldType scopedSelection.1 fieldName with
      | some fieldType => schema.areCompatibleTypes parentType fieldType
      | none => false

def selectionConforms [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GType -> Scalar -> Bool)
    (typeScope : Name) : Selection Scalar -> Bool
  | .singleField fieldName args
  | .singleAliasedField _ fieldName args =>
      match schema.lookupFieldInType typeScope fieldName with
      | some field => schema.argumentsConform checkScalar field.args args && schema.isLeafType field.type.name
      | none => false
  | .nestedField fieldName args selections
  | .nestedAliasedField _ fieldName args selections =>
      match schema.lookupFieldInType typeScope fieldName with
      | some field =>
          schema.argumentsConform checkScalar field.args args
            && schema.isCompositeType field.type.name
            && selections.all (schema.selectionConforms checkScalar field.type.name)
      | none => false
  | .inlineFragment typeCondition selections =>
      Selection.isFragmentSpreadPossible schema typeScope typeCondition
        && selections.all (schema.selectionConforms checkScalar typeCondition)
termination_by selection => Selection.selectionSize selection
decreasing_by
  all_goals sorry

def selectionsConform [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GType -> Scalar -> Bool)
    (typeScope : Name) (selections : List (Selection Scalar)) : Bool :=
  selections.all (schema.selectionConforms checkScalar typeScope)

def queryConforms [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GType -> Scalar -> Bool)
    (query : Query Scalar) : Bool :=
  schema.selectionsConform checkScalar schema.queryType query.selectionSet

end GraphQLSchema

end GraphCoQL
