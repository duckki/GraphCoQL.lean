import GraphCoQL.QueryAux

namespace GraphCoQL

namespace GraphQLSchema

def argumentsConform [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (args : List FieldArgumentDefinition) (provided : List (Name × Value Scalar)) : Bool :=
  provided.all (fun (name, value) =>
    args.any fun arg => arg.name == name && schema.isValidValue checkScalar arg.type value)
    && List.uniqueBy Prod.fst provided

def areCompatibleTypes (schema : GraphQLSchema) (ty ty' : GType) : Bool :=
  match ty, ty' with
  | .named rty, .named rty' =>
      if schema.isScalarType rty || schema.isEnumType rty then
        rty == rty'
      else
        schema.isCompositeType rty'
  | .list rty, .list rty' => schema.areCompatibleTypes rty rty'
  | _, _ => false

def hasCompatibleType [BEq Scalar]
    (schema : GraphQLSchema) (parentType : GType) (scopedSelection : Name × Selection Scalar) : Bool :=
  match scopedSelection with
  | (_, .inlineFragment _ _) => false
  | (typeScope, selection) =>
    match selection.name? with
    | none => false
    | some fieldName =>
      match schema.lookupFieldType typeScope fieldName with
      | some fieldType => schema.areCompatibleTypes fieldType parentType
      | none => false

def isConsistent [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (typeScope : Name) : Selection Scalar -> Bool
  | .singleField fieldName args
  | .singleAliasedField _ fieldName args =>
      match schema.lookupFieldInType typeScope fieldName with
      | some field =>
          schema.isLeafType field.type.name
            && schema.argumentsConform checkScalar field.args args
      | none => false
  | .nestedField fieldName args selections
  | .nestedAliasedField _ fieldName args selections =>
      match schema.lookupFieldInType typeScope fieldName with
      | some field =>
          (schema.isObjectType field.type.name || schema.isAbstractType field.type.name)
            && schema.argumentsConform checkScalar field.args args
            && selections != []
            && selections.all (schema.isConsistent checkScalar field.type.name)
      | none => false
  | .inlineFragment typeCondition selections =>
      Selection.isFragmentSpreadPossible schema typeScope typeCondition
        && selections != []
        && selections.all (schema.isConsistent checkScalar typeCondition)
termination_by selection => Selection.selectionSize selection
decreasing_by
  all_goals sorry

def areTypeCompatible [BEq Scalar]
    (schema : GraphQLSchema) : List (Name × Selection Scalar) -> Bool
  | [] => true
  | (typeScope, .singleField fieldName _) :: rest =>
      match schema.lookupFieldInType typeScope fieldName with
      | some field =>
          (Selection.findPairsWithResponseName fieldName rest).all (schema.hasCompatibleType field.type)
            && schema.areTypeCompatible (Selection.filterPairsWithResponseName fieldName rest)
      | none => false
  | (typeScope, .singleAliasedField alias fieldName _) :: rest =>
      match schema.lookupFieldInType typeScope fieldName with
      | some field =>
          (Selection.findPairsWithResponseName alias rest).all (schema.hasCompatibleType field.type)
            && schema.areTypeCompatible (Selection.filterPairsWithResponseName alias rest)
      | none => false
  | (typeScope, .nestedField fieldName _ selections) :: rest =>
      match schema.lookupFieldInType typeScope fieldName with
      | some field =>
          let similarQueries := Selection.findPairsWithResponseName fieldName rest
          (similarQueries.all (schema.hasCompatibleType field.type))
            && schema.areTypeCompatible
              (selections.map (fun selection => (field.type.name, selection))
                ++ Selection.mergePairsSelectionSets schema similarQueries)
            && schema.areTypeCompatible (Selection.filterPairsWithResponseName fieldName rest)
      | none => false
  | (typeScope, .nestedAliasedField alias fieldName _ selections) :: rest =>
      match schema.lookupFieldInType typeScope fieldName with
      | some field =>
          let similarQueries := Selection.findPairsWithResponseName alias rest
          (similarQueries.all (schema.hasCompatibleType field.type))
            && schema.areTypeCompatible
              (selections.map (fun selection => (field.type.name, selection))
                ++ Selection.mergePairsSelectionSets schema similarQueries)
            && schema.areTypeCompatible (Selection.filterPairsWithResponseName fieldName rest)
      | none => false
  | (_, .inlineFragment typeCondition selections) :: rest =>
      schema.areTypeCompatible (selections.map (fun selection => (typeCondition, selection)) ++ rest)
termination_by scopedSelections => Selection.selectionsSizeAux scopedSelections
decreasing_by
  all_goals sorry

def areRenamingConsistent [BEq Scalar]
    (schema : GraphQLSchema) : List (Name × Selection Scalar) -> Bool
  | [] => true
  | (typeScope, .singleField fieldName args) :: rest =>
      let selection := Selection.singleField fieldName args
      let similar :=
        if schema.isObjectType typeScope then
          Selection.findValidPairsWithResponseName schema typeScope fieldName rest
        else
          Selection.findPairsWithResponseName fieldName rest
      (similar.map Prod.snd).all (Selection.equivalent selection)
        && schema.areRenamingConsistent (Selection.filterPairsWithResponseName fieldName rest)
  | (typeScope, .singleAliasedField alias fieldName args) :: rest =>
      let selection := Selection.singleAliasedField alias fieldName args
      let similar :=
        if schema.isObjectType typeScope then
          Selection.findValidPairsWithResponseName schema typeScope alias rest
        else
          Selection.findPairsWithResponseName alias rest
      (similar.map Prod.snd).all (Selection.equivalent selection)
        && schema.areRenamingConsistent (Selection.filterPairsWithResponseName alias rest)
  | (typeScope, .nestedField fieldName args selections) :: rest =>
      match schema.lookupFieldInType typeScope fieldName with
      | some field =>
          let selection := Selection.nestedField fieldName args selections
          let similar :=
            if schema.isObjectType typeScope then
              Selection.findValidPairsWithResponseName schema typeScope fieldName rest
            else
              Selection.findPairsWithResponseName fieldName rest
          (similar.map Prod.snd).all (Selection.equivalent selection)
            && schema.areRenamingConsistent
              (selections.map (fun selection => (field.type.name, selection))
                ++ Selection.mergePairsSelectionSets schema similar)
            && schema.areRenamingConsistent (Selection.filterPairsWithResponseName fieldName rest)
      | none => false
  | (typeScope, .nestedAliasedField alias fieldName args selections) :: rest =>
      match schema.lookupFieldInType typeScope fieldName with
      | some field =>
          let selection := Selection.nestedAliasedField alias fieldName args selections
          let similar :=
            if schema.isObjectType typeScope then
              Selection.findValidPairsWithResponseName schema typeScope alias rest
            else
              Selection.findPairsWithResponseName alias rest
          (similar.map Prod.snd).all (Selection.equivalent selection)
            && schema.areRenamingConsistent
              (selections.map (fun selection => (field.type.name, selection))
                ++ Selection.mergePairsSelectionSets schema similar)
            && schema.areRenamingConsistent (Selection.filterPairsWithResponseName alias rest)
      | none => false
  | (typeScope, .inlineFragment typeCondition selections) :: rest =>
      if Selection.isFragmentSpreadPossible schema typeScope typeCondition then
        schema.areRenamingConsistent (selections.map (fun selection => (typeCondition, selection)) ++ rest)
      else
        schema.areRenamingConsistent rest
termination_by scopedSelections => Selection.selectionsSizeAux scopedSelections
decreasing_by
  all_goals sorry

def selectionsConform [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (typeScope : Name) (selections : List (Selection Scalar)) : Bool :=
  let scopedSelections := selections.map fun selection => (typeScope, selection)
  selections.all (schema.isConsistent checkScalar typeScope)
    && schema.areTypeCompatible scopedSelections
    && schema.areRenamingConsistent scopedSelections

def queryConforms [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GraphQLSchema -> Name -> Scalar -> Bool)
    (query : Query Scalar) : Bool :=
  schema.selectionsConform checkScalar schema.queryType query.selectionSet

end GraphQLSchema

end GraphCoQL
