import GraphCoQL.SchemaAux

namespace GraphCoQL

namespace GraphQLSchema

def isWfFieldArgument (schema : GraphQLSchema) (arg : FieldArgumentDefinition) : Bool :=
  schema.isValidInputType arg.type

def isWfField (schema : GraphQLSchema) (field : FieldDefinition) : Bool :=
  schema.isValidOutputType field.type
    && field.args.all (schema.isWfFieldArgument ·)
    && List.uniqueBy FieldArgumentDefinition.name field.args

def implementsInterfaceCorrectly
    (schema : GraphQLSchema) (objectTdef : TypeDefinition) (interfaceType : Name) : Bool :=
  match objectTdef, schema.lookupType interfaceType with
  | .object _ _ objectFields, some (.interface _ interfaceFields) =>
      interfaceFields.all fun interfaceField =>
        objectFields.any fun objectField =>
          objectField.name == interfaceField.name
            && interfaceField.args.all (fun arg => objectField.args.any (· == arg))
            && schema.isSubtype objectField.type interfaceField.type
  | _, _ => false

def isWfTypeDef (schema : GraphQLSchema) : TypeDefinition -> Bool
  | .scalar _ => true
  | .object _ interfaces fields =>
      fields != []
        && List.uniqueBy FieldDefinition.name fields
        && fields.all schema.isWfField
        && List.uniqueBy id interfaces
        && interfaces.all schema.isInterfaceType
        && interfaces.all (schema.implementsInterfaceCorrectly (.object "" interfaces fields))
  | .interface _ fields =>
      fields != []
        && fields.all schema.isWfField
        && List.uniqueBy FieldDefinition.name fields
  | .union _ members =>
      members != []
        && members.all schema.isObjectType
        && List.uniqueBy id members
  | .enum _ members =>
      members != []

def isWfSchema (schema : GraphQLSchema) : Bool :=
  schema.isObjectType schema.queryType
    && List.uniqueBy TypeDefinition.name schema.typeDefinitions
    && schema.typeDefinitions.all schema.isWfTypeDef

structure WfGraphQLSchema where
  schema : GraphQLSchema
  isWf : schema.isWfSchema = true

end GraphQLSchema

abbrev WfGraphQLSchema := GraphQLSchema.WfGraphQLSchema

end GraphCoQL
