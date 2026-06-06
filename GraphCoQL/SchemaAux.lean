import GraphCoQL.Schema
import GraphCoQL.Value

namespace GraphCoQL

namespace TypeDefinition

def name : TypeDefinition -> Name
  | scalar n => n
  | object n _ _ => n
  | interface n _ => n
  | union n _ => n
  | enum n _ => n

def fields : TypeDefinition -> List FieldDefinition
  | object _ _ fields => fields
  | interface _ fields => fields
  | _ => []

def interfaces : TypeDefinition -> List Name
  | object _ interfaces _ => interfaces
  | _ => []

def unionMembers : TypeDefinition -> List Name
  | union _ members => members
  | _ => []

def enumMembers : TypeDefinition -> List EnumValue
  | enum _ members => members
  | _ => []

end TypeDefinition

namespace GraphQLSchema

def typeNames (schema : GraphQLSchema) : List Name :=
  schema.typeDefinitions.map TypeDefinition.name

def hasName (name : Name) (tdef : TypeDefinition) : Bool :=
  tdef.name == name

def isDeclared (schema : GraphQLSchema) (name : Name) : Bool :=
  schema.typeNames.any fun declared => declared == name

def hasFieldName (name : Name) (field : FieldDefinition) : Bool :=
  field.name == name

def lookupType (schema : GraphQLSchema) (ty : Name) : Option TypeDefinition :=
  List.getFirst? (fun tdef => tdef.name == ty) schema.typeDefinitions

def lookupFieldInType (schema : GraphQLSchema) (ty fieldName : Name) : Option FieldDefinition :=
  match schema.lookupType ty with
  | some tdef => List.getFirst? (hasFieldName fieldName) tdef.fields
  | none => none

def lookupFieldType (schema : GraphQLSchema) (ty fieldName : Name) : Option GType :=
  (schema.lookupFieldInType ty fieldName).map FieldDefinition.type

def lookupArgumentInTypeAndField
    (schema : GraphQLSchema) (ty fieldName argName : Name) : Option FieldArgumentDefinition :=
  match schema.lookupFieldInType ty fieldName with
  | some field => List.getFirst? (fun arg => arg.name == argName) field.args
  | none => none

def fields (schema : GraphQLSchema) (ty : Name) : List FieldDefinition :=
  match schema.lookupType ty with
  | some tdef => tdef.fields
  | none => []

def isScalarType (schema : GraphQLSchema) (ty : Name) : Bool :=
  match schema.lookupType ty with
  | some (.scalar _) => true
  | _ => false

def isObjectType (schema : GraphQLSchema) (ty : Name) : Bool :=
  match schema.lookupType ty with
  | some (.object _ _ _) => true
  | _ => false

def isInterfaceType (schema : GraphQLSchema) (ty : Name) : Bool :=
  match schema.lookupType ty with
  | some (.interface _ _) => true
  | _ => false

def isUnionType (schema : GraphQLSchema) (ty : Name) : Bool :=
  match schema.lookupType ty with
  | some (.union _ _) => true
  | _ => false

def isEnumType (schema : GraphQLSchema) (ty : Name) : Bool :=
  match schema.lookupType ty with
  | some (.enum _ _) => true
  | _ => false

def isAbstractType (schema : GraphQLSchema) (ty : Name) : Bool :=
  schema.isInterfaceType ty || schema.isUnionType ty

def isCompositeType (schema : GraphQLSchema) (ty : Name) : Bool :=
  schema.isObjectType ty || schema.isInterfaceType ty || schema.isUnionType ty

def isLeafType (schema : GraphQLSchema) (ty : Name) : Bool :=
  schema.isScalarType ty || schema.isEnumType ty

def unionMembers (schema : GraphQLSchema) (ty : Name) : List Name :=
  match schema.lookupType ty with
  | some tdef => tdef.unionMembers
  | none => []

def interfaces (schema : GraphQLSchema) (ty : Name) : List Name :=
  match schema.lookupType ty with
  | some tdef => tdef.interfaces
  | none => []

def isValidValue [BEq Scalar]
    (schema : GraphQLSchema) (checkScalar : GType -> Scalar -> Bool)
    (ty : GType) (value : Value Scalar) : Bool :=
  match ty, value with
  | .named name, .scalar scalar =>
      (schema.isScalarType name && checkScalar ty scalar) || schema.isEnumType name
  | .list elemTy, .list values =>
      values.all fun value => schema.isValidValue checkScalar elemTy value
  | _, _ => false

def isSubtype (schema : GraphQLSchema) : GType -> GType -> Bool
  | .named ty, .named ty' =>
      ty == ty'
        || (schema.isObjectType ty && (schema.interfaces ty).any (· == ty'))
        || (schema.isUnionType ty' && (schema.unionMembers ty').any (· == ty))
  | .list ty, .list ty' => schema.isSubtype ty ty'
  | _, _ => false

def implementation (schema : GraphQLSchema) (ty : Name) : List Name :=
  schema.typeDefinitions.filterMap fun tdef =>
    match tdef with
    | .object name interfaces _ => if interfaces.any (· == ty) then some name else none
    | _ => none

def getPossibleTypes (schema : GraphQLSchema) (ty : Name) : List Name :=
  match schema.lookupType ty with
  | some (.object name _ _) => [name]
  | some (.interface _ _) => schema.implementation ty
  | some (.union _ members) => members
  | _ => []

end GraphQLSchema

end GraphCoQL
