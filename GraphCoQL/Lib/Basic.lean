namespace GraphCoQL

namespace List

def getFirst? (p : α -> Bool) : List α -> Option α
  | [] => none
  | x :: xs => if p x then some x else getFirst? p xs

def listSize (f : α -> Nat) : List α -> Nat
  | [] => 0
  | x :: xs => f x + listSize f xs

def seqI [BEq α] (s1 s2 : List α) : List α :=
  s1.filter fun x => s2.any fun y => x == y

def allPairs (p : α -> α -> Bool) : List α -> Bool
  | [] => true
  | x :: xs => xs.all (p x) && allPairs p xs

def uniqueBy [BEq β] (f : α -> β) : List α -> Bool
  | [] => true
  | x :: xs => !(xs.any fun y => f x == f y) && uniqueBy f xs

def undupAux [BEq α] (seen : List α) : List α -> List α
  | [] => []
  | x :: xs =>
      if seen.any (· == x) then
        undupAux seen xs
      else
        x :: undupAux (x :: seen) xs

def undup [BEq α] : List α -> List α :=
  undupAux []

def eraseFirst? [BEq α] (x : α) : List α -> Option (List α)
  | [] => none
  | y :: ys =>
      if y == x then
        some ys
      else
        (eraseFirst? x ys).map fun rest => y :: rest

def permEq [BEq α] : List α -> List α -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | x :: xs, ys =>
      match eraseFirst? x ys with
      | some ys' => permEq xs ys'
      | none => false

def containsBy [BEq β] (f : α -> β) (key : β) (xs : List α) : Bool :=
  xs.any fun x => f x == key

def pairwiseCompatible (p : α -> α -> Bool) : List α -> Bool :=
  allPairs p

end List

def Option.isSome : Option α -> Bool
  | some _ => true
  | none => false

def Bool.implies (p q : Bool) : Bool :=
  !p || q

end GraphCoQL
