import Lake
open Lake DSL

package graphcoql where
  -- Keep this project dependency-light while porting the Coq development.

lean_lib GraphCoQL where
  roots := #[`GraphCoQL]

lean_lib GraphCoQLTests where
  roots := #[`GraphCoQLTests]
