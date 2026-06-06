# GraphCoQL Lean Port Design

**Goal:** Port the full `reference/GraphCoQL` Coq formalization to Lean 4, preserving the module structure, executable definitions, examples, and theorem coverage.

**Scope:** The target is a Lean 4 Lake package rooted at this repository. The port mirrors the Coq module order from `_CoqProject`: library helpers, core definitions, schema theory, query theory, graph theory, responses, query semantics, semantic theory, and examples.

**Architecture:** The Lean code uses Lean-native `List`, `Bool`, `Option`, `BEq`, and `DecidableEq` rather than recreating MathComp wholesale. Coq `seq` maps to `List`, MathComp predicates map to `Bool` functions with accompanying `Prop` lemmas where needed, and Coq `eqType` parameters map to `[BEq Scalar] [LawfulBEq Scalar]` for executable equality plus `[DecidableEq Scalar]` when proof automation needs propositional equality.

**Modules:** The public root `GraphCoQL.lean` imports the main formalization modules. Helper modules live under `GraphCoQL/Lib`. Theory modules will live under `GraphCoQL/Theory`, and examples under `GraphCoQL/Examples`.

**Port Strategy:** Work in reviewable build slices. Each slice starts with an import/build test that fails because the target modules or declarations are absent, then ports the minimum module group needed to make `lake build` pass. The first slice establishes the Lake project and ports the base datatypes plus schema/query/graph/response auxiliary functions. Later slices add well-formedness, conformance, normal form, semantics, theorem modules, and examples.

**Verification:** `lake build` is the required verification gate for every slice. When examples are ported, example modules must compile as part of `lake build`.
