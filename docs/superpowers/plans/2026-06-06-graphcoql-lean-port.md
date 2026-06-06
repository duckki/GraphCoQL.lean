# GraphCoQL Lean Port Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Port `reference/GraphCoQL` to a Lean 4 Lake package with the same formalization surface.

**Architecture:** Mirror the Coq module order while using Lean-native lists, booleans, equality classes, records, recursive functions, and theorem statements. Keep proof-heavy modules separate from executable definitions so each slice is buildable and reviewable.

**Tech Stack:** Lean 4.30.0, Lake, Lean standard library.

---

### Task 1: Project Scaffold And Core Datatypes

**Files:**
- Create: `lean-toolchain`
- Create: `lakefile.lean`
- Create: `GraphCoQL.lean`
- Create: `GraphCoQL/Lib/Basic.lean`
- Create: `GraphCoQL/Value.lean`
- Create: `GraphCoQL/Schema.lean`
- Create: `GraphCoQL/SchemaAux.lean`
- Create: `GraphCoQL/SchemaWellFormedness.lean`
- Create: `GraphCoQL/Query.lean`
- Create: `GraphCoQL/QueryAux.lean`
- Create: `GraphCoQL/QueryConformance.lean`
- Create: `GraphCoQL/QueryNormalForm.lean`
- Create: `GraphCoQL/Graph.lean`
- Create: `GraphCoQL/GraphConformance.lean`
- Create: `GraphCoQL/Response.lean`
- Create: `GraphCoQL/QuerySemantics.lean`
- Create: `GraphCoQLTests/Core.lean`

- [ ] **Step 1: Write the failing build import test**

Create `GraphCoQLTests/Core.lean` importing `GraphCoQL` and constructing representative values from the base modules. Run `lake build GraphCoQLTests`; expected result before implementation: FAIL because imported modules are missing.

- [ ] **Step 2: Port helper list functions**

Implement `GraphCoQL/Lib/Basic.lean` with `getFirst?`, `allPairs`, `seqI`, `listSize`, `uniqueBy`, `isSome`, and boolean helpers used by schema/query/graph ports.

- [ ] **Step 3: Port core datatypes and executable auxiliaries**

Implement `Value`, `Schema`, `SchemaAux`, `SchemaWellFormedness`, `Query`, `QueryAux`, `QueryConformance`, `QueryNormalForm`, `Graph`, `GraphConformance`, `Response`, and `QuerySemantics` definitions needed by the first build slice.

- [ ] **Step 4: Run verification**

Run: `lake build`

Expected: PASS for the scaffold and first core port slice.

### Task 2: Theory Modules

**Files:**
- Create: `GraphCoQL/Theory/SchemaLemmas.lean`
- Create: `GraphCoQL/Theory/QueryAuxLemmas.lean`
- Create: `GraphCoQL/Theory/QueryConformanceLemmas.lean`
- Create: `GraphCoQL/Theory/QueryNormalFormLemmas.lean`
- Create: `GraphCoQL/Theory/GraphLemmas.lean`
- Create: `GraphCoQL/Theory/QuerySemanticsLemmas.lean`

- [ ] **Step 1: Add imports to root/test**

Import all theory modules from `GraphCoQL.lean` and `GraphCoQLTests/Core.lean`. Run `lake build`; expected result: FAIL because theorem modules are missing.

- [ ] **Step 2: Port theorem statements and proofs module-by-module**

Port theorem modules in Coq build order. Replace MathComp reflection lemmas with Lean `Decidable`/`Bool` bridge lemmas.

- [ ] **Step 3: Run verification**

Run: `lake build`

Expected: PASS with theory modules included.

### Task 3: Examples

**Files:**
- Create: `GraphCoQL/Examples/HPExample.lean`
- Create: `GraphCoQL/Examples/SpecExamples.lean`
- Create: `GraphCoQL/Examples/GraphQLJSExamples.lean`
- Create: `GraphCoQL/Examples/GoodBoisExample.lean`
- Create: `GraphCoQL/Examples/OtherExamples.lean`

- [ ] **Step 1: Add imports to root/test**

Import all example modules from `GraphCoQLTests/Core.lean`. Run `lake build`; expected result: FAIL because example modules are missing.

- [ ] **Step 2: Port examples**

Port scalar datatypes, schemas, graphs, queries, well-formedness proofs, conformance proofs, and expected responses from the Coq examples.

- [ ] **Step 3: Run verification**

Run: `lake build`

Expected: PASS with examples included.
