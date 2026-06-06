# GraphCoQL Full Lean Port Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Port the complete `reference/GraphCoQL` development to Lean 4, preserving the Coq definitions, examples, theorem names, and proof obligations.

**Architecture:** Keep the Lean module graph in the same order as `reference/GraphCoQL/_CoqProject`. Port definitions and examples first so the executable formalization surface exists before proof work. Then add all theorem modules with `sorry` placeholders, and finally replace `sorry` proofs with Lean proofs in dependency order.

**Tech Stack:** Lean 4.30.0, Lake, Lean standard library.

---

### Task 1: Full Definition Surface

**Files:**
- Modify: `GraphCoQL/Lib/Basic.lean`
- Modify: `GraphCoQL/Value.lean`
- Modify: `GraphCoQL/Schema.lean`
- Modify: `GraphCoQL/SchemaAux.lean`
- Modify: `GraphCoQL/SchemaWellFormedness.lean`
- Modify: `GraphCoQL/Query.lean`
- Modify: `GraphCoQL/QueryAux.lean`
- Modify: `GraphCoQL/QueryConformance.lean`
- Modify: `GraphCoQL/QueryNormalForm.lean`
- Modify: `GraphCoQL/Graph.lean`
- Modify: `GraphCoQL/GraphConformance.lean`
- Modify: `GraphCoQL/Response.lean`
- Modify: `GraphCoQL/QuerySemantics.lean`
- Modify: `GraphCoQLTests/Core.lean`

- [ ] **Step 1: Add definition coverage imports and guards**

Extend `GraphCoQLTests/Core.lean` with direct calls covering the major Coq definition groups:
`GraphQLSchema.lookupType`, `lookupFieldInType`, `lookupArgumentInTypeAndField`, `isValidValue`, `isSubtype`, `Selection.findFieldsWithResponseName`, `Selection.mergeSelectionSets`, `GraphQLGraph.neighborsWithLabel`, `ResponseValue.isNonRedundant`, `GraphQLGraph.executeQuery`.

Run: `lake build GraphCoQLTests`

Expected: FAIL if a definition is absent or has an unusable API.

- [ ] **Step 2: Fill missing executable definitions**

Port the remaining executable helpers from:
`SeqExtra.v`, `Value.v`, `Schema.v`, `SchemaAux.v`, `SchemaWellFormedness.v`, `Query.v`, `QueryAux.v`, `QueryConformance.v`, `QueryNormalForm.v`, `Graph.v`, `GraphConformance.v`, `Response.v`, and `QuerySemantics.v`.

Use Lean names that correspond directly to the Coq names, preserving constructor structure and argument order where practical.

- [ ] **Step 3: Verify and commit definitions**

Run: `lake build GraphCoQLTests`

Expected: PASS with definition and core behavior guards compiling.

Commit:

```bash
git add GraphCoQL GraphCoQLTests GraphCoQL.lean docs/superpowers/plans/2026-06-06-graphcoql-full-port.md
git commit -m "port GraphCoQL definition surface"
```

### Task 2: Examples With Placeholder Proofs

**Files:**
- Create: `GraphCoQL/Examples/HPExample.lean`
- Create: `GraphCoQL/Examples/SpecExamples.lean`
- Create: `GraphCoQL/Examples/GraphQLJSExamples.lean`
- Create: `GraphCoQL/Examples/GoodBoisExample.lean`
- Create: `GraphCoQL/Examples/OtherExamples.lean`
- Modify: `GraphCoQL.lean`
- Modify: `GraphCoQLTests/Core.lean`

- [ ] **Step 1: Add failing imports**

Import all example modules from `GraphCoQLTests/Core.lean`.

Run: `lake build GraphCoQLTests`

Expected: FAIL because example modules are not present.

- [ ] **Step 2: Port example declarations**

For each Coq example file, port:
scalar datatypes, scalar coercion/check functions, schemas, graph nodes/edges, queries, expected responses, and named conformance/well-formedness declarations. Use `by native_decide` where the boolean proof is immediate; otherwise use `by sorry` for proof fields.

- [ ] **Step 3: Verify and commit examples**

Run: `lake build GraphCoQLTests`

Expected: PASS with warnings only for deliberate `sorry` placeholders.

Commit:

```bash
git add GraphCoQL GraphCoQLTests
git commit -m "port GraphCoQL examples with proof placeholders"
```

### Task 3: Theorem Modules With `sorry`

**Files:**
- Create: `GraphCoQL/Theory/SchemaLemmas.lean`
- Create: `GraphCoQL/Theory/QueryAuxLemmas.lean`
- Create: `GraphCoQL/Theory/QueryConformanceLemmas.lean`
- Create: `GraphCoQL/Theory/QueryNormalFormLemmas.lean`
- Create: `GraphCoQL/Theory/GraphLemmas.lean`
- Create: `GraphCoQL/Theory/QuerySemanticsLemmas.lean`
- Modify: `GraphCoQL.lean`
- Modify: `GraphCoQLTests/Core.lean`

- [ ] **Step 1: Add failing imports**

Import all theorem modules from `GraphCoQL.lean` and `GraphCoQLTests/Core.lean`.

Run: `lake build GraphCoQLTests`

Expected: FAIL because theorem modules are absent.

- [ ] **Step 2: Port theorem declarations**

Create Lean theorem statements corresponding to the lemmas and corollaries in:
`SchemaLemmas.v`, `QueryAuxLemmas.v`, `QueryConformanceLemmas.v`, `QueryNormalFormLemmas.v`, `GraphLemmas.v`, and `QuerySemanticsLemmas.v`.

Use `by sorry` for each proof body. Keep theorem names close to Coq names, converted to Lean identifier style where needed.

- [ ] **Step 3: Verify and commit theorem placeholders**

Run: `lake build GraphCoQLTests`

Expected: PASS with expected `declaration uses 'sorry'` warnings.

Commit:

```bash
git add GraphCoQL GraphCoQLTests
git commit -m "add GraphCoQL theorem placeholders"
```

### Task 4: Replace Placeholder Proofs

**Files:**
- Modify: `GraphCoQL/Theory/SchemaLemmas.lean`
- Modify: `GraphCoQL/Theory/QueryAuxLemmas.lean`
- Modify: `GraphCoQL/Theory/QueryConformanceLemmas.lean`
- Modify: `GraphCoQL/Theory/QueryNormalFormLemmas.lean`
- Modify: `GraphCoQL/Theory/GraphLemmas.lean`
- Modify: `GraphCoQL/Theory/QuerySemanticsLemmas.lean`
- Modify: definition modules only when a theorem exposes a mismatch with the Coq definition.

- [ ] **Step 1: Prove schema and graph lemmas**

Replace `sorry` proofs in `SchemaLemmas.lean` and `GraphLemmas.lean`.

Run: `lake build GraphCoQLTests`

Expected: PASS.

Commit:

```bash
git add GraphCoQL/Theory GraphCoQL
git commit -m "prove schema and graph lemmas"
```

- [ ] **Step 2: Prove query auxiliary and conformance lemmas**

Replace `sorry` proofs in `QueryAuxLemmas.lean` and `QueryConformanceLemmas.lean`.

Run: `lake build GraphCoQLTests`

Expected: PASS.

Commit:

```bash
git add GraphCoQL/Theory GraphCoQL
git commit -m "prove query conformance lemmas"
```

- [ ] **Step 3: Prove normal form lemmas**

Replace `sorry` proofs in `QueryNormalFormLemmas.lean`.

Run: `lake build GraphCoQLTests`

Expected: PASS.

Commit:

```bash
git add GraphCoQL/Theory GraphCoQL
git commit -m "prove query normal form lemmas"
```

- [ ] **Step 4: Prove query semantics lemmas**

Replace `sorry` proofs in `QuerySemanticsLemmas.lean`.

Run: `lake build GraphCoQLTests`

Expected: PASS.

Commit:

```bash
git add GraphCoQL/Theory GraphCoQL
git commit -m "prove query semantics lemmas"
```

### Task 5: Final Verification

**Files:**
- Modify: `GraphCoQLTests/Core.lean`
- Modify: any module still containing `partial def` or `sorry`

- [ ] **Step 1: Remove proof placeholders and unintended partial definitions**

Run:

```bash
rg -n "sorry|admit|axiom|partial def" GraphCoQL GraphCoQLTests
```

Expected: no output, except intentional executable recursion only if documented and justified.

- [ ] **Step 2: Full build**

Run: `lake build`

Expected: PASS.

- [ ] **Step 3: Final commit**

Commit any cleanup:

```bash
git add GraphCoQL GraphCoQLTests docs
git commit -m "complete GraphCoQL Lean port"
```
