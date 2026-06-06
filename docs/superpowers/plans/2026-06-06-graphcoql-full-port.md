# GraphCoQL Full Lean Port Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Maintain the Lean 4 port of `reference/GraphCoQL` as a faithful port of definitions, examples, theorem statements, and proofs.

**Architecture:** Keep the Lean module graph aligned with `reference/GraphCoQL/_CoqProject`. The port uses Lean-native infrastructure where Coq proof automation or MathComp equality boilerplate has no object-language content, while preserving the executable GraphCoQL definitions, examples, theorem statements, and proof coverage.

**Tech Stack:** Lean 4.30.0, Lake, Lean standard library.

---

## Completed Milestones

- [x] **Initial scaffold** (`12decb8`, `a47ff92`)
  - Lake package and root imports.
  - Core modules under `GraphCoQL/`.
  - `GraphCoQLTests` smoke-test target.
  - `reference/GraphCoQL` ignored so the Coq checkout stays available locally without being committed as an embedded repo.

- [x] **Full-port plan created** (`1c83175`)
  - Replaced the initial slice plan with the full port plan.

- [x] **Definition surface expanded** (`bcf269a`)
  - Added broader executable helpers for `QueryAux`, normal form, and query semantics.
  - Added coverage guards for schema lookup, subtype/value checks, selection find/filter/merge helpers, graph neighborhood lookup, response redundancy, and query execution.
  - Verified with `lake build GraphCoQLTests`.

- [x] **Examples added with proof placeholders** (`d43e767`)
  - Added `HPExample`, `SpecExamples`, `GraphQLJSExamples`, `GoodBoisExample`, and `OtherExamples`.
  - Ported representative scalar domains, schemas, graphs, queries, and expected responses.
  - Used `sorry` for example well-formedness/conformance proof fields.
  - Verified with `lake build GraphCoQLTests`.

- [x] **Theory module inventory added** (`68a60b8`)
  - Added theorem modules matching the Coq theory-file layout.
  - Added Coq theorem/corollary names as Lean declarations.
  - Verified with `lake build GraphCoQLTests`.

- [x] **Skeletal theorem bodies discharged** (`da28d63`)
  - Replaced `by sorry` in theorem modules with trivial proofs of the current skeletal `True` statements.
  - Verified with `lake build GraphCoQLTests` and `lake build`.

- [x] **Faithful definitions and theorem statements restored** (`bd1ebcc`, `af5975d`)
  - Revisited definitions against `reference/GraphCoQL` and corrected fidelity gaps.
  - Replaced skeletal theory propositions with faithful Lean statements matching the reference theorem intent.

- [x] **Termination and proof obligations discharged** (`62dc4c6`, `f0171d6`)
  - Removed unintended `partial def`s and termination placeholders.
  - Proved the remaining GraphCoQL theory lemmas with no `sorry`, `admit`, or `axiom`.
  - Verified with `lake build GraphCoQLTests`.

- [x] **Remaining examples ported faithfully** (`5a085be`)
  - Expanded `HPExample`, `GoodBoisExample`, `GraphQLJSExamples`, and `OtherExamples` from compact samples into reference-level example modules.
  - Added executable conformance and response checks for the restored examples.
  - Verified with `lake build GraphCoQLTests`.

## Current Audit

Current status as of the working tree after linter cleanup, based on `5a085be`:

```bash
rg -n "sorry|admit|axiom|partial def|: True := by trivial" GraphCoQL GraphCoQLTests
lake build GraphCoQLTests
lake build
```

Result:

- Placeholder scan has no matches.
- `lake build GraphCoQLTests` passes without Lean linter warnings.
- `lake build` passes.
- The previous proof-script linter warnings in `QueryNormalFormLemmas` and `QuerySemanticsLemmas` have been cleaned up.

## Task History

### Task 1: Make Theorem Statements Faithful

**Files:**
- Modify: `GraphCoQL/Theory/SchemaLemmas.lean`
- Modify: `GraphCoQL/Theory/QueryAuxLemmas.lean`
- Modify: `GraphCoQL/Theory/QueryConformanceLemmas.lean`
- Modify: `GraphCoQL/Theory/QueryNormalFormLemmas.lean`
- Modify: `GraphCoQL/Theory/GraphLemmas.lean`
- Modify: `GraphCoQL/Theory/QuerySemanticsLemmas.lean`
- Modify: definition modules only when a faithful theorem statement exposes a mismatch with the Coq definitions.

- [x] **Step 1: Replace `True` statements in schema and graph theory** (`324d713`)

Port the actual propositions from `reference/GraphCoQL/src/theory/SchemaLemmas.v` and `GraphLemmas.v`.

Use `by sorry` temporarily for proof bodies.

Run: `lake build GraphCoQLTests`

Expected: PASS with `sorry` warnings.

Commit:

```bash
git add GraphCoQL
git commit -m "state schema and graph lemmas faithfully"
```

- [x] **Step 2: Replace `True` statements in query auxiliary and conformance theory** (`b4fa4fd`)

Port the actual propositions from `QueryAuxLemmas.v` and `QueryConformanceLemmas.v`.

Use `by sorry` temporarily for proof bodies.

Run: `lake build GraphCoQLTests`

Expected: PASS with `sorry` warnings.

Commit:

```bash
git add GraphCoQL
git commit -m "state query conformance lemmas faithfully"
```

- [x] **Step 3: Replace `True` statements in normal-form theory** (`021f6bb`)

Port the actual propositions from `QueryNormalFormLemmas.v`.

Use `by sorry` temporarily for proof bodies.

Run: `lake build GraphCoQLTests`

Expected: PASS with `sorry` warnings.

Commit:

```bash
git add GraphCoQL
git commit -m "state query normal form lemmas faithfully"
```

- [x] **Step 4: Replace `True` statements in semantics theory** (`65154aa`)

Port the actual propositions from `QuerySemanticsLemmas.v`.

Use `by sorry` temporarily for proof bodies.

Run: `lake build GraphCoQLTests`

Expected: PASS with `sorry` warnings.

Commit:

```bash
git add GraphCoQL
git commit -m "state query semantics lemmas faithfully"
```

### Task 2: Prove Example Obligations

**Files:**
- Modify: `GraphCoQL/Examples/HPExample.lean`
- Modify: `GraphCoQL/Examples/SpecExamples.lean`
- Modify: `GraphCoQL/Examples/GraphQLJSExamples.lean`
- Modify: `GraphCoQL/Examples/GoodBoisExample.lean`
- Modify: `GraphCoQL/Examples/OtherExamples.lean`
- Modify: definition modules if an example exposes a definition mismatch.

- [x] **Step 1: Replace well-formedness proof placeholders**

Replace `sorry` proofs for `wfSchema` declarations.

Prefer `by native_decide` where the proof reduces cleanly. If reduction fails because a definition is not boolean-computational enough, fix the definition rather than weakening the example.

Run: `lake build GraphCoQLTests`

Expected: PASS.

- [x] **Step 2: Replace conformed graph and query/example proof placeholders**

Replace remaining example `sorry` proofs for conformed graphs and named conformance/rejection examples.

Run: `lake build GraphCoQLTests`

Expected: PASS.

Commit:

```bash
git add GraphCoQL/Examples GraphCoQL
git commit -m "prove GraphCoQL example obligations"
```

### Task 3: Remove Unintended Partial Definitions

**Files:**
- Modify: `GraphCoQL/QueryAux.lean`
- Modify: `GraphCoQL/QueryConformance.lean`
- Modify: `GraphCoQL/QueryNormalForm.lean`
- Modify: `GraphCoQL/QuerySemantics.lean`
- Modify: `GraphCoQL/Response.lean`

- [x] **Step 1: Replace structurally recursive `partial def`s**

For recursive functions over nested selections/responses, use Lean structural recursion, mutual recursion, or explicit `termination_by`/`decreasing_by` proofs.

Current targets include:

```text
GraphCoQL/Response.lean: ResponseValue.isNonRedundant
GraphCoQL/QueryConformance.lean: GraphQLSchema.selectionConforms
GraphCoQL/QueryAux.lean: selection find/filter helpers
GraphCoQL/QueryNormalForm.lean: normal-form predicates and normalization
GraphCoQL/QuerySemantics.lean: executeSelections and simplExecuteSelections
```

Run:

```bash
rg -n "partial def" GraphCoQL GraphCoQLTests
lake build GraphCoQLTests
```

Expected: no `partial def` output and build passes.

Commit:

```bash
git add GraphCoQL
git commit -m "make recursive GraphCoQL definitions total"
```

### Task 4: Prove Faithful Theory

**Files:**
- Modify: all files under `GraphCoQL/Theory/`
- Modify: definition modules only when proof work exposes a definition mismatch.

- [x] **Step 1: Prove schema and graph lemmas**

Replace `sorry` in `SchemaLemmas.lean` and `GraphLemmas.lean`.

Run: `lake build GraphCoQLTests`

Expected: PASS.

- [x] **Step 2: Prove query auxiliary and conformance lemmas** (`0f4216c`, `0738b36`, `f0171d6`)

Replace `sorry` in `QueryAuxLemmas.lean` and `QueryConformanceLemmas.lean`.

Run: `lake build GraphCoQLTests`

Expected: PASS.

- [x] **Step 3: Prove normal-form lemmas** (`f0171d6`)

Replace `sorry` in `QueryNormalFormLemmas.lean`.

Run: `lake build GraphCoQLTests`

Expected: PASS.

- [x] **Step 4: Prove semantics lemmas** (`f0171d6`)

Replace `sorry` in `QuerySemanticsLemmas.lean`.

Run: `lake build GraphCoQLTests`

Expected: PASS.

Commit:

```bash
git add GraphCoQL
git commit -m "prove GraphCoQL theory"
```

### Task 5: Final Verification

**Files:**
- Modify: `GraphCoQLTests/Core.lean`
- Modify: any module still containing placeholders or unintended partial recursion.

- [x] **Step 1: Placeholder audit**

Run:

```bash
rg -n "sorry|admit|axiom|partial def|: True := by trivial" GraphCoQL GraphCoQLTests
```

Observed: no output.

- [x] **Step 2: Full build**

Run:

```bash
lake build GraphCoQLTests
lake build
```

Observed: both commands pass.

- [x] **Step 3: Final proof and example commits**

Relevant commits:

```bash
f0171d6 Discharge remaining GraphCoQL theory proofs
5a085be Port remaining GraphCoQL examples
```

## Open Polish

- [x] Clean existing Lean linter warnings in `GraphCoQL/Theory/QueryNormalFormLemmas.lean` and `GraphCoQL/Theory/QuerySemanticsLemmas.lean`.
  These were unused `simp` arguments, unnecessary `simpa`, and unused-variable warnings; the cleanup was proof-script only.
