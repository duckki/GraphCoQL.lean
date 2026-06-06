# Agent Notes

## Repository Goal

This repository is a Lean 4 port of the original Coq GraphCoQL reference implementation in `reference/GraphCoQL`.
The goal is fidelity to that reference formalization: preserve the GraphCoQL definitions, examples, theorem statements,
and proven behavior as closely as Lean's ecosystem reasonably allows.

This is not a redesign of GraphCoQL and not an attempt to extend GraphQL beyond what the reference project implements.
Coq-specific proof automation and MathComp equality boilerplate may be represented with Lean-native mechanisms, but
object-language definitions, executable semantics, examples, and named theorem coverage should stay aligned with the
reference source.

## Plan And Status

Use the consolidated plan as the source of truth for port status:

- `docs/superpowers/plans/2026-06-06-graphcoql-full-port.md`

Current status:

- Core definitions are ported and total.
- The theory theorem statements and proofs are discharged.
- Example modules are ported with executable conformance and response checks.
- No code placeholders or unsound shortcuts are expected in `GraphCoQL` or `GraphCoQLTests`.
- `lake build GraphCoQLTests` and `lake build` pass. The previous Lean linter warnings in the theory modules have been cleaned up.

## Agent Workflow Notes

- Keep the module graph aligned with `reference/GraphCoQL/_CoqProject`.
- Prefer changing definitions only to improve fidelity to the reference implementation.
- Before claiming completion, run:

```bash
rg -n "sorry|admit|axiom|partial def|: True := by trivial" GraphCoQL GraphCoQLTests
lake build GraphCoQLTests
lake build
```

- Do not commit before review unless the user explicitly asks for a commit.
