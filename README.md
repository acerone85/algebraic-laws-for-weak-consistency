# Algebraic Laws for Weak Consistency

A Lean 4 formalization of [*Algebraic Laws for Weak Consistency*](https://arxiv.org/abs/1702.06028), built on Mathlib.

This is a work in progress. The project combines formal verification of the paper with hands-on learning of Lean, with an emphasis on readable proofs, modular definitions, and explicit assumptions.

## Authorship and agent assistance

Most of the work in this repository is done manually, including developing the definitions and proofs as part of learning Lean and formalizing the paper. AI agents are used only to explain Lean concepts and to review and polish files, including documentation, formatting, and code style. Agent assistance supports the author's work; the mathematical development and proof writing are primarily manual.

## Current status

The formalization currently includes:

- General relation infrastructure: composition, diagonal tests, reflexive closure, distribution over unions, and composition/intersection inclusions.
- Finite histories with transaction identities, observable reads and writes, and session orders.
- Abstract executions with visibility and strict total arbitration, together with causality and last write wins (LWW) predicates.
- Greatest arbitration predecessors satisfying a predicate, their uniqueness, and a characterization by an `Option`-valued selection function.
- Dependency graphs with write-read (WR) and write-write (WW) relations, their well-formedness laws, and derived read-write (RW) anti-dependencies.
- Extraction of a well-formed dependency graph from an abstract execution satisfying LWW for every reader and variable. This construction does not require causality.
- Specification functions with preservation of binary unions and a decomposition into singleton images, together with bundled consistency guarantees and axiom/co-axiom satisfaction predicates.
- The co-axiom implication for arbitrary relation transformers. Its proof requires neither causality, LWW, nor the specification-function constraint.
- Initial dependency laws: removing identity edges leaves per-variable WR and WW relations and their unions unchanged; restricting WR to writing sources and reading targets also leaves it unchanged. These results do not require LWW or causality.

The full development of Figure 3's algebraic laws, X-specifications as sets of guarantees, induced history-level consistency models, model-specific graph criteria, and the completeness correspondence remain to be completed.

## Source layout

| Module | Contents |
| --- | --- |
| [`Relations`](AlgebraicLaws/Relations.lean) | Relation transformers, composition notation, diagonal tests, closure lemmas, and distribution laws. |
| [`Histories`](AlgebraicLaws/Model/Histories.lean) | Transaction behaviour, operations, session orders, and finite histories. |
| [`AbstractExecutions`](AlgebraicLaws/Model/AbstractExecutions.lean) | Visibility, arbitration, predecessor selection, and LWW. |
| [`DependencyGraphs`](AlgebraicLaws/Model/DependencyGraphs.lean) | Dependency relations, reusable well-formedness predicates, and basic properties. |
| [`Extraction`](AlgebraicLaws/Model/Extraction.lean) | Extracted WR and WW relations, their correctness proofs, and `AbstractExecution.extract`. |
| [`XSpecifications`](AlgebraicLaws/Model/XSpecifications.lean) | Specification functions, consistency guarantees, and axiom/co-axiom satisfaction predicates. |
| [`Coaxioms`](AlgebraicLaws/Laws/Coaxioms.lean) | Proof that axiom satisfaction implies co-axiom satisfaction for arbitrary relation transformers. |
| [`Dependencies`](AlgebraicLaws/Laws/Dependencies.lean) | Algebraic laws for extracted dependency relations, including identity-edge removal and WR endpoint tests. |

Dependencies flow from general relation infrastructure to model definitions and then to algebraic laws: `Relations → Model → Laws`. The relation module has no dependency on the execution models. [`AlgebraicLaws.lean`](AlgebraicLaws.lean) is the umbrella import.

## Building

Install Lean through [elan](https://github.com/leanprover/elan), then run these commands from the repository root:

```sh
lake exe cache get
lake build
```

The Lean toolchain is pinned in [`lean-toolchain`](lean-toolchain), and the Mathlib dependency is configured in [`lakefile.toml`](lakefile.toml), with dependency revisions recorded in [`lake-manifest.json`](lake-manifest.json). The cache command downloads precompiled Mathlib artifacts to avoid building Mathlib from source.

To build a particular module and its dependencies:

```sh
lake build AlgebraicLaws.Laws.Dependencies
```

For interactive development, open the repository in VS Code with the Lean 4 extension installed.

## Planned development

- Complete the algebraic laws of Figure 3, building on the co-axiom theorem and initial dependency laws.
- Define X-specifications as sets of consistency guarantees, their execution semantics, and the induced consistency models over histories.
- Instantiate the algebraic laws to establish model-specific acyclicity conditions and the paper's robustness criteria.
- Formalize graph specifications and the completeness correspondence for the covered class of specifications, including reconstruction of abstract executions from dependency graphs under the appropriate hypotheses.

Definitions and proof interfaces may evolve as the formalization progresses. The current development uses finite histories and read/write transaction behaviour; more general settings are future work.

## License

Released under the [MIT License](LICENSE). Copyright © 2026 0xCode ltd.
