# Algebraic Laws for Weak Consistency

A Lean 4 formalization of [*Algebraic Laws for Weak Consistency*](https://arxiv.org/abs/1702.06028), built on Mathlib.

This is a work in progress. The project combines formal verification of the paper with hands-on learning of Lean, with an emphasis on readable proofs, modular definitions, and explicit assumptions.

## Authorship and agent assistance

Most of the work in this repository is done manually, including developing the definitions and proofs as part of learning Lean and formalizing the paper. AI agents explain Lean concepts, review and polish files, and carry out explicitly requested refactors and auxiliary proofs. The mathematical development and proof writing remain primarily manual and author-led.

## Current status

The formalization currently includes:

- General relation infrastructure: composition, diagonal tests, reflexive and transitive closures, distribution over binary and indexed unions, composition/intersection inclusions, and closure unfolding and sliding identities.
- Finite histories with transaction identities, arbitrary stored behaviour values, and session orders. Independent `ReadWriteBehaviour` and `SerialisableMarkerBehaviour` interfaces interpret reads/writes and serialisability markings; a concrete marked read/write representation implements both.
- Abstract executions with visibility and strict total arbitration, together with causality and last write wins (LWW) predicates. Extensionality and uniqueness results cover histories with at most one participating transaction.
- Greatest arbitration predecessors satisfying a predicate, their uniqueness, and a characterization by an `Option`-valued selection function.
- Dependency graphs with write-read (WR) and write-write (WW) relations, their well-formedness laws, and derived read-write (RW) anti-dependencies.
- Extraction of a well-formed dependency graph from an abstract execution satisfying LWW for every reader and variable. This construction does not require causality.
- Unrestricted specification functions and consistency guarantees pairing two such functions. Locality is an optional `IsLocal` property: local functions preserve binary unions and admit a decomposition into singleton images. Axiom and co-axiom satisfaction are defined for unrestricted guarantees.
- Generic consistency models as predicates on histories, and execution specifications as predicates on histories bundled with abstract executions. `ExecutionSpecification.modelOf` admits histories with a satisfying execution witness and is monotone with respect to specification implication. Execution specifications use the standard pointwise lattice operations `⊓` and `⨅`. Applying `ExecutionSpecification.modelOf` to a binary or indexed infimum gives a subset of the corresponding infimum of models. The reverse binary inclusion can fail when a history admits distinct executions; the indexed separation holds for every nontrivial index type with decidable equality. Such a history exists exactly when the behaviour and session types are nonempty and the transaction type is nontrivial.
- Named execution specifications and induced history-level models for Read Atomic (RA), serialisability (SER), update atomicity (UA), causal consistency (CC), consistent prefix (CP), snapshot isolation (SI), parallel snapshot isolation (PSI), and RedBlue (RB). RA requires exactly LWW, which all eight specifications include. CC, PSI, and RB explicitly require transitive visibility; SER, CP, and SI imply it through their axioms. Session-order preservation is not an implicit requirement of these definitions.
- All algebraic laws of Figure 3: diagonal-test laws (a), dependency laws (b), abstract-execution laws (c), and guarantee-induced laws (d). Some laws are established as stronger equalities, and the defining inclusions for abstract executions and axiom satisfaction are supplied by their definitions.
- One-sided and two-sided endpoint-test laws for WR, WW, and RW, identity-edge removal, and the relational characterization of RW using converse WR and WW.
- Equivalence of axiom and co-axiom satisfaction for arbitrary relation transformers, without locality, causality, or LWW assumptions. The two further locality-dependent laws require locality only of the component used by each law.
- A calculational proof that the union of WR, WW, and RW is acyclic under the serialisability axiom, using the algebraic laws and `gcongr` for monotonicity steps.
- Snapshot isolation's consistent-prefix (CP) and update-atomicity (UA) relation transformers, locality of the CP after-filter, and the consequences `AR ; VIS ≤ VIS`, `VIS ; RW ≤ AR`, and `WW ≤ VIS`.
- A calculational proof of the SI dependency-cycle condition underlying Fekete's robustness criterion: `((WR ⊔ WW) ; RW?)⁺ ∩ Id = ∅`. Here the dependency relations are unions over variables. This execution-level theorem says every dependency cycle has two consecutive RW edges; a program-level robustness theorem remains future work.
- Parallel snapshot isolation (PSI) constraints combining causality and per-variable UA. A calculational proof places the paper's guarded criterion relation `A⁺ ∪ ⋃ₓ ([Writes x] ; A* ; RW(x))⁺` inside arbitration, where `A = WR ∪ WW`, and derives that it has no identity edges. The closure is taken separately for each object before the union. This establishes execution-level soundness of the guarded condition; graph-to-execution completeness remains future work.
- A calculational proof of the RedBlue dependency-cycle criterion: `(WR ⊔ WW ⊔ protect RW)⁺ ∩ Id = ∅`, assuming causality and the RedBlue axiom. Here `protect R = [SerTx] ; WR* ; R ; WR* ; [SerTx]`, and WR, WW, and RW are unions over variables. Protection preserves indexed unions, allowing per-variable anti-dependency bounds to be combined.

Assumptions are explicit in the theorem statements. Within Figure 3, causality is needed for (c.4), (c.8), and (c.9). None of the laws needs an explicit LWW hypothesis with the current dependency definitions: WR already selects the last visible writer. LWW is required when constructing a well-formed dependency graph, to guarantee read-source existence and agreement between read and written values. This distinction does not establish independence from conflict resolution, since last-writer maximality is built into WR.

The following inclusions are proved both for execution specifications and for their induced history-level models. For example, `ExecutionSpecification.ua_le_ra` compares specifications and `ConsistencyModel.ua_le_ra` compares their models. Here `≤` means inclusion of admitted executions or histories, so the model on the left is at least as strong as the model on the right.

| Proved inclusions | Meaning |
| --- | --- |
| `UA ≤ RA` and `CC ≤ RA` | Update atomicity and causal consistency each imply Read Atomic. |
| `SER ≤ SI ≤ PSI` | Serialisability implies SI, and SI implies PSI. |
| `SI ≤ CP ≤ CC` | SI implies consistent prefix, which implies causal visibility. |
| `PSI ≤ UA` and `PSI ≤ CC` | PSI implies update atomicity and causal visibility. |
| `SER ≤ RB ≤ CC` | Serialisability implies RedBlue for the stored markings, and RedBlue implies causal visibility. |

Each named model has an `executionSpecification` and an induced `model`. The theorems `ExecutionSpecification.psi_eq_cc_inf_ua` and `ExecutionSpecification.si_eq_cp_inf_ua` express PSI as the intersection of CC and UA, and SI as the intersection of CP and UA. They concern one shared execution witness. At the history-model level, the corresponding results are only `PSI.model ≤ CC.model ⊓ UA.model` and `SI.model ≤ CP.model ⊓ UA.model`; separate model memberships may use different witnesses. Equalities at the model level and strictness of the named-model inclusions are not claimed.

`GraphSpecification.modelOf` admits histories with a satisfying dependency graph. `ReadAtomic.correspondence` proves that `GraphSpecification.modelOf ReadAtomic.graphSpecification = ReadAtomic.model`. The general weak and strong correspondence results remain to be completed. The paper's restricted X-specifications as sets of guarantees are not yet formalized within the generic execution-specification semantics.

## Source layout

| Module | Contents |
| --- | --- |
| [`Relations`](AlgebraicLaws/Relations.lean) | Relation transformers, composition notation, diagonal tests, closure lemmas, and distribution laws. |
| [`Behaviours`](AlgebraicLaws/Model/Behaviours.lean) | Independent read/write and serialisability-marker interfaces, observable operations, and concrete behaviour representations. |
| [`Histories`](AlgebraicLaws/Model/Histories.lean) | Session orders, finite histories with arbitrary behaviour values, and read/write and serialisability predicates. |
| [`AbstractExecutions`](AlgebraicLaws/Model/AbstractExecutions.lean) | Visibility, arbitration, predecessor selection, LWW, and the existence of histories admitting distinct executions. |
| [`DependencyGraphs`](AlgebraicLaws/Model/DependencyGraphs.lean) | Dependency relations, reusable well-formedness predicates, and basic properties. |
| [`Extraction`](AlgebraicLaws/Model/Extraction.lean) | Execution WR, WW, and RW relations; the LWW-dependent graph construction; and correspondence of the extracted relations. |
| [`ConsistencyGuarantees`](AlgebraicLaws/Model/ConsistencyGuarantees.lean) | Unrestricted consistency guarantees, optional locality and its algebraic consequences, and axiom/co-axiom satisfaction predicates. |
| [`ConsistencyModels`](AlgebraicLaws/Model/ConsistencyModels.lean) | Generic history-level consistency models, ordered by pointwise implication. |
| [`ExecutionSpecifications`](AlgebraicLaws/Model/ExecutionSpecifications.lean) | Umbrella import for the execution-specification definitions and examples. |
| [`ExecutionSpecifications.Basic`](AlgebraicLaws/Model/ExecutionSpecifications/Basic.lean) | Bundled execution witnesses, induced models, monotonicity, and infimum-inclusion and separation results. |
| [`ExecutionSpecifications.Examples`](AlgebraicLaws/Model/ExecutionSpecifications/Examples.lean) | All eight named execution specifications and history-level models, specification equalities, and specification/model inclusions. |
| [`Coaxioms`](AlgebraicLaws/Laws/Coaxioms.lean) | Axiom/co-axiom equivalence, the two locality-dependent laws of Figure 3(d), and a diagonal-test visibility bound. |
| [`Dependencies`](AlgebraicLaws/Laws/Dependencies.lean) | Figure 3(b), endpoint-test laws for WR/WW/RW, and the relational characterization of RW. |
| [`Abstract-execution laws`](AlgebraicLaws/Laws/AbstractExecutions.lean) | Dependency inclusions, anti-visibility, and arbitration laws that do not require causality. |
| [`CausalConsistency`](AlgebraicLaws/ConsistencyModels/CausalConsistency.lean) | Visibility closure, anti-visibility composition, and left/right absorption laws under causal visibility. |
| [`Serialisability`](AlgebraicLaws/ConsistencyModels/Serialisability.lean) | Identity filters, the equivalence between their axiom and `AR ≤ VIS`, and a calculational proof of dependency-graph acyclicity. |
| [`ConsistentPrefix`](AlgebraicLaws/ConsistencyModels/ConsistentPrefix.lean) | CP relation transformers, locality of the after-filter, and axiom/co-axiom consequences. |
| [`UpdateAtomic`](AlgebraicLaws/ConsistencyModels/UpdateAtomic.lean) | Shared UA relation transformers, per-variable and aggregate visibility bounds, and writer/RW and WW/RW composition laws. |
| [`SnapshotIsolation`](AlgebraicLaws/ConsistencyModels/SnapshotIsolation.lean) | Imports the shared CP and UA guarantees and derives the SI dependency-cycle theorem underlying Fekete's robustness criterion. |
| [`ParallelSnapshotIsolation`](AlgebraicLaws/ConsistencyModels/ParallelSnapshotIsolation.lean) | PSI constraints, the guarded per-object arbitration bound, and the combined criterion with its identity-edge exclusion corollary. |
| [`RedBlue`](AlgebraicLaws/ConsistencyModels/RedBlue.lean) | Marking-based filters, protection of dependency relations, indexed-union preservation, arbitration bounds, and the RedBlue acyclicity criterion. |

General relation infrastructure supports the foundational model definitions, algebraic laws, and concrete consistency-model results. The execution-specification examples import concrete model guarantees to assemble history-level models and compare them. Thus the `Model` directory contains both foundational definitions and examples that depend on later layers. The relation module has no dependency on the execution models. [`AlgebraicLaws.lean`](AlgebraicLaws.lean) is the umbrella import.

For the generic execution-specification definitions alone, use:

```lean
import AlgebraicLaws.Model.ExecutionSpecifications.Basic
```

To include the named specifications, models, and comparisons, use:

```lean
import AlgebraicLaws.Model.ExecutionSpecifications
```

## Documentation

[Generated Lean API documentation](https://acerone85.github.io/algebraic-laws-for-weak-consistency/docs/) is published by CI after a successful push to `main`. It describes the declarations in that revision; local uncommitted changes will not appear there.

## Building

Install Lean through [elan](https://github.com/leanprover/elan), then run these commands from the repository root:

```sh
lake exe cache get
lake build
```

The Lean toolchain is pinned in [`lean-toolchain`](lean-toolchain), and the Mathlib dependency is configured in [`lakefile.toml`](lakefile.toml), with dependency revisions recorded in [`lake-manifest.json`](lake-manifest.json). The cache command downloads precompiled Mathlib artifacts to avoid building Mathlib from source.

To build a particular module and its dependencies:

```sh
lake build AlgebraicLaws.ConsistencyModels.Serialisability
```

For interactive development, open the repository in VS Code with the Lean 4 extension installed.

## Planned development

Remaining developments include:

- Weak correspondence by extraction, proving inclusion of execution-based models in the corresponding graph-based models using the existing acyclicity criteria.
- Strong correspondence for the paper's covered class of specifications, using the fixed-point constraint system to reconstruct abstract executions from dependency graphs under the appropriate hypotheses.
- The paper's restricted X-specifications as sets of guarantees within the general execution-specification semantics, as needed to state the correspondence results.
- Later, concrete anomaly histories with acceptance and rejection results, including separating examples for strict named-model inclusions. Acceptance requires a satisfying execution witness; rejection must rule out every witness. Further comparisons will distinguish proofs that reuse an execution witness from proofs that require a different witness.

A further planned development is a semantics of Snapshot Isolation derived from Berenson et al., [*A Critique of ANSI SQL Isolation Levels* (1995)](https://arxiv.org/abs/cs/0701157), together with a proof of correspondence with the SI X-specification. The observable-history projection and assumptions will be explicit, distinguishing soundness from completeness. This is separate from the existing execution-level SI acyclicity result.

Definitions and proof interfaces may evolve as the formalization progresses. The current development uses finite histories with arbitrary behaviour representations. Read/write dependencies and LWW require the `ReadWriteBehaviour` interface; the general visibility, arbitration, and co-axiom laws do not.

## License

Released under the [MIT License](LICENSE). Copyright © 2026 0xCode ltd.
