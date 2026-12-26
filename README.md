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
- Specification functions with preservation of binary unions and a decomposition into singleton images, together with bundled consistency guarantees and axiom/co-axiom satisfaction predicates.
- Generic consistency models as predicates on histories, and execution specifications as predicates on histories bundled with abstract executions. `modelOf` admits histories with a satisfying execution witness. Execution specifications use the standard pointwise lattice operations `⊓` and `⨅`. Applying `modelOf` to a binary or indexed infimum gives a subset of the corresponding infimum of models. The reverse binary inclusion can fail when a history admits distinct executions; the indexed separation holds for every nontrivial index type with decidable equality. Such a history exists exactly when the behaviour and session types are nonempty and the transaction type is nontrivial.
- All algebraic laws of Figure 3: diagonal-test laws (a), dependency laws (b), abstract-execution laws (c), and guarantee-induced laws (d). Some laws are established as stronger equalities, and the defining inclusions for abstract executions and axiom satisfaction are supplied by their definitions.
- One-sided and two-sided endpoint-test laws for WR, WW, and RW, identity-edge removal, and the relational characterization of RW using converse WR and WW.
- The co-axiom implication for arbitrary relation transformers, plus the two locality-dependent laws for specification functions.
- A calculational proof that the union of WR, WW, and RW is acyclic under the serialisability axiom, using the algebraic laws and `gcongr` for monotonicity steps.
- Snapshot isolation's consistent-prefix (CP) and update-atomicity (UA) relation transformers, the specification-function law for the CP after-filter, and the consequences `AR ; VIS ≤ VIS`, `VIS ; RW ≤ AR`, and `WW ≤ VIS`.
- A calculational proof of the SI dependency-cycle condition underlying Fekete's robustness criterion: `((WR ⊔ WW) ; RW?)⁺ ∩ Id = ∅`. Here the dependency relations are unions over variables. This execution-level theorem says every dependency cycle has two consecutive RW edges; a program-level robustness theorem remains future work.
- Parallel snapshot isolation (PSI) constraints combining causality and per-variable UA. A calculational proof places the paper's guarded criterion relation `A⁺ ∪ ⋃ₓ ([Writes x] ; A* ; RW(x))⁺` inside arbitration, where `A = WR ∪ WW`, and derives that it has no identity edges. The closure is taken separately for each object before the union. This establishes execution-level soundness of the guarded condition; graph-to-execution completeness remains future work.
- A calculational proof of the RedBlue dependency-cycle criterion: `(WR ⊔ WW ⊔ protect RW)⁺ ∩ Id = ∅`, assuming causality and the RedBlue axiom. Here `protect R = [SerTx] ; WR* ; R ; WR* ; [SerTx]`, and WR, WW, and RW are unions over variables. Protection preserves indexed unions, allowing per-variable anti-dependency bounds to be combined.

Assumptions are explicit in the theorem statements. Within Figure 3, causality is needed for (c.4), (c.8), and (c.9). None of the laws needs an explicit LWW hypothesis with the current dependency definitions: WR already selects the last visible writer. LWW is required when constructing a well-formed dependency graph, to guarantee read-source existence and agreement between read and written values. This distinction does not establish independence from conflict resolution, since last-writer maximality is built into WR.

Named history-level models built from the existing guarantees, their inclusion and strictness results, graph-based history semantics, and the weak and strong correspondence results remain to be completed. The generic execution-specification semantics is already in place; X-specifications as sets of guarantees remain to be formalized.

## Source layout

| Module | Contents |
| --- | --- |
| [`Relations`](AlgebraicLaws/Relations.lean) | Relation transformers, composition notation, diagonal tests, closure lemmas, and distribution laws. |
| [`Behaviours`](AlgebraicLaws/Model/Behaviours.lean) | Independent read/write and serialisability-marker interfaces, observable operations, and concrete behaviour representations. |
| [`Histories`](AlgebraicLaws/Model/Histories.lean) | Session orders, finite histories with arbitrary behaviour values, and read/write and serialisability predicates. |
| [`AbstractExecutions`](AlgebraicLaws/Model/AbstractExecutions.lean) | Visibility, arbitration, predecessor selection, and LWW. |
| [`DependencyGraphs`](AlgebraicLaws/Model/DependencyGraphs.lean) | Dependency relations, reusable well-formedness predicates, and basic properties. |
| [`Extraction`](AlgebraicLaws/Model/Extraction.lean) | Extracted WR and WW relations, their correctness proofs, and `AbstractExecution.extract`. |
| [`XSpecifications`](AlgebraicLaws/Model/XSpecifications.lean) | Specification functions, consistency guarantees, and axiom/co-axiom satisfaction predicates. |
| [`ConsistencyModels`](AlgebraicLaws/Model/ConsistencyModels.lean) | Generic history-level consistency models, ordered by pointwise implication. |
| [`ExecutionSpecifications`](AlgebraicLaws/Model/ExecutionSpecifications.lean) | Bundled execution witnesses, induced consistency models, infima of execution specifications, model-inclusion and separation results, and the existence of histories admitting distinct executions. |
| [`Coaxioms`](AlgebraicLaws/Laws/Coaxioms.lean) | The co-axiom implication and the two locality-dependent laws of Figure 3(d). |
| [`Dependencies`](AlgebraicLaws/Laws/Dependencies.lean) | Figure 3(b), endpoint-test laws for WR/WW/RW, and the relational characterization of RW. |
| [`Abstract-execution laws`](AlgebraicLaws/Laws/AbstractExecutions.lean) | Dependency inclusions, anti-visibility, and arbitration laws that do not require causality. |
| [`CausalConsistency`](AlgebraicLaws/ConsistencyModels/CausalConsistency.lean) | Visibility closure, anti-visibility composition, and left/right absorption laws under causal visibility. |
| [`Serialisability`](AlgebraicLaws/ConsistencyModels/Serialisability.lean) | Identity filters and a calculational proof of dependency-graph acyclicity under their axiom. |
| [`ConsistentPrefix`](AlgebraicLaws/ConsistencyModels/ConsistentPrefix.lean) | CP relation transformers, the specification-function law for the after-filter, and axiom/co-axiom consequences. |
| [`UpdateAtomic`](AlgebraicLaws/ConsistencyModels/UpdateAtomic.lean) | Shared UA relation transformers, per-variable and aggregate visibility bounds, and writer/RW and WW/RW composition laws. |
| [`SnapshotIsolation`](AlgebraicLaws/ConsistencyModels/SnapshotIsolation.lean) | The shared CP and UA axioms and the SI dependency-cycle theorem underlying Fekete's robustness criterion. |
| [`ParallelSnapshotIsolation`](AlgebraicLaws/ConsistencyModels/ParallelSnapshotIsolation.lean) | PSI constraints, the guarded per-object arbitration bound, and the combined criterion with its identity-edge exclusion corollary. |
| [`RedBlue`](AlgebraicLaws/ConsistencyModels/RedBlue.lean) | Marking-based filters, protection of dependency relations, indexed-union preservation, arbitration bounds, and the RedBlue acyclicity criterion. |

Dependencies flow from general relation infrastructure to model definitions and then to algebraic laws: `Relations → Model → Laws → ConsistencyModels`. The relation module has no dependency on the execution models. [`AlgebraicLaws.lean`](AlgebraicLaws.lean) is the umbrella import.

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

The next phase connects the existing execution-level laws to history-level models. The aim is to complete a representative SI/PSI development before strong correspondence, then expand the model comparisons and anomaly catalogue afterwards.

1. **Complete the execution-specification API.** Add a membership characterization for `modelOf` and prove that implication between execution specifications induces inclusion between their consistency models.
2. **Define named specifications and induced models.** Reuse the existing guarantees for causal consistency, UA, CP, serialisability, SI, PSI, and RedBlue. Assemble the intended LWW, causality, and session requirements explicitly. Formalize the paper's restricted X-specifications as sets of guarantees within the general execution-specification semantics.
3. **Establish model inclusions.** Start with execution-level implications that reuse the same witness, then lift them to history-level inclusions. Keep these separate from inclusions whose proofs may require changing execution witnesses.
4. **Lift the acyclicity criteria to histories.** Define G-specifications and their induced history-level models. Use extraction and the existing algebraic criteria to prove weak correspondence: inclusion of each covered X-model in the corresponding G-model. Membership supplies a suitable dependency-graph witness; it does not assert the criterion for every graph over the history.
5. **Complete an SI/PSI milestone.** Define both history-level models, prove their inclusion, lift their existing graph criteria, and check one separating anomaly to establish strictness. Prove acceptance by constructing a satisfying execution and rejection by ruling out every execution witness.
6. **Prove strong correspondence.** For the paper's covered class of specifications, formalize the fixed-point constraint system and reconstruct abstract executions from dependency graphs under the appropriate hypotheses. The SI/PSI milestone precedes this step; the full anomaly catalogue is not a prerequisite.
7. **Expand comparisons and the anomaly catalogue.** Reuse concrete histories across model-specific acceptance and rejection results, and use separating histories to establish further strict inclusions. Apply strong correspondence where it simplifies membership proofs.

A further planned development is a semantics of Snapshot Isolation derived from Berenson et al., [*A Critique of ANSI SQL Isolation Levels* (1995)](https://arxiv.org/abs/cs/0701157), together with a proof of correspondence with the SI X-specification. The observable-history projection and assumptions will be explicit, distinguishing soundness from completeness. This is separate from the SI/PSI milestone above.

Definitions and proof interfaces may evolve as the formalization progresses. The current development uses finite histories with arbitrary behaviour representations. Read/write dependencies and LWW require the `ReadWriteBehaviour` interface; the general visibility, arbitration, and co-axiom laws do not.

## License

Released under the [MIT License](LICENSE). Copyright © 2026 0xCode ltd.
