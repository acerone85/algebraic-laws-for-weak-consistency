module

public import AlgebraicLaws.Relations
public import AlgebraicLaws.Model.Histories
public import AlgebraicLaws.Model.ConsistencyModels
public import AlgebraicLaws.Model.Behaviours
public import AlgebraicLaws.Model.AbstractExecutions
public import AlgebraicLaws.Model.ExecutionSpecifications
public import AlgebraicLaws.Model.DependencyGraphs
public import AlgebraicLaws.Model.GraphSpecifications
public import AlgebraicLaws.Model.Extraction
public import AlgebraicLaws.Model.ConsistencyGuarantees
public import AlgebraicLaws.Laws.Coaxioms
public import AlgebraicLaws.Laws.Dependencies
public import AlgebraicLaws.Laws.AbstractExecutions
public import AlgebraicLaws.ConsistencyModels.CausalConsistency
public import AlgebraicLaws.ConsistencyModels.Serialisability
public import AlgebraicLaws.ConsistencyModels.ConsistentPrefix
public import AlgebraicLaws.ConsistencyModels.UpdateAtomic
public import AlgebraicLaws.ConsistencyModels.SnapshotIsolation
public import AlgebraicLaws.ConsistencyModels.ParallelSnapshotIsolation
public import AlgebraicLaws.ConsistencyModels.RedBlue

/-!
# Algebraic laws for weak consistency

Umbrella import for the relation infrastructure, transaction histories, abstract
executions, dependency graphs and extraction, consistency guarantees, algebraic
laws, and execution and graph specifications with their induced history-level models.

Import an individual module to use a smaller part of the development. In particular,
`AlgebraicLaws.Model.ExecutionSpecifications.Basic` provides the generic execution
specification semantics without importing the catalogue of named models.
-/
