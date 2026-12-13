/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.ConsistencyModels.UpdateAtomic
public import AlgebraicLaws.Model.XSpecifications
public import AlgebraicLaws.Laws.Dependencies
public import AlgebraicLaws.Laws.AbstractExecutions
public import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Parallel snapshot isolation

Parallel snapshot isolation's causality and per-variable update-atomicity
constraints. Dependency-graph conditions will be derived using the algebraic laws.
-/

public section

namespace AlgebraicLaws
namespace ParallelSnapshotIsolation

open UpdateAtomic

universe u v w s

variable {Tx : Type w} {Var : Type u} {Val : Type v} {Session : Type s}

variable {h : History (Tx := Tx) (Session := Session) (Var := Var) (Val := Val)}

variable {ae : AbstractExecution h}

/-- The causality and update-atomicity constraints of parallel snapshot isolation.

LWW remains a separate validity requirement on the abstract execution. -/
def PSI (ae : AbstractExecution h) :=
  ae.IsCausal ∧ ∀ x : Var, Satisfies ae (ua_before x) (ua_after x)


end ParallelSnapshotIsolation
end AlgebraicLaws
