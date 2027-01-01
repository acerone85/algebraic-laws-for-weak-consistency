/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.GraphSpecifications.Basic
public import AlgebraicLaws.Model.ExecutionSpecifications.Basic
public import AlgebraicLaws.Model.Extraction

set_option linter.style.header false

/-!
# Dependency graph realisability

A dependency graph is realisable if some last-write-wins execution over the
same history extracts to that graph.
-/

public section

namespace AlgebraicLaws

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}
variable [readWrite : ReadWriteBehaviour Behaviour]

variable {h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}

/-- A graph is realisable if an LWW execution over the same history extracts to it. -/
@[expose]
def Realisable (g : DependencyGraph h) : Prop :=
  ∃ (ae : AbstractExecution h) (hLww : ae.IsLWW), ae.extract hLww = g

/-- An execution with the graph's WR and WW relations witnesses its realisability. -/
theorem from_dep_eqs (g : DependencyGraph h) :
    (∃ ae : AbstractExecution h, ae.wr = g.wr ∧ ae.ww = g.ww) → Realisable g := by
  intro ⟨ae, hEqWr, hEqWw⟩
  refine ⟨ae, g.isLWW_of_wr_eq ae hEqWr, ?_⟩
  ext : 1
  · simpa using hEqWr
  · simpa using hEqWw

end AlgebraicLaws
