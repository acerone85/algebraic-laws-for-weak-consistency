/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.ConsistencyModels.ConsistentPrefix
public import AlgebraicLaws.ConsistencyModels.UpdateAtomic
public import AlgebraicLaws.Model.ConsistencyGuarantees
public import AlgebraicLaws.Laws.Dependencies
public import AlgebraicLaws.Laws.AbstractExecutions
public import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Snapshot isolation

The consistent-prefix (CP) and update-atomicity (UA) axioms of snapshot isolation,
with their algebraic consequences, are imported from `ConsistentPrefix` and
`UpdateAtomic`. A calculational proof establishes the
acyclicity condition underlying Fekete's robustness criterion:
`((WR ⊔ WW) ∘ᵣ Relation.ReflGen RW)⁺ ⊓ Eq ≤ ⊥`.

Here WR, WW, and RW are the unions of the per-variable dependency relations.
The result uses CP and UA without an explicit causality or LWW hypothesis;
last-writer maximality is already built into the extracted WR relation.
-/

attribute [local gcongr] Relation.TransGen.mono

public section

namespace AlgebraicLaws
namespace SnapshotIsolation

open AbstractExecution

open ConsistentPrefix UpdateAtomic

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable {h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}

variable [readWrite : ReadWriteBehaviour Behaviour]
variable {ae : AbstractExecution h}

/-- The SI dependency-cycle condition underlying Fekete's robustness criterion.

Under CP and per-variable UA, `(WR ⊔ WW) ∘ᵣ RW?` is acyclic. Equivalently,
every cycle in the union of dependency relations has two consecutive RW edges.
This is an execution-level result; program-level robustness additionally requires
relating the program's permitted executions to these dependency relations. -/
theorem dependency_criterion_inf_eq_le_bot
    (hSatisfiesCP : Satisfies ae ConsistentPrefix.before ConsistentPrefix.after)
    (hSatisfiesUA : ∀ (x : readWrite.Var), Satisfies ae (UpdateAtomic.before x) (UpdateAtomic.after x)) :
    let wr := ⨆ x : readWrite.Var, ae.wr x
    let ww := ⨆ x : readWrite.Var, ae.ww x
    let rw := ⨆ x : readWrite.Var, ae.rw x
    ((wr ⊔ ww) ∘ᵣ Relation.ReflGen rw)⁺ ⊓ Eq ≤ ⊥ := by
  intro wr ww rw
  calc
    _ = ((wr ⊔ ww) ∘ᵣ Relation.ReflGen rw)⁺ ⊓ Eq := rfl
    _ ≤ (ae.vis ∘ᵣ Relation.ReflGen rw)⁺ ⊓ Eq := by
      gcongr
      exact sup_le (iSup_wr_le_vis ae) (ua_axiom hSatisfiesUA)
    _ = (ae.vis ∘ᵣ (Eq ⊔ rw))⁺ ⊓ Eq := by
      congr
      exact reflGen_eq_eq_sup rw
    _ = ((ae.vis ∘ᵣ Eq) ⊔ (ae.vis ∘ᵣ rw))⁺ ⊓ Eq := by
      congr
      exact comp_sup _ _ _
    _ = (ae.vis ⊔ (ae.vis ∘ᵣ rw))⁺ ⊓ Eq := by
      congr
      rw [Relation.comp_eq]
    _ ≤ (ae.vis ⊔ ae.ar)⁺ ⊓ Eq := by
      gcongr
      apply cp_coaxiom hSatisfiesCP
    _ ≤ (ae.ar ⊔ ae.ar)⁺ ⊓ Eq := by
      gcongr
      exact ae.vis_in_ar
    _ ≤ ae.ar⁺ ⊓ Eq := by
      rw [sup_idem]
    _ ≤ ae.ar ⊓ Eq := by
      gcongr
      exact transGen_ar_le_ar ae
    _ ≤ ⊥ := by
      exact ar_inf_eq_le_bot ae

end SnapshotIsolation
end AlgebraicLaws
