/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.ConsistencyModels.UpdateAtomic
public import AlgebraicLaws.Model.ConsistencyGuarantees
public import AlgebraicLaws.Laws.Dependencies
public import AlgebraicLaws.Laws.AbstractExecutions
public import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Parallel snapshot isolation

Parallel snapshot isolation's causality and per-variable update-atomicity
constraints, together with the guarded dependency criterion from the paper.
The criterion relation is included in arbitration and therefore has no identity edges.
-/

public section

namespace AlgebraicLaws
namespace ParallelSnapshotIsolation

open AbstractExecution

open UpdateAtomic

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable {h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}

variable [readWrite : ReadWriteBehaviour Behaviour]
variable {ae : AbstractExecution h}

/-- The causality and update-atomicity constraints of parallel snapshot isolation.

LWW remains a separate validity requirement on the abstract execution. -/
@[expose]
def PSI (ae : AbstractExecution h) :=
  ae.IsCausal ∧ ∀ x : readWrite.Var, Satisfies ae (UpdateAtomic.before x) (UpdateAtomic.after x)

/-- A writer of `x` precedes the target of an RW dependency on `x` after any WR/WW path.

UA puts WR and WW in visibility, and causality collapses their paths. The empty-path
case uses UA for `x`; the nonempty-path case uses last-visible-writer maximality. -/
theorem writes_comp_wr_sup_ww_star_comp_rw_le_ar
    (ae : AbstractExecution h) (hPSI : PSI ae) (x : readWrite.Var) :
    let wr := ⨆ x : readWrite.Var, ae.wr x
    let ww := ⨆ x : readWrite.Var, ae.ww x
    [h.Writes x]ᵣ ∘ᵣ Relation.ReflTransGen (wr ⊔ ww) ∘ᵣ ae.rw x ≤ ae.ar := by
  intro wr ww
  let : IsTrans h.transactions ae.vis := hPSI.1
  calc
    _ = [h.Writes x]ᵣ ∘ᵣ Relation.ReflTransGen (wr ⊔ ww) ∘ᵣ ae.rw x := rfl
    _ ≤ [h.Writes x]ᵣ ∘ᵣ Relation.ReflTransGen ae.vis ∘ᵣ ae.rw x := by
      gcongr
      exact ua_iSup_wr_sup_iSup_ww_le_vis hPSI.2
    _ = [h.Writes x]ᵣ ∘ᵣ (Eq ⊔ ae.vis⁺) ∘ᵣ ae.rw x := by
      rw [reflTransGen_eq_eq_sup_transGen]
    _ = [h.Writes x]ᵣ ∘ᵣ (Eq ⊔ ae.vis) ∘ᵣ ae.rw x := by
      rw [Relation.transGen_eq_self]
    _ = ([h.Writes x]ᵣ ∘ᵣ Eq ∘ᵣ ae.rw x) ⊔
        ([h.Writes x]ᵣ ∘ᵣ ae.vis ∘ᵣ ae.rw x) := by
      rw [sup_comp]
      rw [comp_sup]
    _ = ([h.Writes x]ᵣ ∘ᵣ ae.rw x) ⊔ ([h.Writes x]ᵣ ∘ᵣ ae.vis ∘ᵣ ae.rw x) := by
      rw [Relation.eq_comp]
    _ ≤ ae.ar ⊔ ([h.Writes x]ᵣ ∘ᵣ ae.vis ∘ᵣ ae.rw x) := by
      gcongr
      refine le_trans (b := ae.ww x) ?_ (ww_le_ar ae x)
      exact writes_comp_rw_le_ww (ae := ae) x (hPSI.2 x)
    _ ≤ ae.ar ⊔ ae.ar := by
      gcongr
      exact writes_comp_vis_comp_rw_le_ar ae x
    _ = ae.ar := by
      rw [sup_idem]

/-- The guarded PSI criterion relation is included in arbitration.

The transitive closure is taken separately for each object, before the indexed union.
The WR/WW component requires no PSI assumption; the guarded components use PSI. -/
theorem dependency_criterion_le_ar (ae : AbstractExecution h) (hPSI : PSI ae) :
    let wr := ⨆ x : readWrite.Var, ae.wr x
    let ww := ⨆ x : readWrite.Var, ae.ww x
    (wr ⊔ ww)⁺ ⊔
      (⨆ x : readWrite.Var, ([h.Writes x]ᵣ ∘ᵣ Relation.ReflTransGen (wr ⊔ ww) ∘ᵣ ae.rw x)⁺) ≤ ae.ar := by
  intro wr ww
  refine sup_le ?_ ?_
  · exact wr_sup_ww_trans_le_ar ae
  · refine iSup_le fun x ↦ ?_
    calc
      _ ≤ ae.ar⁺ := by
        gcongr
        exact writes_comp_wr_sup_ww_star_comp_rw_le_ar ae hPSI x
      _ ≤ ae.ar := transGen_ar_le_ar ae

/-- The guarded PSI criterion relation has no identity edges.

This is the execution-level soundness direction of the paper's guarded PSI graph condition.
No explicit LWW hypothesis is needed for these extracted dependency relations. -/
theorem dependency_criterion_inf_eq_le_bot (ae : AbstractExecution h) (hPSI : PSI ae) :
    let wr := ⨆ x : readWrite.Var, ae.wr x
    let ww := ⨆ x : readWrite.Var, ae.ww x
    ((wr ⊔ ww)⁺ ⊔
      (⨆ x : readWrite.Var, ([h.Writes x]ᵣ ∘ᵣ Relation.ReflTransGen (wr ⊔ ww) ∘ᵣ ae.rw x)⁺)) ⊓ Eq ≤ ⊥ := by
  intro wr ww
  calc
    _ ≤ ae.ar ⊓ Eq := by
      gcongr
      exact dependency_criterion_le_ar ae hPSI
    _ ≤ ⊥ := ar_inf_eq_le_bot ae

end ParallelSnapshotIsolation
end AlgebraicLaws
