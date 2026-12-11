/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.XSpecifications
public import AlgebraicLaws.Laws.Dependencies
public import AlgebraicLaws.Laws.AbstractExecutions
public import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Update atomicity

The per-variable relation transformers for update atomicity (UA) and their
consequence that every write-write dependency is visible. These definitions
are shared by snapshot isolation and parallel snapshot isolation.
-/

public section

namespace AlgebraicLaws
namespace UpdateAtomic

universe u v w s

variable {Tx : Type w} {Var : Type u} {Val : Type v} {Session : Type s}

variable {h : History (Tx := Tx) (Session := Session) (Var := Var) (Val := Val)}

variable {ae : AbstractExecution h}

/-- The filter selecting writers of `x` before arbitration in the update-atomicity axiom. -/
def ua_before (x : Var) : RelationFunction (Tx := h.transactions) := fun _ ↦ [h.Writes x]ᵣ

/-- The filter selecting writers of `x` after arbitration in the update-atomicity axiom. -/
def ua_after (x : Var) : RelationFunction (Tx := h.transactions) := fun _ ↦ [h.Writes x]ᵣ

/-- Per-variable update atomicity makes every write-write dependency visible. -/
theorem ua_axiom (hSatisfies : ∀ x : Var, Satisfies ae (ua_before x) (ua_after x)) :
    let ww := ⨆ x : Var, ae.ww x
    ww ≤ ae.vis := by
  intro ww
  calc
    _ = ww := rfl
    _ = ⨆ x : Var, ae.ww x := rfl
    _ = ⨆ x : Var, [h.Writes x]ᵣ ∘ᵣ ae.ww x ∘ᵣ [h.Writes x]ᵣ := by
      apply iSup_congr
      intro x
      rw [write_comp_ww_comp_write_eq_ww ae x]
    _ ≤ ⨆ x : Var, [h.Writes x]ᵣ ∘ᵣ ae.ar ∘ᵣ [h.Writes x]ᵣ := by
      apply iSup_mono
      intro x
      gcongr
      exact ww_le_ar ae x
    _ ≤ ⨆ _ : Var, ae.vis := by
      apply iSup_mono
      intro x
      exact hSatisfies x
    _ ≤ ae.vis := by
      exact iSup_const_le

end UpdateAtomic
end AlgebraicLaws
