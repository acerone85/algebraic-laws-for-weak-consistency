/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.Histories
public import AlgebraicLaws.Model.XSpecifications
public import AlgebraicLaws.Laws.Coaxioms
public import AlgebraicLaws.Laws.Dependencies
public import AlgebraicLaws.Laws.AbstractExecutions
public import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Snapshot isolation

The consistent-prefix (CP) and update-atomicity (UA) axioms of snapshot isolation,
with their algebraic consequences. A calculational proof establishes the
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

universe u v w s

variable {Tx : Type w} {Var : Type u} {Val : Type v} {Session : Type s}

variable {h : History (Tx := Tx) (Session := Session) (Var := Var) (Val := Val)}

variable {ae : AbstractExecution h}

/-- The identity filter before arbitration in the consistent-prefix axiom. -/
def cp_before : RelationFunction (Tx := h.transactions) := fun _ ↦ Eq

/-- The visibility filter after arbitration in the consistent-prefix axiom, excluding identity. -/
def cp_after : RelationFunction (Tx := h.transactions) := fun r ↦ r \ Eq

/-- The filter selecting writers of `x` before arbitration in the update-atomicity axiom. -/
def ua_before (x : Var) : RelationFunction (Tx := h.transactions) := fun _ ↦ [h.Writes x]ᵣ

/-- The filter selecting writers of `x` after arbitration in the update-atomicity axiom. -/
def ua_after (x : Var) : RelationFunction (Tx := h.transactions) := fun _ ↦ [h.Writes x]ᵣ

/-- Removing identity edges is a specification function. -/
theorem after_isSpecificationFunction :
    IsSpecificationFunction (Tx := h.transactions) cp_after := by
  intro r
  unfold cp_after
  calc
    r \ Eq = Relation.ReflGen r \ Eq :=
      sdiff_eq_reflGen_sdiff_eq r
    _ = (⊤ ⊓ Relation.ReflGen r) \ Eq := by
      rw [top_inf_eq]
    _ = (⊤ \ Eq) ⊓ Relation.ReflGen r := by
      rw [sdiff_inf_right_comm]

/-- Consistent prefix closes visibility under preceding arbitration edges. -/
theorem cp_axiom (hSatisfies : Satisfies ae cp_before cp_after) :
    ae.ar ∘ᵣ ae.vis ≤ ae.vis := by
  unfold Satisfies cp_before cp_after at hSatisfies
  calc
    _ = ae.ar ∘ᵣ ae.vis := rfl
    _ = ae.ar ∘ᵣ (ae.vis \ Eq) := by
      rw [vis_sdiff_eq_self]
    _ = Eq ∘ᵣ ae.ar ∘ᵣ (ae.vis \ Eq) := by
      rw [Relation.eq_comp]
    _ ≤ ae.vis := by
      exact hSatisfies

/-- A visibility edge followed by an anti-dependency is an arbitration edge under CP.

The identity exclusion from the general co-axiom is unnecessary here:
`VIS ∘ᵣ antiVIS` is already irreflexive. -/
theorem cp_coaxiom (hSatisfies : Satisfies ae cp_before cp_after) :
    let rw := ⨆ x : Var, ae.rw x
    (ae.vis ∘ᵣ rw) ≤ ae.ar := by
  intro rw
  have hCoaxiom := coaxiom h ae cp_before cp_after hSatisfies
  unfold Cosatisfies cp_before cp_after at hCoaxiom
  calc
    _ = (ae.vis ∘ᵣ rw) := rfl
    _ ≤ (ae.vis ∘ᵣ ae.antiVis) := by
      gcongr
      exact rw_iSup_le_antivis ae
    _ = (ae.vis ∘ᵣ ae.antiVis) \ Eq := by
      symm
      apply (inf_eq_le_bot_to_sdiff_eq_self _).mp
      exact vis_comp_antivis_irrefl ae
    _ = ((ae.vis \ Eq) ∘ᵣ ae.antiVis) \ Eq := by
      congr
      rw [vis_sdiff_eq_self]
    _ = ((ae.vis \ Eq) ∘ᵣ ae.antiVis ∘ᵣ Eq) \ Eq := by
      rw [Relation.comp_eq]
    _ ≤ ae.ar := by exact hCoaxiom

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

/-- The SI dependency-cycle condition underlying Fekete's robustness criterion.

Under CP and per-variable UA, `(WR ⊔ WW) ∘ᵣ RW?` is acyclic. Equivalently,
every cycle in the union of dependency relations has two consecutive RW edges.
This is an execution-level result; program-level robustness additionally requires
relating the program's permitted executions to these dependency relations. -/
theorem fekete_robustness
    (hSatisfiesCP : Satisfies ae cp_before cp_after)
    (hSatisfiesUA : ∀ (x : Var), Satisfies ae (ua_before x) (ua_after x)) :
    let wr := ⨆ x : Var, ae.wr x
    let ww := ⨆ x : Var, ae.ww x
    let rw := ⨆ x : Var, ae.rw x
    ((wr ⊔ ww) ∘ᵣ Relation.ReflGen rw)⁺ ⊓ Eq ≤ ⊥ := by
  intro wr ww rw
  calc
    _ = ((wr ⊔ ww) ∘ᵣ Relation.ReflGen rw)⁺ ⊓ Eq := rfl
    _ ≤ (ae.vis ∘ᵣ Relation.ReflGen rw)⁺ ⊓ Eq := by
      gcongr
      exact sup_le (wr_iSup_le_vis ae) (ua_axiom hSatisfiesUA)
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
      exact ar_trans_le_ar ae
    _ ≤ ⊥ := by
      exact ar_inf_eq_le_bot ae

end SnapshotIsolation
end AlgebraicLaws
