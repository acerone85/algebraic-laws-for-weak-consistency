/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.Histories
public import AlgebraicLaws.Model.ConsistencyGuarantees
public import AlgebraicLaws.Laws.Coaxioms
public import AlgebraicLaws.Laws.Dependencies
public import AlgebraicLaws.Laws.AbstractExecutions
public import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Serialisability

The identity filters induce the serialisability axiom. Its dependency-graph
acyclicity criterion is derived using the algebraic laws in a calculational proof,
with monotonicity steps handled by `gcongr`.
-/

attribute [local gcongr] Relation.TransGen.mono

public section

namespace AlgebraicLaws
namespace Serialisability

open AbstractExecution

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable {h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}

variable {ae : AbstractExecution h}

/-- The identity filter on the left of arbitration in the serialisability axiom. -/
@[expose]
def before : SpecificationFunction (Tx := h.transactions) := fun _ ↦ Eq

/-- The identity filter on the right of arbitration in the serialisability axiom. -/
@[expose]
def after : SpecificationFunction (Tx := h.transactions) := fun _ ↦ Eq

/-- The serialisability consistency guarantee. -/
@[expose]
def guarantee : ConsistencyGuarantee (Tx := h.transactions) where
  before := before
  after := after

/-- The serialisability before-filter is local. -/
instance isLocal_before : IsLocal (before (h := h)) where
  eq_top_inf_reflGen := by
    intro r
    ext s t
    constructor
    · intro hEq
      subst t
      exact ⟨rfl, Relation.ReflGen.refl⟩
    · exact And.left

/-- The serialisability after-filter is local. -/
instance isLocal_after : IsLocal (after (h := h)) :=
  inferInstanceAs (IsLocal (before (h := h)))

/-- The before component of the serialisability guarantee is local. -/
instance isLocal_guarantee_before : IsLocal (guarantee (h := h)).before :=
  inferInstanceAs (IsLocal (before (h := h)))

/-- The after component of the serialisability guarantee is local. -/
instance isLocal_guarantee_after : IsLocal (guarantee (h := h)).after :=
  inferInstanceAs (IsLocal (after (h := h)))

/-- The serialisability axiom is equivalent to arbitration being included in visibility. -/
theorem satisfies_iff_ar_le_vis :
    Satisfies ae guarantee ↔ ae.ar ≤ ae.vis := by
  dsimp only [Satisfies, guarantee, before, after]
  constructor <;> simp [Relation.eq_comp]

/-- The serialisability co-axiom puts every nonidentity anti-visibility edge in arbitration. -/
theorem cosatisfies_iff_antiVis_sdiff_eq_le_ar :
    Cosatisfies ae guarantee ↔ ae.antiVis \ Eq ≤ ae.ar := by
  simp only [Cosatisfies, guarantee, before, after, Relation.eq_comp, Relation.comp_eq]

variable [readWrite : ReadWriteBehaviour Behaviour]

/-- The union of write-read, write-write, and read-write dependencies is acyclic
under the serialisability axiom. The calculation uses the algebraic laws and
monotonicity, without additional causality or last-write-wins assumptions. -/
theorem dependency_criterion_inf_eq_le_bot (hSatisfies : Satisfies ae guarantee) :
    let wr := ⨆ (x : readWrite.Var), ae.wr x
    let ww := ⨆ (x : readWrite.Var), ae.ww x
    let rw := ⨆ (x : readWrite.Var), ae.rw x
    (wr ⊔ ww ⊔ rw)⁺ ⊓ Eq ≤ ⊥ := by
  intro wr ww rw
  calc
    _ = (wr ⊔ ww ⊔ rw)⁺ ⊓ Eq := rfl
    _ ≤ (ae.vis ⊔ ww ⊔ rw)⁺ ⊓ Eq := by
      gcongr
      exact iSup_wr_le_vis ae
    _ ≤ (ae.vis ⊔ ae.ar ⊔ rw)⁺ ⊓ Eq := by
      gcongr
      exact iSup_ww_le_ar ae
    _ ≤ (ae.vis ⊔ ae.ar ⊔ (rw \ Eq))⁺ ⊓ Eq := by
      rw [iSup_rw_sdiff_eq_self ae]
    _ ≤ (ae.vis ⊔ ae.ar ⊔ (ae.antiVis \ Eq))⁺ ⊓ Eq := by
      gcongr
      exact iSup_rw_le_antiVis ae
    _ ≤ (ae.ar ⊔ ae.ar ⊔ (ae.antiVis \ Eq))⁺ ⊓ Eq := by
      gcongr
      exact ae.vis_in_ar
    _ = (ae.ar ⊔ (ae.antiVis \ Eq))⁺ ⊓ Eq := by
      congr
      exact sup_idem _
    _ = (ae.ar ⊔ ((ae.antiVis ∘ᵣ Eq) \ Eq))⁺ ⊓ Eq := by
      rw [Relation.comp_eq]
    _ = (ae.ar ⊔ (Eq ∘ᵣ ae.antiVis ∘ᵣ Eq) \ Eq)⁺ ⊓ Eq := by
      rw [Relation.eq_comp]
    _ = (ae.ar ⊔ (before ae.vis ∘ᵣ ae.antiVis ∘ᵣ after ae.vis) \ Eq)⁺ ⊓ Eq := by
      rw [before, after]
    _ ≤ (ae.ar ⊔ ae.ar)⁺ ⊓ Eq := by
      gcongr
      exact cosatisfies_of_satisfies _ ae guarantee hSatisfies
    _ = (ae.ar)⁺ ⊓ Eq := by
      rw [sup_idem]
    _ ≤ ae.ar ⊓ Eq := by
      gcongr
      exact transGen_ar_le_ar ae
    _ ≤ ⊥ := by
      exact ar_inf_eq_le_bot ae

end Serialisability
end AlgebraicLaws
