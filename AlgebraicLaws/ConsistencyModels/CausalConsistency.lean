/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.AbstractExecutions
public import AlgebraicLaws.Relations
import AlgebraicLaws.Laws.AbstractExecutions
import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Causal consistency

Algebraic consequences of transitive visibility. Each result assumes
`AbstractExecution.IsCausal` explicitly and requires no read/write interpretation
of transaction behaviour.
-/

public section

namespace AlgebraicLaws
namespace AbstractExecution

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable {h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}

/-- In a causal execution, every nonempty visibility path is a visibility edge. -/
theorem causal_transGen_vis_le_vis (ae : AbstractExecution h) (hCausal : ae.IsCausal) :
    ae.vis⁺ ≤ ae.vis := by
  let : IsTrans h.transactions ae.vis := hCausal
  exact le_of_eq (Relation.transGen_eq_self (r := ae.vis))

/-- Causal transitivity preserves anti-visibility when visibility is appended. -/
theorem causal_antiVis_comp_vis_le_antiVis (ae : AbstractExecution h) (hCausal : ae.IsCausal) :
    ae.antiVis ∘ᵣ ae.vis ≤ ae.antiVis := by
  intro s t ⟨u, ⟨hAntiVis, hVisUT⟩⟩
  unfold AbstractExecution.antiVis at hAntiVis
  intro hVisTS
  apply hAntiVis
  exact hCausal.trans _ _ _ hVisUT hVisTS

/-- In a causal execution, anti-visibility followed by visibility is anti-visibility
and cannot be an identity edge. -/
theorem causal_antiVis_comp_vis_le_antiVis_sdiff_eq (ae : AbstractExecution h) (hCausal : ae.IsCausal) :
    ae.antiVis ∘ᵣ ae.vis ≤ ae.antiVis \ Eq := by
  calc
    _ = ae.antiVis ∘ᵣ ae.vis := rfl
    _ = (ae.antiVis ∘ᵣ ae.vis) \ Eq := by
      exact antiVis_comp_vis_eq_sdiff_eq ae
    _ ≤ ae.antiVis \ Eq := by
      gcongr
      exact causal_antiVis_comp_vis_le_antiVis ae hCausal

/-- Causal transitivity preserves anti-visibility when visibility is prepended. -/
theorem causal_vis_comp_antiVis_le_antiVis (ae : AbstractExecution h) (hCausal : ae.IsCausal) :
    ae.vis ∘ᵣ ae.antiVis ≤ ae.antiVis := by
  intro s t ⟨u, ⟨hVisSU, hAntiVisUT⟩⟩ hVisTS
  apply hAntiVisUT
  exact hCausal.trans _ _ _ hVisTS hVisSU

/-- In a causal execution, visibility followed by anti-visibility is anti-visibility
and cannot be an identity edge. -/
theorem causal_vis_comp_antiVis_le_antiVis_sdiff_eq (ae : AbstractExecution h) (hCausal : ae.IsCausal) :
    ae.vis ∘ᵣ ae.antiVis ≤ ae.antiVis \ Eq := by
  calc
    _ = ae.vis ∘ᵣ ae.antiVis := rfl
    _ = (ae.vis ∘ᵣ ae.antiVis) \ Eq := by
      exact vis_comp_antiVis_eq_sdiff_eq ae
    _ ≤ ae.antiVis \ Eq := by
      gcongr
      exact causal_vis_comp_antiVis_le_antiVis ae hCausal

/-- In a causal execution, anti-visibility excluding identity absorbs reflexive
visibility on the left. -/
theorem causal_antiVis_sdiff_eq_left_absorb (ae : AbstractExecution h) (hCausal : ae.IsCausal) :
    (Relation.ReflGen ae.vis) ∘ᵣ (ae.antiVis \ Eq) ≤ ae.antiVis \ Eq := by
  calc
    _ = (Relation.ReflGen ae.vis) ∘ᵣ (ae.antiVis \ Eq) := rfl
    _ ≤ (Relation.ReflGen ae.vis ∘ᵣ ae.antiVis) \ Eq := by
      exact reflGen_vis_comp_antiVis_sdiff_eq_le_sdiff_eq ae
    _ = (ae.antiVis ⊔ ae.vis ∘ᵣ ae.antiVis) \ Eq := by
      congr
      rw [reflGen_comp_eq_sup]
    _ ≤ (ae.antiVis ⊔ ae.antiVis) \ Eq := by
      gcongr
      exact causal_vis_comp_antiVis_le_antiVis ae hCausal
    _ = ae.antiVis \ Eq := by rw [sup_idem]

/-- In a causal execution, anti-visibility excluding identity absorbs reflexive
visibility on the right. -/
theorem causal_antiVis_sdiff_eq_right_absorb (ae : AbstractExecution h) (hCausal : ae.IsCausal) :
    (ae.antiVis \ Eq) ∘ᵣ Relation.ReflGen ae.vis ≤ ae.antiVis \ Eq := by
  calc
    _ = (ae.antiVis \ Eq) ∘ᵣ Relation.ReflGen ae.vis := rfl
    _ ≤ (ae.antiVis ∘ᵣ Relation.ReflGen ae.vis) \ Eq := by
      exact antiVis_sdiff_eq_comp_reflGen_vis_le_sdiff_eq ae
    _ = (ae.antiVis ⊔ ae.antiVis ∘ᵣ ae.vis) \ Eq := by
      rw [comp_reflGen_eq_sup]
    _ ≤ (ae.antiVis ⊔ ae.antiVis) \ Eq := by
      gcongr
      exact causal_antiVis_comp_vis_le_antiVis ae hCausal
    _ = ae.antiVis \ Eq := by
      rw [sup_idem]

end AbstractExecution
end AlgebraicLaws
