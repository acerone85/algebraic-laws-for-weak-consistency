/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.XSpecifications

set_option linter.style.header false

/-!
# Co-axioms

Satisfaction of an abstract-execution axiom implies its induced co-axiom.
The argument uses total arbitration, without requiring causality or last write wins.
-/

public section

namespace AlgebraicLaws

universe u v w s

variable {Tx : Type w} {Var : Type u} {Val : Type v} {Session : Type s}

/-- An axiom implies its co-axiom for arbitrary relation transformers. -/
theorem coaxiom :
  ∀ (h: History (Tx := Tx) (Val := Val) (Var := Var) (Session := Session))
  (ae: AbstractExecution h)
  (before after: RelationFunction (Tx := h.transactions)),
    Satisfies (h := h) ae before after → Cosatisfies (h := h) ae before after := by
  intro h ae before after hSatisfies
  unfold Satisfies at hSatisfies
  unfold Cosatisfies
  intro s t hCosatisfies
  obtain ⟨hCosatisfies, hNeqST⟩ := hCosatisfies
  have hAr :=  trichotomous_of ae.ar s t
  rcases hAr with hArST | hEq | hArTS
  · exact hArST
  · contradiction
  · obtain ⟨s', hAfterSS', ⟨t', hAntivisS'T', hBeforeT'T ⟩⟩ := hCosatisfies
    have hComp : (before ae.vis ∘r ae.ar ∘r after ae.vis) t' s' := by
      exists t
      constructor
      · exact hBeforeT'T
      · exists s
    have hVisT'S' := (hSatisfies t' s') hComp
    contradiction

end AlgebraicLaws
