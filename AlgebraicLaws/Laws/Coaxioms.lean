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

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

/-- An axiom implies its co-axiom for arbitrary relation transformers. -/
theorem cosatisfies_of_satisfies :
    ∀ (h : History (Tx := Tx) (Behaviour := Behaviour) (Session := Session))
      (ae : AbstractExecution h)
      (before after : RelationFunction (Tx := h.transactions)),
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
  · obtain ⟨s', hAfterSS', ⟨t', hAntivisS'T', hBeforeT'T⟩⟩ := hCosatisfies
    have hComp : (before ae.vis ∘ᵣ ae.ar ∘ᵣ after ae.vis) t' s' := by
      exists t
      constructor
      · exact hBeforeT'T
      · exists s
    have hVisT'S' := (hSatisfies t' s') hComp
    contradiction

/-- Arbitration followed by the after relation and anti-visibility remains anti-visible
when the reversed endpoints match the before mask. Locality of before supplies
the missing guarantee edge; neither causality nor last write wins is required. -/
theorem ar_comp_after_comp_antiVis_inf_before_top_flip_le_antiVis
    (ae : AbstractExecution h) (cg : ConsistencyGuarantee)
    (hSatisfies : Satisfies ae cg.before cg.after) :
    (ae.ar ∘ᵣ cg.after ae.vis ∘ᵣ ae.antiVis) ⊓ (cg.before ⊤)ᵀ ≤ ae.antiVis := by
  intro s t hAll hVisTS
  obtain ⟨hComp, hBeforeTopTS⟩ := hAll
  obtain ⟨s', ⟨hArSS', hCG⟩⟩ := hComp
  obtain ⟨t', ⟨hAfterS'T', hAntiVisCompBefore⟩⟩ := hCG
  have hBeforeST : cg.before ae.vis t s := by
    rw [cg.before.property ae.vis]
    constructor
    · exact hBeforeTopTS
    · right
      exact hVisTS
  have hNeqS'S : s' ≠ s := by
    intro hEq
    rw [hEq] at hArSS'
    exact ae.ar_total_order.irrefl _ hArSS'
  have hARS'S : ae.ar s' s := by
    apply cosatisfies_of_satisfies h ae cg.before cg.after hSatisfies
    constructor
    · exists t'
      apply And.intro hAfterS'T'
      exists t
    · exact hNeqS'S
  apply ae.ar_total_order.irrefl s
  apply ae.ar_total_order.trans
  · exact hArSS'
  · exact hARS'S

/-- The dual locality law: anti-visibility followed by the before relation and
arbitration remains anti-visible when the reversed endpoints match the after mask.
This is Figure 3(d.4), and requires neither causality nor last write wins. -/
theorem antiVis_comp_before_comp_ar_inf_after_top_flip_le_antiVis
    {h : History (Tx := Tx) (Behaviour := Behaviour) (Session := Session)}
    (ae : AbstractExecution h) (cg : ConsistencyGuarantee (Tx := h.transactions))
    (hSatisfies : Satisfies ae cg.before cg.after) :
    (ae.antiVis ∘ᵣ cg.before ae.vis ∘ᵣ ae.ar) ⊓ (cg.after ⊤)ᵀ ≤ ae.antiVis := by
  intro s t hAll hVisTS
  obtain ⟨hComp, hAfterTopTS⟩ := hAll
  obtain ⟨s', ⟨hAntiVisSS', hBeforeCompAr⟩⟩ := hComp
  obtain ⟨t', ⟨hBeforeS'T', hArT'T⟩⟩ := hBeforeCompAr
  have hAfterTS : cg.after ae.vis t s := by
    rw [cg.after.property ae.vis]
    constructor
    · exact hAfterTopTS
    · right
      exact hVisTS
  have hNeqTT' : t ≠ t' := by
    intro hEq
    rw [hEq] at hArT'T
    exact ae.ar_total_order.irrefl _ hArT'T
  have hArTT' : ae.ar t t' := by
    apply cosatisfies_of_satisfies h ae cg.before cg.after hSatisfies
    constructor
    · exists s
      apply And.intro hAfterTS
      exists s'
    · exact hNeqTT'
  apply ae.ar_total_order.irrefl t'
  apply ae.ar_total_order.trans
  · exact hArT'T
  · exact hArTT'

/-- For an axiom with the same diagonal test on both sides, nonidentity
anti-visibility edges between selected transactions must be visibility edges. -/
theorem diagonalTest_comp_antiVis_comp_diagonalTest_le_vis
    {h : History (Tx := Tx) (Behaviour := Behaviour) (Session := Session)}
    (ae : AbstractExecution h) (p : h.transactions → Prop)
    (hSatisfies : Satisfies ae (fun _ ↦ [p]ᵣ) (fun _ ↦ [p]ᵣ)) :
    ([p]ᵣ ∘ᵣ ae.antiVis ∘ᵣ [p]ᵣ) \ Eq ≤ ae.vis := by
  intro s t hAxiom
  have ⟨⟨s', ⟨hAfter, ⟨t', ⟨hAntiVis, hBefore⟩⟩⟩⟩, hNeq⟩ := hAxiom
  have ⟨hEqSS', _⟩ := hAfter
  have ⟨hEqTT', _⟩ := hBefore
  have hAtST := cosatisfies_of_satisfies _ ae _ _ hSatisfies _ _ hAxiom
  apply hSatisfies
  dsimp only
  rw [← hEqSS'] at hAfter
  rw [hEqTT'] at hBefore
  exists s
  apply And.intro hAfter
  exists t

end AlgebraicLaws
