/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.ConsistencyGuarantees

set_option linter.style.header false

/-!
# Co-axioms

An abstract execution satisfies an axiom exactly when it satisfies the induced co-axiom.
The equivalence uses strict total arbitration and visibility's inclusion in arbitration;
it requires neither locality, causality, nor last write wins.

The two further laws of Figure 3(d) require locality only of the guarantee component
they use: `before` for the arbitration-prefix law and `after` for its dual.
A separate result specialises diagonal-test guarantees to visibility bounds.
-/

public section

namespace AlgebraicLaws

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

/-- An axiom implies its co-axiom for arbitrary relation transformers. -/
theorem cosatisfies_of_satisfies
    {h : History (Tx := Tx) (Behaviour := Behaviour) (Session := Session)}
    (ae : AbstractExecution h) (cg : ConsistencyGuarantee (Tx := h.transactions))
    (hSatisfies : Satisfies ae cg) : Cosatisfies ae cg := by
  unfold Satisfies at hSatisfies
  unfold Cosatisfies
  intro s t hCosatisfies
  obtain ⟨hCosatisfies, hNeqST⟩ := hCosatisfies
  have hAr :=  trichotomous_of ae.ar s t
  rcases hAr with hArST | hEq | hArTS
  · exact hArST
  · contradiction
  · obtain ⟨s', hAfterSS', ⟨t', hAntivisS'T', hBeforeT'T⟩⟩ := hCosatisfies
    have hComp : (cg.before ae.vis ∘ᵣ ae.ar ∘ᵣ cg.after ae.vis) t' s' := by
      exists t
      constructor
      · exact hBeforeT'T
      · exists s
    have hVisT'S' := (hSatisfies t' s') hComp
    contradiction

/-- The co-axiom implies its axiom for an arbitrary consistency guarantee. -/
theorem satisfies_of_cosatisfies
    {h : History (Tx := Tx) (Behaviour := Behaviour) (Session := Session)}
    (ae : AbstractExecution h) (cg : ConsistencyGuarantee (Tx := h.transactions))
    (hCosatisfies : Cosatisfies ae cg) : Satisfies ae cg := by
  classical
  intro s t ⟨u, ⟨hBefore, ⟨v, ⟨hAr, hAfter⟩⟩⟩⟩
  dsimp only [Cosatisfies] at hCosatisfies
  by_cases hVisST : ae.vis s t
  · exact hVisST
  · have hAntivis : ae.antiVis t s := by
      dsimp only [AbstractExecution.antiVis]
      exact hVisST
    have hNeq : u ≠ v := by
      intro hEqUV
      rw [hEqUV] at hAr
      exact ae.ar_total_order.irrefl v hAr
    exfalso
    apply ae.ar_total_order.irrefl v
    refine ae.ar_total_order.toIsTrans.trans _ _ _ ?_ hAr
    apply hCosatisfies
    constructor
    · exists t
      apply And.intro hAfter
      exists s
    · exact hNeq.symm

/-- An axiom and its co-axiom are equivalent, without locality, causality or LWW. -/
theorem satisfies_iff_cosatisfies
    {h : History (Tx := Tx) (Behaviour := Behaviour) (Session := Session)}
    (ae : AbstractExecution h) (cg : ConsistencyGuarantee (Tx := h.transactions)) :
    Satisfies ae cg ↔ Cosatisfies ae cg := by
  constructor
  · exact cosatisfies_of_satisfies ae cg
  · exact satisfies_of_cosatisfies ae cg

/-- Arbitration followed by the after relation and anti-visibility remains anti-visible
when the reversed endpoints match the before mask. Locality of before supplies
the missing guarantee edge; neither causality nor last write wins is required. -/
theorem ar_comp_after_comp_antiVis_inf_before_top_flip_le_antiVis
    (ae : AbstractExecution h) (cg : ConsistencyGuarantee) [IsLocal cg.before]
    (hSatisfies : Satisfies ae cg) :
    (ae.ar ∘ᵣ cg.after ae.vis ∘ᵣ ae.antiVis) ⊓ (cg.before ⊤)ᵀ ≤ ae.antiVis := by
  intro s t hAll hVisTS
  obtain ⟨hComp, hBeforeTopTS⟩ := hAll
  obtain ⟨s', ⟨hArSS', hCG⟩⟩ := hComp
  obtain ⟨t', ⟨hAfterS'T', hAntiVisCompBefore⟩⟩ := hCG
  have hBeforeST : cg.before ae.vis t s := by
    exact cg.before.apply_top_inf_le ae.vis t s ⟨hBeforeTopTS, hVisTS⟩
  have hNeqS'S : s' ≠ s := by
    intro hEq
    rw [hEq] at hArSS'
    exact ae.ar_total_order.irrefl _ hArSS'
  have hARS'S : ae.ar s' s := by
    apply cosatisfies_of_satisfies ae cg hSatisfies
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
    (ae : AbstractExecution h) (cg : ConsistencyGuarantee (Tx := h.transactions)) [IsLocal cg.after]
    (hSatisfies : Satisfies ae cg) :
    (ae.antiVis ∘ᵣ cg.before ae.vis ∘ᵣ ae.ar) ⊓ (cg.after ⊤)ᵀ ≤ ae.antiVis := by
  intro s t hAll hVisTS
  obtain ⟨hComp, hAfterTopTS⟩ := hAll
  obtain ⟨s', ⟨hAntiVisSS', hBeforeCompAr⟩⟩ := hComp
  obtain ⟨t', ⟨hBeforeS'T', hArT'T⟩⟩ := hBeforeCompAr
  have hAfterTS : cg.after ae.vis t s := by
    exact cg.after.apply_top_inf_le ae.vis t s ⟨hAfterTopTS, hVisTS⟩
  have hNeqTT' : t ≠ t' := by
    intro hEq
    rw [hEq] at hArT'T
    exact ae.ar_total_order.irrefl _ hArT'T
  have hArTT' : ae.ar t t' := by
    apply cosatisfies_of_satisfies ae cg hSatisfies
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
    (hSatisfies : Satisfies ae { before := fun _ ↦ [p]ᵣ, after := fun _ ↦ [p]ᵣ }) :
    ([p]ᵣ ∘ᵣ ae.antiVis ∘ᵣ [p]ᵣ) \ Eq ≤ ae.vis := by
  intro s t hAxiom
  have ⟨⟨s', ⟨hAfter, ⟨t', ⟨hAntiVis, hBefore⟩⟩⟩⟩, hNeq⟩ := hAxiom
  have ⟨hEqSS', _⟩ := hAfter
  have ⟨hEqTT', _⟩ := hBefore
  have hAtST := cosatisfies_of_satisfies ae _ hSatisfies _ _ hAxiom
  apply hSatisfies
  dsimp only
  rw [← hEqSS'] at hAfter
  rw [hEqTT'] at hBefore
  exists s
  apply And.intro hAfter
  exists t

end AlgebraicLaws
