/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import Mathlib.Basic.Rel
public import Mathlib.Logic.Relation
public import AlgebraicLaws.Relations
public import AlgebraicLaws.Model.XSpecifications
public import AlgebraicLaws.Model.Extraction

set_option linter.style.header false

public section

namespace AlgebraicLaws

universe u v w s

variable {Tx : Type w} {Var : Type u} {Val : Type v} {Session : Type s}

variable {h : History (Tx := Tx) (Session := Session) (Var := Var) (Val := Val)}

namespace AbstractExecution

end AbstractExecution

theorem wr_le_vis (ae : AbstractExecution h) :
  ∀ x : Var, ae.wr x ≤ ae.vis := by
  intro x writer reader ⟨_, ⟨⟨_, ⟨hVis, _⟩⟩, _⟩⟩
  exact hVis

theorem wr_iSup_le_vis (ae : AbstractExecution h) :
  let wr := ⨆ (x: Var), ae.wr x
  wr ≤ ae.vis := by
  intro wr writer reader hWr
  unfold wr at hWr
  simp only [iSup_apply, iSup_Prop_eq] at hWr
  obtain ⟨x, hWr⟩ := hWr
  exact wr_le_vis ae x _ _ hWr

theorem ww_le_ar (ae : AbstractExecution h) :
  ∀ x : Var, ae.ww x ≤ ae.ar := by
  intro x writer reader ⟨hAr,_⟩
  exact hAr

theorem ww_iSup_le_ar (ae : AbstractExecution h) :
  let ww := ⨆ (x: Var), ae.ww x
  ww ≤ ae.ar := by
  intro ww writer reader hWw
  unfold ww at hWw
  simp only [iSup_apply, iSup_Prop_eq] at hWw
  obtain ⟨x, hWw⟩ := hWw
  exact ww_le_ar ae x _ _ hWw

/-- An anti-dependency's target cannot be visible to its reader, by maximality
of the read source among visible writers. No last-write-wins assumption is needed. -/
theorem rw_le_antivis (ae : AbstractExecution h) (x : Var) :
    ae.rw x ≤ ae.antiVis := by
  intro reader writer ⟨_, ⟨readsFrom, ⟨hWr, hWw⟩⟩⟩
  obtain ⟨_, hLastPredecessor⟩ := hWr
  obtain ⟨_, hMaxReadsFrom⟩ := hLastPredecessor
  intro hVisWriterReader
  have hArWriterReader : ae.ar writer reader := by
    exact ae.vis_in_ar _ _ hVisWriterReader
  have ⟨hArReadsFromWriter, ⟨_, hWrite⟩⟩ := hWw
  have hVisibleWriter : ae.IsVisibleWriter reader writer x := by
    constructor
    · exact hVisWriterReader
    · exact hWrite
  have hReflGenArWriterReadsFrom : Relation.ReflGen ae.ar writer readsFrom := by
    apply hMaxReadsFrom
    constructor
    · exact hArWriterReader
    · dsimp only
      exact hVisibleWriter
  have hArWriterReadsFrom : ae.ar writer readsFrom := by
    rcases hReflGenArWriterReadsFrom with _ | hAr
    · exact hArReadsFromWriter
    · exact hAr
  have hArCyclic : ae.ar readsFrom readsFrom := by
    apply ae.ar_total_order.toIsTrans.trans
    · exact hArReadsFromWriter
    · exact hArWriterReadsFrom
  exact ae.ar_total_order.irrefl _ hArCyclic

theorem causal_vis_trans_le_vis (ae : AbstractExecution h) (hCausal : ae.IsCausal) :
  ae.vis⁺ ≤ ae.vis := by
  intro s t hVisTrans
  induction hVisTrans with
  | single hVis  => exact hVis
  | tail _ hVis hInduction =>
    exact hCausal.trans _ _ _ hInduction hVis

theorem ar_trans_le_ar (ae : AbstractExecution h) :
  ae.ar⁺ ≤ ae.ar := by
  intro s t hArTrans
  induction hArTrans with
  | single hAr  => exact hAr
  | tail _ hAr hInduction =>
    exact ae.ar_total_order.toIsTrans.trans _ _ _ hInduction hAr

theorem writes_comp_vis_comp_rw_le_ar (ae : AbstractExecution h) (x : Var) :
  [h.Writes x]ᵣ ∘ᵣ ae.vis ∘ᵣ ae.rw x ≤ ae.ar := by
  intro lhsWriter rhsWriter hComp
  obtain ⟨lhsWriter', ⟨hLhsWrites, hVisCompRw⟩⟩ := hComp
  obtain ⟨reader, ⟨hVis, hRw⟩⟩ := hVisCompRw
  obtain ⟨hEqLhsWriters, hWritesLhsWriter⟩ := hLhsWrites
  rw[← hEqLhsWriters] at hVis
  have ⟨hNeqReaderRhsWriter, ⟨readsFrom, ⟨hWr, hWw⟩⟩⟩ := hRw
  have ⟨_, ⟨_, hLastPredecessor⟩⟩ := hWr
  have ⟨hArReadsFromWriter, _⟩ := hWw
  have hvisibleLhsWriter : ae.IsVisibleWriter reader lhsWriter x := by
    constructor
    · exact hVis
    · exact hWritesLhsWriter
  have hReflGenArLhsWriterReadsFrom : Relation.ReflGen ae.ar lhsWriter readsFrom := by
    apply hLastPredecessor
    unfold AbstractExecution.IsPredecessorWith
    constructor
    · exact ae.vis_in_ar _ _ hVis
    · exact hvisibleLhsWriter
  rcases hReflGenArLhsWriterReadsFrom with _ | hAr
  · exact hArReadsFromWriter
  · exact ae.ar_total_order.trans _ _ _ hAr hArReadsFromWriter

theorem antivis_comp_vis_irrefl (ae : AbstractExecution h) :
  (ae.antiVis ∘ᵣ ae.vis) ⊓ Eq ≤ ⊥ := by
  intro s t ⟨⟨u, ⟨ hAntiVis, hVis⟩⟩, hEq⟩
  unfold AbstractExecution.antiVis at hAntiVis
  rw [hEq] at hAntiVis
  exact False.elim (hAntiVis hVis)

/-- Visibility followed by anti-visibility cannot return to its starting transaction. -/
theorem vis_comp_antivis_irrefl (ae : AbstractExecution h) :
    (ae.vis ∘ᵣ ae.antiVis) ⊓ Eq ≤ ⊥ := by
  intro s t ⟨⟨u, ⟨hVis, hAntiVis⟩⟩, hEq⟩
  unfold AbstractExecution.antiVis at hAntiVis
  rw [← hEq] at hAntiVis
  exact False.elim (hAntiVis hVis)

theorem causal_antivis_comp_vis_le_antivis (ae : AbstractExecution h) (hCausal : ae.IsCausal) :
  ae.antiVis ∘ᵣ ae.vis ≤ ae.antiVis := by
  intro s t ⟨u, ⟨hAntiVis, hVisUT⟩⟩
  unfold AbstractExecution.antiVis at hAntiVis
  intro hVisTS
  apply hAntiVis
  exact hCausal.trans _ _ _ hVisUT hVisTS

theorem causal_vis_comp_antivis_le_antivis (ae : AbstractExecution h) (hCausal : ae.IsCausal) :
  ae.vis ∘ᵣ ae.antiVis ≤ ae.antiVis := by
  intro s t ⟨u, ⟨hVisSU, hAntiVisUT ⟩⟩ hVisTS
  apply hAntiVisUT
  exact hCausal.trans _ _ _ hVisTS hVisSU

theorem ar_inf_eq_le_bot (ae : AbstractExecution h) : ae.ar ⊓ Eq ≤ ⊥ := by
  intro s t ⟨hAr, hEq⟩
  rw[hEq] at hAr
  exact ae.ar_total_order.irrefl _ hAr



end AlgebraicLaws
