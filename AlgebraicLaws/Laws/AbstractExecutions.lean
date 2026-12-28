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

/-!
# Abstract-execution laws

Algebraic inclusions connecting dependencies, visibility, anti-visibility, and
arbitration, without assuming causality. Laws requiring causal visibility are
provided by `AlgebraicLaws.ConsistencyModels.CausalConsistency`.
-/

public section

namespace AlgebraicLaws
namespace AbstractExecution

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable {h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}

section ReadWrite

variable [readWrite : ReadWriteBehaviour Behaviour]

/-- Each write-read dependency is a visibility edge. -/
theorem wr_le_vis (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, ae.wr x ≤ ae.vis := by
  intro x writer reader ⟨_, ⟨⟨_, ⟨hVis, _⟩⟩, _⟩⟩
  exact hVis

/-- The union of all write-read dependencies is contained in visibility. -/
theorem iSup_wr_le_vis (ae : AbstractExecution h) :
    let wr := ⨆ (x : readWrite.Var), ae.wr x
    wr ≤ ae.vis := by
  intro wr writer reader hWr
  unfold wr at hWr
  simp only [iSup_apply, iSup_Prop_eq] at hWr
  obtain ⟨x, hWr⟩ := hWr
  exact wr_le_vis ae x _ _ hWr

/-- Each write-write dependency respects arbitration. -/
theorem ww_le_ar (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, ae.ww x ≤ ae.ar := by
  intro x writer reader ⟨hAr, _⟩
  exact hAr

/-- The union of all write-write dependencies respects arbitration. -/
theorem iSup_ww_le_ar (ae : AbstractExecution h) :
    let ww := ⨆ (x : readWrite.Var), ae.ww x
    ww ≤ ae.ar := by
  intro ww writer reader hWw
  unfold ww at hWw
  simp only [iSup_apply, iSup_Prop_eq] at hWw
  obtain ⟨x, hWw⟩ := hWw
  exact ww_le_ar ae x _ _ hWw

/-- An anti-dependency's target cannot be visible to its reader, by maximality
of the read source among visible writers. No last-write-wins assumption is needed. -/
theorem rw_le_antiVis (ae : AbstractExecution h) (x : readWrite.Var) :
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

/-- The union of all read-write anti-dependencies is contained in anti-visibility. -/
theorem iSup_rw_le_antiVis (ae : AbstractExecution h) :
    let rw := ⨆ (x : readWrite.Var), ae.rw x
    rw ≤ ae.antiVis := by
  intro rw writer reader hRw
  unfold rw at hRw
  simp only [iSup_apply, iSup_Prop_eq] at hRw
  obtain ⟨x, hRw⟩ := hRw
  exact rw_le_antiVis ae x _ _ hRw

end ReadWrite

/-- Every nonempty arbitration path is an arbitration edge. -/
theorem transGen_ar_le_ar (ae : AbstractExecution h) :
    ae.ar⁺ ≤ ae.ar := by
  intro s t hArTrans
  induction hArTrans with
  | single hAr => exact hAr
  | tail _ hAr hInduction =>
    exact ae.ar_total_order.toIsTrans.trans _ _ _ hInduction hAr

section ReadWrite

variable [readWrite : ReadWriteBehaviour Behaviour]

/-- A writer visible to a reader precedes every target of that reader's anti-dependencies. -/
theorem writes_comp_vis_comp_rw_le_ar (ae : AbstractExecution h) (x : readWrite.Var) :
    [h.Writes x]ᵣ ∘ᵣ ae.vis ∘ᵣ ae.rw x ≤ ae.ar := by
  intro lhsWriter rhsWriter hComp
  obtain ⟨lhsWriter', ⟨hLhsWrites, hVisCompRw⟩⟩ := hComp
  obtain ⟨reader, ⟨hVis, hRw⟩⟩ := hVisCompRw
  obtain ⟨hEqLhsWriters, hWritesLhsWriter⟩ := hLhsWrites
  rw [← hEqLhsWriters] at hVis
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

end ReadWrite

/-- Anti-visibility followed by visibility cannot return to its starting transaction. -/
theorem antiVis_comp_vis_irrefl (ae : AbstractExecution h) :
    (ae.antiVis ∘ᵣ ae.vis) ⊓ Eq ≤ ⊥ := by
  intro s t ⟨⟨u, ⟨hAntiVis, hVis⟩⟩, hEq⟩
  unfold AbstractExecution.antiVis at hAntiVis
  rw [hEq] at hAntiVis
  exact False.elim (hAntiVis hVis)

/-- Visibility followed by anti-visibility cannot return to its starting transaction. -/
theorem vis_comp_antiVis_irrefl (ae : AbstractExecution h) :
    (ae.vis ∘ᵣ ae.antiVis) ⊓ Eq ≤ ⊥ := by
  intro s t ⟨⟨u, ⟨hVis, hAntiVis⟩⟩, hEq⟩
  unfold AbstractExecution.antiVis at hAntiVis
  rw [← hEq] at hAntiVis
  exact False.elim (hAntiVis hVis)

/-- Arbitration has no identity edges. -/
theorem ar_inf_eq_le_bot (ae : AbstractExecution h) : ae.ar ⊓ Eq ≤ ⊥ := by
  intro s t ⟨hAr, hEq⟩
  rw [hEq] at hAr
  exact ae.ar_total_order.irrefl _ hAr

/-- Excluding identity edges leaves visibility unchanged. -/
theorem vis_sdiff_eq_self (ae : AbstractExecution h) : ae.vis \ Eq = ae.vis := by
  ext s t
  constructor
  · intro ⟨hVis, _⟩
    exact hVis
  · intro hVis
    constructor
    · exact hVis
    · intro hEq
      rw [hEq] at hVis
      exact (AbstractExecution.irrefl_vis ae).irrefl _ hVis

section ReadWrite

variable [readWrite : ReadWriteBehaviour Behaviour]

/-- Arbitration restricted at both endpoints to writers of a variable is its write-dependency relation. -/
theorem writes_comp_ar_comp_writes_eq_ww
    (ae : AbstractExecution h) (x : readWrite.Var) :
    [h.Writes x]ᵣ ∘ᵣ ae.ar ∘ᵣ [h.Writes x]ᵣ = ae.ww x := by
  ext s t
  constructor
  · intro ⟨s', ⟨hWritesS, ⟨t', ⟨hArS'T', hWritesT⟩⟩⟩⟩
    unfold AbstractExecution.ww
    rw [← And.left hWritesS] at hArS'T'
    rw [And.left hWritesT] at hArS'T'
    apply And.intro hArS'T'
    constructor
    · exact hWritesS.right
    · rw [And.left hWritesT] at hWritesT
      exact hWritesT.right
  · intro ⟨hAr, ⟨hWritesS, hWritesT⟩⟩
    exists s
    apply And.intro (And.intro rfl hWritesS)
    exists t

/-- Write dependencies on a fixed variable are transitive. -/
theorem ww_comp_ww_le_ww (ae : AbstractExecution h) (x : readWrite.Var) :
    ae.ww x ∘ᵣ ae.ww x ≤ ae.ww x := by
  intro s t ⟨u, ⟨hWwSU, hWwUT⟩⟩
  have hWritesS := AbstractExecution.ww_lhs_is_writer _ _ _ _ hWwSU
  have hWritesU := AbstractExecution.ww_rhs_is_writer _ _ _ _ hWwSU
  have hWritesT := AbstractExecution.ww_rhs_is_writer _ _ _ _ hWwUT
  apply (AbstractExecution.isTrans_ww_on_writes ae x).trans
    ⟨s, hWritesS⟩ ⟨u, hWritesU⟩ ⟨t, hWritesT⟩
  · exact hWwSU
  · exact hWwUT

/-- Every nonempty path of WR and WW dependencies respects arbitration.

No update-atomicity, causality, or LWW hypothesis is required. -/
theorem wr_sup_ww_trans_le_ar (ae : AbstractExecution h) :
    let wr := ⨆ x : readWrite.Var, ae.wr x
    let ww := ⨆ x : readWrite.Var, ae.ww x
    (wr ⊔ ww)⁺ ≤ ae.ar := by
  intro wr ww
  calc
    _ = (wr ⊔ ww)⁺ := rfl
    _ ≤ ae.ar⁺ := by
      gcongr
      exact sup_le (le_trans (iSup_wr_le_vis ae) ae.vis_in_ar) (iSup_ww_le_ar ae)
    _ ≤ ae.ar := by
      exact transGen_ar_le_ar ae

/-- WR and WW dependencies alone cannot form a cycle in an abstract execution.

Consequently, every dependency cycle must contain an RW anti-dependency. -/
theorem wr_sup_ww_inf_eq_le_bot (ae : AbstractExecution h) :
    let wr := ⨆ x : readWrite.Var, ae.wr x
    let ww := ⨆ x : readWrite.Var, ae.ww x
    (wr ⊔ ww)⁺ ⊓ Eq ≤ ⊥ := by
  intro wr ww
  calc
    _ = (wr ⊔ ww)⁺ ⊓ Eq := rfl
    _ ≤ ae.ar ⊓ Eq := by
      gcongr
      exact wr_sup_ww_trans_le_ar ae
    _ ≤ ⊥ := by
      exact ar_inf_eq_le_bot ae

end ReadWrite

/-- An arbitration edge rules out visibility in the opposite direction. -/
theorem ar_le_antiVis (ae : AbstractExecution h) :
    ae.ar ≤ ae.antiVis := by
  intro s t hArST hVisTS
  have hArTS := ae.vis_in_ar t s hVisTS
  have hArTT := ae.ar_total_order.trans _ _ _ hArTS hArST
  exact ae.ar_total_order.irrefl _ hArTT

/-- Excluding identity edges leaves visibility followed by anti-visibility unchanged. -/
theorem vis_comp_antiVis_eq_sdiff_eq (ae : AbstractExecution h) :
    ae.vis ∘ᵣ ae.antiVis = (ae.vis ∘ᵣ ae.antiVis) \ Eq := by
  calc
    _ = ae.vis ∘ᵣ ae.antiVis := rfl
    _ = (ae.vis ∘ᵣ ae.antiVis) \ ⊥ := by rw [sdiff_bot]
    _ = (ae.vis ∘ᵣ ae.antiVis) \ ((ae.vis ∘ᵣ ae.antiVis) ⊓ Eq) := by
      congr
      apply le_antisymm
      · exact bot_le
      · exact vis_comp_antiVis_irrefl ae
    _ = (ae.vis ∘ᵣ ae.antiVis) \ Eq := by
      rw [sdiff_inf_self_left]

/-- Identity exclusion in anti-visibility survives prepending reflexive visibility. -/
theorem reflGen_vis_comp_antiVis_sdiff_eq_le_sdiff_eq (ae : AbstractExecution h) :
    Relation.ReflGen ae.vis ∘ᵣ (ae.antiVis \ Eq) ≤
      (Relation.ReflGen ae.vis ∘ᵣ ae.antiVis) \ Eq := by
  calc
    _ = Relation.ReflGen ae.vis ∘ᵣ (ae.antiVis \ Eq) := rfl
    _ = (ae.antiVis \ Eq) ⊔ (ae.vis ∘ᵣ (ae.antiVis \ Eq)) := by
      rw [reflGen_comp_eq_sup]
    _ ≤ (ae.antiVis \ Eq) ⊔ (ae.vis ∘ᵣ ae.antiVis) := by
      gcongr
      exact sdiff_le
    _ = (ae.antiVis \ Eq) ⊔ ((ae.vis ∘ᵣ ae.antiVis) \ Eq) := by
      congr
      exact vis_comp_antiVis_eq_sdiff_eq ae
    _ = (ae.antiVis ⊔ (ae.vis ∘ᵣ ae.antiVis)) \ Eq := by
      rw [sup_sdiff]
    _ = (Relation.ReflGen ae.vis ∘ᵣ ae.antiVis) \ Eq := by
      rw [reflGen_comp_eq_sup]

/-- Excluding identity edges leaves anti-visibility followed by visibility unchanged. -/
theorem antiVis_comp_vis_eq_sdiff_eq (ae : AbstractExecution h) :
    ae.antiVis ∘ᵣ ae.vis = (ae.antiVis ∘ᵣ ae.vis) \ Eq := by
  calc
    _ = ae.antiVis ∘ᵣ ae.vis := rfl
    _ = (ae.antiVis ∘ᵣ ae.vis) \ ⊥ := by rw [sdiff_bot]
    _ = (ae.antiVis ∘ᵣ ae.vis) \ ((ae.antiVis ∘ᵣ ae.vis) ⊓ Eq) := by
      congr
      apply le_antisymm
      · exact bot_le
      · exact antiVis_comp_vis_irrefl ae
    _ = (ae.antiVis ∘ᵣ ae.vis) \ Eq := by
      rw [sdiff_inf_self_left]

/-- Identity exclusion in anti-visibility survives appending reflexive visibility. -/
theorem antiVis_sdiff_eq_comp_reflGen_vis_le_sdiff_eq (ae : AbstractExecution h) :
    (ae.antiVis \ Eq) ∘ᵣ Relation.ReflGen ae.vis ≤
      (ae.antiVis ∘ᵣ Relation.ReflGen ae.vis) \ Eq := by
  calc
    _ = (ae.antiVis \ Eq) ∘ᵣ Relation.ReflGen ae.vis := rfl
    _ = (ae.antiVis \ Eq) ⊔ ((ae.antiVis \ Eq) ∘ᵣ ae.vis) := by
      rw [comp_reflGen_eq_sup]
    _ ≤ (ae.antiVis \ Eq) ⊔ (ae.antiVis ∘ᵣ ae.vis) := by
      gcongr
      exact sdiff_le
    _ = (ae.antiVis \ Eq) ⊔ ((ae.antiVis ∘ᵣ ae.vis) \ Eq) := by
      congr
      exact antiVis_comp_vis_eq_sdiff_eq ae
    _ = (ae.antiVis ⊔ (ae.antiVis ∘ᵣ ae.vis)) \ Eq := by
      rw [sup_sdiff]
    _ = (ae.antiVis ∘ᵣ Relation.ReflGen ae.vis) \ Eq := by
      rw [comp_reflGen_eq_sup]

end AbstractExecution
end AlgebraicLaws
