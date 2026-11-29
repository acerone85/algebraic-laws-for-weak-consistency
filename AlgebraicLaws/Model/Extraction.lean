/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.Histories
public import AlgebraicLaws.Model.AbstractExecutions
public import AlgebraicLaws.Model.DependencyGraphs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.RelClasses

set_option linter.style.header false

public section

namespace AlgebraicLaws

universe u v w s

variable {Tx : Type w} {Var : Type u} {Val : Type v} {Session : Type s}

variable (h : History (Tx := Tx) (Session := Session) (Var := Var) (Val := Val))

namespace AbstractExecution

variable {h}
variable (ae : AbstractExecution h)

@[expose]
def wr (x : Var) : Rel h.transactions h.transactions :=
  fun writer reader =>
    (∃ v : Val, reader ∋[h] .read x v) ∧
    ae.IsLastPredecessorWith h (target := reader) (maxPredecessor := writer)
      (fun writer => ae.IsVisibleWriter _ (reader := reader) (writer := writer) x)

theorem wr_well_formed (x : Var) :
  (∀ (reader: h.transactions), ae.LastWriterWins h reader x) →
    ∀ reader writer: h.transactions, WrWellFormed h ae.wr reader writer x := by
  intro hLastWriteWins reader writer ⟨⟨v, hReadsV⟩, hLastPredecessor⟩
  constructor
  · have hWriterArReader : ae.ar writer reader := by
      obtain ⟨ hCandidate, hPredecessor⟩ := hLastPredecessor
      obtain ⟨ hAr, _ ⟩ := hCandidate
      exact hAr
    intro hReaderEqWriter
    rw[hReaderEqWriter] at hWriterArReader
    exact ae.ar_total_order.toIrrefl.irrefl writer hWriterArReader
  · exists v
    constructor
    · exact hReadsV
    · have hLastWriter := hLastWriteWins reader v hReadsV
      obtain ⟨_, hLastWriteMatchesRead⟩ := hLastWriter
      unfold LastVisibleWriterMatchesRead at hLastWriteMatchesRead
      exact hLastWriteMatchesRead hReadsV writer hLastPredecessor

theorem wr_read_has_source :
  (∀ (reader: h.transactions) (x: Var), ae.LastWriterWins h reader x) →
    ReadHasSource h ae.wr := by
  intro hLastWriteWins reader x v hReadsV
  unfold wr
  unfold LastWriterWins at hLastWriteWins
  have ⟨⟨writer, hVisibleWriter⟩, _⟩ := hLastWriteWins reader x v hReadsV
  have ⟨maxWriter, hMaxWriter⟩  :=
    visible_writer_to_max_visible_writer h ae reader writer x hVisibleWriter
  exists maxWriter
  constructor
  · exists v
  · exact hMaxWriter

theorem wr_single_writer_per_read :
  SingleWriterPerRead h ae.wr := by
  unfold SingleWriterPerRead
  intro reader writer writer' x v hReadsV hReadsFromWriter hReadsFromWriter'
  have ⟨_, hLastWriter⟩ := hReadsFromWriter
  have ⟨_, hLastWriter'⟩ := hReadsFromWriter'
  exact
    last_predecessor_with_is_unique
      h ae reader writer writer' _ hLastWriter hLastWriter'

@[expose]
def ww (x : Var) : Rel h.transactions h.transactions :=
  fun lhs rhs ↦
    ae.ar lhs rhs ∧ (∃ v: Val, lhs ∋[h] .write x v) ∧ (∃v: Val, rhs ∋[h] .write x v)

theorem ww_is_trichotomous (x : Var) :
  Std.Trichotomous (fun s t : {writer | ∃ v, writer ∋[h] .write x v} ↦ ae.ww x s t) := by
  constructor
  intro s t hNotWwST hNotWwTS
  apply Subtype.ext
  apply ae.ar_total_order.toTrichotomous.trichotomous
  · intro hArST
    apply hNotWwST
    constructor
    · exact hArST
    · exact ⟨s.property, t.property⟩
  · intro hArTS
    apply hNotWwTS
    constructor
    · exact hArTS
    · exact ⟨t.property, s.property⟩

theorem ww_is_irreflexive (x : Var) :
  Std.Irrefl (α := { writer | ∃ v, writer ∋[h] .write x v}) (fun s t ↦ ae.ww x s t) := by
    constructor
    intro s ⟨ hArSS, _ ⟩
    exact ae.ar_total_order.toIrrefl.irrefl s hArSS

theorem ww_is_transitive (x : Var) :
  IsTrans { writer | ∃ v, writer ∋[h] .write x v} fun s t ↦ ae.ww x s t := by
    constructor
    intro s t u hWwST hWwTU
    constructor
    · have ⟨hArST, _⟩ := hWwST
      have ⟨hArTU, _⟩ := hWwTU
      apply ae.ar_total_order.toIsTrans.trans s t u hArST hArTU
    · have ⟨_, ⟨hSWriter, _⟩⟩ := hWwST
      have ⟨_, ⟨_, hUWriter⟩⟩ := hWwTU
      exact ⟨hSWriter, hUWriter⟩


theorem ww_is_strict_order (x : Var) :
  IsStrictOrder { writer | ∃ v, writer ∋[h] .write x v} (fun s t  ↦ ae.ww x s t) := by
    refine IsStrictOrder.mk
      (toIrrefl := ww_is_irreflexive ae x)
      (toIsTrans := ww_is_transitive ae x)


theorem ww_strict_total_order :
  WwStrictTotalOrderPerVariable h ae.ww := by
  intro x
  refine IsStrictTotalOrder.mk
    (toTrichotomous := ww_is_trichotomous ae x )
    (toIsStrictOrder := ww_is_strict_order ae x)

theorem ww_lhs_is_writer : WwLhsIsWriter h ae.ww := by
  intro lhs rhs x hLhsArRhs
  obtain ⟨_, ⟨hLhsWriter, _⟩⟩ := hLhsArRhs
  exact hLhsWriter

theorem ww_rhs_is_writer : WwRhsIsWriter h ae.ww := by
  intro lhs rhs x hLhsArRhs
  obtain ⟨_, ⟨_, hRhsWriter⟩⟩ := hLhsArRhs
  exact hRhsWriter

def extract (lww : ∀ (t : h.transactions) (x : Var), LastWriterWins h ae t x) : DependencyGraph h :=
  {
        wr := ae.wr
        ww := ae.ww
        wr_well_formed :=
          fun reader writer x => wr_well_formed ae x (fun t => lww t x) reader writer
        wr_single_writer_per_read := wr_single_writer_per_read ae
        read_has_source := wr_read_has_source ae lww
        ww_strict_order := ww_strict_total_order ae
        ww_writes_lhs := ww_lhs_is_writer ae
        ww_writes_rhs := ww_rhs_is_writer ae
  }

end AbstractExecution

end AlgebraicLaws
