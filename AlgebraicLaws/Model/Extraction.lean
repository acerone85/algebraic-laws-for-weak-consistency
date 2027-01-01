/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.AbstractExecutions
public import AlgebraicLaws.Model.DependencyGraphs

set_option linter.style.header false

/-!
# Extracting dependency graphs

Write-read dependencies select the last visible writer of each variable read by a
transaction. Write-write dependencies restrict arbitration to writers of the same
variable. Read-write anti-dependencies connect readers to writers that follow their
read source in that variable's write order, excluding self-edges.

These dependency relations are defined without assuming causality or last write wins
(LWW). LWW for every reader and variable supplies read-source existence and agreement
between read and written values, allowing `AbstractExecution.extract` to construct a
well-formed dependency graph over the same history. Causality is not required.
Projection lemmas identify the extracted graph's relations with the execution relations.
-/

public section

namespace AlgebraicLaws

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable (h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour))

variable [readWrite : ReadWriteBehaviour Behaviour]
namespace AbstractExecution

variable {h}
variable (ae : AbstractExecution h)

/-! ## Write-read dependencies -/

/-- Relates the last visible writer of `x` to its reader, with the writer as the
left endpoint and the reader as the right endpoint. Matching read and write values
follow from last write wins. -/
@[expose]
def wr (x : readWrite.Var) : Rel h.transactions h.transactions :=
  fun writer reader =>
    h.Reads x reader ∧
    ae.IsLastPredecessorWith (target := reader) (maxPredecessor := writer)
      (fun writer => ae.IsVisibleWriter (reader := reader) (writer := writer) x)

/-- The source of a write-read dependency is a writer visible to its reader. -/
theorem isVisibleWriter_of_wr (x : readWrite.Var) {writer reader : h.transactions}
    (hWr : ae.wr x writer reader) : ae.IsVisibleWriter reader writer x := by
  exact hWr.2.1.2

/-- Extracted write-read edges are irreflexive, independently of last write wins. -/
theorem irrefl_wr (x : readWrite.Var) : Std.Irrefl (ae.wr x) := by
  constructor
  intro t hWr
  have hVisTT := (isVisibleWriter_of_wr ae x hWr).1
  exact (irrefl_vis ae).irrefl _ hVisTT

/-- Under last write wins, each write-read edge has distinct endpoints and matching values. -/
theorem wr_well_formed (hLww : ae.IsLWW) :
    WrWellFormed h ae.wr := by
  intro x writer reader ⟨⟨v, hReadsV⟩, hLastPredecessor⟩
  constructor
  · intro hReaderEqWriter
    subst reader
    exact (irrefl_wr ae x).irrefl writer ⟨⟨v, hReadsV⟩, hLastPredecessor⟩
  · exists v
    constructor
    · exact hReadsV
    · have hLastWriter := hLww reader x v hReadsV
      obtain ⟨_, hLastWriteMatchesRead⟩ := hLastWriter
      unfold LastVisibleWriterMatchesRead at hLastWriteMatchesRead
      exact hLastWriteMatchesRead hReadsV writer hLastPredecessor

/-- Under last write wins, every recorded read has a write-read source. -/
theorem wr_read_has_source (hLww : ae.IsLWW) :
    ReadHasSource h ae.wr := by
  intro x reader v hReadsV
  unfold wr
  have ⟨⟨writer, hVisibleWriter⟩, _⟩ := hLww reader x v hReadsV
  have ⟨maxWriter, hMaxWriter⟩ :=
    IsVisibleWriter.exists_isLastPredecessorWith ae x hVisibleWriter
  exists maxWriter
  constructor
  · exists v
  · exact hMaxWriter

/-- Each read has at most one source, by uniqueness of the last visible writer. -/
theorem wr_single_writer_per_read :
    SingleWriterPerRead h ae.wr := by
  unfold SingleWriterPerRead
  intro x writer reader writer' v _ hReadsFromWriter hReadsFromWriter'
  have ⟨_, hLastWriter⟩ := hReadsFromWriter
  have ⟨_, hLastWriter'⟩ := hReadsFromWriter'
  exact
    IsLastPredecessorWith.unique ae hLastWriter hLastWriter'

/-! ## Write-write dependencies -/

/-- Arbitration restricted to edges whose endpoints both write `x`. -/
@[expose]
def ww (x : readWrite.Var) : Rel h.transactions h.transactions :=
  fun lhs rhs ↦
    ae.ar lhs rhs ∧ h.Writes x lhs ∧ h.Writes x rhs

/-- The write order is trichotomous on the writers of a fixed variable. -/
theorem trichotomous_ww_on_writes (x : readWrite.Var) :
    Std.Trichotomous (fun s t : {writer : h.transactions | h.Writes x writer} ↦ ae.ww x s t) := by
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

/-- Extracted write-write edges are irreflexive on all participating transactions. -/
theorem irrefl_ww (x : readWrite.Var) : Std.Irrefl (ae.ww x) := by
  constructor
  intro t ⟨hAr, _⟩
  exact (ae.ar_total_order.toIrrefl.irrefl _ hAr)

/-- The write order is irreflexive on the writers of a fixed variable. -/
theorem irrefl_ww_on_writes (x : readWrite.Var) :
    Std.Irrefl (α := {writer : h.transactions | h.Writes x writer}) (fun s t ↦ ae.ww x s t) := by
  constructor
  intro s hWwSS
  exact (irrefl_ww ae x).irrefl s hWwSS

/-- The write order is transitive on the writers of a fixed variable. -/
theorem isTrans_ww_on_writes (x : readWrite.Var) :
    IsTrans {writer : h.transactions | h.Writes x writer} fun s t ↦ ae.ww x s t := by
  constructor
  intro s t u hWwST hWwTU
  constructor
  · have ⟨hArST, _⟩ := hWwST
    have ⟨hArTU, _⟩ := hWwTU
    apply ae.ar_total_order.toIsTrans.trans s t u hArST hArTU
  · have ⟨_, ⟨hSWriter, _⟩⟩ := hWwST
    have ⟨_, ⟨_, hUWriter⟩⟩ := hWwTU
    exact ⟨hSWriter, hUWriter⟩

/-- The write order is a strict order on the writers of a fixed variable. -/
theorem isStrictOrder_ww_on_writes (x : readWrite.Var) :
    IsStrictOrder {writer : h.transactions | h.Writes x writer} (fun s t ↦ ae.ww x s t) := by
  exact IsStrictOrder.mk
    (toIrrefl := irrefl_ww_on_writes ae x)
    (toIsTrans := isTrans_ww_on_writes ae x)

/-- The write order strictly and totally orders the writers of each variable. -/
theorem ww_strict_total_order :
    WwStrictTotalOrderPerVariable h ae.ww := by
  intro x
  exact IsStrictTotalOrder.mk
    (toTrichotomous := trichotomous_ww_on_writes ae x)
    (toIsStrictOrder := isStrictOrder_ww_on_writes ae x)

/-- The left endpoint of a write-write dependency writes the variable. -/
theorem ww_lhs_is_writer : WwLhsIsWriter h ae.ww := by
  intro x lhs rhs hLhsArRhs
  obtain ⟨_, ⟨hLhsWriter, _⟩⟩ := hLhsArRhs
  exact hLhsWriter

/-- The right endpoint of a write-write dependency writes the variable. -/
theorem ww_rhs_is_writer : WwRhsIsWriter h ae.ww := by
  intro x lhs rhs hLhsArRhs
  obtain ⟨_, ⟨_, hRhsWriter⟩⟩ := hLhsArRhs
  exact hRhsWriter

/-! ## Read-write anti-dependencies -/

/-- A reader is anti-dependent on a distinct writer when that writer follows
its read source in the write order for the variable. -/
@[expose]
def rw (x : readWrite.Var) : Rel h.transactions h.transactions :=
  fun reader writer => reader ≠ writer ∧
    ∃ readsFrom : h.transactions, ae.wr x readsFrom reader ∧
      ae.ww x readsFrom writer

/-! ## Graph extraction -/

/-- Extracts a dependency graph over the same history from an abstract execution
satisfying last write wins for every reader and variable. -/
def extract (hLww : ae.IsLWW) :
    DependencyGraph h where
  wr := ae.wr
  ww := ae.ww
  wr_well_formed := wr_well_formed ae hLww
  read_has_source := wr_read_has_source ae hLww
  wr_single_writer_per_read := wr_single_writer_per_read ae
  ww_strict_order := ww_strict_total_order ae
  ww_writes_lhs := ww_lhs_is_writer ae
  ww_writes_rhs := ww_rhs_is_writer ae

/-- Extraction preserves the execution's read-from relations. -/
@[simp]
theorem extract_wr (hLww : ae.IsLWW) :
    (ae.extract hLww).wr = ae.wr := by
  rfl

/-- Extraction preserves the execution's write-write relations. -/
@[simp]
theorem extract_ww (hLww : ae.IsLWW) :
    (ae.extract hLww).ww = ae.ww := by
  rfl

/-- Read-write anti-dependencies agree with those of the extracted dependency graph. -/
theorem rw_eq_extract_rw (x : readWrite.Var) (hLww : ae.IsLWW) :
    ae.rw x = (ae.extract hLww).rw x := by
  rfl

end AbstractExecution

namespace DependencyGraph

variable {h}

/-- Agreement with a dependency graph's write-read relation suffices for last write wins.
The graph supplies a matching source for each read, and execution WR makes it the
last visible writer. -/
theorem isLWW_of_wr_eq (ae : AbstractExecution h) (g : DependencyGraph h)
    (hEqWr : ae.wr = g.wr) : ae.IsLWW := by
  intro reader x v hRead
  obtain ⟨writer, hWr⟩ := g.read_has_source x reader v hRead
  have hWrite := g.write_of_wr_of_read hWr hRead
  rw [← hEqWr] at hWr
  constructor
  · exact ⟨writer, ae.isVisibleWriter_of_wr x hWr⟩
  · intro _ maxWriter hMax
    have hEq := AbstractExecution.IsLastPredecessorWith.unique ae hMax hWr.2
    rw [hEq]
    exact hWrite

end DependencyGraph

end AlgebraicLaws
