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
variable.

An abstract execution satisfying last write wins for every reader and variable
therefore determines a well-formed dependency graph over the same history.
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

/-- Relates a reader of `x` to its last visible writer, with the writer as the
left endpoint. Matching read and write values follow from last write wins. -/
@[expose]
def wr (x : readWrite.Var) : Rel h.transactions h.transactions :=
  fun writer reader =>
    (∃ v : readWrite.Val, reader ∋[h] .read x v) ∧
    ae.IsLastPredecessorWith (target := reader) (maxPredecessor := writer)
      (fun writer => ae.IsVisibleWriter (reader := reader) (writer := writer) x)

/-- Extracted write-read edges are irreflexive, independently of last write wins. -/
theorem wr_is_irreflexive : ∀ x : readWrite.Var, Std.Irrefl (ae.wr x) := by
  intro x
  constructor
  intro t ⟨_, ⟨⟨_, hVis⟩, _⟩⟩
  simp only at hVis
  have ⟨hVisTT, _⟩ := hVis
  exact (vis_is_irreflexive ae).irrefl _ hVisTT

/-- Under last write wins, each write-read edge has distinct endpoints and matching values. -/
theorem wr_well_formed
    (lww : ∀ (reader : h.transactions) (x : readWrite.Var), ae.LastWriterWins reader x) :
    WrWellFormed h ae.wr := by
  intro reader writer x ⟨⟨v, hReadsV⟩, hLastPredecessor⟩
  constructor
  · have hWriterArReader : ae.ar writer reader := by
      obtain ⟨hCandidate, _⟩ := hLastPredecessor
      obtain ⟨hAr, _⟩ := hCandidate
      exact hAr
    intro hReaderEqWriter
    rw [hReaderEqWriter] at hWriterArReader
    exact ae.ar_total_order.toIrrefl.irrefl writer hWriterArReader
  · exists v
    constructor
    · exact hReadsV
    · have hLastWriter := lww reader x v hReadsV
      obtain ⟨_, hLastWriteMatchesRead⟩ := hLastWriter
      unfold LastVisibleWriterMatchesRead at hLastWriteMatchesRead
      exact hLastWriteMatchesRead hReadsV writer hLastPredecessor

/-- Under last write wins, every recorded read has a write-read source. -/
theorem wr_read_has_source :
    (∀ (reader : h.transactions) (x : readWrite.Var), ae.LastWriterWins reader x) →
    ReadHasSource h ae.wr := by
  intro hLastWriteWins reader x v hReadsV
  unfold wr
  unfold LastWriterWins at hLastWriteWins
  have ⟨⟨writer, hVisibleWriter⟩, _⟩ := hLastWriteWins reader x v hReadsV
  have ⟨maxWriter, hMaxWriter⟩ :=
    visible_writer_to_max_visible_writer ae reader writer x hVisibleWriter
  exists maxWriter
  constructor
  · exists v
  · exact hMaxWriter

/-- Each read has at most one source, by uniqueness of the last visible writer. -/
theorem wr_single_writer_per_read :
    SingleWriterPerRead h ae.wr := by
  unfold SingleWriterPerRead
  intro reader writer writer' x v _ hReadsFromWriter hReadsFromWriter'
  have ⟨_, hLastWriter⟩ := hReadsFromWriter
  have ⟨_, hLastWriter'⟩ := hReadsFromWriter'
  exact
    last_predecessor_with_is_unique
      ae reader writer writer' _ hLastWriter hLastWriter'

/-! ## Write-write dependencies -/

/-- Arbitration restricted to edges whose endpoints both write `x`. -/
@[expose]
def ww (x : readWrite.Var) : Rel h.transactions h.transactions :=
  fun lhs rhs ↦
    ae.ar lhs rhs ∧ (∃ v : readWrite.Val, lhs ∋[h] .write x v) ∧ (∃ v : readWrite.Val, rhs ∋[h] .write x v)

/-- The write order is trichotomous on the writers of a fixed variable. -/
theorem ww_is_trichotomous (x : readWrite.Var) :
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

/-- The write order is irreflexive on the writers of a fixed variable. -/
theorem ww_is_irreflexive_over_writes (x : readWrite.Var) :
    Std.Irrefl (α := {writer | ∃ v, writer ∋[h] .write x v}) (fun s t ↦ ae.ww x s t) := by
  constructor
  intro s ⟨hArSS, _⟩
  exact ae.ar_total_order.toIrrefl.irrefl s hArSS

/-- Extracted write-write edges are irreflexive on all participating transactions. -/
theorem ww_is_irreflexive (x : readWrite.Var) : Std.Irrefl (ae.ww x) := by
  constructor
  intro t ⟨hAr, _⟩
  exact (ae.ar_total_order.toIrrefl.irrefl _ hAr)

/-- The write order is transitive on the writers of a fixed variable. -/
theorem ww_is_transitive (x : readWrite.Var) :
    IsTrans {writer | ∃ v, writer ∋[h] .write x v} fun s t ↦ ae.ww x s t := by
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
theorem ww_is_strict_order (x : readWrite.Var) :
    IsStrictOrder {writer | ∃ v, writer ∋[h] .write x v} (fun s t ↦ ae.ww x s t) := by
  exact IsStrictOrder.mk
    (toIrrefl := ww_is_irreflexive_over_writes ae x)
    (toIsTrans := ww_is_transitive ae x)

/-- The write order strictly and totally orders the writers of each variable. -/
theorem ww_strict_total_order :
    WwStrictTotalOrderPerVariable h ae.ww := by
  intro x
  exact IsStrictTotalOrder.mk
    (toTrichotomous := ww_is_trichotomous ae x)
    (toIsStrictOrder := ww_is_strict_order ae x)

/-- The left endpoint of a write-write dependency writes the variable. -/
theorem ww_lhs_is_writer : WwLhsIsWriter h ae.ww := by
  intro lhs rhs x hLhsArRhs
  obtain ⟨_, ⟨hLhsWriter, _⟩⟩ := hLhsArRhs
  exact hLhsWriter

/-- The right endpoint of a write-write dependency writes the variable. -/
theorem ww_rhs_is_writer : WwRhsIsWriter h ae.ww := by
  intro lhs rhs x hLhsArRhs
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
@[expose]
def extract (lww : ∀ (reader : h.transactions) (x : readWrite.Var), LastWriterWins ae reader x) :
    DependencyGraph h where
  wr := ae.wr
  ww := ae.ww
  wr_well_formed := wr_well_formed ae lww
  read_has_source := wr_read_has_source ae lww
  wr_single_writer_per_read := wr_single_writer_per_read ae
  ww_strict_order := ww_strict_total_order ae
  ww_writes_lhs := ww_lhs_is_writer ae
  ww_writes_rhs := ww_rhs_is_writer ae

/-- Read-write anti-dependencies agree with those of the extracted dependency graph. -/
theorem rw_eq_extract_rw
    (lww : ∀ (reader : h.transactions) (x : readWrite.Var), LastWriterWins ae reader x)
    (x : readWrite.Var) :
    ae.rw x = (ae.extract lww).rw x := by
  rfl

end AbstractExecution

end AlgebraicLaws
