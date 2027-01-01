/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.Histories
public import Mathlib.Order.RelClasses

set_option linter.style.header false

/-!
# Dependency graphs

Write-read dependencies identify the source of each read. Write-write dependencies
strictly order the writers of each variable. Read-write anti-dependencies are derived
from these relations by connecting a reader to writers that supersede its source.
-/

public section

namespace AlgebraicLaws

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable (h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour))

variable [readWrite : ReadWriteBehaviour Behaviour]
/-- Every write-read edge connects distinct transactions and matches their read and write values. -/
@[expose]
def WrWellFormed (wr : readWrite.Var → Rel h.transactions h.transactions) : Prop :=
  ∀ (x : readWrite.Var) (writer reader : h.transactions),
    wr x writer reader →
      reader ≠ writer ∧ ∃ v, reader ∋[h] .read x v ∧ writer ∋[h] .write x v

/-- Every recorded read has a source in the write-read relation. -/
@[expose]
def ReadHasSource (wr : readWrite.Var → Rel h.transactions h.transactions) : Prop :=
    ∀ (x : readWrite.Var) (reader : h.transactions) (v : readWrite.Val),
      reader ∋[h] .read x v → ∃ writer : h.transactions, wr x writer reader

/-- Each recorded read has at most one source writer for its variable. -/
@[expose]
def SingleWriterPerRead (wr : readWrite.Var → Rel h.transactions h.transactions) : Prop :=
  ∀ (x : readWrite.Var) (writer reader writer' : h.transactions) (v : readWrite.Val),
    reader ∋[h] .read x v → wr x writer reader → wr x writer' reader → writer = writer'

/-- Write-write edges strictly and totally order the writers of each variable. -/
@[expose]
def WwStrictTotalOrderPerVariable (ww : readWrite.Var → Rel h.transactions h.transactions) :=
  ∀ x : readWrite.Var, IsStrictTotalOrder
      {writer : h.transactions | h.Writes x writer}
      (fun s t => ww x s t)

/-- The source of each write-write edge writes the variable. -/
@[expose]
def WwLhsIsWriter (ww : readWrite.Var → Rel h.transactions h.transactions) :=
  ∀ (x : readWrite.Var) (lhs rhs : h.transactions),
      ww x lhs rhs → h.Writes x lhs

/-- The target of each write-write edge writes the variable. -/
@[expose]
def WwRhsIsWriter (ww : readWrite.Var → Rel h.transactions h.transactions) :=
  ∀ (x : readWrite.Var) (lhs rhs : h.transactions),
      ww x lhs rhs → h.Writes x rhs

/-- Dependencies over a history, with a unique matching source for every read and
a strict total write order for each variable. -/
@[ext]
structure DependencyGraph where
  /-- Relates a source writer to a transaction that reads its value. -/
  wr : readWrite.Var → Rel h.transactions h.transactions
  /-- Orders the transactions writing each variable from earlier to later. -/
  ww : readWrite.Var → Rel h.transactions h.transactions

  /-- A read source is distinct from its reader and writes the value read. -/
  wr_well_formed : WrWellFormed h wr

  /-- Every recorded read has a source writer. -/
  read_has_source : ReadHasSource h wr

  /-- Each reader has at most one source for a given variable. -/
  wr_single_writer_per_read : SingleWriterPerRead h wr

  /-- Write-write dependencies form a strict total order on the writers of each variable. -/
  ww_strict_order : WwStrictTotalOrderPerVariable h ww

  /-- The left endpoint of a write-write dependency writes the variable. -/
  ww_writes_lhs : WwLhsIsWriter h ww

  /-- The right endpoint of a write-write dependency writes the variable. -/
  ww_writes_rhs : WwRhsIsWriter h ww

namespace DependencyGraph

variable {h}
variable (g : DependencyGraph (h := h))

/-- A reader is anti-dependent on a distinct writer when that writer comes after
its read source in the write order for the variable. -/
@[expose]
def rw (x : readWrite.Var) : Rel h.transactions h.transactions :=
  fun reader writer : h.transactions =>
    reader ≠ writer ∧
    ∃ readsFromWriter : h.transactions, g.wr x readsFromWriter reader ∧
      g.ww x readsFromWriter writer

/-! ## Basic properties of dependencies -/

/-- A write-read dependency cannot connect a transaction to itself. -/
theorem irrefl_wr (x : readWrite.Var) : Std.Irrefl (g.wr x) := by
  constructor
  intro t hWr
  obtain ⟨hNotEqual, _⟩ := g.wr_well_formed x t t hWr
  exact hNotEqual rfl

/-- The write order is irreflexive on all participating transactions. -/
theorem irrefl_ww (x : readWrite.Var) : Std.Irrefl (g.ww x) := by
  constructor
  intro t hWW
  have hTWrites : h.Writes x t := g.ww_writes_lhs x t t hWW
  have hIrrefl := (g.ww_strict_order x).toIrrefl.irrefl
  let t' : {writer : h.transactions | h.Writes x writer} := by
    refine ⟨t, ?_⟩
    exact hTWrites
  exact (hIrrefl t') hWW

/-- The write order is transitive on all participating transactions. -/
theorem isTrans_ww (x : readWrite.Var) : IsTrans h.transactions (g.ww x) := by
  constructor
  intro s t u hWWST hWWTU
  have hWritesS : h.Writes x s := g.ww_writes_lhs x s _ hWWST
  have hWritesT : h.Writes x t := g.ww_writes_rhs x _ t hWWST
  have hWritesU : h.Writes x u := g.ww_writes_rhs x _ u hWWTU
  have hTrans := (g.ww_strict_order x).toIsTrans.trans
  let s' : {writer : h.transactions | h.Writes x writer} := by
    exists s
  let t' : {writer : h.transactions | h.Writes x writer} := by
    exists t
  let u' : {writer : h.transactions | h.Writes x writer} := by
    exists u
  exact hTrans s' t' u' hWWST hWWTU

/-- An anti-dependency cannot connect a transaction to itself. -/
theorem irrefl_rw (x : readWrite.Var) : Std.Irrefl (g.rw x) := by
  unfold rw
  constructor
  intro t ⟨hNeT, _⟩
  exact hNeT rfl

/-- An anti-dependency connects a reader of `x` to a writer of `x`. -/
theorem rw_connects_reader_to_writer (x : readWrite.Var) {reader writer : h.transactions}
    (hRw : g.rw x reader writer) :
    h.Reads x reader ∧
    h.Writes x writer := by
  obtain ⟨_, readsFromWriter, hWR, hWW⟩ := hRw
  constructor
  · obtain ⟨_, v, hRead, _⟩ := g.wr_well_formed x readsFromWriter reader hWR
    exact ⟨v, hRead⟩
  · exact g.ww_writes_rhs x _ _ hWW

theorem write_of_wr_of_read {x : readWrite.Var}
    {writer reader : h.transactions} {v : readWrite.Val}
    (hWr : g.wr x writer reader)
    (hRead : reader∋[h] .read x v) :
    writer ∋[h] .write x v := by
  obtain ⟨_, w, hReaderReadsW, hWriterWritesW⟩ := g.wr_well_formed x writer reader hWr
  have hVEqW := History.read_unique hRead hReaderReadsW
  rw [hVEqW]
  exact hWriterWritesW

theorem read_of_wr_of_write {x : readWrite.Var}
    {writer reader : h.transactions} {v : readWrite.Val}
    (hWr : g.wr x writer reader)
    (hWrite : writer∋[h] .write x v) :
    reader ∋[h] .read x v := by
  obtain ⟨_, w, hReaderReadsW, hWriterWritesW⟩ := g.wr_well_formed x writer reader hWr
  have hVEqW := History.write_unique hWrite hWriterWritesW
  rw [hVEqW]
  exact hReaderReadsW

end DependencyGraph

end AlgebraicLaws
