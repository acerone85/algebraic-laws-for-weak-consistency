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
  ∀ (reader writer : h.transactions) (x : readWrite.Var),
    wr x writer reader →
      reader ≠ writer ∧ ∃ v, reader ∋[h] .read x v ∧ writer ∋[h] .write x v

/-- Every recorded read has a source in the write-read relation. -/
@[expose]
def ReadHasSource (wr : readWrite.Var → Rel h.transactions h.transactions) : Prop :=
    ∀ (reader : h.transactions) (x : readWrite.Var) (v : readWrite.Val),
      reader ∋[h] .read x v → ∃ writer : h.transactions, wr x writer reader

/-- Each recorded read has at most one source writer for its variable. -/
@[expose]
def SingleWriterPerRead (wr : readWrite.Var → Rel h.transactions h.transactions) : Prop :=
  ∀ (reader writer writer' : h.transactions) (x : readWrite.Var) (v : readWrite.Val),
    reader ∋[h] .read x v → wr x writer reader → wr x writer' reader → writer = writer'

/-- Write-write edges strictly and totally order the writers of each variable. -/
@[expose]
def WwStrictTotalOrderPerVariable (ww : readWrite.Var → Rel h.transactions h.transactions) :=
  ∀ x : readWrite.Var, IsStrictTotalOrder
      {writer : h.transactions | ∃ v : readWrite.Val, writer ∋[h] .write x v}
      (fun s t => ww x s t)

/-- The source of each write-write edge writes the variable. -/
@[expose]
def WwLhsIsWriter (ww : readWrite.Var → Rel h.transactions h.transactions) :=
  ∀ (lhs rhs : h.transactions) (x : readWrite.Var),
      ww x lhs rhs → ∃ v : readWrite.Val, lhs ∋[h] .write x v

/-- The target of each write-write edge writes the variable. -/
@[expose]
def WwRhsIsWriter (ww : readWrite.Var → Rel h.transactions h.transactions) :=
  ∀ (lhs rhs : h.transactions) (x : readWrite.Var),
      ww x lhs rhs → ∃ v : readWrite.Val, rhs ∋[h] .write x v

/-- Dependencies over a history, with a unique matching source for every read and
a strict total write order for each variable. -/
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
theorem wr_is_irreflexive (x : readWrite.Var) : Std.Irrefl (g.wr x) := by
  constructor
  intro t hWr
  obtain ⟨hNotEqual, _⟩ := g.wr_well_formed t t x hWr
  exact hNotEqual rfl

/-- The write order is irreflexive on all participating transactions. -/
theorem ww_is_irreflexive (x : readWrite.Var) : Std.Irrefl (g.ww x) := by
  constructor
  intro t hWW
  have hTWrites : ∃ v, t ∋[h] .write x v :=
    g.ww_writes_lhs t t x hWW
  obtain ⟨v, hTWritesV⟩ := hTWrites
  have hIrrefl := (g.ww_strict_order x).toIrrefl.irrefl
  let t' : {writer | ∃ v, writer ∋[h] .write x v} := by
    exists t
    exists v
  exact (hIrrefl t') hWW

/-- The write order is transitive on all participating transactions. -/
theorem ww_is_transitive (x : readWrite.Var) : IsTrans h.transactions (g.ww x) := by
  constructor
  intro s t u hWWST hWWTU
  have hWritesS : ∃ v : readWrite.Val, s ∋[h] .write x v := g.ww_writes_lhs s _ x hWWST
  have hWritesT : ∃ v : readWrite.Val, t ∋[h] .write x v := g.ww_writes_rhs _ t x hWWST
  have hWritesU : ∃ v : readWrite.Val, u ∋[h] .write x v := g.ww_writes_rhs _ u x hWWTU
  have hTrans := (g.ww_strict_order x).toIsTrans.trans
  let s' : {writer | ∃ v, writer ∋[h] .write x v} := by
    exists s
  let t' : {writer | ∃ v, writer ∋[h] .write x v} := by
    exists t
  let u' : {writer | ∃ v, writer ∋[h] .write x v} := by
    exists u
  exact hTrans s' t' u' hWWST hWWTU

/-- An anti-dependency cannot connect a transaction to itself. -/
theorem rw_is_irreflexive (x : readWrite.Var) : Std.Irrefl (g.rw x) := by
  unfold rw
  constructor
  intro t ⟨hNeT, _⟩
  exact hNeT rfl

/-- An anti-dependency connects a reader of `x` to a writer of `x`. -/
theorem rw_connects_reader_to_writer (x : readWrite.Var) (reader writer : h.transactions) :
    g.rw x reader writer →
    (∃ v : readWrite.Val, reader ∋[h] .read x v) ∧
    (∃ v : readWrite.Val, writer ∋[h] .write x v) := by
  intro ⟨_, readsFromWriter, hWR, hWW⟩
  constructor
  · obtain ⟨_, v, hRead, _⟩ := g.wr_well_formed reader readsFromWriter x hWR
    exact ⟨v, hRead⟩
  · exact g.ww_writes_rhs _ _ x hWW

end DependencyGraph

end AlgebraicLaws
