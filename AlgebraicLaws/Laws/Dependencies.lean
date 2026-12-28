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
# Dependency laws

Endpoint tests and identity-edge removal for extracted WR, WW, and RW
relations, together with a relational characterization of anti-dependencies.
-/

public section

namespace AlgebraicLaws
namespace AbstractExecution

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable {h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}

variable [readWrite : ReadWriteBehaviour Behaviour]
/-- Removing identity edges leaves the write-read relation for each variable unchanged. -/
theorem wr_sdiff_eq_self (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, ae.wr x \ Eq = ae.wr x := by
  intro x
  exact sdiff_eq_self_of_irrefl _ (AbstractExecution.irrefl_wr ae x)

/-- Removing identity edges leaves the union of all write-read relations unchanged. -/
theorem iSup_wr_sdiff_eq_self (ae : AbstractExecution h) :
    let wr := ⨆ (x : readWrite.Var), ae.wr x
    wr \ Eq = wr := by
  simp only
  rw [iSup_sdiff_eq]
  simp [wr_sdiff_eq_self _ _]

/-- Testing that the source writes leaves write-read dependencies unchanged. -/
theorem writes_comp_wr_eq_wr (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, [h.Writes x]ᵣ ∘ᵣ ae.wr x = ae.wr x := by
  intro x
  have hWrites : ∀ writer reader : h.transactions, ae.wr x writer reader →
      ∃ v : readWrite.Val, writer ∋[h] .write x v := by
    intro writer reader ⟨_, ⟨⟨_, ⟨_, hWrites⟩⟩, _⟩⟩
    exact hWrites
  unfold History.Writes
  exact diagonalTest_comp_eq_self (ae.wr x) _ hWrites

/-- Testing that the target reads leaves write-read dependencies unchanged. -/
theorem wr_comp_reads_eq_wr (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, ae.wr x ∘ᵣ [h.Reads x]ᵣ = ae.wr x := by
  intro x
  have hReads : ∀ writer reader : h.transactions, ae.wr x writer reader →
      ∃ v : readWrite.Val, reader ∋[h] .read x v := by
    intro writer reader ⟨hReads, _⟩
    exact hReads
  unfold History.Reads
  exact comp_diagonalTest_eq_self (ae.wr x) _ hReads

/-- Testing that the source writes and the target reads leaves write-read dependencies unchanged. -/
theorem writes_comp_wr_comp_reads_eq_wr (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, [h.Writes x]ᵣ ∘ᵣ ae.wr x ∘ᵣ [h.Reads x]ᵣ = ae.wr x := by
  intro x
  rw [wr_comp_reads_eq_wr ae x, writes_comp_wr_eq_wr ae x]

/-- Removing identity edges leaves each write-write relation unchanged. -/
theorem ww_sdiff_eq_self (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, ae.ww x \ Eq = ae.ww x := by
  intro x
  exact sdiff_eq_self_of_irrefl _ (AbstractExecution.irrefl_ww ae x)

/-- Removing identity edges leaves the union of all write-write relations unchanged. -/
theorem iSup_ww_sdiff_eq_self (ae : AbstractExecution h) :
    let ww := ⨆ (x : readWrite.Var), ae.ww x
    ww \ Eq = ww := by
  simp only
  rw [iSup_sdiff_eq]
  simp [ww_sdiff_eq_self]

/-- Testing that the source writes leaves write-write dependencies unchanged. -/
theorem writes_comp_ww_eq_ww (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, [h.Writes x]ᵣ ∘ᵣ ae.ww x = ae.ww x := by
  intro x
  have hWritesL : ∀ s t : h.transactions, ae.ww x s t → ∃ v, s ∋[h] .write x v := by
    intro s t ⟨_, ⟨hWrites, _⟩⟩
    exact hWrites
  unfold History.Writes
  exact diagonalTest_comp_eq_self (ae.ww x) _ hWritesL

/-- Testing that the target writes leaves write-write dependencies unchanged. -/
theorem ww_comp_writes_eq_ww (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, ae.ww x ∘ᵣ [h.Writes x]ᵣ = ae.ww x := by
  intro x
  have hWritesR : ∀ s t : h.transactions, ae.ww x s t → ∃ v, t ∋[h] .write x v := by
    intro s t ⟨_, ⟨_, hWrites⟩⟩
    exact hWrites
  unfold History.Writes
  exact comp_diagonalTest_eq_self (ae.ww x) _ hWritesR

/-- Testing that both endpoints write leaves write-write dependencies unchanged. -/
theorem writes_comp_ww_comp_writes_eq_ww (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, [h.Writes x]ᵣ ∘ᵣ ae.ww x ∘ᵣ [h.Writes x]ᵣ = ae.ww x := by
  intro x
  rw [ww_comp_writes_eq_ww ae x, writes_comp_ww_eq_ww ae x]

/-- Removing identity edges leaves each read-write anti-dependency relation unchanged. -/
theorem rw_sdiff_eq_self (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, ae.rw x \ Eq = ae.rw x := by
  intro x
  ext reader writer
  constructor
  · intro ⟨hRw, _⟩
    exact hRw
  · intro hRw
    have ⟨hNeq, _⟩ := hRw
    constructor
    · exact hRw
    · exact hNeq

/-- Removing identity edges leaves the union of all read-write anti-dependencies unchanged. -/
theorem iSup_rw_sdiff_eq_self (ae : AbstractExecution h) :
    let rw := ⨆ (x : readWrite.Var), ae.rw x
    rw \ Eq = rw := by
  simp only
  rw [iSup_sdiff_eq]
  simp [rw_sdiff_eq_self]

/-- Anti-dependencies are converse write-read edges followed by write-write edges,
excluding identity. -/
theorem rw_eq_flip_wr_comp_ww_sdiff_eq (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, ae.rw x = ((ae.wr x)ᵀ ∘ᵣ ae.ww x) \ Eq := by
  intro x
  ext reader writer
  constructor
  · intro ⟨hNeq, ⟨readsFromWriter, ⟨hWr, hWw⟩⟩⟩
    constructor
    · exists readsFromWriter
    · exact hNeq
  · intro ⟨⟨readsFromWriter, hComp⟩, hNeq⟩
    unfold AbstractExecution.rw
    constructor
    · exact hNeq
    · exists readsFromWriter

/-- Testing that the source reads leaves read-write anti-dependencies unchanged. -/
theorem reads_comp_rw_eq_rw (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, [h.Reads x]ᵣ ∘ᵣ ae.rw x = ae.rw x := by
  intro x
  calc
    [h.Reads x]ᵣ ∘ᵣ ae.rw x =
        [h.Reads x]ᵣ ∘ᵣ (((ae.wr x)ᵀ ∘ᵣ ae.ww x) \ Eq) := by
      rw [rw_eq_flip_wr_comp_ww_sdiff_eq]
    _ = ([h.Reads x]ᵣ ∘ᵣ ((ae.wr x)ᵀ ∘ᵣ ae.ww x)) \ Eq := by
      rw [diagonalTest_comp_sdiff_eq_sdiff_diagonalTest_comp]
    _ = ((ae.wr x ∘ᵣ [h.Reads x]ᵣ)ᵀ ∘ᵣ ae.ww x) \ Eq := by
      rw [Relation.flip_comp, ← diagonalTest_eq_diagonalTest_flip, Relation.comp_assoc]
    _ = ((ae.wr x)ᵀ ∘ᵣ ae.ww x) \ Eq := by
      rw [wr_comp_reads_eq_wr ae x]
    _ = ae.rw x := by
      rw [rw_eq_flip_wr_comp_ww_sdiff_eq]

/-- Testing that the target writes leaves read-write anti-dependencies unchanged. -/
theorem rw_comp_writes_eq_rw (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, ae.rw x ∘ᵣ [h.Writes x]ᵣ = ae.rw x := by
  intro x
  calc
    ae.rw x ∘ᵣ [h.Writes x]ᵣ =
        (((ae.wr x)ᵀ ∘ᵣ ae.ww x) \ Eq) ∘ᵣ [h.Writes x]ᵣ := by
      rw [rw_eq_flip_wr_comp_ww_sdiff_eq]
    _ = (((ae.wr x)ᵀ ∘ᵣ ae.ww x) ∘ᵣ [h.Writes x]ᵣ) \ Eq := by
      rw [comp_diagonalTest_sdiff_eq_sdiff_comp_diagonalTest]
    _ = ((ae.wr x)ᵀ ∘ᵣ ae.ww x) \ Eq := by
      rw [Relation.comp_assoc, ww_comp_writes_eq_ww ae x]
    _ = ae.rw x := by
      rw [rw_eq_flip_wr_comp_ww_sdiff_eq]

/-- Testing that the source reads and the target writes leaves anti-dependencies unchanged. -/
theorem reads_comp_rw_comp_writes_eq_rw (ae : AbstractExecution h) :
    ∀ x : readWrite.Var, [h.Reads x]ᵣ ∘ᵣ ae.rw x ∘ᵣ [h.Writes x]ᵣ = ae.rw x := by
  intro x
  rw [rw_comp_writes_eq_rw ae x, reads_comp_rw_eq_rw ae x]

end AbstractExecution
end AlgebraicLaws
