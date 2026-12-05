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

variable (ae : AbstractExecution h)
def rw (x : Var) : Rel h.transactions h.transactions :=
  fun reader writer => reader ≠ writer ∧
    ∃ readsFrom : h.transactions, ae.wr x readsFrom reader ∧
      ae.ww x readsFrom writer
end AbstractExecution

/-- Removing identity edges leaves the write-read relation for each variable unchanged. -/
theorem wr_sdiff_eq_self (ae : AbstractExecution h) :
  ∀ x : Var, ae.wr x \ Eq = ae.wr x := by
  intro x
  exact sdiff_eq_self_of_irrefl _ (AbstractExecution.wr_is_irreflexive ae x)

/-- Removing identity edges leaves the union of all write-read relations unchanged. -/
theorem iSup_wr_sdiff_eq_self (ae : AbstractExecution h) :
  let wr := ⨆ (x : Var), ae.wr x
  wr \ Eq = wr := by
  simp only
  rw [iSup_sdiff_eq]
  simp [wr_sdiff_eq_self _ _]

/-- Testing that the source writes and the target reads leaves write-read dependencies unchanged. -/
theorem write_comp_wr_comp_read_eq_wr (ae : AbstractExecution h) :
    ∀ x : Var,
      [fun t => ∃ v : Val, t ∋[h] .write x v]ᵣ ∘ᵣ ae.wr x ∘ᵣ
        [fun t => ∃ v : Val, t ∋[h] .read x v]ᵣ = ae.wr x := by
  intro x
  have hWrites : ∀ writer reader : h.transactions, ae.wr x writer reader →
      ∃ v : Val, writer ∋[h] .write x v := by
    intro writer reader ⟨_, ⟨⟨_, ⟨_, hWrites⟩⟩, _⟩⟩
    exact hWrites
  have hReads : ∀ writer reader : h.transactions, ae.wr x writer reader →
      ∃ v : Val, reader ∋[h] .read x v := by
    intro writer reader ⟨hReads, _⟩
    exact hReads
  rw [← Relation.comp_assoc, diagonalTest_comp_eq_self (ae.wr x) _ hWrites]
  rw [comp_diagonalTest_eq_self (ae.wr x) _ hReads]

theorem ww_sdiff_eq_self (ae : AbstractExecution h) :
  ∀ x: Var, ae.ww x \ Eq = ae.ww x := by
  intro x
  exact sdiff_eq_self_of_irrefl _ (AbstractExecution.ww_is_irreflexive ae x)

theorem iSup_ww_sdiff_eq_self (ae : AbstractExecution h) :
  let ww := ⨆ (x: Var), ae.ww x
  ww \ Eq = ww := by
  simp only
  rw [iSup_sdiff_eq]
  simp [ww_sdiff_eq_self]




end AlgebraicLaws
