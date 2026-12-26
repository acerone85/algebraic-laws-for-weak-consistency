/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.ExecutionSpecifications.Basic
public import AlgebraicLaws.ConsistencyModels.Serialisability
public import AlgebraicLaws.ConsistencyModels.UpdateAtomic

set_option linter.style.header false

/-!
# Examples of execution specifications

Shared last-write-wins requirements and named consistency models assembled from
execution specifications and the existing consistency guarantees.
-/

public section

namespace AlgebraicLaws

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable [readWrite : ReadWriteBehaviour Behaviour]

namespace ExecutionSpecification

/-- Every read in the execution satisfies last write wins. -/
def lww : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨h, ae⟩ ↦ ∀ (t : h.transactions) (x : readWrite.Var), AbstractExecution.LastWriterWins ae t x

end ExecutionSpecification

namespace Serialisability

/-- The serialisability axiom requires visibility to contain arbitration. -/
def visTotalOrder : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ Satisfies ae Serialisability.before Serialisability.after

/-- A shared execution witness satisfies the serialisability axiom and last write wins. -/
def specification : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  visTotalOrder ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the serialisability specification. -/
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  modelOf specification

end Serialisability

namespace UpdateAtomic

/-- Writers of `x` are ordered by visibility according to arbitration. -/
def varNoWriteConflicts (x : readWrite.Var) :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ Satisfies ae (ua_before x) (ua_after x)

/-- One execution satisfies the update-atomicity axiom for every variable. -/
def noWriteConflicts :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  ⨅ (x : readWrite.Var), varNoWriteConflicts x

/-- A shared execution witness satisfies update atomicity and last write wins. -/
def specification : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  noWriteConflicts ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the update-atomicity specification. -/
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  modelOf specification

end UpdateAtomic

abbrev SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
abbrev UA := UpdateAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)

/-- Every serialisable history belongs to the update-atomic consistency model. -/
theorem ser_le_ua :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let UA := UpdateAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ UA := by
  intro SER UA
  apply modelOf_monotone
  unfold Serialisability.specification
  unfold UpdateAtomic.specification
  gcongr
  unfold Serialisability.visTotalOrder
  unfold UpdateAtomic.noWriteConflicts
  unfold UpdateAtomic.varNoWriteConflicts
  simp only [le_iInf_iff]
  intro x ⟨h, ae⟩ hSer
  dsimp only [Satisfies, Serialisability.before, Serialisability.after] at hSer
  dsimp only [Satisfies, UpdateAtomic.ua_before, UpdateAtomic.ua_after]
  calc
    _ = [h.Writes x]ᵣ ∘ᵣ ae.ar ∘ᵣ [h.Writes x]ᵣ := rfl
    _ ≤ Eq ∘ᵣ ae.ar ∘ᵣ Eq := by
      gcongr <;> exact diagonalTest_le_Eq _
    _ ≤ ae.vis := hSer

end AlgebraicLaws
