/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.ConsistencyModels
public import AlgebraicLaws.Model.AbstractExecutions

set_option linter.style.header false

/-!
# Execution specifications

Properties of abstract executions and the history-level consistency models they
induce. The general semantics is independent of the restricted form of the paper's
X-specification axioms.
-/

public section

namespace AlgebraicLaws

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

abbrev HistoryWitness :=
  Σ h : History (Tx := Tx) (Session := Session) Behaviour, AbstractExecution h

@[expose]
def ExecutionSpecification :=
  HistoryWitness (Tx := Tx) (Session := Session) (Behaviour := Behaviour) → Prop

def modelOf (es : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)) :
  ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun h : History Behaviour ↦ ∃ ae : AbstractExecution h, es ⟨h, ae⟩

@[expose]
def compose (lhes rhes : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)) :
  ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨h, ae⟩ ↦ lhes ⟨h, ae⟩ ∧ rhes ⟨h, ae⟩

scoped infixr:80 " ⊕ₓ " => compose

theorem compose_le_model_inf :
  ∀ lhes rhes : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour),
    modelOf (lhes ⊕ₓ rhes) ≤ modelOf lhes ⊓ modelOf rhes := by
  intro lhes rhes h hModelOfXPlus
  obtain ⟨ae, ⟨hLhes, hRhes⟩⟩ := hModelOfXPlus
  constructor <;> exists ae

end AlgebraicLaws
