/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.ConsistencyModels
public import AlgebraicLaws.Model.DependencyGraphs

set_option linter.style.header false

/-!
# Graph specifications

Properties of dependency graphs and the history-level consistency models they induce.
-/

public section

namespace AlgebraicLaws

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}
variable [readWrite : ReadWriteBehaviour Behaviour]

abbrev GraphWitness :=
  Σ h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour), DependencyGraph h

abbrev GraphSpecification :=
  GraphWitness (Tx := Tx) (Session := Session) (Behaviour := Behaviour) → Prop

namespace GraphSpecification

@[expose]
def modelOf :
  GraphSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) →
    ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
    fun gs h ↦ ∃ graph : DependencyGraph h, gs ⟨h, graph⟩

end GraphSpecification

end AlgebraicLaws
