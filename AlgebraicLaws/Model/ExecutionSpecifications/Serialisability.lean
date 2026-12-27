/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.ExecutionSpecifications.Basic
public import AlgebraicLaws.ConsistencyModels.Serialisability

set_option linter.style.header false

/-!
# Serialisability execution specifications

Execution specifications and induced history-level consistency models for
serialisability, using the existing identity-filter guarantee.
-/

public section

namespace AlgebraicLaws
namespace Serialisability

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable {h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}

variable {ae : AbstractExecution h}

variable [readWrite : ReadWriteBehaviour Behaviour]

def vis_total_order : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ Satisfies ae Serialisability.before Serialisability.after

def lww : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨h, ae⟩ ↦ ∀ (t: h.transactions) (x : readWrite.Var), AbstractExecution.LastWriterWins ae t x

def specification :  ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  vis_total_order ⊕ₓ lww

def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  modelOf specification


end Serialisability
end AlgebraicLaws
