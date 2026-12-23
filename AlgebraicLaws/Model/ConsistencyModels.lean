/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.Histories

set_option linter.style.header false

/-!
# Consistency models

History-level consistency models, independently of the specification language
used to describe their admitted histories.
-/

public section

namespace AlgebraicLaws

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

/-- A history-level predicate describing the histories admitted by a consistency model. -/
abbrev ConsistencyModel := History (Tx := Tx) (Session := Session) Behaviour → Prop

end AlgebraicLaws
