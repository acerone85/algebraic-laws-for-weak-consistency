/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.XSpecifications
public import AlgebraicLaws.Laws.Coaxioms
public import AlgebraicLaws.Laws.Dependencies
public import AlgebraicLaws.Laws.AbstractExecutions
public import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Red-blue consistency

Development of red-blue consistency guarantees and their dependency-graph criteria
for histories whose behaviours expose serialisability markings.
-/

public section

namespace AlgebraicLaws
namespace RedBlue

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable {h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}

variable [readWrite : ReadWriteBehaviour Behaviour]
variable [serialisableMarker : SerialisableMarkerBehaviour Behaviour]
variable {ae : AbstractExecution h}

end RedBlue
end AlgebraicLaws
