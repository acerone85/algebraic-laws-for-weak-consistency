/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.GraphSpecifications.Basic
public import AlgebraicLaws.Model.ExecutionSpecifications.Basic
public import AlgebraicLaws.Model.Extraction

set_option linter.style.header false

/-!
# Dependency graph realisability

A dependency graph is realisable if some last-write-wins execution over the
same history extracts to that graph.
-/

public section

namespace AlgebraicLaws

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}
variable [readWrite : ReadWriteBehaviour Behaviour]

end AlgebraicLaws
