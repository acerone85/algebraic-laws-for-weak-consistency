/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.RelClasses
public import Mathlib.Basic.Rel
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice

set_option linter.style.header false

public section

namespace AlgebraicLaws

scoped infixr:80 " ∘r " => Relation.Comp

theorem reflgen_sup.{u} {α : Type u} (r₁ r₂ : Rel α α) :
  Relation.ReflGen (r₁ ⊔ r₂) =
    (Relation.ReflGen r₁) ⊔ (Relation.ReflGen r₂) := by
  ext x y
  constructor
  · intro hRBoth
    rcases hRBoth with _ | hRBoth
    · left
      apply (Relation.reflGen_iff _ _ _).mpr
      left
      rfl
    · rcases hRBoth with hR1 | hR2
      · left
        apply (Relation.reflGen_iff _ _ _).mpr
        right
        exact hR1
      · right
        apply (Relation.reflGen_iff _ _ _).mpr
        right
        exact hR2
  · intro hRBoth
    apply (Relation.reflGen_iff _ _ _).mpr
    rcases hRBoth with hR1 | hR2
    · rcases hR1 with _ | hR1
      · left
        rfl
      · right
        left
        exact hR1
    · rcases hR2 with _ | hR2
      · left
        rfl
      · right
        right
        exact hR2

end AlgebraicLaws
