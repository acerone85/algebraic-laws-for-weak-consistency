/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.Histories
public import AlgebraicLaws.Model.AbstractExecutions
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.RelClasses
public import AlgebraicLaws.Relations

set_option linter.style.header false

/-!
# Abstract-execution specifications

A specification function filters the reflexive closure of an input relation through
its value on the universal relation. This module develops these functions and their
preservation of binary unions, together with their decomposition into singleton images.
-/

public section

namespace AlgebraicLaws

universe u v w s

variable {Tx : Type w} {Var : Type u} {Val : Type v} {Session : Type s}

/-- A function mapping binary relations on transaction identities to binary relations. -/
abbrev RelationFunction := Rel Tx Tx → Rel Tx Tx

/-- The universal relation on transaction identities. -/
def rTop : Rel Tx Tx := fun _ _ => True

/-- The relation containing exactly the ordered pair `(s, t)`. -/
def singleton (s t : Tx) : Rel Tx Tx := fun s' t' => s = s' ∧ t = t'

/-- A relation transformer is a specification function when its output is the
intersection of its value on the universal relation with the input's reflexive closure. -/
def IsSpecificationFunction (ρ : RelationFunction) :=
  ∀ r : Rel Tx Tx, ρ r = ρ rTop ⊓ Relation.ReflGen r

@[expose]
def SpecificationFunction := { ρ : RelationFunction (Tx := Tx) // IsSpecificationFunction ρ}

instance : CoeFun (SpecificationFunction (Tx := Tx))
  (fun _ ↦ RelationFunction (Tx := Tx)) where
  coe ρ := ρ.val

namespace SpecificationFunction

/-- Specification functions preserve binary unions of relations. -/
theorem specification_function_sup
    (ρ : RelationFunction)
    (hSpecificationFunction : IsSpecificationFunction ρ) :
    ∀ r₁ r₂ : Rel Tx Tx, ρ (r₁ ⊔ r₂) = (ρ r₁) ⊔ (ρ r₂) := by
  intro r₁ r₂
  have hSpecificationSup := hSpecificationFunction (r₁ ⊔ r₂)
  have hSpecificationR1 := hSpecificationFunction r₁
  have hSpecificationR2 := hSpecificationFunction r₂
  calc
    ρ (r₁ ⊔ r₂) = ρ rTop ⊓ Relation.ReflGen (r₁ ⊔ r₂) := hSpecificationSup
    _ = ρ rTop ⊓ (Relation.ReflGen r₁ ⊔ Relation.ReflGen r₂) := by rw [reflgen_sup]
    _ = (ρ rTop ⊓ Relation.ReflGen r₁) ⊔ (ρ rTop ⊓ Relation.ReflGen r₂) := by rw [inf_sup_left]
    _ = ρ r₁ ⊔ ρ r₂ := by rw [← hSpecificationR1, ← hSpecificationR2]

/-- The union of a specification function's images of all singleton relations
is its value on the universal relation. -/
theorem specification_function_isup_to_top
    (ρ : RelationFunction)
    (hSpecificationFunction : IsSpecificationFunction ρ) :
    ⨆ (s : Tx) (t : Tx), ρ (singleton s t) = ρ rTop := by
  ext s' t'
  constructor
  · intro hSingletonSup
    have hSingletonSupInner : (⨆ (s : Tx) (t : Tx), (ρ (singleton s t) s' t')) := by
      simp only [← iSup_apply]
      exact hSingletonSup
    have hSingletonSupExist : ∃ (s : Tx) (t : Tx), (ρ (singleton s t) s' t') := by
      simp only [← iSup_Prop_eq]
      exact hSingletonSupInner
    obtain ⟨s'', hSingletonSupExist⟩ := hSingletonSupExist
    obtain ⟨t'', hSingletonSupExist⟩ := hSingletonSupExist
    have hSpecificationFunctionSingleton := hSpecificationFunction (singleton s'' t'')
    rw [hSpecificationFunctionSingleton] at hSingletonSupExist
    have ⟨hRTop, _⟩ := hSingletonSupExist
    exact hRTop
  · intro hRTop
    simp only [iSup_apply, iSup_Prop_eq]
    exists s'
    exists t'
    have hSpecificationFunctionSingleton := hSpecificationFunction (singleton s' t')
    rw [hSpecificationFunctionSingleton]
    constructor
    · exact hRTop
    · constructor
      simp [singleton]

/-- A specification function's value is the union of its singleton images,
intersected with the reflexive closure of the input relation. -/
theorem specification_function_isup_singleton
    (ρ : RelationFunction)
    (hSpecificationFunction : IsSpecificationFunction ρ) :
    ∀ r : Rel Tx Tx, ρ r = (⨆ (s : Tx) (t : Tx), ρ (singleton s t)) ⊓ Relation.ReflGen r := by
  intro r
  rw [specification_function_isup_to_top ρ hSpecificationFunction]
  exact hSpecificationFunction r

end SpecificationFunction

structure ConsistencyGuarantee where
  before : SpecificationFunction (Tx := Tx)
  after : SpecificationFunction (Tx := Tx)

namespace ConsistencyGuarantee

variable {h : History (Tx := Tx) (Var := Var)
  (Val := Val) (Session := Session)}

def Satisfies (ae : AbstractExecution h) (cg : ConsistencyGuarantee (Tx := ↑h.transactions)) :=
  (cg.before ae.vis) ∘r ae.ar ∘r (cg.after ae.vis) ≤ ae.vis

def Cosatisfies (ae : AbstractExecution h) (cg : ConsistencyGuarantee (Tx := ↑h.transactions)) :=
  ((cg.after ae.vis) ∘r (ae.antivis) ∘r (cg.before ae.vis)) \ Eq ≤ ae.ar

/-- Satisfaction of a guarantee implies its induced co-axiom, using total arbitration.
Neither causality nor last write wins is required. -/
theorem coaxiom :
    ∀ (h : History (Tx := Tx) (Val := Val) (Var := Var) (Session := Session))
      (ae : AbstractExecution h)
      (cg : ConsistencyGuarantee (Tx := ↑h.transactions)),
      Satisfies ae cg → Cosatisfies ae cg := by
  intro h ae cg hSatisfies
  unfold Satisfies at hSatisfies
  unfold Cosatisfies
  intro s t hCosatisfies
  obtain ⟨hComposition, hNeqST⟩ := hCosatisfies
  have hAr := trichotomous_of ae.ar s t
  rcases hAr with hArST | hEq | hArTS
  · exact hArST
  · exact (hNeqST hEq).elim
  · obtain ⟨s', hAfterSS', ⟨t', hAntivisS'T', hBeforeT'T⟩⟩ := hComposition
    have hComp : (cg.before ae.vis ∘r ae.ar ∘r cg.after ae.vis) t' s' := by
      exists t
      constructor
      · exact hBeforeT'T
      · exists s
    have hVisT'S' := hSatisfies t' s' hComp
    exact (hAntivisS'T' hVisT'S').elim

end ConsistencyGuarantee

end AlgebraicLaws
