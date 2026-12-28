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
# Consistency guarantees

Consistency guarantees pair unrestricted specification functions. Locality is an
optional property, expressed by `IsLocal`; local functions preserve binary unions
and admit a decomposition into singleton-relation images.
-/

public section

namespace AlgebraicLaws

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

/-- The relation containing exactly the ordered pair `(s, t)`. -/
def relationSingleton (s t : Tx) : Rel Tx Tx := fun s' t' => s = s' ∧ t = t'

/-- A specification function is local when it filters the input's reflexive closure
through its value on the universal relation. -/
class IsLocal (ρ : SpecificationFunction (Tx := Tx)) : Prop where
  /-- The output is the universal mask intersected with the reflexive input. -/
  eq_top_inf_reflGen : ∀ r, ρ r = ρ ⊤ ⊓ Relation.ReflGen r

/-- A specification function bundled with proof of locality. -/
@[expose]
def LocalSpecificationFunction := {ρ : SpecificationFunction (Tx := Tx) // IsLocal ρ}

instance : CoeFun (LocalSpecificationFunction (Tx := Tx))
    (fun _ ↦ SpecificationFunction (Tx := Tx)) where
  coe ρ := ρ.val

namespace SpecificationFunction

/-- An input edge selected by the universal mask belongs to the function's output. -/
theorem apply_top_inf_le (ρ : SpecificationFunction (Tx := Tx)) [IsLocal ρ] (r : Rel Tx Tx) :
    ρ ⊤ ⊓ r ≤ ρ r := by
  calc
    _ ≤ ρ ⊤ ⊓ Relation.ReflGen r := by
      gcongr
      exact fun _ _ ↦ Relation.ReflGen.single
    _ = ρ r := (IsLocal.eq_top_inf_reflGen (ρ := ρ) r).symm

/-- Local specification functions preserve binary unions of relations. -/
theorem map_sup
    (ρ : SpecificationFunction)
    [IsLocal ρ] :
    ∀ r₁ r₂ : Rel Tx Tx, ρ (r₁ ⊔ r₂) = (ρ r₁) ⊔ (ρ r₂) := by
  intro r₁ r₂
  have hSpecificationSup := IsLocal.eq_top_inf_reflGen (ρ := ρ) (r₁ ⊔ r₂)
  have hSpecificationR1 := IsLocal.eq_top_inf_reflGen (ρ := ρ) r₁
  have hSpecificationR2 := IsLocal.eq_top_inf_reflGen (ρ := ρ) r₂
  calc
    ρ (r₁ ⊔ r₂) = ρ ⊤ ⊓ Relation.ReflGen (r₁ ⊔ r₂) := hSpecificationSup
    _ = ρ ⊤ ⊓ (Relation.ReflGen r₁ ⊔ Relation.ReflGen r₂) := by rw [reflGen_sup]
    _ = (ρ ⊤ ⊓ Relation.ReflGen r₁) ⊔ (ρ ⊤ ⊓ Relation.ReflGen r₂) := by rw [inf_sup_left]
    _ = ρ r₁ ⊔ ρ r₂ := by rw [← hSpecificationR1, ← hSpecificationR2]

/-- The union of a local specification function's images of all singleton relations
is its value on the universal relation. -/
theorem iSup_relationSingleton_eq_apply_top
    (ρ : SpecificationFunction)
    [IsLocal ρ] :
    ⨆ (s : Tx) (t : Tx), ρ (relationSingleton s t) = ρ ⊤ := by
  ext s' t'
  constructor
  · intro hSingletonSup
    have hSingletonSupInner : (⨆ (s : Tx) (t : Tx), (ρ (relationSingleton s t) s' t')) := by
      simp only [← iSup_apply]
      exact hSingletonSup
    have hSingletonSupExist : ∃ (s : Tx) (t : Tx), (ρ (relationSingleton s t) s' t') := by
      simp only [← iSup_Prop_eq]
      exact hSingletonSupInner
    obtain ⟨s'', hSingletonSupExist⟩ := hSingletonSupExist
    obtain ⟨t'', hSingletonSupExist⟩ := hSingletonSupExist
    have hSpecificationFunctionSingleton := IsLocal.eq_top_inf_reflGen (ρ := ρ) (relationSingleton s'' t'')
    rw [hSpecificationFunctionSingleton] at hSingletonSupExist
    have ⟨hRTop, _⟩ := hSingletonSupExist
    exact hRTop
  · intro hRTop
    simp only [iSup_apply, iSup_Prop_eq]
    exists s'
    exists t'
    have hSpecificationFunctionSingleton := IsLocal.eq_top_inf_reflGen (ρ := ρ) (relationSingleton s' t')
    rw [hSpecificationFunctionSingleton]
    constructor
    · exact hRTop
    · constructor
      simp [relationSingleton]

/-- A local specification function's value is the union of its singleton images,
intersected with the reflexive closure of the input relation. -/
theorem eq_iSup_relationSingleton_inf_reflGen
    (ρ : SpecificationFunction)
    [IsLocal ρ] :
    ∀ r : Rel Tx Tx, ρ r = (⨆ (s : Tx) (t : Tx), ρ (relationSingleton s t)) ⊓ Relation.ReflGen r := by
  intro r
  rw [iSup_relationSingleton_eq_apply_top ρ]
  exact IsLocal.eq_top_inf_reflGen (ρ := ρ) r

end SpecificationFunction

/-- Two unrestricted specification functions inducing a visibility axiom around arbitration. -/
structure ConsistencyGuarantee where
  /-- The filter applied before arbitration. -/
  before : SpecificationFunction (Tx := Tx)
  /-- The filter applied after arbitration. -/
  after : SpecificationFunction (Tx := Tx)

variable {h : History (Tx := Tx) (Behaviour := Behaviour) (Session := Session)}

/-- The two relation transformers induce an axiom satisfied by this execution. -/
@[expose]
def Satisfies (ae : AbstractExecution h)
    (before after : SpecificationFunction (Tx := ↑h.transactions)) :=
  (before ae.vis) ∘ᵣ ae.ar ∘ᵣ (after ae.vis) ≤ ae.vis

/-- The two relation transformers induce a co-axiom satisfied by this execution. -/
@[expose]
def Cosatisfies (ae : AbstractExecution h)
    (before after : SpecificationFunction (Tx := ↑h.transactions)) :=
  ((after ae.vis) ∘ᵣ (ae.antiVis) ∘ᵣ (before ae.vis)) \ Eq ≤ ae.ar

end AlgebraicLaws
