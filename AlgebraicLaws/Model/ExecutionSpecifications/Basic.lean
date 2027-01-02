/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.ConsistencyModels
public import AlgebraicLaws.Model.AbstractExecutions
import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Execution specifications

Properties of abstract executions and the history-level consistency models they
induce. The general semantics is independent of the restricted form of the paper's
X-specification axioms.
-/

public section

namespace AlgebraicLaws

universe w s b u

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

/-- A history bundled with an abstract execution over that history. -/
abbrev ExecutionWitness :=
  Σ h : History (Tx := Tx) (Session := Session) Behaviour, AbstractExecution h

/-- A property of histories bundled with their abstract executions.

Infimum (`⊓`) and indexed infimum (`⨅`) require the same execution witness to
satisfy all specifications. Infima of the induced history-level models may use
separate execution witnesses. -/
abbrev ExecutionSpecification :=
  ExecutionWitness (Tx := Tx) (Session := Session) (Behaviour := Behaviour) → Prop

namespace ExecutionSpecification

/-- The consistency model admitting precisely the histories with an execution satisfying `es`.

No causality or last-write-wins condition is imposed unless it is part of `es`. -/
@[expose]
def modelOf (es : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)) :
  ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun h : History Behaviour ↦ ∃ ae : AbstractExecution h, es ⟨h, ae⟩

/-- A shared execution witness gives a witness for each specification separately. -/
theorem modelOf_inf_le
    (lhes rhes : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)) :
    modelOf (lhes ⊓ rhes) ≤ modelOf lhes ⊓ modelOf rhes := by
  intro h hModelOfInf
  obtain ⟨ae, ⟨hLhes, hRhes⟩⟩ := hModelOfInf
  constructor <;> exists ae

/-- If some history admits distinct executions, model intersection need not admit
a shared witness for the two specifications. -/
theorem not_inf_modelOf_le_modelOf_inf
    (hNontrivial :
      ∃ h : History (Tx := Tx) (Session := Session) Behaviour,
        Nontrivial (AbstractExecution h)) :
    ∃ lhes rhes : ExecutionSpecification
        (Tx := Tx) (Session := Session) (Behaviour := Behaviour),
      ¬ (modelOf lhes ⊓ modelOf rhes ≤ modelOf (lhes ⊓ rhes)) := by
  obtain ⟨h, hNontrivial⟩ := hNontrivial
  have ⟨ae1, ae2, hNeqAe1Ae2⟩ := hNontrivial.exists_pair_ne
  exists (fun hae ↦ hae = ⟨h, ae1⟩)
  exists (fun hae ↦ hae = ⟨h, ae2⟩)
  intro hLeq
  have hBot : modelOf ((fun hae ↦ hae = ⟨h, ae1⟩) ⊓ fun hae ↦ hae = ⟨h, ae2⟩) ≤ ⊥ := by
    intro h' ⟨ae, hLhes, hRhes⟩
    have hEqWitnesses := hLhes.symm.trans hRhes
    have hEqExecutions : ae1 = ae2 :=
      eq_of_heq (Sigma.mk.inj hEqWitnesses).2
    exact hNeqAe1Ae2 hEqExecutions
  have hLebot := le_trans hLeq hBot
  apply hLebot h
  constructor
  · exists ae1
  · exists ae2

/-- Strengthening an execution specification can only restrict its induced history-level model.
The implication reuses the same abstract-execution witness. -/
@[gcongr]
theorem modelOf_monotone
    (es1 es2 : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour))
    (hLe : es1 ≤ es2) : modelOf es1 ≤ modelOf es2 := by
  calc
    _ = modelOf es1 := rfl
    _ = modelOf (es1 ⊓ es2) := by rw[inf_eq_left.mpr hLe]
    _ ≤ modelOf es1 ⊓ modelOf es2 := modelOf_inf_le _ _
    _ ≤ modelOf es2 := inf_le_right

/-- A witness satisfying every specification gives a separate model-membership witness
for each index. -/
theorem modelOf_iInf_le {Index : Type u}
    (p : Index → ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)) :
    modelOf (⨅ i : Index, p i) ≤ ⨅ i : Index, modelOf (p i) := by
  intro h ⟨ae, hAllSpecs⟩
  simp only [iInf_apply, iInf_Prop_eq] at hAllSpecs
  simp only [iInf_apply, iInf_Prop_eq]
  intro i
  exists ae
  exact hAllSpecs i

-- Keep decidable equality explicit to preserve the constructive proof.
set_option linter.unusedDecidableInType false in
/-- If some history admits distinct executions, every nontrivial index type with decidable equality
admits a family whose model intersection is not included in its shared-witness model. -/
theorem not_iInf_modelOf_le_modelOf_iInf {Index : Type u} [DecidableEq Index]
    (hNontrivialAbstractExecution :
      ∃ h : History (Tx := Tx) (Session := Session) Behaviour,
        Nontrivial (AbstractExecution h))
    (hNontrivialIndex : Nontrivial Index) :
    ∃ p : Index → ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour),
      ¬ ((⨅ i : Index, modelOf (p i)) ≤ modelOf (⨅ i : Index, p i)) := by
  obtain ⟨spec1, spec2, hNotLe⟩ :=
    not_inf_modelOf_le_modelOf_inf hNontrivialAbstractExecution
  obtain ⟨i1, i2, hNeqI1I2⟩ := hNontrivialIndex
  exists (fun i : Index ↦ if i = i2 then spec2 else spec1)
  intro hModelInfLe
  apply hNotLe
  intro h ⟨hModel1, hModel2⟩
  have hAllModels : (⨅ i : Index, modelOf (if i = i2 then spec2 else spec1)) h := by
    simp only [iInf_apply, iInf_Prop_eq]
    intro i
    by_cases hEqI : i = i2
    · simpa only [ite_eq_left hEqI] using hModel2
    · simpa only [ite_eq_right hEqI] using hModel1
  obtain ⟨ae, hAllSpecs⟩ := hModelInfLe h hAllModels
  simp only [iInf_apply, iInf_Prop_eq] at hAllSpecs
  refine ⟨ae, ?_, ?_⟩
  · have hSpec1 := hAllSpecs i1
    simpa only [ite_eq_right hNeqI1I2] using hSpec1
  · have hSpec2 := hAllSpecs i2
    simpa only [↓reduceIte] using hSpec2

/-- Execution specifications are equal when they agree at every history/execution witness. -/
@[ext]
theorem ext
    {lhes rhes : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}
    (hforAll : ∀ ew : ExecutionWitness, lhes ew = rhes ew) :
    lhes = rhes := by
  funext witness
  exact hforAll witness

end ExecutionSpecification

end AlgebraicLaws
