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

theorem modelOf_monotone (lhgs rhgs : GraphSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour))
  (hLe : lhgs ≤ rhgs) : modelOf lhgs ≤ modelOf rhgs := by
  intro h ⟨g, hLhgs⟩
  have hRhgs := hLe _ hLhgs
  exists g

theorem modelOf_inf_le
    (lhgs rhgs : GraphSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)) :
    modelOf (lhgs ⊓ rhgs) ≤ modelOf lhgs ⊓ modelOf rhgs := by
  intro h hModelOfInf
  obtain ⟨g, ⟨hLhgs, hRhgs⟩⟩ := hModelOfInf
  constructor <;> exists g

theorem not_inf_modelOf_le_modelOf_inf
    (hNontrivial :
      ∃ h : History (Tx := Tx) (Session := Session) Behaviour,
        Nontrivial (DependencyGraph h)) :
    ∃ lhgs rhgs : GraphSpecification
        (Tx := Tx) (Session := Session) (Behaviour := Behaviour),
      ¬ (modelOf lhgs ⊓ modelOf rhgs ≤ modelOf (lhgs ⊓ rhgs)) := by
  obtain ⟨h, hNontrivial⟩ := hNontrivial
  have ⟨g1, g2, hNeqG1G2⟩ := hNontrivial.exists_pair_ne
  exists (fun hg ↦ hg = ⟨h, g1⟩)
  exists (fun hg ↦ hg = ⟨h, g2⟩)
  intro hLeq
  have hBot : modelOf ((fun hae ↦ hae = ⟨h, g1⟩) ⊓ fun hae ↦ hae = ⟨h, g2⟩) ≤ ⊥ := by
    intro h' ⟨ae, hLhgs, hRhgs⟩
    have hEqWitnesses := hLhgs.symm.trans hRhgs
    have hEqGraphs : g1 = g2 :=
      eq_of_heq (Sigma.mk.inj hEqWitnesses).2
    exact hNeqG1G2 hEqGraphs
  have hLebot := le_trans hLeq hBot
  apply hLebot h
  constructor
  · exists g1
  · exists g2



end GraphSpecification

end AlgebraicLaws
