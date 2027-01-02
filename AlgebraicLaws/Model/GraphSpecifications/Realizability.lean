/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.GraphSpecifications.Basic
public import AlgebraicLaws.Model.ExecutionSpecifications.Basic
public import AlgebraicLaws.Model.ExecutionSpecifications.Examples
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

variable {h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}

/-- A graph is realisable if an LWW execution over the same history extracts to it. -/
@[expose]
def Realisable (g : DependencyGraph h) : Prop :=
  ∃ (ae : AbstractExecution h) (hLww : ae.IsLWW), ae.extract hLww = g

/-- An execution with the graph's WR and WW relations witnesses its realisability. -/
theorem from_dep_eqs (g : DependencyGraph h) :
    (∃ ae : AbstractExecution h, ae.wr = g.wr ∧ ae.ww = g.ww) → Realisable g := by
  intro ⟨ae, hEqWr, hEqWw⟩
  refine ⟨ae, g.isLWW_of_wr_eq ae hEqWr, ?_⟩
  ext : 1
  · simpa using hEqWr
  · simpa using hEqWw

namespace ReadAtomic

/-- Read Atomic admits precisely the realisable dependency graphs. -/
@[expose]
def graphSpecification :
    GraphSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, g⟩ ↦ Realisable g

/-- The graph and execution specifications of Read Atomic admit the same histories. -/
theorem correspondence :
    GraphSpecification.modelOf (graphSpecification
      (Tx := Tx) (Session := Session) (Behaviour := Behaviour)) = model := by
  apply eq_of_le_of_ge
  · intro h ⟨g, hRealisable⟩
    obtain ⟨ae, hLww, _⟩ := hRealisable
    exists ae
  · intro h ⟨ae, hLww⟩
    exists ae.extract hLww
    exists ae
    exists hLww

end ReadAtomic

namespace GraphSpecification

@[expose]
def pullback (gs : GraphSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)) :
  ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨h, ae⟩  ↦ ∃ hLww : ae.IsLWW, gs ⟨h, ae.extract hLww⟩

theorem modelOf_pullback (gs : GraphSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)) :
  ExecutionSpecification.modelOf (pullback gs) = GraphSpecification.modelOf (gs ⊓ ReadAtomic.graphSpecification) := by
  apply eq_of_le_of_ge
  · intro h ⟨ae, ⟨hLww, hGs⟩⟩
    exists ae.extract hLww
    apply And.intro hGs
    exists ae
    exists hLww
  · intro h ⟨g, ⟨hGs, ⟨ae, ⟨hLww, hExtract⟩⟩⟩⟩
    rw [←hExtract] at hGs
    exists ae
    exists hLww

theorem modelOf_pullback_of_realisable
  (gs : GraphSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour))
  (hRealisable : gs ≤ ReadAtomic.graphSpecification) :
  ExecutionSpecification.modelOf (pullback gs) = GraphSpecification.modelOf (gs) := by
  have hGsEqInf : gs = gs ⊓ ReadAtomic.graphSpecification := (inf_eq_left.mpr hRealisable).symm
  nth_rw 2 [hGsEqInf]
  apply modelOf_pullback
end GraphSpecification

end AlgebraicLaws
