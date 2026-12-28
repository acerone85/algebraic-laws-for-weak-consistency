/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.ConsistencyGuarantees
public import AlgebraicLaws.Laws.Coaxioms
public import AlgebraicLaws.Laws.AbstractExecutions
public import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Consistent prefix

The relation transformers for the consistent-prefix (CP) axiom, the
specification-function law for its after-filter, and the induced axiom and
co-axiom inequalities. These results are used by snapshot isolation.
-/

public section

namespace AlgebraicLaws
namespace ConsistentPrefix

open AbstractExecution

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable {h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}

variable {ae : AbstractExecution h}

/-- The identity filter before arbitration in the consistent-prefix axiom. -/
@[expose]
def before : SpecificationFunction (Tx := h.transactions) := fun _ ↦ Eq

/-- The visibility filter after arbitration in the consistent-prefix axiom, excluding identity. -/
@[expose]
def after : SpecificationFunction (Tx := h.transactions) := fun r ↦ r \ Eq

/-- The consistent-prefix before-filter is local. -/
instance isLocal_before : IsLocal (before (h := h)) where
  eq_top_inf_reflGen := by
    intro r
    ext s t
    constructor
    · intro hEq
      subst t
      exact ⟨rfl, Relation.ReflGen.refl⟩
    · exact And.left

/-- The consistent-prefix after-filter is local. -/
instance isLocal_after : IsLocal (after (h := h)) where
  eq_top_inf_reflGen := by
    intro r
    unfold after
    calc
      r \ Eq = Relation.ReflGen r \ Eq :=
        sdiff_eq_reflGen_sdiff_eq r
      _ = (⊤ ⊓ Relation.ReflGen r) \ Eq := by
        rw [top_inf_eq]
      _ = (⊤ \ Eq) ⊓ Relation.ReflGen r := by
        rw [sdiff_inf_right_comm]

/-- Consistent prefix closes visibility under preceding arbitration edges. -/
theorem cp_axiom (hSatisfies : Satisfies ae before after) :
    ae.ar ∘ᵣ ae.vis ≤ ae.vis := by
  unfold Satisfies before after at hSatisfies
  calc
    _ = ae.ar ∘ᵣ ae.vis := rfl
    _ = ae.ar ∘ᵣ (ae.vis \ Eq) := by
      rw [vis_sdiff_eq_self]
    _ = Eq ∘ᵣ ae.ar ∘ᵣ (ae.vis \ Eq) := by
      rw [Relation.eq_comp]
    _ ≤ ae.vis := by
      exact hSatisfies

theorem satisfies_iff_ar_comp_vis_le_vis :
  Satisfies ae before after ↔ ae.ar ∘ᵣ ae.vis ≤ ae.vis := by
  constructor
  · exact cp_axiom
  · dsimp only [Satisfies, before, after]
    intro hArVisLeVis
    calc
    _ = Eq ∘ᵣ ae.ar ∘ᵣ (ae.vis \ Eq) := rfl
    _ = ae.ar ∘ᵣ (ae.vis \ Eq) := by
      rw [Relation.eq_comp]
    _ ≤ ae.ar ∘ᵣ ae.vis := by
      gcongr
      exact sdiff_le
    _ ≤ ae.vis := hArVisLeVis

/-- A visibility edge followed by an anti-dependency is an arbitration edge under CP.

The identity exclusion from the general co-axiom is unnecessary here:
`VIS ∘ᵣ antiVIS` is already irreflexive. -/
theorem cp_coaxiom [readWrite : ReadWriteBehaviour Behaviour]
    (hSatisfies : Satisfies ae before after) :
    let rw := ⨆ x : readWrite.Var, ae.rw x
    (ae.vis ∘ᵣ rw) ≤ ae.ar := by
  intro rw
  have hCoaxiom := cosatisfies_of_satisfies h ae before after hSatisfies
  unfold Cosatisfies before after at hCoaxiom
  calc
    _ = (ae.vis ∘ᵣ rw) := rfl
    _ ≤ (ae.vis ∘ᵣ ae.antiVis) := by
      gcongr
      exact iSup_rw_le_antiVis ae
    _ = (ae.vis ∘ᵣ ae.antiVis) \ Eq := by
      exact vis_comp_antiVis_eq_sdiff_eq ae
    _ = ((ae.vis \ Eq) ∘ᵣ ae.antiVis) \ Eq := by
      congr
      rw [vis_sdiff_eq_self]
    _ = ((ae.vis \ Eq) ∘ᵣ ae.antiVis ∘ᵣ Eq) \ Eq := by
      rw [Relation.comp_eq]
    _ ≤ ae.ar := by exact hCoaxiom

/-- Consistent prefix makes visibility closed under composition. -/
theorem vis_comp_vis_le_vis_of_satisfies (hSatisfies : Satisfies ae before after) :
    ae.vis ∘ᵣ ae.vis ≤ ae.vis := by
  calc
    _ = ae.vis ∘ᵣ ae.vis := rfl
    _ ≤ ae.ar ∘ᵣ ae.vis := by
      gcongr
      exact ae.vis_in_ar
    _ ≤ ae.vis := by exact cp_axiom hSatisfies

/-- Under consistent prefix, every nonempty visibility path is a visibility edge. -/
theorem transGen_vis_le_vis_of_satisfies (hSatisfies : Satisfies ae before after) :
    ae.vis⁺ ≤ ae.vis := by
  let : IsTrans h.transactions ae.vis :=
    isTrans_iff_comp_le_self.mpr (vis_comp_vis_le_vis_of_satisfies hSatisfies)
  exact le_of_eq (Relation.transGen_eq_self (r := ae.vis))

/-- Every abstract execution satisfying the consistent-prefix axiom is causal. -/
theorem isCausal_of_satisfies (hSatisfies : Satisfies ae before after) :
    ae.IsCausal := by
  exact isTrans_iff_comp_le_self.mpr (vis_comp_vis_le_vis_of_satisfies hSatisfies)

end ConsistentPrefix
end AlgebraicLaws
