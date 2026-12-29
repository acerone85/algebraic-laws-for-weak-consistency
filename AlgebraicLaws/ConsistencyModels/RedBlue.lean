/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.ConsistencyGuarantees
public import AlgebraicLaws.Model.Extraction
import AlgebraicLaws.Laws.Coaxioms
import AlgebraicLaws.Laws.Dependencies
import AlgebraicLaws.Laws.AbstractExecutions
import AlgebraicLaws.ConsistencyModels.CausalConsistency
import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Red-blue consistency

Development of red-blue consistency guarantees and their dependency-graph criteria
for histories whose behaviours expose serialisability markings.
-/

public section

namespace AlgebraicLaws
namespace RedBlue

open AbstractExecution

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable {h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}

variable [readWrite : ReadWriteBehaviour Behaviour]
variable [serialisableMarker : SerialisableMarkerBehaviour Behaviour]
variable (ae : AbstractExecution h)

/-- Restrict a relation to paths between serialisable transactions, allowing
read-dependency paths before and after the relation. -/
def protect (ae : AbstractExecution h) (r : Rel h.transactions h.transactions) :=
  let wr := ⨆ (x : readWrite.Var), ae.wr x
  [h.Serialisable]ᵣ ∘ᵣ Relation.ReflTransGen wr ∘ᵣ r ∘ᵣ Relation.ReflTransGen wr ∘ᵣ [h.Serialisable]ᵣ

/-- Protection consists of serialisability tests surrounding read-dependency paths and `r`. -/
theorem protect_eq (ae : AbstractExecution h) (r : Rel h.transactions h.transactions) :
    protect ae r =
      [h.Serialisable]ᵣ ∘ᵣ Relation.ReflTransGen (⨆ x, ae.wr x) ∘ᵣ r ∘ᵣ
        Relation.ReflTransGen (⨆ x, ae.wr x) ∘ᵣ [h.Serialisable]ᵣ := by
  rfl

/-- Protection preserves indexed unions of relations, without a causality
or red-blue axiom assumption. -/
theorem protect_iSup {ι : Type u} (ae : AbstractExecution h)
    (f : ι → Rel h.transactions h.transactions) :
    protect ae (⨆ i, f i) = ⨆ i, protect ae (f i) := by
  unfold protect
  dsimp only
  rw [iSup_comp, comp_iSup, comp_iSup]

/-- The left serialisability test in the red-blue consistency guarantee. -/
def before : SpecificationFunction (Tx := h.transactions) := fun _ ↦ [h.Serialisable]ᵣ

/-- The right serialisability test in the red-blue consistency guarantee. -/
def after : SpecificationFunction (Tx := h.transactions) := fun _ ↦ [h.Serialisable]ᵣ

/-- The red-blue consistency guarantee. -/
@[expose]
def guarantee : ConsistencyGuarantee (Tx := h.transactions) where
  before := before
  after := after

/-- The red-blue before-filter is local. -/
instance isLocal_before : IsLocal (before (h := h)) where
  eq_top_inf_reflGen := by
    intro r
    ext s t
    constructor
    · intro hTest
      exact ⟨hTest, by
        obtain ⟨hEq, _⟩ := hTest
        subst t
        exact Relation.ReflGen.refl⟩
    · exact And.left

/-- The red-blue after-filter is local. -/
instance isLocal_after : IsLocal (after (h := h)) :=
  inferInstanceAs (IsLocal (before (h := h)))

/-- The before component of the red-blue guarantee is local. -/
instance isLocal_guarantee_before : IsLocal (guarantee (h := h)).before :=
  inferInstanceAs (IsLocal (before (h := h)))

/-- The after component of the red-blue guarantee is local. -/
instance isLocal_guarantee_after : IsLocal (guarantee (h := h)).after :=
  inferInstanceAs (IsLocal (after (h := h)))

omit readWrite in
/-- The RedBlue axiom requires arbitration between marked transactions to be visible. -/
theorem satisfies_iff_serialisable_comp_ar_comp_serialisable_le_vis :
    Satisfies ae guarantee ↔
      [h.Serialisable]ᵣ ∘ᵣ ae.ar ∘ᵣ [h.Serialisable]ᵣ ≤ ae.vis := by
  rfl

omit readWrite in
/-- The RedBlue co-axiom orders nonidentity anti-visibility edges between marked transactions. -/
theorem cosatisfies_iff_serialisable_comp_antiVis_comp_serialisable_sdiff_eq_le_ar :
    Cosatisfies ae guarantee ↔
      ([h.Serialisable]ᵣ ∘ᵣ ae.antiVis ∘ᵣ [h.Serialisable]ᵣ) \ Eq ≤ ae.ar := by
  rfl

/-- Every protected anti-dependency respects arbitration in a causal red-blue execution. -/
theorem protect_rw_le_ar (x : readWrite.Var)
    (hCausal : ae.IsCausal) (hRB : Satisfies ae guarantee) :
    protect ae (ae.rw x) ≤ ae.ar := by
  unfold protect
  extract_lets wr
  calc
    _ = [h.Serialisable]ᵣ ∘ᵣ Relation.ReflTransGen wr ∘ᵣ ae.rw x ∘ᵣ
        Relation.ReflTransGen wr ∘ᵣ [h.Serialisable]ᵣ := rfl
    _ ≤ [h.Serialisable]ᵣ ∘ᵣ Relation.ReflTransGen ae.vis ∘ᵣ ae.rw x ∘ᵣ
        Relation.ReflTransGen ae.vis ∘ᵣ [h.Serialisable]ᵣ := by
      gcongr <;> exact iSup_wr_le_vis ae
    _ ≤ [h.Serialisable]ᵣ ∘ᵣ Relation.ReflGen ae.vis ∘ᵣ ae.rw x ∘ᵣ
        Relation.ReflGen ae.vis ∘ᵣ [h.Serialisable]ᵣ := by
      gcongr <;> (
        let : IsTrans _ ae.vis := hCausal
        rw [Relation.reflTransGen_eq_reflGen]
      )
    _ = [h.Serialisable]ᵣ ∘ᵣ Relation.ReflGen ae.vis ∘ᵣ (ae.rw x \ Eq) ∘ᵣ
        Relation.ReflGen ae.vis ∘ᵣ [h.Serialisable]ᵣ := by
      congr
      rw [rw_sdiff_eq_self ae x]
    _ ≤ [h.Serialisable]ᵣ ∘ᵣ Relation.ReflGen ae.vis ∘ᵣ (ae.antiVis \ Eq) ∘ᵣ
        Relation.ReflGen ae.vis ∘ᵣ [h.Serialisable]ᵣ := by
      gcongr
      exact rw_le_antiVis ae x
    _ = [h.Serialisable]ᵣ ∘ᵣ (Relation.ReflGen ae.vis ∘ᵣ (ae.antiVis \ Eq)) ∘ᵣ
        Relation.ReflGen ae.vis ∘ᵣ [h.Serialisable]ᵣ := by
      simp [Relation.comp_assoc]
    _ ≤ [h.Serialisable]ᵣ ∘ᵣ (ae.antiVis \ Eq) ∘ᵣ
        Relation.ReflGen ae.vis ∘ᵣ [h.Serialisable]ᵣ := by
      gcongr
      exact causal_antiVis_sdiff_eq_left_absorb ae hCausal
    _ ≤ [h.Serialisable]ᵣ ∘ᵣ ((ae.antiVis \ Eq) ∘ᵣ Relation.ReflGen ae.vis) ∘ᵣ
        [h.Serialisable]ᵣ := by
      simp [Relation.comp_assoc]
    _ ≤ [h.Serialisable]ᵣ ∘ᵣ (ae.antiVis \ Eq) ∘ᵣ [h.Serialisable]ᵣ := by
      gcongr
      exact causal_antiVis_sdiff_eq_right_absorb ae hCausal
    _ = ([h.Serialisable]ᵣ ∘ᵣ ae.antiVis ∘ᵣ [h.Serialisable]ᵣ) \ Eq := by
      rw [← comp_diagonalTest_sdiff_eq_sdiff_comp_diagonalTest,
        diagonalTest_comp_sdiff_eq_sdiff_diagonalTest_comp]
    _ ≤ ae.ar := by
      exact (cosatisfies_iff_serialisable_comp_antiVis_comp_serialisable_sdiff_eq_le_ar ae).mp
        (cosatisfies_of_satisfies ae guarantee hRB)

/-- The protected union of all anti-dependencies respects arbitration in a
causal red-blue execution. -/
theorem protect_iSup_rw_le_ar (hCausal : ae.IsCausal)
    (hRB : Satisfies ae guarantee) :
    let rw := ⨆ x : readWrite.Var, ae.rw x
    protect ae rw ≤ ae.ar := by
  intro rw
  calc
    _ = protect ae rw := rfl
    _ = ⨆ x : readWrite.Var, protect ae (ae.rw x) :=
      protect_iSup ae (fun x => ae.rw x)
    _ ≤ ae.ar := iSup_le (fun x ↦ protect_rw_le_ar ae x hCausal hRB)

/-- WR, WW, and protected RW dependencies are jointly included in arbitration.
Each dependency relation is the union over all variables. -/
theorem dependency_criterion_le_ar (hCausal : ae.IsCausal)
    (hRB : Satisfies ae guarantee) :
    let wr := ⨆ x : readWrite.Var, ae.wr x
    let ww := ⨆ x : readWrite.Var, ae.ww x
    let rw := ⨆ x : readWrite.Var, ae.rw x
    wr ⊔ ww ⊔ protect ae rw ≤ ae.ar := by
  intro wr ww rw
  calc
    _ = wr ⊔ ww ⊔ protect ae rw := rfl
    _  ≤ ae.ar ⊔ ae.ar ⊔ ae.ar := by
      gcongr
      · exact le_trans (iSup_wr_le_vis ae) ae.vis_in_ar
      · exact iSup_ww_le_ar ae
      · exact protect_iSup_rw_le_ar ae hCausal hRB
    _ = ae.ar := by simp only [sup_idem]

/-- WR, WW, and protected RW dependencies cannot form a cycle in a causal
red-blue execution. Each dependency relation is the union over all variables. -/
theorem dependency_criterion_inf_eq_le_bot (hCausal : ae.IsCausal)
    (hRB : Satisfies ae guarantee) :
    let wr := ⨆ x : readWrite.Var, ae.wr x
    let ww := ⨆ x : readWrite.Var, ae.ww x
    let rw := ⨆ x : readWrite.Var, ae.rw x
    (wr ⊔ ww ⊔ protect ae rw)⁺ ⊓ Eq ≤ ⊥ := by
  intro wr ww rw
  calc
    _ = (wr ⊔ ww ⊔ protect ae rw)⁺ ⊓ Eq := rfl
    _ ≤ ae.ar⁺ ⊓ Eq := by
      gcongr
      exact dependency_criterion_le_ar ae hCausal hRB
    _ ≤ ae.ar ⊓ Eq := by
      gcongr
      exact transGen_ar_le_ar ae
    _ ≤ ⊥ := by
      exact ar_inf_eq_le_bot ae

end RedBlue
end AlgebraicLaws
