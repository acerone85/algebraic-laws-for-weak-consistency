/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.ConsistencyGuarantees
public import AlgebraicLaws.Laws.Dependencies
public import AlgebraicLaws.Laws.AbstractExecutions
public import AlgebraicLaws.Laws.Coaxioms
public import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Update atomicity

The per-variable relation transformers for update atomicity (UA) and their
consequence that every write-write dependency is visible. These definitions
are shared by snapshot isolation and parallel snapshot isolation.
-/

public section

namespace AlgebraicLaws
namespace UpdateAtomic

open AbstractExecution

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable {h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}

variable [readWrite : ReadWriteBehaviour Behaviour]
variable (ae : AbstractExecution h)

/-- The filter selecting writers of `x` before arbitration in the update-atomicity axiom. -/
@[expose]
def before (x : readWrite.Var) : SpecificationFunction (Tx := h.transactions) := fun _ ↦ [h.Writes x]ᵣ

/-- The filter selecting writers of `x` after arbitration in the update-atomicity axiom. -/
@[expose]
def after (x : readWrite.Var) : SpecificationFunction (Tx := h.transactions) := fun _ ↦ [h.Writes x]ᵣ

/-- The update-atomicity consistency guarantee. -/
@[expose]
def guarantee (x : readWrite.Var) : ConsistencyGuarantee (Tx := h.transactions) where
  before := before x
  after := after x

/-- The update-atomicity before-filter is local. -/
instance isLocal_before (x : readWrite.Var) : IsLocal (before (h := h) x) where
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

/-- The update-atomicity after-filter is local. -/
instance isLocal_after (x : readWrite.Var) : IsLocal (after (h := h) x) :=
  inferInstanceAs (IsLocal (before (h := h) x))

/-- The before component of the update-atomicity guarantee is local. -/
instance isLocal_guarantee_before (x : readWrite.Var) : IsLocal (guarantee (h := h) x).before :=
  inferInstanceAs (IsLocal (before (h := h) x))

/-- The after component of the update-atomicity guarantee is local. -/
instance isLocal_guarantee_after (x : readWrite.Var) : IsLocal (guarantee (h := h) x).after :=
  inferInstanceAs (IsLocal (after (h := h) x))

/-- The update-atomicity axiom for `x` is precisely visibility of its write order. -/
theorem satisfies_iff_ww_le_vis (x : readWrite.Var) :
    Satisfies ae (guarantee x) ↔ ae.ww x ≤ ae.vis := by
  dsimp only [Satisfies, guarantee, before, after]
  rw [writes_comp_ar_comp_writes_eq_ww]

/-- The update-atomicity co-axiom orders nonidentity anti-visibility edges
between writers of the same variable. -/
theorem cosatisfies_iff_writes_comp_antiVis_comp_writes_sdiff_eq_le_ar (x : readWrite.Var) :
    Cosatisfies ae (guarantee x) ↔
      ([h.Writes x]ᵣ ∘ᵣ ae.antiVis ∘ᵣ [h.Writes x]ᵣ) \ Eq ≤ ae.ar := by
  rfl

/-- Update atomicity for all variables is precisely visibility of the union of write orders. -/
theorem forall_satisfies_iff_iSup_ww_le_vis :
    (∀ x : readWrite.Var, Satisfies ae (guarantee x)) ↔
      (⨆ x : readWrite.Var, ae.ww x) ≤ ae.vis := by
  constructor
  · intro hSatisfies
    apply iSup_le
    intro x
    exact (satisfies_iff_ww_le_vis ae x).mp (hSatisfies x)
  · intro hWwLeVis x
    apply (satisfies_iff_ww_le_vis ae x).mpr
    exact le_trans (le_iSup (fun x : readWrite.Var ↦ ae.ww x) x) hWwLeVis

/-- Update atomicity for `x` makes every write-write dependency on `x` visible. -/
theorem ua_axiom_per_var (x : readWrite.Var) (hSatisfies : Satisfies ae (guarantee x)) :
    ae.ww x ≤ ae.vis := by
  calc
    _ = ae.ww x := rfl
    _ = [h.Writes x]ᵣ ∘ᵣ ae.ww x ∘ᵣ [h.Writes x]ᵣ := by
      rw [writes_comp_ww_comp_writes_eq_ww _ x]
    _ ≤ [h.Writes x]ᵣ ∘ᵣ ae.ar ∘ᵣ [h.Writes x]ᵣ := by
      gcongr
      exact ww_le_ar _ x
    _ ≤ ae.vis := by
      exact hSatisfies

/-- Per-variable update atomicity makes every write-write dependency visible. -/
theorem ua_axiom (hSatisfies : ∀ x : readWrite.Var, Satisfies ae (guarantee x)) :
    let ww := ⨆ x : readWrite.Var, ae.ww x
    ww ≤ ae.vis := by
  intro ww
  calc
    _ = ww := rfl
    _ = ⨆ x : readWrite.Var, ae.ww x := rfl
    _ ≤ ⨆ _ : readWrite.Var, ae.vis := by
      apply iSup_mono
      intro x
      exact ua_axiom_per_var ae x (hSatisfies x)
    _ ≤ ae.vis := by
      exact iSup_const_le

/-- Under update atomicity for `x`, both WR and WW dependencies on `x` are visible. -/
theorem ua_wr_sup_ww_le_vis (x : readWrite.Var) (hSatisfies : Satisfies ae (guarantee x)) :
    ae.wr x ⊔ ae.ww x ≤ ae.vis := by
  calc
    _ = ae.wr x ⊔ ae.ww x := rfl
    _ ≤ ae.vis ⊔ ae.ww x := by
      gcongr
      exact wr_le_vis _ x
    _ ≤ ae.vis ⊔ ae.vis := by
      gcongr
      exact ua_axiom_per_var ae x hSatisfies
    _ = ae.vis := by
      rw [sup_idem]

/-- Under update atomicity for every variable, the unions of WR and WW lie in visibility. -/
theorem ua_iSup_wr_sup_iSup_ww_le_vis
    (hSatisfies : ∀ x : readWrite.Var, Satisfies ae (guarantee x)) :
    let wr := ⨆ (x : readWrite.Var), ae.wr x
    let ww := ⨆ (x : readWrite.Var), ae.ww x
    wr ⊔ ww ≤ ae.vis := by
  intro wr ww
  calc
    _ = wr ⊔ ww := rfl
    _ = (⨆ x : readWrite.Var, ae.wr x) ⊔ (⨆ x : readWrite.Var, ae.ww x) := rfl
    _ = ⨆ x : readWrite.Var, ae.wr x ⊔ ae.ww x := by rw [iSup_sup_eq]
    _ ≤ ⨆ x : readWrite.Var, ae.vis := by
      apply iSup_mono
      intro x
      exact ua_wr_sup_ww_le_vis ae x (hSatisfies x)
    _ ≤ ae.vis := by
      apply (iSup_le_iff).mpr
      exact fun _ ↦ le_refl ae.vis

/-- Under update atomicity, an anti-dependency whose source writes the same variable
is a write dependency. -/
theorem writes_comp_rw_le_ww (x : readWrite.Var)
    (hSatisfies : Satisfies ae (guarantee x)) :
    [h.Writes x]ᵣ ∘ᵣ ae.rw x ≤ ae.ww x := by
  calc
    _ = [h.Writes x]ᵣ ∘ᵣ ae.rw x := rfl
    _ = ([h.Writes x]ᵣ ∘ᵣ [h.Writes x]ᵣ) ∘ᵣ ae.rw x := by
      congr
      rw [diagonalTest_idem]
    _ = ([h.Writes x]ᵣ ∘ᵣ [h.Writes x]ᵣ) ∘ᵣ (ae.rw x ∘ᵣ [h.Writes x]ᵣ) := by
      congr
      rw [rw_comp_writes_eq_rw]
    _ = ([h.Writes x]ᵣ ∘ᵣ [h.Writes x]ᵣ) ∘ᵣ ae.rw x ∘ᵣ ([h.Writes x]ᵣ ∘ᵣ [h.Writes x]ᵣ) := by
      congr
      rw [diagonalTest_idem]
    _ = ([h.Writes x]ᵣ ∘ᵣ [h.Writes x]ᵣ) ∘ᵣ (ae.rw x \ Eq) ∘ᵣ ([h.Writes x]ᵣ ∘ᵣ [h.Writes x]ᵣ) := by
      congr
      rw [rw_sdiff_eq_self]
    _ = [h.Writes x]ᵣ ∘ᵣ (([h.Writes x]ᵣ ∘ᵣ ae.rw x ∘ᵣ [h.Writes x]ᵣ) \ Eq) ∘ᵣ [h.Writes x]ᵣ := by
      simp only [
        diagonalTest_comp_sdiff_eq_sdiff_diagonalTest_comp,
        comp_diagonalTest_sdiff_eq_sdiff_comp_diagonalTest,
        Relation.comp_assoc
      ]
    _ ≤ [h.Writes x]ᵣ ∘ᵣ (([h.Writes x]ᵣ ∘ᵣ ae.antiVis ∘ᵣ [h.Writes x]ᵣ) \ Eq) ∘ᵣ [h.Writes x]ᵣ := by
      gcongr
      exact rw_le_antiVis ae x
    _ ≤ [h.Writes x]ᵣ ∘ᵣ ae.ar ∘ᵣ [h.Writes x]ᵣ := by
      gcongr
      exact cosatisfies_of_satisfies _ (guarantee x) hSatisfies
    _ = ae.ww x := by
      exact writes_comp_ar_comp_writes_eq_ww _ x

/-- Under update atomicity, a write dependency followed by an anti-dependency
on the same variable factors through two write dependencies. -/
theorem ww_comp_rw_le_ww_comp_ww (x : readWrite.Var)
    (hSatisfies : Satisfies ae (guarantee x)) :
    ae.ww x ∘ᵣ ae.rw x ≤ ae.ww x ∘ᵣ ae.ww x := by
  calc
    _ = ae.ww x ∘ᵣ ae.rw x := rfl
    _ = (ae.ww x ∘ᵣ [h.Writes x]ᵣ) ∘ᵣ ae.rw x := by
      congr
      rw [ww_comp_writes_eq_ww]
    _ ≤ ae.ww x ∘ᵣ ae.ww x := by
      rw [Relation.comp_assoc]
      gcongr
      exact writes_comp_rw_le_ww ae _ hSatisfies

/-- Under update atomicity, write dependencies absorb following anti-dependencies
on the same variable. -/
theorem ww_comp_rw_le_ww (x : readWrite.Var)
    (hSatisfies : Satisfies ae (guarantee x)) :
    ae.ww x ∘ᵣ ae.rw x ≤ ae.ww x := by
  calc
    _ = ae.ww x ∘ᵣ ae.rw x := rfl
    _ ≤ ae.ww x ∘ᵣ ae.ww x := by
      exact ww_comp_rw_le_ww_comp_ww ae x hSatisfies
    _ ≤ ae.ww x := by
      exact ww_comp_ww_le_ww ae x

end UpdateAtomic
end AlgebraicLaws
