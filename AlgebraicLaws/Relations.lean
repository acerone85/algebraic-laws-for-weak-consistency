/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import Mathlib.Basic.Rel
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Relations

General relation definitions, composition notation, and closure lemmas.
This module is independent of histories and execution models.
-/

public section

namespace AlgebraicLaws

/-- A function mapping binary relations on a carrier to binary relations on that carrier. -/
abbrev RelationFunction {Tx : Type u} := Rel Tx Tx → Rel Tx Tx

scoped infixr:80 " ∘ᵣ " => Relation.Comp

/-- Reflexive closure preserves binary unions of relations. -/
theorem reflGen_sup.{u} {α : Type u} (r₁ r₂ : Rel α α) :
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

/-- The identity relation restricted to elements satisfying `p`. -/
@[expose]
def diagonalTest.{u} {α : Type u} (p : α → Prop) : α → α → Prop :=
  fun x y => x = y ∧ p x

scoped notation:max "[" p "]ᵣ" => diagonalTest p

variable {α : Type u}

/-- Testing the always-true predicate gives the identity relation. -/
theorem diagonalTest_top : [(⊤ : α → Prop)]ᵣ = Eq := by
  ext x y
  constructor
  · intro ⟨hEq, _⟩
    exact hEq
  · intro hEq
    constructor
    · exact hEq
    · simp

/-- Testing the always-false predicate gives the empty relation. -/
theorem diagonalTest_bot : [(⊥ : α → Prop)]ᵣ = ⊥ := by
  ext x y
  constructor
  · intro ⟨_, hFalse⟩
    exact hFalse
  · intro hBot
    simp at hBot

/-- A diagonal test on the source leaves a relation unchanged when every source satisfies it. -/
theorem diagonalTest_comp_eq_self (r : Rel α α) (p : α → Prop) (h : ∀ x y : α, r x y → p x) :
    [p]ᵣ ∘ᵣ r = r := by
  ext x y
  constructor
  · intro hComp
    have ⟨z, ⟨⟨hEqXZ, _⟩, hRZy⟩⟩ := hComp
    rw [hEqXZ]
    exact hRZy
  · intro hRXY
    have hPX : p x := h x y hRXY
    exists x

/-- A source selected by a diagonal test satisfies its predicate. -/
theorem of_diagonalTest_comp (p : α → Prop) :
    ∀ (r : Rel α α) (x y : α), ([p]ᵣ ∘ᵣ r) x y → p x := by
  intro r x y ⟨z, ⟨⟨_, hP⟩, _⟩⟩
  exact hP

/-- A target selected by a diagonal test satisfies its predicate. -/
theorem of_comp_diagonalTest (p : α → Prop) :
    ∀ (r : Rel α α) (x y : α), (r ∘ᵣ [p]ᵣ) x y → p y := by
  intro r x y ⟨z, ⟨_, ⟨hEq, hP⟩⟩⟩
  rw [← hEq]
  exact hP

/-- A target test commutes with subtraction of another relation. -/
theorem comp_diagonalTest_sdiff_eq_sdiff_comp_diagonalTest (r₁ r₂ : Rel α α) (p : α → Prop) :
    (r₁ ∘ᵣ [p]ᵣ) \ r₂ = (r₁ \ r₂) ∘ᵣ [p]ᵣ := by
  ext x y
  constructor
  · intro ⟨⟨z, ⟨hR1, hDiagonalP⟩⟩, hNotR2⟩
    have ⟨hEq, hP⟩ := hDiagonalP
    exists z
    constructor
    · constructor
      · exact hR1
      · rw [hEq]
        exact hNotR2
    · exact hDiagonalP
  · intro ⟨z, ⟨⟨hR1, hNotR2⟩, hDiagonalP⟩⟩
    constructor
    · exists z
    · obtain ⟨hEq, _⟩ := hDiagonalP
      rw [← hEq]
      exact hNotR2

/-- A source test commutes with subtraction of another relation. -/
theorem diagonalTest_comp_sdiff_eq_sdiff_diagonalTest_comp (r₁ r₂ : Rel α α) (p : α → Prop) :
    ([p]ᵣ ∘ᵣ r₁) \ r₂ = [p]ᵣ ∘ᵣ (r₁ \ r₂) := by
  ext x y
  constructor
  · intro ⟨⟨z, ⟨hP, hR1⟩⟩, hNotR2⟩
    exists z
    constructor
    · exact hP
    · constructor
      · exact hR1
      · obtain ⟨hEq, _⟩ := hP
        rw [← hEq]
        exact hNotR2
  · intro ⟨z, ⟨hP, ⟨hR1, hNotR2⟩⟩⟩
    constructor
    · exists z
    · obtain ⟨hEq, _⟩ := hP
      rw [hEq]
      exact hNotR2

/-- A diagonal test on the target leaves a relation unchanged when every target satisfies it. -/
theorem comp_diagonalTest_eq_self (r : Rel α α) (p : α → Prop) (h : ∀ x y : α, r x y → p y) :
    r ∘ᵣ [p]ᵣ = r := by
  ext x y
  constructor
  · intro ⟨z, ⟨hRXZ, ⟨hEqZY, hPY⟩⟩⟩
    rw [hEqZY] at hRXZ
    exact hRXZ
  · intro hRXY
    exists y
    constructor
    · exact hRXY
    · constructor
      · rfl
      · exact h x y hRXY

/-- Removing identity edges from an irreflexive relation leaves it unchanged. -/
theorem sdiff_eq_self_of_irrefl (r : Rel α α) (hIrrefl : Std.Irrefl r) :
    r \ Eq = r := by
  ext x y
  constructor
  · intro ⟨hR, _⟩
    exact hR
  · intro hR
    constructor
    · exact hR
    · have hNotRXX := hIrrefl.irrefl x
      intro hEq
      nth_rw 2 [hEq] at hNotRXX
      exact hNotRXX hR

/-- Composition distributes over a union in its right operand. -/
theorem comp_sup (r₁ r₂ r₃ : Rel α α) :
    r₁ ∘ᵣ (r₂ ⊔ r₃) = (r₁ ∘ᵣ r₂) ⊔ (r₁ ∘ᵣ r₃) := by
  ext x y
  constructor
  · intro ⟨z, ⟨hR1XZ, hR2CupR3ZY⟩⟩
    rcases hR2CupR3ZY with hR2ZY | hR3ZY
    · left
      exists z
    · right
      exists z
  · intro hSup
    rcases hSup with ⟨z, ⟨hR1, hR2⟩⟩ | ⟨z, ⟨hR1, hR3⟩⟩
    · exists z
      constructor
      · exact hR1
      · left
        exact hR2
    · exists z
      constructor
      · exact hR1
      · right
        exact hR3

/-- Composition distributes over an indexed union in its right operand. -/
theorem comp_iSup {ι : Type v} (r : Rel α α) (s : ι → Rel α α) :
    r ∘ᵣ (⨆ i, s i) = ⨆ i, r ∘ᵣ s i := by
  ext x y
  simp only [Relation.Comp, iSup_apply, iSup_Prop_eq]
  constructor
  · rintro ⟨z, hR, i, hS⟩
    exact ⟨i, z, hR, hS⟩
  · rintro ⟨i, z, hR, hS⟩
    exact ⟨z, hR, i, hS⟩

/-- Composition distributes over an indexed union in its left operand. -/
theorem iSup_comp {ι : Type v} (r : ι → Rel α α) (s : Rel α α) :
    (⨆ i, r i) ∘ᵣ s = ⨆ i, r i ∘ᵣ s := by
  ext x y
  simp only [Relation.Comp, iSup_apply, iSup_Prop_eq]
  constructor
  · rintro ⟨z, ⟨i, hR⟩, hS⟩
    exact ⟨i, z, hR, hS⟩
  · rintro ⟨i, z, hR, hS⟩
    exact ⟨z, ⟨i, hR⟩, hS⟩

/-- Composition distributes over a union in its left operand. -/
theorem sup_comp (r₁ r₂ r₃ : Rel α α) :
    (r₁ ⊔ r₂) ∘ᵣ r₃ = (r₁ ∘ᵣ r₃) ⊔ (r₂ ∘ᵣ r₃) := by
  ext x y
  constructor
  · intro ⟨z, ⟨hR1SupR2, hR3⟩⟩
    rcases hR1SupR2 with hR1 | hR2
    · left
      exists z
    · right
      exists z
  · intro hSup
    rcases hSup with ⟨z, ⟨hR1, hR3⟩⟩ | ⟨z, ⟨hR2, hR3⟩⟩
    · exists z
      constructor
      · left
        exact hR1
      · exact hR3
    · exists z
      constructor
      · right
        exact hR2
      · exact hR3

/-- Composition with an intersection is contained in the intersection of the compositions. -/
theorem comp_inf_le (r₁ r₂ r₃ : Rel α α) :
    r₁ ∘ᵣ (r₂ ⊓ r₃) ≤ (r₁ ∘ᵣ r₂) ⊓ (r₁ ∘ᵣ r₃) := by
  intro x y ⟨z, ⟨hR1, ⟨hR2, hR3⟩⟩⟩
  constructor <;> exists z

/-- An intersection followed by composition is contained in both compositions. -/
theorem inf_comp_le (r₁ r₂ r₃ : Rel α α) :
    (r₁ ⊓ r₂) ∘ᵣ r₃ ≤ (r₁ ∘ᵣ r₃) ⊓ (r₂ ∘ᵣ r₃) := by
  intro x y ⟨z, ⟨⟨hR1, hR2⟩, hR3⟩⟩
  constructor <;> exists z

scoped postfix:max "ᵀ" => flip

/-- A diagonal test is equal to its converse. -/
theorem diagonalTest_eq_diagonalTest_flip (p : α → Prop) : [p]ᵣ = [p]ᵣᵀ := by
  ext x y
  constructor
  · intro ⟨hEq, hP⟩
    unfold flip
    constructor
    · rw [hEq]
    · rw [← hEq]
      exact hP
  · intro ⟨hEq, hP⟩
    rw [hEq]
    constructor
    · rfl
    · rw [← hEq]
      exact hP

/-- Every diagonal test is contained in the identity relation. -/
theorem diagonalTest_le_eq (p : α → Prop) : [p]ᵣ ≤ Eq := by
  intro x y ⟨hEq, _⟩
  exact hEq

/-- Testing a conjunction is equivalent to composing the two diagonal tests. -/
theorem diagonalTest_inf_eq_comp (p q : α → Prop) :
    [p ⊓ q]ᵣ = [p]ᵣ ∘ᵣ [q]ᵣ := by
  ext x y
  constructor
  · intro ⟨hEq, ⟨hP, hQ⟩⟩
    exists y
    constructor
    · exact And.intro hEq hP
    · rw [← hEq]
      exact And.intro rfl hQ
  · intro ⟨z, ⟨⟨hEqXZ, hP⟩, ⟨hEqYZ, hQ⟩⟩⟩
    rw [← hEqYZ]
    constructor
    · exact hEqXZ
    · constructor
      · exact hP
      · rw [hEqXZ]
        exact hQ

/-- A target test commutes with intersection with another relation. -/
theorem comp_diagonalTest_inf_eq_inf_comp_diagonalTest (r₁ r₂ : Rel α α) (p : α → Prop) :
    (r₁ ∘ᵣ [p]ᵣ) ⊓ r₂ = (r₁ ⊓ r₂) ∘ᵣ [p]ᵣ := by
  ext x y
  constructor
  · intro ⟨⟨z, ⟨hR1, ⟨hEq, hP⟩⟩⟩, hR2⟩
    exists z
    constructor
    · rw [← hEq] at hR2
      exact And.intro hR1 hR2
    · exact And.intro hEq hP
  · intro ⟨z, ⟨⟨hR1, hR2⟩, ⟨hEq, hP⟩⟩⟩
    constructor
    · rw [← hEq]
      exists z
    · rw [← hEq]
      exact hR2

/-- A source test commutes with intersection with another relation. -/
theorem diagonalTest_comp_inf_eq_diagonalTest_inf_comp (r₁ r₂ : Rel α α) (p : α → Prop) :
    ([p]ᵣ ∘ᵣ r₁) ⊓ r₂ = [p]ᵣ ∘ᵣ (r₁ ⊓ r₂) := by
  ext x y
  constructor
  · intro ⟨⟨z, ⟨⟨hEq, hP⟩, hR1⟩⟩, hR2⟩
    exists x
    · constructor
      · exact And.intro rfl hP
      · rw [← hEq] at hR1
        exact And.intro hR1 hR2
  · intro ⟨z, ⟨⟨hEq, hP⟩, ⟨hR1, hR2⟩⟩⟩
    constructor
    · exists z
    · rw [hEq]
      exact hR2

/-- Taking the converse commutes with taking the complement of a relation. -/
theorem compl_flip_eq_flip_compl (r : Rel α α) : (rᶜ)ᵀ = (rᵀ)ᶜ := by
  ext x y
  constructor
  · intro hNotRXY hRYX
    exact hNotRXY hRYX
  · intro hNotRYX hRXY
    exact hNotRYX hRXY

/-- Removing identity edges gives the same relation before and after reflexive closure. -/
theorem sdiff_eq_reflGen_sdiff_eq (r : Rel α α) :
    r \ Eq = (Relation.ReflGen r) \ Eq := by
  ext x y
  constructor
  · intro ⟨hR, hNeq⟩
    constructor
    · apply (Relation.reflGen_iff r _ _).mpr
      right
      exact hR
    · exact hNeq
  · intro ⟨hReflGen, hNeq⟩
    rcases (Relation.reflGen_iff r _ _).mp hReflGen with hEq | hR
    · rw [hEq] at hNeq
      exact False.elim (hNeq rfl)
    · exact And.intro hR hNeq

/-- Relation composition is monotone in both arguments. -/
@[gcongr]
theorem comp_mono
    {r r' : Rel α β} {s s' : Rel β γ}
    (hr : r ≤ r') (hs : s ≤ s') :
    r ∘ᵣ s ≤ r' ∘ᵣ s' := by
  intro x y ⟨z, ⟨hR, hS⟩⟩
  exists z
  exact And.intro (hr x z hR) (hs z y hS)

/-- A relation has no identity edges exactly when excluding identity leaves it unchanged. -/
theorem inf_eq_le_bot_to_sdiff_eq_self (r : Rel α α) :
    r ⊓ Eq ≤ ⊥ ↔ r \ Eq = r := by
  constructor
  · intro h
    ext x y
    constructor
    · intro ⟨hR, _⟩
      exact hR
    · intro hR
      constructor
      · exact hR
      · intro hEq
        exact h x y (And.intro hR hEq)
  · intro hRSdiffEq x y ⟨hR, hEq⟩
    rw [← hRSdiffEq] at hR
    have ⟨_, hNeq⟩ := hR
    exact hNeq hEq

/-- The reflexive closure of a relation is its union with equality. -/
theorem reflGen_eq_eq_sup (r : Rel α α) :
    Relation.ReflGen r = Eq ⊔ r := by
  ext x y
  simp only [Relation.reflGen_iff, Pi.sup_apply, eq_comm]
  rfl

/-- Composing a reflexive closure on the left allows either an identity step
or a step in the original relation. -/
theorem reflGen_comp_eq_sup (r s : Rel α α) :
    Relation.ReflGen r ∘ᵣ s = s ⊔ (r ∘ᵣ s) := by
  rw [reflGen_eq_eq_sup, sup_comp, Relation.eq_comp]

/-- Composing a reflexive closure on the right allows either an identity step
or a step in the original relation. -/
theorem comp_reflGen_eq_sup (r s : Rel α α) :
    r ∘ᵣ Relation.ReflGen s = r ⊔ (r ∘ᵣ s) := by
  rw [reflGen_eq_eq_sup, comp_sup, Relation.comp_eq]

/-- A diagonal test is idempotent under relation composition. -/
theorem diagonalTest_idem (p : α → Prop) :
    [p]ᵣ ∘ᵣ [p]ᵣ = [p]ᵣ := by
  ext x y
  constructor
  · intro ⟨z, ⟨hPXZ, hPZY⟩⟩
    rw [And.left hPXZ]
    exact hPZY
  · intro hPXY
    exists y
    have hPY := And.right hPXY
    rw [And.left hPXY] at hPY
    apply And.intro hPXY
    exact And.intro rfl hPY

/-- Prepending a diagonal test can only restrict a relation. -/
theorem diagonalTest_comp_le (p : α → Prop) (r : Rel α α) :
    [p]ᵣ ∘ᵣ r ≤ r := by
  calc
    _ = [p]ᵣ ∘ᵣ r := rfl
    _ ≤ Eq ∘ᵣ r := by
      gcongr
      exact diagonalTest_le_eq p
    _ ≤ r := by rw [Relation.eq_comp]

scoped postfix:max "⁺" => Relation.TransGen

/-- Transitive closure is monotone with respect to relation inclusion. -/
@[gcongr]
theorem transGen_mono {r s : Rel α α} (hRLeS : r ≤ s) :
    r⁺ ≤ s⁺ := by
  intro x y hRXY
  induction hRXY with
  | single hRXY =>
      exact Relation.TransGen.single (hRLeS _ _ hRXY)
  | @tail z y hRTransXZ hRZY ihSTransXZ =>
      apply Relation.TransGen.tail
      · exact ihSTransXZ
      · exact hRLeS _ _ hRZY

/-- Reflexive transitive closure is monotone with respect to relation inclusion. -/
@[gcongr]
theorem reflTransGen_mono {r s : Rel α α} (hRLeS : r ≤ s) :
    Relation.ReflTransGen r ≤ Relation.ReflTransGen s := by
  intro x y hRXY
  induction hRXY with
  | refl => refine .refl
  | @tail z y hRStarXZ hRZY ih =>
      refine .tail (b := z) ?_ ?_
      · exact ih
      · exact hRLeS z y hRZY

/-- A nonempty path is a single edge or an edge followed by a nonempty path. -/
theorem transGen_eq_sup_comp_transGen {r : Rel α α} :
    r⁺ = r ⊔ (r ∘ᵣ r⁺) := by
  ext x y
  constructor
  · intro hRTransXY
    cases hRTransXY using Relation.TransGen.head_induction_on with
    | single hRAY =>
        exact Or.intro_left _ hRAY
    | @head a c hRAC hRTransCY =>
        right
        exists c
  · rintro (hR | hRCompRTransxy)
    · refine .single ?_
      exact hR
    · obtain ⟨z, ⟨hRXZ, hRTransZY⟩⟩ := hRCompRTransxy
      refine .head (b := z) ?_ ?_
      · exact hRXZ
      · exact hRTransZY

/-- A reflexive transitive path is an identity step or a nonempty path. -/
theorem reflTransGen_eq_eq_sup_transGen {r : Rel α α} :
    Relation.ReflTransGen r = Eq ⊔ r⁺ := by
  ext x y
  constructor
  · intro hReflTransGenXY
    induction hReflTransGenXY with
    | refl =>
        left
        rfl
    | @tail z y hReflTransGenXZ hRZY ihEqCompTransXZ =>
        right
        rcases ihEqCompTransXZ with hEqXZ | hRTransXZ
        · rw [hEqXZ]
          refine .single ?_
          exact hRZY
        · refine .tail (b := z) ?_ ?_
          · exact hRTransXZ
          · exact hRZY
  · rintro (hEqXY | hTransXY)
    · rw [hEqXY]
    · apply Relation.transGen_le_reflTransGen (r := r)
      exact hTransXY

/-- An edge followed by a reflexive transitive path is exactly a nonempty path. -/
theorem comp_reflTransGen_eq_transGen (r : Rel α α) :
    r ∘ᵣ Relation.ReflTransGen r = r⁺ := by
  ext x y
  constructor
  · intro ⟨z, ⟨hR, hReflTransGen⟩⟩
    induction hReflTransGen with
    | refl => exact Relation.TransGen.single hR
    | tail hTransGen hR ih =>
      apply Relation.TransGen.tail
      · exact ih
      · exact hR
  · intro hRTransXY
    cases hRTransXY using Relation.TransGen.head_induction_on with
    | @single z hR =>
      exists y
    | @head a c hRTrans hR =>
      exists c
      apply And.intro hRTrans
      apply Relation.transGen_le_reflTransGen
      exact hR

/-- A reflexive transitive path followed by an edge is exactly a nonempty path. -/
theorem reflTransGen_comp_eq_transGen (r : Rel α α) :
    Relation.ReflTransGen r ∘ᵣ r = r⁺ := by
  ext x y
  constructor
  · intro ⟨z, ⟨hReflTransGenXZ, hRZY⟩⟩
    induction hReflTransGenXZ using Relation.ReflTransGen.head_induction_on with
    | refl =>
        refine .single ?_
        exact hRZY
    | @head b c hRBC hRTransGenCZ ih =>
        apply Relation.TransGen.head
        · exact hRBC
        · exact ih
  · intro hRTransXY
    cases hRTransXY with
    | single =>
        exists x
    | @tail z _ hRTransXZ hRZY =>
        exists z
        constructor
        · apply Relation.transGen_le_reflTransGen
          exact hRTransXZ
        · exact hRZY

/-- An initial `r` edge can be moved past alternating `s` and `r` paths
by exchanging the order of the repeated composition. -/
theorem comp_reflTransGen_slide (r s : Rel α α) :
    r ∘ᵣ Relation.ReflTransGen (s ∘ᵣ r) = (Relation.ReflTransGen (r ∘ᵣ s)) ∘ᵣ r := by
  ext x y
  constructor
  · intro ⟨z, ⟨hRXZ, hReflTransGenZY⟩⟩
    induction hReflTransGenZY with
    | refl =>
        exists x
    | @tail w y hReflTransGenSCompRZW hSCompRWY ih =>
        obtain ⟨u, ⟨hSWU, hRUY⟩⟩ := hSCompRWY
        exists u
        apply And.comm.mp
        apply And.intro hRUY
        obtain ⟨t, ⟨hReflTransGenRCompSXT, hRTW⟩⟩ := ih
        apply Relation.ReflTransGen.tail hReflTransGenRCompSXT
        exists w
  · intro ⟨z, ⟨hReflTransGenXZ, hRZY⟩⟩
    induction hReflTransGenXZ using Relation.ReflTransGen.head_induction_on with
    | refl =>
        exists y
    | @head x u hRCompSWU hReflTransGenRCompSUZ hRCompReflTransGenUY =>
        obtain ⟨w, ⟨hRXZ, hSWU⟩⟩ := hRCompSWU
        exists w
        apply And.intro hRXZ
        have ⟨t, ⟨hRUT, hReflTransGenTY⟩⟩ := hRCompReflTransGenUY
        apply Relation.ReflTransGen.head
        · exists u
        · exact hReflTransGenTY

/-- Alternating `r` and `s` edges, starting with `r` and ending with `s`,
form precisely the nonempty paths of `r ∘ᵣ s`. -/
theorem comp_reflTransGen_comp_eq_transGen (r s : Rel α α) :
    r ∘ᵣ Relation.ReflTransGen (s ∘ᵣ r) ∘ᵣ s = (r ∘ᵣ s)⁺ := by
  calc
    _ = Relation.ReflTransGen (r ∘ᵣ s) ∘ᵣ (r ∘ᵣ s) := by
      simp only [← Relation.comp_assoc, comp_reflTransGen_slide]
    _ = (r ∘ᵣ s)⁺ := by rw [reflTransGen_comp_eq_transGen]

@[gcongr]
theorem diagonalTest_mono {p q : α → Prop} (hPQ : p ≤ q) :
    [p]ᵣ ≤ [q]ᵣ := by
  intro s t ⟨hEq, hP⟩
  apply And.intro hEq
  exact hPQ s hP

theorem isTrans_iff_comp_le_self {r : Rel α α} :
  IsTrans α r ↔ r ∘ᵣ r ≤ r := by
  constructor
  · intro hTrans x y ⟨z, ⟨hRXZ, hRZY⟩⟩
    exact hTrans.trans x z y hRXZ hRZY
  · intro hComp
    constructor
    intro x y z hRXY hRYZ
    refine hComp x z ?_
    exists y

end AlgebraicLaws
