/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.ConsistencyModels
public import AlgebraicLaws.Model.AbstractExecutions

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
abbrev HistoryWitness :=
  Σ h : History (Tx := Tx) (Session := Session) Behaviour, AbstractExecution h

/-- A property of histories bundled with their abstract executions. -/
@[expose]
def ExecutionSpecification :=
  HistoryWitness (Tx := Tx) (Session := Session) (Behaviour := Behaviour) → Prop

/-- The consistency model admitting precisely the histories with an execution satisfying `es`.

No causality or last-write-wins condition is imposed unless it is part of `es`. -/
@[expose]
def modelOf (es : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)) :
  ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun h : History Behaviour ↦ ∃ ae : AbstractExecution h, es ⟨h, ae⟩

/-- Conjunction of execution specifications, requiring the same execution witness for both. -/
@[expose]
def compose (lhes rhes : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)) :
  ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨h, ae⟩ ↦ lhes ⟨h, ae⟩ ∧ rhes ⟨h, ae⟩

scoped infixr:80 " ⊕ₓ " => compose

/-- A shared execution witness gives a witness for each specification separately. -/
theorem compose_le_model_inf :
    ∀ lhes rhes : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour),
    modelOf (lhes ⊕ₓ rhes) ≤ modelOf lhes ⊓ modelOf rhes := by
  intro lhes rhes h hModelOfXPlus
  obtain ⟨ae, ⟨hLhes, hRhes⟩⟩ := hModelOfXPlus
  constructor <;> exists ae

/-- If some history admits distinct executions, model intersection need not admit
a shared witness for the two specifications. -/
theorem not_model_inf_le_compose
    (hNontrivial :
      ∃ h : History (Tx := Tx) (Session := Session) Behaviour,
        Nontrivial (AbstractExecution h)) :
    ∃ lhes rhes : ExecutionSpecification
        (Tx := Tx) (Session := Session) (Behaviour := Behaviour),
      ¬ (modelOf lhes ⊓ modelOf rhes ≤ modelOf (lhes ⊕ₓ rhes)) := by
  obtain ⟨h, hNontrivial⟩ := hNontrivial
  have ⟨ae1, ae2, hNeqAe1Ae2⟩ := hNontrivial.exists_pair_ne
  exists (fun hae ↦ hae = ⟨h, ae1⟩)
  exists (fun hae ↦ hae = ⟨h, ae2⟩)
  intro hLeq
  have hBot : modelOf ((fun hae ↦ hae = ⟨h, ae1⟩) ⊕ₓ fun hae ↦ hae = ⟨h, ae2⟩) ≤ ⊥ := by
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

/-- Some history admits distinct abstract executions exactly when the behaviour and
session types are nonempty and the transaction type has two distinct elements.

The reverse implication constructs a two-transaction history and executions
with the same arbitration but different visibility relations. -/
theorem exists_nontrivial_abstractExecution_iff :
    (∃ h : History (Tx := Tx) (Session := Session) Behaviour,
        Nontrivial (AbstractExecution h)) ↔ Nonempty Behaviour ∧ Nonempty Session ∧ Nontrivial Tx := by
  constructor
  · intro ⟨h, hNonTrivialAE⟩
    have ⟨ae1, ae2, hNeqAE1AE2⟩ := hNonTrivialAE.exists_pair_ne
    have hNonemptyTx : Nonempty h.transactions := by
      apply not_isEmpty_iff.mp
      intro hEmptyTX
      apply hNeqAE1AE2
      exact (AbstractExecution.subsingleton_of_isEmpty h hEmptyTX).allEq ae1 ae2
    apply And.intro (hNonemptyTx.map h.transactionBehaviour)
    apply And.intro (hNonemptyTx.map h.sessionOrder.sessionOf)
    refine @Function.Injective.nontrivial ↥h.transactions Tx ?_ Subtype.val Subtype.val_injective
    apply not_subsingleton_iff_nontrivial.mp
    intro hSubsingletonTx
    have hEqAE1AE2 := (AbstractExecution.subsingleton_of_subsingleton h hSubsingletonTx).allEq ae1 ae2
    exact hNeqAE1AE2 hEqAE1AE2
  · classical
    intro ⟨hNonEmptyBehaviour, ⟨hNonEmptySession, hNonTrivialTx⟩⟩
    have ⟨s, t, hNeqST⟩ := hNonTrivialTx.exists_pair_ne
    obtain ⟨behaviour⟩ := hNonEmptyBehaviour
    obtain ⟨session⟩ := hNonEmptySession
    refine ⟨{
      transactions := ({s, t} : Finset Tx)
      sessionOrder := {
        sessionOf := fun _ ↦ session
        so := fun s1 t1 ↦ s == s1 ∧ t == t1
        same_session := by simp
        strict_order := ?_
        comparable_in_session := ?_
      }
      transactionBehaviour := fun _ ↦ behaviour
    : History Behaviour }, ?_⟩
    · refine {
        toIrrefl := ?_
        trans := ?_
      }
      · constructor
        intro s' ⟨hEqS, hEqT⟩
        simp only [beq_iff_eq] at hEqS
        simp only [beq_iff_eq] at hEqT
        rw [← hEqT] at hEqS
        exact hNeqST hEqS
      · intro s' t' u' ⟨hEqSS', hEqTT'⟩ ⟨hEqST', hEqTU'⟩
        exfalso
        simp only [beq_iff_eq] at hEqTT'
        simp only [beq_iff_eq] at hEqST'
        rw [← hEqTT'] at hEqST'
        exact hNeqST hEqST'
    · intro s' t' hNeqS'T' _
      have hCasesS' : s' = s ∨ s' = t := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using s'.property
      have hCasesT' : t' = s ∨ t' = t := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using t'.property
      rcases hCasesS' with hEqSS' | hEqTS'
      · left
        rcases hCasesT' with hEqST' | hEqTT'
        · exfalso
          have hEqS'T' : s' = t' := Subtype.ext (hEqSS'.trans hEqST'.symm)
          exact hNeqS'T' hEqS'T'
        · simp only [beq_iff_eq]
          apply And.intro hEqSS'.symm
          exact hEqTT'.symm
      · right
        rcases hCasesT' with hEqST' | hEqTT'
        · simp only [beq_iff_eq]
          apply And.intro hEqST'.symm
          exact hEqTS'.symm
        · exfalso
          have hEqS'T' := Subtype.ext (hEqTS'.trans hEqTT'.symm)
          exact hNeqS'T' hEqS'T'
    · have hArTotal : IsStrictTotalOrder ↥({s, t} : Finset Tx)
          (fun s' t' ↦ s = s' ∧ t = t') := by
        refine {
          trichotomous := ?_
          irrefl := ?_
          trans := ?_
        }
        · intro s' t' hNotForward hNotBackward
          have hCasesS' : s' = s ∨ s' = t := by
            simpa only [Finset.mem_insert, Finset.mem_singleton] using s'.property
          have hCasesT' : t' = s ∨ t' = t := by
            simpa only [Finset.mem_insert, Finset.mem_singleton] using t'.property
          rcases hCasesS' with hEqSS' | hEqTS'
          · rcases hCasesT' with hEqST' | hEqTT'
            · exact Subtype.ext (hEqSS'.trans hEqST'.symm)
            · exact False.elim (hNotForward ⟨hEqSS'.symm, hEqTT'.symm⟩)
          · rcases hCasesT' with hEqST' | hEqTT'
            · exact False.elim (hNotBackward ⟨hEqST'.symm, hEqTS'.symm⟩)
            · exact Subtype.ext (hEqTS'.trans hEqTT'.symm)
        · intro s' ⟨hEqSS', hEqTS'⟩
          exact hNeqST (hEqSS'.trans hEqTS'.symm)
        · intro s' t' u' ⟨hEqSS', hEqTT'⟩ ⟨hEqST', hEqTU'⟩
          exact False.elim (hNeqST (hEqST'.trans hEqTT'.symm))
      constructor
      refine ⟨{
        vis := ⊥
        ar := fun s' t' ↦ s = s' ∧ t = t'
        vis_in_ar := bot_le
        ar_total_order := hArTotal
      }, {
        vis := fun s' t' ↦ s = s' ∧ t = t'
        ar := fun s' t' ↦ s = s' ∧ t = t'
        vis_in_ar := le_refl _
        ar_total_order := hArTotal
      }, ?_⟩
      intro hEqExecutions
      have hEqVis := congrArg AbstractExecution.vis hEqExecutions
      dsimp only at hEqVis
      have hNoEdge : (⊥ : Rel ↥({s, t} : Finset Tx) ↥({s, t} : Finset Tx))
          ⟨s, by simp⟩ ⟨t, by simp⟩ := by
        rw [hEqVis]
        exact ⟨rfl, rfl⟩
      exact hNoEdge

def iCompose {Index : Type u}
  (p : Index → ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)) :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour):=
    fun ⟨h, ae⟩ ↦ ∀ i : Index, p i ⟨h, ae⟩

scoped notation3 "⨁ₓ " (...)", " p:60:(scoped f => iCompose f) => p

theorem icompose_le_model_infi {Index : Type u} :
 ∀ (p : Index → ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)),
  modelOf (⨁ₓ i : Index, p i) ≤ ⨅ i : Index, modelOf (p i) := by
  intro p h ⟨ae, hICompose⟩
  unfold iCompose at hICompose
  simp only at hICompose
  simp only [iInf_apply, iInf_Prop_eq]
  intro i
  exists ae
  exact hICompose i

theorem model_infi_not_le_icompose {Index : Type u}  [DecidableEq Index]
  (hNontrivialAbstractExecution :
      ∃ h : History (Tx := Tx) (Session := Session) Behaviour,
        Nontrivial (AbstractExecution h))
  (hNontrivialIndex : Nontrivial Index) :
  exists p : Index → ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour),
  ¬ (( ⨅ i : Index, modelOf (p i)) ≤ modelOf (⨁ₓ i : Index, p i )) := by
  have ⟨i1, i2, hNeqI1I2⟩ := hNontrivialIndex
  have ⟨h, ⟨ae1, ae2, hNeqAE1AE2⟩⟩  := hNontrivialAbstractExecution
  let spec1 : ExecutionSpecification := fun hae ↦ hae = ⟨h, ae1⟩
  let spec2 : ExecutionSpecification := fun hae ↦ hae = ⟨h, ae2⟩
  exists (fun i : Index ↦ if i = i2 then spec2 else spec1)
  dsimp only
  intro hLe
  have hLe := hLe h
  simp only [iInf_apply, iInf_Prop_eq, le_Prop_eq] at hLe
  have hAll : (∀ (i : Index), modelOf (if i = i2 then spec2 else spec1) h) := by
    intro i
    by_cases hEq : i = i2
    · exists ae2
      rw[hEq]
      simp only [↓reduceIte]
      rfl
    · exists ae1
      rw [ite_eq_right hEq]
  obtain hComp := hLe hAll
  obtain ⟨ae, hComp⟩ := hComp
  unfold iCompose at hComp
  simp only at hComp
  have hEqAe1 : ae = ae1 := by
    have hComp := hComp i1
    rw [ite_eq_right hNeqI1I2] at hComp
    unfold spec1 at hComp
    exact eq_of_heq (Sigma.mk.inj hComp).2
  have hEqAe2 : ae = ae2:= by
    have hComp := hComp i2
    simp only at hComp
    unfold spec2 at hComp
    exact eq_of_heq (Sigma.mk.inj hComp).2
  rw [hEqAe1] at hEqAe2
  exact hNeqAE1AE2 hEqAe2



end AlgebraicLaws
