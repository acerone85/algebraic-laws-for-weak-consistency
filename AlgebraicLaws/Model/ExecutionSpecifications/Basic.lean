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

/-- A property of histories bundled with their abstract executions.

Infimum (`⊓`) and indexed infimum (`⨅`) require the same execution witness to
satisfy all specifications. Infima of the induced history-level models may use
separate execution witnesses. -/
abbrev ExecutionSpecification :=
  HistoryWitness (Tx := Tx) (Session := Session) (Behaviour := Behaviour) → Prop

/-- The consistency model admitting precisely the histories with an execution satisfying `es`.

No causality or last-write-wins condition is imposed unless it is part of `es`. -/
@[expose]
def modelOf (es : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)) :
  ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun h : History Behaviour ↦ ∃ ae : AbstractExecution h, es ⟨h, ae⟩

/-- A shared execution witness gives a witness for each specification separately. -/
theorem modelOf_inf_le :
    ∀ lhes rhes : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour),
    modelOf (lhes ⊓ rhes) ≤ modelOf lhes ⊓ modelOf rhes := by
  intro lhes rhes h hModelOfInf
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

@[gcongr]
theorem modelOf_monotone :
  ∀ es1 es2 : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour),
    es1 ≤ es2 → modelOf es1 ≤ modelOf es2 := by
  intro es1 es2 hLe
  calc
    _ = modelOf es1 := rfl
    _ = modelOf (es1 ⊓ es2) := by rw[inf_eq_left.mpr hLe]
    _ ≤ modelOf es1 ⊓ modelOf es2 := modelOf_inf_le _ _
    _ ≤ modelOf es2 := inf_le_right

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

/-- A witness satisfying every specification gives a separate model-membership witness
for each index. -/
theorem modelOf_iInf_le {Index : Type u} :
    ∀ p : Index → ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour),
      modelOf (⨅ i : Index, p i) ≤ ⨅ i : Index, modelOf (p i) := by
  intro p h ⟨ae, hAllSpecs⟩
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
theorem ExecutionSpecification.ext
    {lhes rhes : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour)}
    (hforAll : ∀ hw : HistoryWitness, lhes hw = rhes hw) :
    lhes = rhes := by
  funext witness
  exact hforAll witness

end AlgebraicLaws
