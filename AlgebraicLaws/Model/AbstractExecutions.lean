/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.Histories
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.RelClasses

set_option linter.style.header false

/-!
# Abstract executions

Visibility and arbitration over a fixed history, together with causality and
operations for selecting the last arbitration predecessor satisfying a predicate.
-/

public section

namespace AlgebraicLaws

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable (h : History (Tx := Tx) (Session := Session) (Behaviour := Behaviour))

/-- Visibility and strict total arbitration over a history, with visibility
contained in arbitration. -/
structure AbstractExecution where
  /-- Transactions whose updates are visible to each transaction. -/
  vis : Rel h.transactions h.transactions
  /-- The strict total order used to arbitrate updates. -/
  ar : Rel h.transactions h.transactions
  /-- Every visibility edge respects arbitration. -/
  vis_in_ar : vis ≤ ar
  /-- Arbitration is a strict total order. -/
  ar_total_order : IsStrictTotalOrder h.transactions ar

attribute [instance] AbstractExecution.ar_total_order
namespace AbstractExecution

variable {h}

variable (ae : AbstractExecution h)

/-- The converse of the complement of visibility: the target is not visible to the source. -/
@[expose]
def antiVis : Rel h.transactions h.transactions := fun s t ↦ ¬ (ae.vis t s)

/-! ## Visibility and causality -/

/-- An execution is causal when visibility is transitive. -/
@[expose]
def IsCausal : Prop := IsTrans h.transactions ae.vis

/-- Visibility is irreflexive because it is contained in arbitration. -/
theorem vis_is_irreflexive : Std.Irrefl ae.vis := by
  constructor
  intro t visTT
  have arTT : ae.ar t t := ae.vis_in_ar _ _ visTT
  exact (ae.ar_total_order.irrefl _) arTT

/-- Causal visibility is a strict order. -/
theorem causal_vis_is_strict_order : IsCausal ae → IsStrictOrder _ ae.vis := by
  intro hCausal
  exact { toIrrefl := vis_is_irreflexive ae, toIsTrans := hCausal }

/-! ## Arbitration predecessors -/

/-- Arbitration predecessors of `t` satisfying `p`. -/
@[expose]
def predecessorsWith (t : h.transactions)
    (p : h.transactions → Prop) [DecidableRel ae.ar] [DecidablePred p] :
    Finset h.transactions :=
  Finset.univ.filter (fun s => ae.ar s t ∧ p s)

/-- Membership in the filtered predecessor set means arbitration precedence
and satisfaction of `p`. -/
@[simp]
theorem mem_predecessorsWith {ae : AbstractExecution h} {target predecessor : h.transactions}
    {p : h.transactions → Prop} [DecidableRel ae.ar] [DecidablePred p] :
    predecessor ∈ predecessorsWith ae target p ↔ ae.ar predecessor target ∧ p predecessor := by
  simp [predecessorsWith]

/-- A qualifying predecessor of `target` in arbitration. -/
@[expose]
def IsPredecessorWith (target predecessor : h.transactions) (p : h.transactions → Prop) : Prop :=
  ae.ar predecessor target ∧ p predecessor

/-- `maxPredecessor` is the greatest arbitration predecessor of `target` satisfying `p`. -/
@[expose]
def IsLastPredecessorWith (target maxPredecessor : h.transactions)
    (p : h.transactions → Prop) : Prop :=
  let candidates : Set ↑h.transactions := {r | IsPredecessorWith ae target r p}
  maxPredecessor ∈ candidates ∧
    ∀ r ∈ candidates, Relation.ReflGen ae.ar r maxPredecessor

/-- Returns the greatest qualifying predecessor, or `none` if there is none. -/
@[expose]
def lastPredecessorWith (target : h.transactions)
    (p : h.transactions → Prop) [DecidableRel ae.ar] [DecidablePred p] :
    Option h.transactions :=
  let := linearOrderOfSTO ae.ar
  let candidates := predecessorsWith ae target p
  if hc : candidates.Nonempty then some (candidates.max' hc) else none

/-- The computed predecessor satisfies exactly the greatest-predecessor predicate. -/
theorem isLastPredecessorWith_iff_lastPredecessorWith_eq_some
    (target maxPredecessor : h.transactions) (p : h.transactions → Prop)
    [DecidableRel ae.ar] [DecidablePred p] :
    IsLastPredecessorWith ae target maxPredecessor p ↔
      lastPredecessorWith ae target p = some maxPredecessor := by
  let := linearOrderOfSTO ae.ar
  constructor
  · intro hLast
    obtain ⟨hs, hGreatest⟩ := hLast
    have hsMem : maxPredecessor ∈ predecessorsWith ae target p :=
      (mem_predecessorsWith).mpr hs
    have hNonempty : (predecessorsWith ae target p).Nonempty := ⟨maxPredecessor, hsMem⟩
    simp only [lastPredecessorWith, dite_eq_left hNonempty, Option.some.injEq]
    apply le_antisymm
    · apply Finset.max'_le
      intro r hr
      have hRefl := hGreatest r ((mem_predecessorsWith).mp hr)
      rw [Relation.reflGen_iff, eq_comm] at hRefl
      exact hRefl
    · exact Finset.le_max' _ maxPredecessor hsMem
  · intro hLast
    unfold lastPredecessorWith at hLast
    dsimp only at hLast
    split at hLast
    next hNonempty =>
      have hMax := Option.some.inj hLast
      constructor
      · rw [← hMax]
        exact (mem_predecessorsWith).mp (Finset.max'_mem _ hNonempty)
      · intro r hr
        rw [Relation.reflGen_iff, eq_comm]
        change r ≤ maxPredecessor
        rw [← hMax]
        exact Finset.le_max' _ r ((mem_predecessorsWith).mpr hr)
    next hEmpty => contradiction

/-- Two greatest arbitration predecessors satisfying the same predicate are equal. -/
theorem last_predecessor_with_is_unique
    (target maxPredecessor maxPredecessor' : h.transactions) (p : h.transactions → Prop) :
    IsLastPredecessorWith ae target maxPredecessor p →
    IsLastPredecessorWith ae target maxPredecessor' p →
    maxPredecessor = maxPredecessor' := by
  classical
  intro hMax hMax'
  have hEq : lastPredecessorWith ae target p = some maxPredecessor :=
    (isLastPredecessorWith_iff_lastPredecessorWith_eq_some ae target maxPredecessor p).mp hMax
  have hEq' : lastPredecessorWith ae target p = some maxPredecessor' :=
    (isLastPredecessorWith_iff_lastPredecessorWith_eq_some ae target maxPredecessor' p).mp hMax'
  rw [hEq'] at hEq
  apply Option.some_injective
  exact hEq.symm

end AbstractExecution

namespace AbstractExecution

variable {h}

/-- Abstract executions are equal when their visibility and arbitration relations are equal. -/
@[ext]
theorem ext {ae1 ae2 : AbstractExecution h}
    (hVis : ae1.vis = ae2.vis)
    (hAr : ae1.ar = ae2.ar) :
    ae1 = ae2 := by
  cases ae1 with
  | mk vis1 ar1 vis_in_ar1 ar_total_order1 =>
    cases ae2 with
    | mk vis2 ar2 vis_in_ar2 ar_total_order2 =>
      dsimp only at hVis
      dsimp only at hAr
      subst hVis
      subst hAr
      rfl

/-- A history with at most one participating transaction admits at most one abstract execution. -/
theorem subsingleton_of_subsingleton (h : History (Tx := Tx) (Session := Session) Behaviour)
    (hSubsingleton : Subsingleton ↥h.transactions) :
    Subsingleton (AbstractExecution h) := by
  constructor
  intro ae1 ae2
  obtain hAllEqTx := hSubsingleton.allEq
  ext s t <;>
    have hEqST := hAllEqTx s t <;>
    subst hEqST
  · constructor <;> intro hVisSS <;> exfalso
    · exact (vis_is_irreflexive ae1).irrefl _ hVisSS
    · exact (vis_is_irreflexive ae2).irrefl _ hVisSS
  · constructor <;> intro hArSS <;> exfalso
    · exact ae1.ar_total_order.irrefl s hArSS
    · exact ae2.ar_total_order.irrefl s hArSS

/-- An empty history admits at most one abstract execution. -/
theorem subsingleton_of_isEmpty (h : History (Tx := Tx) (Session := Session) Behaviour)
    (hEmpty : IsEmpty ↥h.transactions) :
    Subsingleton (AbstractExecution h) := by
  let : IsEmpty h.transactions := hEmpty
  let hSubsingleton : Subsingleton h.transactions := inferInstance
  exact subsingleton_of_subsingleton h hSubsingleton

end AbstractExecution

namespace AbstractExecution

variable {h}

variable (ae : AbstractExecution h)

variable [readWrite : ReadWriteBehaviour Behaviour]

/-! ## Visible writers and last write wins -/

/-- A transaction visible to `reader` that writes variable `x`. -/
@[expose]
def IsVisibleWriter (reader writer : h.transactions) (x : readWrite.Var) : Prop :=
  ae.vis writer reader ∧ ∃ v : readWrite.Val, writer ∋[h] .write x v

/-- Every last visible writer of `x` writes the value read by `reader`. -/
@[expose]
def LastVisibleWriterMatchesRead (reader : h.transactions) (x : readWrite.Var) (v : readWrite.Val) : Prop :=
  reader ∋[h] .read x v →
    ∀ maxWriter : h.transactions,
    IsLastPredecessorWith ae
      (target := reader)
      (maxPredecessor := maxWriter)
      (fun writer : h.transactions =>
        IsVisibleWriter ae (reader := reader) (writer := writer) x) →
    maxWriter ∋[h] .write x v

/-- Each read of `x` has a visible writer and agrees with its last visible writer. -/
@[expose]
def LastWriterWins (reader : h.transactions) (x : readWrite.Var) : Prop :=
  ∀ v : readWrite.Val,
    reader ∋[h] .read x v →
      (∃ maxWriter : h.transactions, IsVisibleWriter ae
        (reader := reader)
        (writer := maxWriter)
        x) ∧
      LastVisibleWriterMatchesRead ae (reader := reader) x v

/-- A visible writer is an arbitration predecessor satisfying the visible-writer predicate. -/
theorem visible_writer_to_predecessor (reader writer : h.transactions) (x : readWrite.Var) :
    IsVisibleWriter ae reader writer x →
    IsPredecessorWith ae
      (target := reader)
      (predecessor := writer)
      (fun writer => IsVisibleWriter ae reader writer x) := by
  intro hVisibleWriter
  constructor
  · obtain ⟨hVis, _⟩ := hVisibleWriter
    apply ae.vis_in_ar
    exact hVis
  · exact hVisibleWriter

/-- In a finite history, a visible writer guarantees the existence of a last visible writer. -/
theorem visible_writer_to_max_visible_writer (reader writer : h.transactions) (x : readWrite.Var) :
    IsVisibleWriter ae reader writer x →
    ∃ maxWriter : h.transactions,
      IsLastPredecessorWith ae (target := reader) (maxPredecessor := maxWriter)
      (fun writer => IsVisibleWriter ae reader writer x) := by
  classical
  intro hVisibleWriter
  have hNonEmptyPredecessor :
    { writer | ae.ar writer reader ∧ IsVisibleWriter ae reader writer x }.Nonempty := by
    unfold Set.Nonempty
    exists writer
    apply visible_writer_to_predecessor
    exact hVisibleWriter
  have hNonEmptyPredecessorFin :
    predecessorsWith ae reader (fun writer => IsVisibleWriter ae reader writer x)
      |> Finset.Nonempty := by
    obtain ⟨hWriter, hQualifyingWriter⟩ := hNonEmptyPredecessor
    exists hWriter
    apply (mem_predecessorsWith).mpr
    exact hQualifyingWriter
  let maxWriterOpt :=
    lastPredecessorWith ae reader (fun writer => IsVisibleWriter ae reader writer x)
  have hMax : ∃ maxWriter, maxWriterOpt = some maxWriter := by
    unfold maxWriterOpt lastPredecessorWith
    dsimp only
    rw [dite_eq_left hNonEmptyPredecessorFin]
    exact ⟨_, rfl⟩
  obtain ⟨maxWriter, hMaxWriter⟩ := hMax
  exists maxWriter
  apply (isLastPredecessorWith_iff_lastPredecessorWith_eq_some ae reader maxWriter _).mpr
  exact hMaxWriter

end AbstractExecution

end AlgebraicLaws
