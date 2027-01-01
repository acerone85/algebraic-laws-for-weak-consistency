/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Rel
public import AlgebraicLaws.Model.Behaviours

set_option linter.style.header false

/-!
# Histories

A history selects finitely many transaction identities, assigns a behaviour value
to each transaction, and groups transactions into sessions, each with a strict
total order. Behaviour representations are arbitrary; a read/write interface is
required only when interpreting them as observable reads and writes.
-/

public section

namespace AlgebraicLaws

universe w s b

variable {Tx : Type w} {Session : Type s}
variable {Behaviour : Type b}

/-- A session order on the participating transactions.

`sessionOf` partitions the transactions by session identifier. The relation `so`
is a strict total order within each session, with edges confined to that session.
Transactions with the same session identifier form a session. Unused session
identifiers are permitted.
-/
structure SessionOrder (transactions : Finset Tx) where
  /-- Assigns a session identifier to each participating transaction. -/
  sessionOf : ↑transactions → Session
  /-- Orders transactions by their submission order within a session. -/
  so : Rel ↑transactions ↑transactions

  /-- Related transactions belong to the same session. -/
  same_session : ∀ s t, so s t → sessionOf s = sessionOf t

  /-- Session order is transitive and irreflexive. -/
  strict_order :
    IsStrictOrder ↑transactions so

  /-- Distinct transactions in the same session are ordered. -/
  comparable_in_session :
    ∀ s t, s ≠ t → sessionOf s = sessionOf t → so s t ∨ so t s

attribute [instance] SessionOrder.strict_order

namespace SessionOrder

variable {transactions : Finset Tx}
variable (order : SessionOrder (Session := Session) transactions)

/-- The session order contains no edges. -/
@[expose]
def IsEmpty : Prop :=
  order.so = fun _ _ => False

end SessionOrder

/-- A finite set of transaction identities equipped with their observable behaviour
and a session order. -/
structure History (Behaviour : Type b) where
  /-- The finite set of participating transaction identities. -/
  transactions : Finset Tx
  /-- The session structure on precisely the participating transactions. -/
  sessionOrder : SessionOrder (Session := Session) transactions

  /-- The observable behaviour of each participating transaction. -/
  transactionBehaviour : ↑transactions → Behaviour

namespace History

variable [readWrite : ReadWriteBehaviour Behaviour]

variable (h : History (Behaviour := Behaviour) (Tx := Tx) (Session := Session))

/-- Transaction `t` performs the given observable operation. -/
@[expose]
def Performs (t : h.transactions) (operation : Operation (Var := readWrite.Var) (Val := readWrite.Val)) : Prop :=
  match operation with
  | .read x v => readWrite.read (h.transactionBehaviour t) x = some v
  | .write x v => readWrite.write (h.transactionBehaviour t) x = some v

end History

namespace History

variable [serialisableFlags : SerialisableMarkerBehaviour Behaviour]

variable (h : History (Behaviour := Behaviour) (Tx := Tx) (Session := Session))

/-- Transaction `t` is marked as serialisable by its stored behaviour's marker interpretation. -/
@[expose]
def Serialisable (t : h.transactions) : Prop :=
  serialisableFlags.serialisable (h.transactionBehaviour t)

end History

scoped notation:50 t "∋[" h "] " op:51 => History.Performs h t op

namespace History

variable (h : History (Behaviour := Behaviour) (Tx := Tx) (Session := Session))

variable [readWrite : ReadWriteBehaviour Behaviour]

section

variable {h}

theorem read_unique : t ∋[h] .read x v → t ∋[h] .read x w → v = w := by
  simp only [History.Performs]
  intro hReadsV hReadsW
  rw [hReadsV] at hReadsW
  exact Option.some.inj hReadsW

theorem write_unique : t ∋[h] .write x v → t ∋[h] .write x w → v = w := by
  simp only [History.Performs]
  intro hWritesV hWritesW
  rw [hWritesV] at hWritesW
  exact Option.some.inj hWritesW

end

/-- The predicate selecting participating transactions that write some value to `x`. -/
@[expose]
def Writes (x : readWrite.Var) :=
  fun t : h.transactions => ∃ v : readWrite.Val, Performs h t (Operation.write x v)

/-- The predicate selecting participating transactions that read some value from `x`. -/
@[expose]
def Reads (x : readWrite.Var) :=
  fun t : h.transactions => ∃ v : readWrite.Val, Performs h t (Operation.read x v)

end History

namespace History

variable (h : History (Behaviour := Behaviour) (Tx := Tx) (Session := Session))

/-- Transactions in the same session are equal or ordered in one direction. -/
theorem same_session_comparable {s t : h.transactions}
    (hs : h.sessionOrder.sessionOf s = h.sessionOrder.sessionOf t) :
    s = t ∨ h.sessionOrder.so s t ∨ h.sessionOrder.so t s := by
  by_cases heq : s = t
  · left
    exact heq
  · have hcomp := h.sessionOrder.comparable_in_session s t heq hs
    right
    exact hcomp

/-- Every finite transaction set admits a history with an empty session order,
using transaction identities as session identifiers. -/
theorem exists_history_with_empty_session_order
    (transactions : Finset Tx)
    (transactionBehaviour : ↑transactions → Behaviour) :
    ∃ h : History (Session := Tx) (Behaviour := Behaviour),
      h.transactions = transactions ∧ h.sessionOrder.IsEmpty := by
  let sessionOrder : SessionOrder transactions := {
    sessionOf := fun t : ↑transactions => t.val
    so := fun _ _ => False
    same_session := by
      intro s t h
      contradiction
    strict_order := {
      toIrrefl := by
        constructor
        intro _ hFalse
        exact hFalse
      toIsTrans := by
        constructor
        intro _ _ _ hf1 _
        exact hf1
    }
    comparable_in_session := by
      intro s t hneq heq
      exact (hneq (Subtype.ext heq)).elim
  }
  let h : History (Session := Tx) (Behaviour := Behaviour) := {
    transactions := transactions
    sessionOrder := sessionOrder
    transactionBehaviour := transactionBehaviour
  }
  exists h

end History

end AlgebraicLaws
