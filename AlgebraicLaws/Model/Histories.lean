/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Rel

set_option linter.style.header false

/-!
# Histories

Transactions, their observable reads and writes, and finite histories with sessions.

Transaction behaviour assigns at most one read value and one write value to each
variable. A history selects finitely many transaction identities and groups them
into sessions, each with a strict total order.
-/

public section

namespace AlgebraicLaws

universe u v w s

variable {Var : Type u} {Val : Type v}
variable {Tx : Type w} {Session : Type s}

/-- The observable reads and writes of a transaction.

For each variable, `read` and `write` give the observed and written values,
respectively, or `none` when the corresponding operation is absent. This encodes
at most one read value and at most one write value per variable. A transaction may
both read and write a variable, with different values.
-/
structure TransactionBehaviour where
  /-- The value read from each variable, when a read occurs. -/
  read : Var → Option Val
  /-- The value written to each variable, when a write occurs. -/
  write : Var → Option Val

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
structure History where
  /-- The finite set of participating transaction identities. -/
  transactions : Finset Tx
  /-- The session structure on precisely the participating transactions. -/
  sessionOrder : SessionOrder (Session := Session) transactions

  /-- The observable behaviour of each participating transaction. -/
  transactionBehaviour : ↑transactions → TransactionBehaviour (Var := Var) (Val := Val)

/-- An observable read or write of a value at a variable. -/
inductive Operation where
  | write : Var → Val → Operation
  | read : Var → Val → Operation

namespace History

variable (h : History (Var := Var) (Val := Val) (Tx := Tx) (Session := Session))

/-- Transaction `t` performs the given observable operation. -/
@[expose]
def Performs (t : h.transactions) (operation : Operation (Var := Var) (Val := Val)) : Prop :=
  match operation with
  | .read x v => (h.transactionBehaviour t).read x = some v
  | .write x v => (h.transactionBehaviour t).write x = some v

end History

scoped notation:50 t "∋[" h "] " op:51 => History.Performs h t op

namespace History

variable (h : History (Var := Var) (Val := Val) (Tx := Tx) (Session := Session))

/-- The predicate selecting participating transactions that write some value to `x`. -/
@[expose]
def Writes (x : Var) :=
  fun t : h.transactions => ∃ v : Val, Performs _ t (Operation.write x v)

/-- The predicate selecting participating transactions that read some value from `x`. -/
@[expose]
def Reads (x : Var) :=
  fun t : h.transactions => ∃ v : Val, Performs _ t (Operation.read x v)

/-- Transactions in the same session are equal or ordered in one direction. -/
theorem same_session_comparable (s t : h.transactions)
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
    (transactionBehaviour : ↑transactions → TransactionBehaviour (Var := Var) (Val := Val)) :
    ∃ h : History (Session := Tx) (Var := Var) (Val := Val),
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
  let h : History (Session := Tx) := {
    transactions := transactions
    sessionOrder := sessionOrder
    transactionBehaviour := transactionBehaviour
  }
  exists h

end History

end AlgebraicLaws
