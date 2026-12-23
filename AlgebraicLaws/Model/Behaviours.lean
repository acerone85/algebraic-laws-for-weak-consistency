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
# Transaction behaviours

A behaviour value records a transaction's observable actions and metadata.
Histories associate a behaviour value with each participating transaction.

Typeclasses provide interfaces for interpreting behaviour values, such as
observed reads and writes or serialisability markings.
-/

public section

namespace AlgebraicLaws

universe u v w

/-- An interpretation of behaviour values as read/write observations, with associated
variable and value types. -/
class ReadWriteBehaviour (Behaviour : Type u) where
  /-- The variables observed by the behaviour. -/
  Var : Type v
  /-- The values observed or written by the behaviour. -/
  Val : Type w
  /-- The recorded read value, or `none` when no read occurs. -/
  read : Behaviour → Var → Option Val
  /-- The recorded write value, or `none` when no write occurs. -/
  write : Behaviour → Var → Option Val

/-- An observable read or write of a value at a variable. -/
inductive Operation {Var : Type v} {Val : Type w} where
  | write : Var → Val → Operation
  | read : Var → Val → Operation

/-- The observable reads and writes of a transaction.

For each variable, `read` and `write` give the observed and written values,
respectively, or `none` when the corresponding operation is absent. This encodes
at most one read value and at most one write value per variable. A transaction may
both read and write a variable, with different values.
-/
structure TransactionBehaviour {Var : Type v} {Val : Type w} where
  /-- The value read from each variable, when a read occurs. -/
  read : Var → Option Val
  /-- The value written to each variable, when a write occurs. -/
  write : Var → Option Val

instance (Var : Type v) (Val : Type w) :
  ReadWriteBehaviour (TransactionBehaviour (Var := Var) (Val := Val)) where
  Var := Var
  Val := Val
  read b x := b.read x
  write b x := b.write x

/-- An interpretation of behaviour values as carrying a serialisability marking. -/
class SerialisableMarkerBehaviour (Behaviour : Type u) where
  /-- Whether the behaviour is marked as serialisable. -/
  serialisable : Behaviour → Prop

/-- Read/write observations together with a serialisability marking. -/
structure TransactionBehaviourWithSerialisableFlags {Var : Type v} {Val : Type w} where
  /-- The recorded reads and writes. -/
  transactionBehaviour : TransactionBehaviour (Var := Var) (Val := Val)
  /-- Whether the transaction is marked as serialisable. -/
  isSerialisable : Bool

open ReadWriteBehaviour

instance (Var : Type v) (Val : Type w) :
  ReadWriteBehaviour (TransactionBehaviourWithSerialisableFlags (Var := Var) (Val := Val)) where
  Var := Var
  Val := Val
  read b := read b.transactionBehaviour
  write b := write b.transactionBehaviour

instance (Var : Type v) (Val : Type w) :
  SerialisableMarkerBehaviour (TransactionBehaviourWithSerialisableFlags (Var := Var) (Val := Val)) where
  serialisable b := b.isSerialisable == true

end AlgebraicLaws
