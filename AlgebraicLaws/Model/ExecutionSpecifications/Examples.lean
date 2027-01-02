/-
Copyright (c) 2026 0xCode ltd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Andrea Cerone
-/
module

public import AlgebraicLaws.Model.ExecutionSpecifications.Basic
public import AlgebraicLaws.ConsistencyModels.Serialisability
public import AlgebraicLaws.ConsistencyModels.UpdateAtomic
public import AlgebraicLaws.ConsistencyModels.ConsistentPrefix
public import AlgebraicLaws.ConsistencyModels.ParallelSnapshotIsolation
public import AlgebraicLaws.ConsistencyModels.SnapshotIsolation
public import AlgebraicLaws.ConsistencyModels.RedBlue
import AlgebraicLaws.Laws.AbstractExecutions
import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Examples of execution specifications

Shared last-write-wins requirements and named consistency models assembled from
execution specifications and the existing consistency guarantees.

The comparison theorems use these local abbreviations:

| Abbreviation | Namespace |
| --- | --- |
| RA | `ReadAtomic` |
| SER | `Serialisability` |
| UA | `UpdateAtomic` |
| CC | `CausalConsistency` |
| CP | `ConsistentPrefix` |
| PSI | `ParallelSnapshotIsolation` |
| SI | `SnapshotIsolation` |
| RB | `RedBlue` |

Each namespace provides an `executionSpecification` and its induced history-level
`model`. RA requires exactly LWW, which all eight specifications include.
CC, PSI, and RedBlue explicitly require causal visibility. SER, CP, and SI imply
it through their axioms.
Session-order preservation is not an implicit requirement of these definitions.

Theorems in `ExecutionSpecification` compare execution specifications.
Their counterparts in `ConsistencyModel` compare the induced models.
For example, `ConsistencyModel.ua_le_ra` lifts `ExecutionSpecification.ua_le_ra`
by reusing the execution witness.

At the specification level, PSI equals CC intersected with UA, and SI equals CP
intersected with UA. These equalities require one execution to satisfy both components.
At the history-model level, only the corresponding inclusions are established: model
intersection permits different execution witnesses. Strictness of named-model
inclusions is not established here.
-/

public section

namespace AlgebraicLaws

universe w s b

variable {Tx : Type w} {Session : Type s} {Behaviour : Type b}

variable [readWrite : ReadWriteBehaviour Behaviour]

namespace ExecutionSpecification

/-- Every read in the execution satisfies last write wins. -/
@[expose]
def lww : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ ae.IsLWW

end ExecutionSpecification

namespace ReadAtomic

@[expose]
def executionSpecification :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  ExecutionSpecification.lww

@[expose]
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  ExecutionSpecification.modelOf executionSpecification

end ReadAtomic

namespace Serialisability

/-- The serialisability axiom requires visibility to contain arbitration. -/
def visTotalOrder : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ Satisfies ae Serialisability.guarantee

/-- A shared execution witness satisfies the serialisability axiom and last write wins. -/
@[expose]
def executionSpecification :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  visTotalOrder ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the serialisability specification. -/
@[expose]
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  ExecutionSpecification.modelOf executionSpecification

end Serialisability

namespace UpdateAtomic

/-- Writers of `x` are ordered by visibility according to arbitration. -/
def varNoWriteConflicts (x : readWrite.Var) :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ Satisfies ae (UpdateAtomic.guarantee x)

/-- One execution satisfies the update-atomicity axiom for every variable. -/
def noWriteConflicts :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  ⨅ (x : readWrite.Var), varNoWriteConflicts x

/-- A shared execution witness satisfies update atomicity and last write wins. -/
@[expose]
def executionSpecification :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  noWriteConflicts ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the update-atomicity specification. -/
@[expose]
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  ExecutionSpecification.modelOf executionSpecification

end UpdateAtomic

namespace CausalConsistency

/-- The visibility relation of the execution is transitive. -/
def transitiveVis :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ ae.IsCausal

/-- A shared execution witness satisfies causal visibility and last write wins. -/
@[expose]
def executionSpecification :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  transitiveVis ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the causal consistency specification. -/
@[expose]
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  ExecutionSpecification.modelOf executionSpecification

end CausalConsistency

namespace ConsistentPrefix

/-- Visibility contains every arbitration predecessor of a visible transaction. -/
def consistentPrefix :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ Satisfies ae ConsistentPrefix.guarantee

/-- A shared execution witness satisfies the consistent-prefix axiom and last write wins. -/
@[expose]
def executionSpecification :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  consistentPrefix ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the consistent-prefix specification. -/
@[expose]
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  ExecutionSpecification.modelOf executionSpecification

end ConsistentPrefix

namespace ParallelSnapshotIsolation

/-- The execution satisfies the existing causality and update-atomicity predicate for PSI. -/
def psi :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ PSI ae

/-- A shared execution witness satisfies PSI and last write wins. -/
@[expose]
def executionSpecification :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  psi ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the PSI specification. -/
@[expose]
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  ExecutionSpecification.modelOf executionSpecification

end ParallelSnapshotIsolation

namespace SnapshotIsolation

/-- The execution satisfies the CP and per-variable UA axioms used by the SI laws. -/
def si : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ Satisfies ae ConsistentPrefix.guarantee ∧
    ∀ x : readWrite.Var, Satisfies ae (UpdateAtomic.guarantee x)

/-- A shared execution witness satisfies SI and last write wins. -/
@[expose]
def executionSpecification :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  si ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the SI specification. -/
@[expose]
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  ExecutionSpecification.modelOf executionSpecification

end SnapshotIsolation

namespace RedBlue

variable [serialisableMarker : SerialisableMarkerBehaviour Behaviour]

/-- The execution is causal and visibility orders marked transactions according to arbitration. -/
def redBlue : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ ae.IsCausal ∧ Satisfies ae RedBlue.guarantee

/-- A shared execution witness satisfies the RedBlue constraints and last write wins. -/
@[expose]
def executionSpecification :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  redBlue ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the RedBlue specification. -/
@[expose]
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  ExecutionSpecification.modelOf executionSpecification

end RedBlue

namespace ExecutionSpecification

/-- Every serialisable execution satisfies the update-atomic specification. -/
theorem ser_le_ua :
    Serialisability.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      UpdateAtomic.executionSpecification := by
  unfold Serialisability.executionSpecification
  unfold UpdateAtomic.executionSpecification
  gcongr
  unfold Serialisability.visTotalOrder
  unfold UpdateAtomic.noWriteConflicts
  unfold UpdateAtomic.varNoWriteConflicts
  simp only [le_iInf_iff]
  intro x ⟨h, ae⟩ hSer
  have hArLeVis := (Serialisability.satisfies_iff_ar_le_vis ae).mp hSer
  apply (UpdateAtomic.satisfies_iff_ww_le_vis ae x).mpr
  calc
    ae.ww x ≤ ae.ar := AbstractExecution.ww_le_ar ae x
    _ ≤ ae.vis := hArLeVis

/-- Every serialisable execution satisfies the consistent-prefix specification. -/
theorem ser_le_cp :
    Serialisability.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ConsistentPrefix.executionSpecification := by
  dsimp only [Serialisability.executionSpecification, ConsistentPrefix.executionSpecification]
  gcongr
  intro ⟨h, ae⟩
  dsimp only [Serialisability.visTotalOrder, ConsistentPrefix.consistentPrefix]
  intro hSer
  have hArLeVis := (Serialisability.satisfies_iff_ar_le_vis ae).mp hSer
  apply (ConsistentPrefix.satisfies_iff_ar_comp_vis_le_vis ae).mpr
  calc
    _ = ae.ar ∘ᵣ ae.vis := rfl
    _ ≤ ae.ar ∘ᵣ ae.ar := by
      gcongr
      exact ae.vis_in_ar
    _ ≤ ae.ar := by
      exact isTrans_iff_comp_le_self.mp ae.ar_total_order.toIsTrans
    _ ≤ ae.vis := hArLeVis

/-- Every consistent-prefix execution satisfies the causal consistency specification. -/
theorem cp_le_cc :
    ConsistentPrefix.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      CausalConsistency.executionSpecification := by
  dsimp only [ConsistentPrefix.executionSpecification, CausalConsistency.executionSpecification]
  gcongr
  intro ⟨h, ae⟩ hConsistentPrefix
  exact ConsistentPrefix.isCausal_of_satisfies ae hConsistentPrefix

/-- Every serialisable execution satisfies the causal consistency specification. -/
theorem ser_le_cc :
    Serialisability.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      CausalConsistency.executionSpecification := by
  exact le_trans ser_le_cp cp_le_cc

/-- Every PSI execution satisfies the causal consistency specification. -/
theorem psi_le_cc :
    ParallelSnapshotIsolation.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      CausalConsistency.executionSpecification := by
  dsimp only [ParallelSnapshotIsolation.executionSpecification, CausalConsistency.executionSpecification]
  gcongr
  intro ⟨h, ae⟩ hPSI
  dsimp only [ParallelSnapshotIsolation.psi, ParallelSnapshotIsolation.PSI] at hPSI
  exact hPSI.1

/-- Every PSI execution satisfies the update-atomic specification. -/
theorem psi_le_ua :
    ParallelSnapshotIsolation.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      UpdateAtomic.executionSpecification := by
  dsimp only [ParallelSnapshotIsolation.executionSpecification, UpdateAtomic.executionSpecification]
  gcongr
  intro ⟨h, ae⟩ hPSI
  dsimp only [ParallelSnapshotIsolation.psi, ParallelSnapshotIsolation.PSI] at hPSI
  simp only [UpdateAtomic.noWriteConflicts, iInf_apply, iInf_Prop_eq]
  exact hPSI.2

/-- A PSI execution satisfies the causal and update-atomic specifications with the same witness. -/
theorem psi_le_cc_inf_ua :
    ParallelSnapshotIsolation.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      CausalConsistency.executionSpecification ⊓ UpdateAtomic.executionSpecification := by
  exact le_inf psi_le_cc psi_le_ua

/-- One execution satisfying both causal consistency and update atomicity satisfies PSI. -/
theorem cc_inf_ua_le_psi :
    CausalConsistency.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ⊓
      UpdateAtomic.executionSpecification ≤ ParallelSnapshotIsolation.executionSpecification := by
  dsimp only [
    CausalConsistency.executionSpecification,
    UpdateAtomic.executionSpecification,
    ParallelSnapshotIsolation.executionSpecification
  ]
  rw [inf_inf_inf_comm, inf_idem]
  gcongr
  intro ⟨h, ae⟩
  simp only [
    Pi.inf_apply,
    inf_Prop_eq,
    ParallelSnapshotIsolation.psi,
    ParallelSnapshotIsolation.PSI,
    le_Prop_eq,
    and_imp
  ]
  intro hCausal hUpdateAtomic
  dsimp only [CausalConsistency.transitiveVis] at hCausal
  apply And.intro hCausal
  simp only [
    UpdateAtomic.noWriteConflicts,
    iInf_apply,
    iInf_Prop_eq
  ] at hUpdateAtomic
  exact hUpdateAtomic

/-- PSI is exactly the intersection of CC and UA on a shared execution witness. -/
theorem psi_eq_cc_inf_ua :
    ParallelSnapshotIsolation.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) =
      CausalConsistency.executionSpecification ⊓ UpdateAtomic.executionSpecification := by
  exact le_antisymm psi_le_cc_inf_ua cc_inf_ua_le_psi

/-- Every SI execution satisfies the consistent-prefix specification. -/
theorem si_le_cp :
    SnapshotIsolation.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ConsistentPrefix.executionSpecification := by
  dsimp only [SnapshotIsolation.executionSpecification, ConsistentPrefix.executionSpecification]
  gcongr
  intro ⟨h, ae⟩ hSI
  dsimp only [SnapshotIsolation.si] at hSI
  exact hSI.1

/-- Every SI execution satisfies the update-atomic specification. -/
theorem si_le_ua :
    SnapshotIsolation.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      UpdateAtomic.executionSpecification := by
  dsimp only [SnapshotIsolation.executionSpecification, UpdateAtomic.executionSpecification]
  gcongr
  intro ⟨h, ae⟩ hSI
  dsimp only [SnapshotIsolation.si] at hSI
  simp only [UpdateAtomic.noWriteConflicts, iInf_apply, iInf_Prop_eq]
  exact hSI.2

/-- An SI execution satisfies the CP and UA specifications with the same witness. -/
theorem si_le_cp_inf_ua :
    SnapshotIsolation.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ConsistentPrefix.executionSpecification ⊓ UpdateAtomic.executionSpecification := by
  exact le_inf si_le_cp si_le_ua

/-- One execution satisfying both consistent prefix and update atomicity satisfies SI. -/
theorem cp_inf_ua_le_si :
    ConsistentPrefix.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ⊓
      UpdateAtomic.executionSpecification ≤ SnapshotIsolation.executionSpecification := by
  dsimp only [
    ConsistentPrefix.executionSpecification,
    UpdateAtomic.executionSpecification,
    SnapshotIsolation.executionSpecification
  ]
  rw [inf_inf_inf_comm, inf_idem]
  gcongr
  intro ⟨h, ae⟩
  simp only [Pi.inf_apply, inf_Prop_eq, SnapshotIsolation.si, le_Prop_eq, and_imp]
  intro hConsistentPrefix hUpdateAtomic
  dsimp only [ConsistentPrefix.consistentPrefix] at hConsistentPrefix
  apply And.intro hConsistentPrefix
  simp only [UpdateAtomic.noWriteConflicts, iInf_apply, iInf_Prop_eq] at hUpdateAtomic
  exact hUpdateAtomic

/-- SI is exactly the intersection of CP and UA on a shared execution witness. -/
theorem si_eq_cp_inf_ua :
    SnapshotIsolation.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) =
      ConsistentPrefix.executionSpecification ⊓ UpdateAtomic.executionSpecification := by
  exact le_antisymm si_le_cp_inf_ua cp_inf_ua_le_si

/-- Every SI execution satisfies the PSI specification. -/
theorem si_le_psi :
    SnapshotIsolation.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ParallelSnapshotIsolation.executionSpecification := by
  calc
    _ ≤ ConsistentPrefix.executionSpecification ⊓ UpdateAtomic.executionSpecification := si_le_cp_inf_ua
    _ ≤ CausalConsistency.executionSpecification ⊓ UpdateAtomic.executionSpecification := by
      exact inf_le_inf cp_le_cc le_rfl
    _ ≤ ParallelSnapshotIsolation.executionSpecification := cc_inf_ua_le_psi

/-- Every serialisable execution satisfies the SI specification. -/
theorem ser_le_si :
    Serialisability.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      SnapshotIsolation.executionSpecification := by
  refine le_trans ?_ cp_inf_ua_le_si
  exact le_inf ser_le_cp ser_le_ua

/-- Every serialisable execution satisfies the PSI specification. -/
theorem ser_le_psi :
    Serialisability.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ParallelSnapshotIsolation.executionSpecification := by
  refine le_trans ?_ cc_inf_ua_le_psi
  exact le_inf ser_le_cc ser_le_ua

/-- Every update-atomic execution satisfies the Read Atomic specification. -/
theorem ua_le_ra :
    UpdateAtomic.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ReadAtomic.executionSpecification := by
  exact inf_le_right

/-- Every causally consistent execution satisfies the Read Atomic specification. -/
theorem cc_le_ra :
    CausalConsistency.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ReadAtomic.executionSpecification := by
  exact inf_le_right

/-- Every consistent-prefix execution satisfies the Read Atomic specification. -/
theorem cp_le_ra :
    ConsistentPrefix.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ReadAtomic.executionSpecification := by
  exact inf_le_right

/-- Every PSI execution satisfies the Read Atomic specification. -/
theorem psi_le_ra :
    ParallelSnapshotIsolation.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ReadAtomic.executionSpecification := by
  exact inf_le_right

/-- Every SI execution satisfies the Read Atomic specification. -/
theorem si_le_ra :
    SnapshotIsolation.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ReadAtomic.executionSpecification := by
  exact inf_le_right

/-- Every serialisable execution satisfies the Read Atomic specification. -/
theorem ser_le_ra :
    Serialisability.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ReadAtomic.executionSpecification := by
  exact inf_le_right

end ExecutionSpecification

namespace ConsistencyModel

/-- Every serialisable history belongs to the update-atomic consistency model. -/
theorem ser_le_ua :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let UA := UpdateAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ UA := by
  intro SER UA
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.ser_le_ua

/-- Every serialisable history belongs to the consistent-prefix consistency model. -/
theorem ser_le_cp :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let CP := ConsistentPrefix.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ CP := by
  intro SER CP
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.ser_le_cp

/-- Every consistent-prefix history belongs to the causal consistency model. -/
theorem cp_le_cc :
  let CP := ConsistentPrefix.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let CC := CausalConsistency.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  CP ≤ CC := by
  intro CP CC
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.cp_le_cc

/-- Every serialisable history belongs to the causal consistency model. -/
theorem ser_le_cc :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let CC := CausalConsistency.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ CC := by
  intro SER CC
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.ser_le_cc

/-- Every PSI history belongs to the causal consistency model. -/
theorem psi_le_cc :
  let PSI := ParallelSnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let CC := CausalConsistency.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  PSI ≤ CC := by
  intro PSI CC
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.psi_le_cc

/-- Every PSI history belongs to the update-atomic consistency model. -/
theorem psi_le_ua :
  let PSI := ParallelSnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let UA := UpdateAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  PSI ≤ UA := by
  intro PSI UA
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.psi_le_ua

/-- Every PSI history belongs to both the causal and update-atomic consistency models. -/
theorem psi_le_cc_inf_ua :
  let UA := UpdateAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let CC := CausalConsistency.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let PSI := ParallelSnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  PSI ≤ CC ⊓ UA := by
  intro UA CC PSI
  exact le_inf psi_le_cc psi_le_ua

/-- Every SI history belongs to the consistent-prefix consistency model. -/
theorem si_le_cp :
  let SI := SnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let CP := ConsistentPrefix.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SI ≤ CP := by
  intro SI CP
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.si_le_cp

/-- Every SI history belongs to the update-atomic consistency model. -/
theorem si_le_ua :
  let SI := SnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let UA := UpdateAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SI ≤ UA := by
  intro SI UA
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.si_le_ua

/-- Every SI history belongs to both the consistent-prefix and update-atomic consistency models. -/
theorem si_le_cp_inf_ua :
  let SI := SnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let CP := ConsistentPrefix.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let UA := UpdateAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SI ≤ CP ⊓ UA := by
  intro SI CP UA
  exact le_inf si_le_cp si_le_ua

/-- Every SI history belongs to the PSI consistency model. -/
theorem si_le_psi :
  let SI := SnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let PSI := ParallelSnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SI ≤ PSI := by
  intro SI PSI
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.si_le_psi

/-- Every serialisable history belongs to the SI consistency model. -/
theorem ser_le_si :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let SI := SnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ SI := by
  intro SER SI
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.ser_le_si

/-- Every serialisable history belongs to the PSI consistency model. -/
theorem ser_le_psi :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let PSI := ParallelSnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ PSI := by
  intro SER PSI
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.ser_le_psi

/-- Every update-atomic history belongs to the Read Atomic model. -/
theorem ua_le_ra :
  let UA := UpdateAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RA := ReadAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  UA ≤ RA := by
  intro UA RA
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.ua_le_ra

/-- Every causally consistent history belongs to the Read Atomic model. -/
theorem cc_le_ra :
  let CC := CausalConsistency.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RA := ReadAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  CC ≤ RA := by
  intro CC RA
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.cc_le_ra

/-- Every consistent-prefix history belongs to the Read Atomic model. -/
theorem cp_le_ra :
  let CP := ConsistentPrefix.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RA := ReadAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  CP ≤ RA := by
  intro CP RA
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.cp_le_ra

/-- Every PSI history belongs to the Read Atomic model. -/
theorem psi_le_ra :
  let PSI := ParallelSnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RA := ReadAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  PSI ≤ RA := by
  intro PSI RA
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.psi_le_ra

/-- Every SI history belongs to the Read Atomic model. -/
theorem si_le_ra :
  let SI := SnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RA := ReadAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SI ≤ RA := by
  intro SI RA
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.si_le_ra

/-- Every serialisable history belongs to the Read Atomic model. -/
theorem ser_le_ra :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RA := ReadAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ RA := by
  intro SER RA
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.ser_le_ra

end ConsistencyModel

section MarkedBehaviours

variable [serialisableMarker : SerialisableMarkerBehaviour Behaviour]

namespace ExecutionSpecification

/-- Every RedBlue execution satisfies the Read Atomic specification. -/
theorem rb_le_ra :
    RedBlue.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ReadAtomic.executionSpecification := by
  exact inf_le_right

/-- Every RedBlue execution satisfies the causal consistency specification. -/
theorem rb_le_cc :
    RedBlue.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      CausalConsistency.executionSpecification := by
  intro ⟨h, ae⟩ hRedBlue
  obtain ⟨⟨hCausal, _⟩, hLww⟩ := hRedBlue
  exact ⟨hCausal, hLww⟩

/-- Every serialisable execution satisfies the RedBlue specification for its transaction markings. -/
theorem ser_le_rb :
    Serialisability.executionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      RedBlue.executionSpecification := by
  intro ⟨h, ae⟩ hSer
  have hCausal := (ser_le_cc ⟨h, ae⟩ hSer).1
  have hArLeVis := (Serialisability.satisfies_iff_ar_le_vis ae).mp hSer.1
  refine ⟨⟨hCausal, ?_⟩, hSer.2⟩
  apply (RedBlue.satisfies_iff_serialisable_comp_ar_comp_serialisable_le_vis ae).mpr
  calc
    _ = [h.Serialisable]ᵣ ∘ᵣ ae.ar ∘ᵣ [h.Serialisable]ᵣ := rfl
    _ ≤ ae.ar := diagonalTest_comp_comp_diagonalTest_le ae.ar (h.Serialisable) (h.Serialisable)
    _ ≤ ae.vis := hArLeVis

end ExecutionSpecification

namespace ConsistencyModel

/-- Every RedBlue history belongs to the Read Atomic model. -/
theorem rb_le_ra :
  let RB := RedBlue.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RA := ReadAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  RB ≤ RA := by
  intro RB RA
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.rb_le_ra

/-- Every RedBlue history belongs to the causal consistency model. -/
theorem rb_le_cc :
  let RB := RedBlue.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let CC := CausalConsistency.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  RB ≤ CC := by
  intro RB CC
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.rb_le_cc

/-- Every serialisable history belongs to the RedBlue model for its transaction markings. -/
theorem ser_le_rb :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RB := RedBlue.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ RB := by
  intro SER RB
  exact ExecutionSpecification.modelOf_monotone _ _ ExecutionSpecification.ser_le_rb

end ConsistencyModel

end MarkedBehaviours

end AlgebraicLaws
