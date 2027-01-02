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
| SER | `Serialisability` |
| UA | `UpdateAtomic` |
| CC | `CausalConsistency` |
| CP | `ConsistentPrefix` |
| PSI | `ParallelSnapshotIsolation` |
| SI | `SnapshotIsolation` |
| RB | `RedBlue` |

Each namespace provides an execution `specification` and its induced history-level
`model`. All seven specifications include LWW. The CC, PSI, and RedBlue definitions
explicitly require causal visibility; SER, CP, and SI imply it through their axioms.
Session-order preservation is not an implicit requirement of these definitions.

The abbreviations in theorem statements refer to models; results whose names contain
`_spec_` compare execution specifications. Specification inclusions lift to model
inclusions by reusing the execution witness.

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
def lww : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ ae.IsLWW

end ExecutionSpecification

namespace ReadAtomic
def specification : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  ExecutionSpecification.lww

def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  modelOf specification
end ReadAtomic

namespace Serialisability

/-- The serialisability axiom requires visibility to contain arbitration. -/
def visTotalOrder : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ Satisfies ae Serialisability.guarantee

/-- A shared execution witness satisfies the serialisability axiom and last write wins. -/
def specification : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  visTotalOrder ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the serialisability specification. -/
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  modelOf specification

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
def specification : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  noWriteConflicts ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the update-atomicity specification. -/
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  modelOf specification

end UpdateAtomic

namespace CausalConsistency

/-- The visibility relation of the execution is transitive. -/
def transitiveVis :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ ae.IsCausal

/-- A shared execution witness satisfies causal visibility and last write wins. -/
def specification : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  transitiveVis ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the causal consistency specification. -/
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  modelOf specification

end CausalConsistency

namespace ConsistentPrefix

/-- Visibility contains every arbitration predecessor of a visible transaction. -/
def consistentPrefix :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ Satisfies ae ConsistentPrefix.guarantee

/-- A shared execution witness satisfies the consistent-prefix axiom and last write wins. -/
def specification : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  consistentPrefix ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the consistent-prefix specification. -/
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  modelOf specification

end ConsistentPrefix

namespace ParallelSnapshotIsolation

/-- The execution satisfies the existing causality and update-atomicity predicate for PSI. -/
def psi :
    ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ PSI ae

/-- A shared execution witness satisfies PSI and last write wins. -/
def specification : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  psi ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the PSI specification. -/
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  modelOf specification

end ParallelSnapshotIsolation

namespace SnapshotIsolation

/-- The execution satisfies the CP and per-variable UA axioms used by the SI laws. -/
def si : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ Satisfies ae ConsistentPrefix.guarantee ∧
    ∀ x : readWrite.Var, Satisfies ae (UpdateAtomic.guarantee x)

/-- A shared execution witness satisfies SI and last write wins. -/
def specification : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  si ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the SI specification. -/
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  modelOf specification

end SnapshotIsolation

namespace RedBlue

variable [serialisableMarker : SerialisableMarkerBehaviour Behaviour]

/-- The execution is causal and visibility orders marked transactions according to arbitration. -/
def redBlue : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  fun ⟨_, ae⟩ ↦ ae.IsCausal ∧ Satisfies ae RedBlue.guarantee

/-- A shared execution witness satisfies the RedBlue constraints and last write wins. -/
def specification : ExecutionSpecification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  redBlue ⊓ ExecutionSpecification.lww

/-- Histories admitting an execution satisfying the RedBlue specification. -/
def model : ConsistencyModel (Tx := Tx) (Session := Session) (Behaviour := Behaviour) :=
  modelOf specification

end RedBlue

/-- Every serialisable execution satisfies the update-atomic specification. -/
theorem ser_spec_le_ua_spec :
    Serialisability.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      UpdateAtomic.specification := by
  unfold Serialisability.specification
  unfold UpdateAtomic.specification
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
theorem ser_spec_le_cp_spec :
    Serialisability.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ConsistentPrefix.specification := by
  dsimp only [Serialisability.specification, ConsistentPrefix.specification]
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
theorem cp_spec_le_cc_spec :
    ConsistentPrefix.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      CausalConsistency.specification := by
  dsimp only [ConsistentPrefix.specification, CausalConsistency.specification]
  gcongr
  intro ⟨h, ae⟩ hConsistentPrefix
  exact ConsistentPrefix.isCausal_of_satisfies ae hConsistentPrefix

/-- Every serialisable execution satisfies the causal consistency specification. -/
theorem ser_spec_le_cc_spec :
    Serialisability.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      CausalConsistency.specification := by
  exact le_trans ser_spec_le_cp_spec cp_spec_le_cc_spec

/-- Every PSI execution satisfies the causal consistency specification. -/
theorem psi_spec_le_cc_spec :
    ParallelSnapshotIsolation.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      CausalConsistency.specification := by
  dsimp only [ParallelSnapshotIsolation.specification, CausalConsistency.specification]
  gcongr
  intro ⟨h, ae⟩ hPSI
  dsimp only [ParallelSnapshotIsolation.psi, ParallelSnapshotIsolation.PSI] at hPSI
  exact hPSI.1

/-- Every PSI execution satisfies the update-atomic specification. -/
theorem psi_spec_le_ua_spec :
    ParallelSnapshotIsolation.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      UpdateAtomic.specification := by
  dsimp only [ParallelSnapshotIsolation.specification, UpdateAtomic.specification]
  gcongr
  intro ⟨h, ae⟩ hPSI
  dsimp only [ParallelSnapshotIsolation.psi, ParallelSnapshotIsolation.PSI] at hPSI
  simp only [UpdateAtomic.noWriteConflicts, iInf_apply, iInf_Prop_eq]
  exact hPSI.2

/-- A PSI execution satisfies the causal and update-atomic specifications with the same witness. -/
theorem psi_spec_le_cc_inf_ua_spec :
    ParallelSnapshotIsolation.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      CausalConsistency.specification ⊓ UpdateAtomic.specification := by
  exact le_inf psi_spec_le_cc_spec psi_spec_le_ua_spec

/-- One execution satisfying both causal consistency and update atomicity satisfies PSI. -/
theorem cc_inf_ua_spec_le_psi_spec :
    CausalConsistency.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ⊓
      UpdateAtomic.specification ≤ ParallelSnapshotIsolation.specification := by
  dsimp only [
    CausalConsistency.specification,
    UpdateAtomic.specification,
    ParallelSnapshotIsolation.specification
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
theorem psi_spec_eq_cc_inf_ua_spec :
    ParallelSnapshotIsolation.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) =
      CausalConsistency.specification ⊓ UpdateAtomic.specification := by
  exact le_antisymm psi_spec_le_cc_inf_ua_spec cc_inf_ua_spec_le_psi_spec

/-- Every SI execution satisfies the consistent-prefix specification. -/
theorem si_spec_le_cp_spec :
    SnapshotIsolation.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ConsistentPrefix.specification := by
  dsimp only [SnapshotIsolation.specification, ConsistentPrefix.specification]
  gcongr
  intro ⟨h, ae⟩ hSI
  dsimp only [SnapshotIsolation.si] at hSI
  exact hSI.1

/-- Every SI execution satisfies the update-atomic specification. -/
theorem si_spec_le_ua_spec :
    SnapshotIsolation.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      UpdateAtomic.specification := by
  dsimp only [SnapshotIsolation.specification, UpdateAtomic.specification]
  gcongr
  intro ⟨h, ae⟩ hSI
  dsimp only [SnapshotIsolation.si] at hSI
  simp only [UpdateAtomic.noWriteConflicts, iInf_apply, iInf_Prop_eq]
  exact hSI.2

/-- An SI execution satisfies the CP and UA specifications with the same witness. -/
theorem si_spec_le_cp_inf_ua_spec :
    SnapshotIsolation.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ConsistentPrefix.specification ⊓ UpdateAtomic.specification := by
  exact le_inf si_spec_le_cp_spec si_spec_le_ua_spec

/-- One execution satisfying both consistent prefix and update atomicity satisfies SI. -/
theorem cp_inf_ua_spec_le_si_spec :
    ConsistentPrefix.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ⊓
      UpdateAtomic.specification ≤ SnapshotIsolation.specification := by
  dsimp only [
    ConsistentPrefix.specification,
    UpdateAtomic.specification,
    SnapshotIsolation.specification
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
theorem si_spec_eq_cp_inf_ua_spec :
    SnapshotIsolation.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) =
      ConsistentPrefix.specification ⊓ UpdateAtomic.specification := by
  exact le_antisymm si_spec_le_cp_inf_ua_spec cp_inf_ua_spec_le_si_spec

/-- Every SI execution satisfies the PSI specification. -/
theorem si_spec_le_psi_spec :
    SnapshotIsolation.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ParallelSnapshotIsolation.specification := by
  calc
    _ ≤ ConsistentPrefix.specification ⊓ UpdateAtomic.specification := si_spec_le_cp_inf_ua_spec
    _ ≤ CausalConsistency.specification ⊓ UpdateAtomic.specification := by
      exact inf_le_inf cp_spec_le_cc_spec le_rfl
    _ ≤ ParallelSnapshotIsolation.specification := cc_inf_ua_spec_le_psi_spec

/-- Every serialisable execution satisfies the SI specification. -/
theorem ser_spec_le_si_spec :
    Serialisability.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      SnapshotIsolation.specification := by
  refine le_trans ?_ cp_inf_ua_spec_le_si_spec
  exact le_inf ser_spec_le_cp_spec ser_spec_le_ua_spec

/-- Every serialisable execution satisfies the PSI specification. -/
theorem ser_spec_le_psi_spec :
    Serialisability.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ParallelSnapshotIsolation.specification := by
  refine le_trans ?_ cc_inf_ua_spec_le_psi_spec
  exact le_inf ser_spec_le_cc_spec ser_spec_le_ua_spec

/-- Every update-atomic execution satisfies the Read Atomic specification. -/
theorem ua_spec_le_ra_spec :
    UpdateAtomic.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ReadAtomic.specification := by
  exact inf_le_right

/-- Every causally consistent execution satisfies the Read Atomic specification. -/
theorem cc_spec_le_ra_spec :
    CausalConsistency.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ReadAtomic.specification := by
  exact inf_le_right

/-- Every consistent-prefix execution satisfies the Read Atomic specification. -/
theorem cp_spec_le_ra_spec :
    ConsistentPrefix.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ReadAtomic.specification := by
  exact inf_le_right

/-- Every PSI execution satisfies the Read Atomic specification. -/
theorem psi_spec_le_ra_spec :
    ParallelSnapshotIsolation.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ReadAtomic.specification := by
  exact inf_le_right

/-- Every SI execution satisfies the Read Atomic specification. -/
theorem si_spec_le_ra_spec :
    SnapshotIsolation.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ReadAtomic.specification := by
  exact inf_le_right

/-- Every serialisable execution satisfies the Read Atomic specification. -/
theorem ser_spec_le_ra_spec :
    Serialisability.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ReadAtomic.specification := by
  exact inf_le_right

/-- Every serialisable history belongs to the update-atomic consistency model. -/
theorem ser_le_ua :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let UA := UpdateAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ UA := by
  intro SER UA
  exact modelOf_monotone _ _ ser_spec_le_ua_spec

/-- Every serialisable history belongs to the consistent-prefix consistency model. -/
theorem ser_le_cp :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let CP := ConsistentPrefix.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ CP := by
  intro SER CP
  exact modelOf_monotone _ _ ser_spec_le_cp_spec

/-- Every consistent-prefix history belongs to the causal consistency model. -/
theorem cp_le_cc :
  let CP := ConsistentPrefix.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let CC := CausalConsistency.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  CP ≤ CC := by
  intro CP CC
  exact modelOf_monotone _ _ cp_spec_le_cc_spec

/-- Every serialisable history belongs to the causal consistency model. -/
theorem ser_le_cc :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let CC := CausalConsistency.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ CC := by
  intro SER CC
  exact modelOf_monotone _ _ ser_spec_le_cc_spec

/-- Every PSI history belongs to the causal consistency model. -/
theorem psi_le_cc :
  let PSI := ParallelSnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let CC := CausalConsistency.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  PSI ≤ CC := by
  intro PSI CC
  exact modelOf_monotone _ _ psi_spec_le_cc_spec

/-- Every PSI history belongs to the update-atomic consistency model. -/
theorem psi_le_ua :
  let PSI := ParallelSnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let UA := UpdateAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  PSI ≤ UA := by
  intro PSI UA
  exact modelOf_monotone _ _ psi_spec_le_ua_spec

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
  exact modelOf_monotone _ _ si_spec_le_cp_spec

/-- Every SI history belongs to the update-atomic consistency model. -/
theorem si_le_ua :
  let SI := SnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let UA := UpdateAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SI ≤ UA := by
  intro SI UA
  exact modelOf_monotone _ _ si_spec_le_ua_spec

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
  exact modelOf_monotone _ _ si_spec_le_psi_spec

/-- Every serialisable history belongs to the SI consistency model. -/
theorem ser_le_si :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let SI := SnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ SI := by
  intro SER SI
  exact modelOf_monotone _ _ ser_spec_le_si_spec

/-- Every serialisable history belongs to the PSI consistency model. -/
theorem ser_le_psi :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let PSI := ParallelSnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ PSI := by
  intro SER PSI
  exact modelOf_monotone _ _ ser_spec_le_psi_spec

/-- Every update-atomic history belongs to the Read Atomic model. -/
theorem ua_le_ra :
  let UA := UpdateAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RA := ReadAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  UA ≤ RA := by
  intro UA RA
  exact modelOf_monotone _ _ ua_spec_le_ra_spec

/-- Every causally consistent history belongs to the Read Atomic model. -/
theorem cc_le_ra :
  let CC := CausalConsistency.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RA := ReadAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  CC ≤ RA := by
  intro CC RA
  exact modelOf_monotone _ _ cc_spec_le_ra_spec

/-- Every consistent-prefix history belongs to the Read Atomic model. -/
theorem cp_le_ra :
  let CP := ConsistentPrefix.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RA := ReadAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  CP ≤ RA := by
  intro CP RA
  exact modelOf_monotone _ _ cp_spec_le_ra_spec

/-- Every PSI history belongs to the Read Atomic model. -/
theorem psi_le_ra :
  let PSI := ParallelSnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RA := ReadAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  PSI ≤ RA := by
  intro PSI RA
  exact modelOf_monotone _ _ psi_spec_le_ra_spec

/-- Every SI history belongs to the Read Atomic model. -/
theorem si_le_ra :
  let SI := SnapshotIsolation.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RA := ReadAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SI ≤ RA := by
  intro SI RA
  exact modelOf_monotone _ _ si_spec_le_ra_spec

/-- Every serialisable history belongs to the Read Atomic model. -/
theorem ser_le_ra :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RA := ReadAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ RA := by
  intro SER RA
  exact modelOf_monotone _ _ ser_spec_le_ra_spec

section MarkedBehaviours

variable [serialisableMarker : SerialisableMarkerBehaviour Behaviour]

/-- Every RedBlue execution satisfies the Read Atomic specification. -/
theorem rb_spec_le_ra_spec :
    RedBlue.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      ReadAtomic.specification := by
  exact inf_le_right

/-- Every RedBlue execution satisfies the causal consistency specification. -/
theorem rb_spec_le_cc_spec :
    RedBlue.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      CausalConsistency.specification := by
  intro ⟨h, ae⟩ hRedBlue
  obtain ⟨⟨hCausal, _⟩, hLww⟩ := hRedBlue
  exact ⟨hCausal, hLww⟩

/-- Every serialisable execution satisfies the RedBlue specification for its transaction markings. -/
theorem ser_spec_le_rb_spec :
    Serialisability.specification (Tx := Tx) (Session := Session) (Behaviour := Behaviour) ≤
      RedBlue.specification := by
  intro ⟨h, ae⟩ hSer
  have hCausal := (ser_spec_le_cc_spec ⟨h, ae⟩ hSer).1
  have hArLeVis := (Serialisability.satisfies_iff_ar_le_vis ae).mp hSer.1
  refine ⟨⟨hCausal, ?_⟩, hSer.2⟩
  apply (RedBlue.satisfies_iff_serialisable_comp_ar_comp_serialisable_le_vis ae).mpr
  calc
    _ = [h.Serialisable]ᵣ ∘ᵣ ae.ar ∘ᵣ [h.Serialisable]ᵣ := rfl
    _ ≤ ae.ar := diagonalTest_comp_comp_diagonalTest_le ae.ar (h.Serialisable) (h.Serialisable)
    _ ≤ ae.vis := hArLeVis

/-- Every RedBlue history belongs to the Read Atomic model. -/
theorem rb_le_ra :
  let RB := RedBlue.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RA := ReadAtomic.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  RB ≤ RA := by
  intro RB RA
  exact modelOf_monotone _ _ rb_spec_le_ra_spec

/-- Every RedBlue history belongs to the causal consistency model. -/
theorem rb_le_cc :
  let RB := RedBlue.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let CC := CausalConsistency.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  RB ≤ CC := by
  intro RB CC
  exact modelOf_monotone _ _ rb_spec_le_cc_spec

/-- Every serialisable history belongs to the RedBlue model for its transaction markings. -/
theorem ser_le_rb :
  let SER := Serialisability.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  let RB := RedBlue.model (Tx := Tx) (Session := Session) (Behaviour := Behaviour)
  SER ≤ RB := by
  intro SER RB
  exact modelOf_monotone _ _ ser_spec_le_rb_spec

end MarkedBehaviours

end AlgebraicLaws
