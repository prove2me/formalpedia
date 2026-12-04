-- Prove2me | Theorems.hex_ea.hex_01.Thm_GlobalTheory_WeakClosed_isTopologicalAddGroup_twTop
-- name    : GlobalTheory.WeakClosed.isTopologicalAddGroup_twTop
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:58.737145+00:00
-- url     : https://prove2.me/theorems/ea012029-ab4d-5c4e-884c-a650c725894b
-- title:
--   Weak Closed: is Topological Add Group tw Top
-- statement:
--   The Weak Closed construction uses the is Topological Add Group tw Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousWittCbInclusionSmulWeakTopology.lean#L63-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousWittCbInclusionSmulWeakTopology.lean#L63-L72

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_26.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfTailStatement
import Definitions.hex_fa.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowInclRSmulMemStatement
import Definitions.hex_ff.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearMapPiContinuousCoordStatement
import Definitions.hex_1d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousZlSmulStatement
import Definitions.hex_b3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousWittCbInclusionSmulWeakTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WeakClosed
open scoped Topology PowerSeries.WithPiTopology
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.WeakClosed

theorem GlobalTheory.WeakClosed.isTopologicalAddGroup_twTop {l : ℕ} [Fact l.Prime] {K LL : FinExt l} (T : Lt K LL) {d : ℕ}
    (b : LatB T d) : letI := twTop T b; IsTopologicalAddGroup (TW (RW LL) T) := by sorry
