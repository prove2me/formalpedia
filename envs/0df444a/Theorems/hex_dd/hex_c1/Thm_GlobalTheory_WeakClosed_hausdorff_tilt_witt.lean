-- Prove2me | Theorems.hex_dd.hex_c1.Thm_GlobalTheory_WeakClosed_hausdorff_tilt_witt
-- name    : GlobalTheory.WeakClosed.hausdorff_tilt_witt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:17:50.246496+00:00
-- url     : https://prove2.me/theorems/ddc1fb1b-2127-5d97-b04e-90587779b529
-- title:
--   Weak Closed: hausdorff tilt witt
-- statement:
--   The Weak Closed construction uses the hausdorff tilt witt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleComparisonPiWachLatticeClosedWeak.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleComparisonPiWachLatticeClosedWeak.lean#L24-L26

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_3c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGaloisOrbitWittTensorLatticeWeakTopoloStatement
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOneTmulStatement
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JDANEqRangeStatement
import Definitions.hex_27.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactSpaceATopStatement
import Definitions.hex_46.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousWittCbInclusionSmulWeakTopologyStatement
import Definitions.hex_29.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleComparisonPiWachLatticeClosedWeak
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WeakClosed
open scoped Topology
open GlobalTheory GlobalTheory.WeakClosed
variable {l : ℕ} [Fact l.Prime]
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

theorem GlobalTheory.WeakClosed.hausdorff_tilt_witt : letI := cbTop l; T2Space (Cb l) := by sorry
