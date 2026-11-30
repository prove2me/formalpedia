-- Prove2me | Theorems.hex_df.hex_1c.Thm_GlobalTheory_UnitaryTheta_onB_smul
-- name    : GlobalTheory.UnitaryTheta.onB_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:16:55.900546+00:00
-- url     : https://prove2.me/theorems/df1c7bf6-a498-5591-9665-06a6cd9aa507
-- title:
--   Unitary Theta: on B smul
-- statement:
--   The Unitary Theta construction uses the on B smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAddHaarMeasurePi.lean#L54-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAddHaarMeasurePi.lean#L54-L69

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_7d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAddHaarMeasurePi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 MeasureTheory
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.UnitaryTheta

theorem GlobalTheory.UnitaryTheta.onB_smul (D : D7) {N N' r : ℕ} (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (hb : OnB D b)
    (z : D.host.K) (hz : D.host.φ₀ (z : D.host.E) * (starRingEnd ℂ) (D.host.φ₀ (z : D.host.E)) = 1) :
    OnB D (fun j => z • b j) := by sorry
