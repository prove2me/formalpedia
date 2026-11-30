-- Prove2me | Theorems.hex_ec.hex_5c.Thm_QEC_Coding_BDL26CanonicalRootWitnessCounterexample_actual_history_exact
-- name    : QEC.Coding.BDL26CanonicalRootWitnessCounterexample.actual_history_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T05:06:46.403311+00:00
-- url     : https://prove2.me/theorems/ec5c6224-22d4-4b80-9072-38eeccd23f65
-- title:
--   BDL26 Canonical Root Witness Counterexample: actual history exact
-- statement:
--   Exactly the two physical steps and the actual C2 correction; no lower step.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/CanonicalRootWitnessCounterexample.lean#L901-L908
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/CanonicalRootWitnessCounterexample.lean#L901-L908

import Definitions.hex_65.hex_47.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks
import Definitions.hex_44.hex_1b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformIsolation
import Definitions.hex_44.hex_51.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalRootWitnessCounterexample
set_option autoImplicit false
attribute [local irreducible] QEC.Coding.BDL26CanonicalHistoryMarks.rootComponent
open QEC QEC.Coding QEC.Coding.BDL26CanonicalRootWitnessCounterexample
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26TannerLocalRegularity BDL26RZLocalReplacement
open BDL26RXDecoderAdapter BDL26RZDecoderAdapter BDL26ReplacementSupport
open BDL26OwnerIncidenceMasks MultiscaleDecoder
open RXCoarseGraining RXCoarseGrainingData
open scoped Classical BigOperators
noncomputable section
open BDL26RZMap1CoordinateBridge BDL26ReplacementCochainMaps
open BDL26RXLocalReplacement BDL26RXStagedRestriction

theorem QEC.Coding.BDL26CanonicalRootWitnessCounterexample.actual_history_exact (S : OddScale) : actualHistory S 2 (upper4 S) =
    [CorrectionHistoryEntry.step (1 : StepIndex 2)
       (LevelTwoHistory.suffixOutput (indexedDecoderData S 4) 1 (topOut S)),
     CorrectionHistoryEntry.step (0 : StepIndex 2)
       (LevelTwoHistory.suffixOutput (indexedDecoderData S 4) 0 (nextOut S)),
     CorrectionHistoryEntry.base (storedBase S)] := by sorry
