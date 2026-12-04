-- Prove2me | Theorems.hex_fb.hex_82.Thm_GlobalTheory_wignerShiftedPlacesExist_proof_shiftExists_of
-- name    : GlobalTheory.wignerShiftedPlacesExist_proof.shiftExists_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:02:47.471485+00:00
-- url     : https://prove2.me/theorems/fb82cb7f-cebe-5f7e-99d8-00ab97a0a44d
-- title:
--   wigner Shifted Places Exist proof: shift Exists of
-- statement:
--   The wigner Shifted Places Exist proof construction uses the shift Exists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WignerShiftedPlacesExistProof.lean#L100-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WignerShiftedPlacesExistProof.lean#L100-L127

import Mathlib
import Definitions.hex_b9.hex_f0.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ShiftExists
import Definitions.hex_f3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerMapsThreePlacesExistsStatement
import Definitions.hex_3d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShiftedTypesLowerBound
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WithRightAction
import Definitions.hex_54.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerShiftedPlacesExistProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutBP2
open GlobalTheory GlobalTheory.wignerShiftedPlacesExist_proof

theorem GlobalTheory.wignerShiftedPlacesExist_proof.shiftExists_of (hA : GlobalTheory.WigSh.AmapsShExists) : GlobalTheory.WigSh.ShiftExists := by sorry
