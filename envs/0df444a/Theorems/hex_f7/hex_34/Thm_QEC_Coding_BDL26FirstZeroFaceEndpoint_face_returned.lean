-- Prove2me | Theorems.hex_f7.hex_34.Thm_QEC_Coding_BDL26FirstZeroFaceEndpoint_face_returned
-- name    : QEC.Coding.BDL26FirstZeroFaceEndpoint.face_returned
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T06:46:32.985405+00:00
-- url     : https://prove2.me/theorems/f734fd99-a764-4360-8222-84df99126ba5
-- title:
--   BDL26 First Zero Face Endpoint: face returned
-- statement:
--   The exact returned word is kept; no equality of input and returned owners.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/FirstZeroFaceEndpoint.lean#L74-L83
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/FirstZeroFaceEndpoint.lean#L74-L83

import Definitions.hex_41.hex_68.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_ActualFailureReadout
import Definitions.hex_d4.hex_8c.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_FirstZeroFaceEndpoint
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26FirstZeroFaceEndpoint
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26IndexedDecoder BDL26OwnerIncidenceMasks BDL26HistorySyndromeSensitivity
open BDL26HistoryErrorTelescoping BDL26HistoryLogicalResidual
open BDL26RZMap1CoordinateBridge BDL26RXLocalReplacement BDL26RZLocalReplacement
open BDL26LevelTwoCode BDL26LevelTwoDistance BDL26TannerLocalRegularity
open BDL26TransposedStoppedDecoder MultiscaleDecoder PauliSymplectic
open BDL26CSSHamiltonian BDL26ActualFailureReadout
open scoped Classical BigOperators

theorem QEC.Coding.BDL26FirstZeroFaceEndpoint.face_returned (S : OddScale) (z : (P S).Z)
    (f : ZDoubleCylinderFace (P S) z S) (h : Error S)
    (hh : faceSupported S z f h) :
    ∃ w : Word F (BDL26LevelTwoDecoder.ExecutableQ S),
      BDL26LevelTwoLocalBranchEndpoint.localSearch S (delta S h)=some w ∧
      D S (delta S h)=BDL26LevelTwoDecoder.toActualError S w ∧
      levelTwoLocalError S (D S (delta S h)) ∧ delta S (D S (delta S h))=delta S h := by sorry
