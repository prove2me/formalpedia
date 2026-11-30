-- Prove2me | Theorems.hex_f8.hex_41.Thm_QEC_Coding_BDL26TransposedStoppedDecoder_pairedResidual_phase
-- name    : QEC.Coding.BDL26TransposedStoppedDecoder.pairedResidual_phase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T15:30:49.51331+00:00
-- url     : https://prove2.me/theorems/f841acec-bc18-4395-b67e-9d09ff745be7
-- title:
--   BDL26 Transposed Stopped Decoder: paired Residual phase
-- statement:
--   The stored binary sign includes the nonzero-background overlap term.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/TransposedStoppedDecoder.lean#L230-L236
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/TransposedStoppedDecoder.lean#L230-L236

import Definitions.hex_f9.hex_1b.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder_Base
import Definitions.hex_d7.hex_66.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_History
import Definitions.hex_28.hex_2f.Def_QEC_Coding_CSS_DaviesLocality
import Definitions.hex_81.hex_c3.Def_QEC_Coding_CSS_Distance
import Definitions.hex_ec.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26TransposedStoppedDecoder
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RZMap1CoordinateBridge MultiscaleDecoder
open PauliSymplectic BDL26CSSHamiltonian
open scoped Classical BigOperators

theorem QEC.Coding.BDL26TransposedStoppedDecoder.pairedResidual_phase (S : OddScale) (n : Nat) (u : XSyndromeDomain S n)
    (v : ZSyndromeDomain S n) (E : Binary (Physical S (n + 2))) :
    (pairedResidual S n u v E).phase = E.phase +
      (∑ q, xCorrection S n u q * E.vector.zPart q) +
      ∑ q, (E.vector.xPart q + xCorrection S n u q) *
        zCorrection S n (translateZ S n v E.vector.zPart) q := by sorry
