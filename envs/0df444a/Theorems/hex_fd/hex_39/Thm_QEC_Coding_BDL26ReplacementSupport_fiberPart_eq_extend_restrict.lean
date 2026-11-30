-- Prove2me | Theorems.hex_fd.hex_39.Thm_QEC_Coding_BDL26ReplacementSupport_fiberPart_eq_extend_restrict
-- name    : QEC.Coding.BDL26ReplacementSupport.fiberPart_eq_extend_restrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T00:55:27.785308+00:00
-- url     : https://prove2.me/theorems/fd39eada-3dc2-4def-8118-30bade535746
-- title:
--   BDL26 Replacement Support: fiber Part eq extend restrict
-- statement:
--   The BDL26 Replacement Support construction uses the fiber Part eq extend restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementSupport.lean#L72-L86
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementSupport.lean#L72-L86

import Definitions.hex_89.hex_19.Def_QEC_Coding_FiniteAlternatingConstruction_RZCoordinateBridge
import Definitions.hex_bc.hex_f7.Def_QEC_Coding_FiniteAlternatingConstruction_QLocalWeight
import Definitions.hex_53.hex_5d.Def_QEC_Coding_FourDimensionalToricCode_Decoder_RXLocalCleaning
import Definitions.hex_cd.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementSupport
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26ReplacementSupport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement BDL26RZLocalReplacement BDL26RZMap1CoordinateBridge
open MultiscaleDecoder
open scoped BigOperators Classical
variable {Label Coordinate : Type} [Fintype Label] [Fintype Coordinate]
  [DecidableEq Label] [DecidableEq Coordinate]

theorem QEC.Coding.BDL26ReplacementSupport.fiberPart_eq_extend_restrict (owner : Coordinate → Label) (label : Label)
    (word : Word Field Coordinate) :
    fiberPart owner label word =
      zeroExtendWord (fiberRegion owner label)
        (fun coordinate => word coordinate.1) := by sorry
