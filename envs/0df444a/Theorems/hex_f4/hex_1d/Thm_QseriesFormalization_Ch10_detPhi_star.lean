-- Prove2me | Theorems.hex_f4.hex_1d.Thm_QseriesFormalization_Ch10_detPhi_star
-- name    : QseriesFormalization.Ch10.detPhi_star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:53:40.27278+00:00
-- url     : https://prove2.me/theorems/f41df797-714b-5fd4-a73f-fedfb6515bdc
-- title:
--   Ch10: det Phi star
-- statement:
--   The Ch10 construction uses the det Phi star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ShintaniSector.lean#L62-L65
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ShintaniSector.lean#L62-L65

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_11.hex_38.Def_QseriesFormalization_Ch10_EmbeddingSigns
import Mathlib.Data.ZMod.Basic
import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.detPhi_star (u v : PhiInt) :
    detPhi (PhiInt.star u) (PhiInt.star v) = -detPhi u v := by sorry
