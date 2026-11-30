-- Prove2me | Theorems.hex_f0.hex_e4.Thm_Formalism_MainNotions_LeviCoordinates_cn_one_lt_rd
-- name    : Formalism.MainNotions.LeviCoordinates.cn_one_lt_rd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:21:53.636289+00:00
-- url     : https://prove2.me/theorems/f0e4295a-795f-5e2d-aeb2-f307f2e7a7cc
-- title:
--   Levi Coordinates: cn one lt rd
-- statement:
--   The Levi Coordinates construction uses the cn one lt rd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnOneLtRd.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnOneLtRd.lean#L70-L80

import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (dimN Vsph)

theorem Formalism.MainNotions.LeviCoordinates.cn_one_lt_rd (I : AutInst) : 1 < I.rd := by sorry
