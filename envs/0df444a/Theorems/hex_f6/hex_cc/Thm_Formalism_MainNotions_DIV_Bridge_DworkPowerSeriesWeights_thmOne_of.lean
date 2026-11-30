-- Prove2me | Theorems.hex_f6.hex_cc.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_thmOne_of
-- name    : Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.thmOne_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:17:37.880132+00:00
-- url     : https://prove2.me/theorems/f6cced08-2c80-5dfb-abe9-cc3cd26301b6
-- title:
--   Dwork Power Series Weights: thm One of
-- statement:
--   The Dwork Power Series Weights construction uses the thm One of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/DworkPowerSeriesWeights.lean#L235-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/DworkPowerSeriesWeights.lean#L235-L262

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_3d.hex_af.Def_Formalism_GaussJetBounds_GaussJetProofs_WeightsAddOverOrbitFamily
import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds

theorem Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.thmOne_of (hB : TieB) (hB0 : KernelFromTwistOneLetter) (hF : TieFrameOne) (L : product_zeroth_first_parts.Loc1) (hL : L.AdmB) : L.ThmOne 1 := by sorry
