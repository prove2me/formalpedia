-- Prove2me | Theorems.hex_ed.hex_99.Thm_Formalism_MainNotions_DIV_Bridge_DworkPowerSeriesWeights_Wc_eq
-- name    : Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.Wc_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:17:31.841283+00:00
-- url     : https://prove2.me/theorems/ed99cbcb-90cd-5ed0-a6c0-bd7896311ee2
-- title:
--   Dwork Power Series Weights: Wc eq
-- statement:
--   The Dwork Power Series Weights construction uses the Wc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/DworkPowerSeriesWeights.lean#L124-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/DworkPowerSeriesWeights.lean#L124-L135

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
variable (L : product_zeroth_first_parts.Loc)

theorem Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.Wc_eq (s : ZMod L.d) :
    L.Wc s = Wcap L.l L.d L.TT (fun s => (L.nu s).rowLen 0) (fun s => (L.nu s).rowLen 1)
      (fun s => (L.nu s).cells.card) s := by sorry
