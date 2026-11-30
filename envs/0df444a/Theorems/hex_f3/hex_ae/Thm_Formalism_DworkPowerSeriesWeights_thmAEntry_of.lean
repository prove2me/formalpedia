-- Prove2me | Theorems.hex_f3.hex_ae.Thm_Formalism_DworkPowerSeriesWeights_thmAEntry_of
-- name    : Formalism.DworkPowerSeriesWeights.thmAEntry_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:08:31.361671+00:00
-- url     : https://prove2.me/theorems/f3ae17b7-ef9a-491e-a525-cbed75163f5c
-- title:
--   Dwork Power Series Weights: thm AEntry of
-- statement:
--   The Dwork Power Series Weights construction uses the thm AEntry of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/TheoremAMatrixEntries.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/TheoremAMatrixEntries.lean#L59-L68

import Definitions.hex_f7.hex_c1.Def_Formalism_GaussJetBounds_StatementV
import Definitions.hex_39.hex_87.Def_Formalism_GaussJetBounds_GaussJetProofs_CoefficientBoundMembership
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_08.hex_66.Def_Formalism_GaussJetBounds_GaussJetProofs_TheoremAMatrixEntries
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
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds

theorem Formalism.DworkPowerSeriesWeights.thmAEntry_of (hW : ThmAWeyl) : ThmAEntry := by sorry
