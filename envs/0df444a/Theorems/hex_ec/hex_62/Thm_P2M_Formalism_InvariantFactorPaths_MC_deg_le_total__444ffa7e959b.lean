-- Prove2me | Theorems.hex_ec.hex_62.Thm_P2M_Formalism_InvariantFactorPaths_MC_deg_le_total__444ffa7e959b
-- name    : P2M_Formalism_InvariantFactorPaths_MC_deg_le_total__444ffa7e959b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:56:27.87169+00:00
-- url     : https://prove2.me/theorems/ec62cdf3-834b-4b28-88ea-fd9123653a4f
-- title:
--   P2 M Formalism Invariant Factor Paths MC deg le total  444ffa7e959b: P2 M Formalism Invariant Factor Paths MC deg le total  444ffa7e959b
-- statement:
--   The P2 M Formalism Invariant Factor Paths MC deg le total  444ffa7e959b construction uses the P2 M Formalism Invariant Factor Paths MC deg le total  444ffa7e959b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/PartnerMeanCoordinates/PartnerMeanProofs/GramHypothesisOfLogBound.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/PartnerMeanCoordinates/PartnerMeanProofs/GramHypothesisOfLogBound.lean#L120-L122

import Definitions.hex_2b.hex_fc.Def_Formalism_PolynomialDimension_ChainOrderLetters
import Definitions.hex_e4.hex_6d.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_TheoremMCKap7
import Definitions.hex_9c.hex_90.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_NatLogLeOfLe
import Definitions.hex_58.hex_17.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_GammaZeroIntegral
import Definitions.hex_d5.hex_ee.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_TheoremMXBOfPoint
import Definitions.hex_ab.hex_c4.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_GramHypothesisOfLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.MC
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW Formalism.InvariantFactorPaths.L4 MvPolynomial Finset

theorem P2M_Formalism_InvariantFactorPaths_MC_deg_le_total__444ffa7e959b {N : ℕ} (LL : Letters N) (x : Fin N) : LL.deg x ≤ LL.total := by sorry

alias «Formalism».«InvariantFactorPaths».«MC».«deg_le_total'» := P2M_Formalism_InvariantFactorPaths_MC_deg_le_total__444ffa7e959b
