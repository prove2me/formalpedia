-- Prove2me | Theorems.hex_dd.hex_77.Thm_Formalism_InvariantFactorPaths_MC_kap_num
-- name    : Formalism.InvariantFactorPaths.MC.kap_num
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:27:29.054047+00:00
-- url     : https://prove2.me/theorems/dd77db18-1cfc-49ad-9a44-c8f38b2f5cc4
-- title:
--   MC: kap num
-- statement:
--   The MC construction uses the kap num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/PartnerMeanCoordinates/PartnerMeanProofs/TheoremMCKap7.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/PartnerMeanCoordinates/PartnerMeanProofs/TheoremMCKap7.lean#L13-L16

import Definitions.hex_df.hex_6d.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_Statement
import Definitions.hex_29.hex_aa.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_GamIntC
import Definitions.hex_8c.hex_37.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_PartnerConditionHolds
import Definitions.hex_8a.hex_e1.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_RestrictedSaturationHolds
import Definitions.hex_1c.hex_ab.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_HighestVectorProjectionPos
import Definitions.hex_71.hex_b2.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundPosOfProjSat
import Definitions.hex_40.hex_9b.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_FinalLL
import Definitions.hex_e4.hex_6d.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_TheoremMCKap7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.MC
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.InvariantFactorPaths.OddLevelGainBounds Formalism.InvariantFactorPaths.OddLevelGainBounds.TB Formalism.InvariantFactorPaths.PW Formalism.InvariantFactorPaths.L4 MvPolynomial Finset

theorem Formalism.InvariantFactorPaths.MC.kap_num (N s : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) (hN : N ≤ 2 * s + 2) :
    (3 / 2 : ℝ) * (((N : ℝ) + 2) * Q) ≤ 3 * ((s : ℝ) + 2) * Q := by sorry
