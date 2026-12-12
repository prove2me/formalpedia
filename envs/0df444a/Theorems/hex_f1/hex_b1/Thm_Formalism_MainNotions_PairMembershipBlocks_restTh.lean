-- Prove2me | Theorems.hex_f1.hex_b1.Thm_Formalism_MainNotions_PairMembershipBlocks_restTh
-- name    : Formalism.MainNotions.PairMembershipBlocks.restTh
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:34:54.843266+00:00
-- url     : https://prove2.me/theorems/f1b1ba73-3a24-5e21-bd74-c9ef44dd1441
-- title:
--   Pair Membership Blocks: rest Th
-- statement:
--   The Pair Membership Blocks construction uses the rest Th property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ValSCongrSupp.lean#L151-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ValSCongrSupp.lean#L151-L194

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
import Definitions.hex_cd.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValSCongrSupp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics

theorem Formalism.MainNotions.PairMembershipBlocks.restTh : RestTh := by sorry
