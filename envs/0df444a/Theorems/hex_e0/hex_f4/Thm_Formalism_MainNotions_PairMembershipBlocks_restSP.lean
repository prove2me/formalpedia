-- Prove2me | Theorems.hex_e0.hex_f4.Thm_Formalism_MainNotions_PairMembershipBlocks_restSP
-- name    : Formalism.MainNotions.PairMembershipBlocks.restSP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T06:36:46.201413+00:00
-- url     : https://prove2.me/theorems/e0f4c79d-c155-57ca-af88-3dd38d37de62
-- title:
--   Pair Membership Blocks: rest SP
-- statement:
--   The Pair Membership Blocks construction uses the rest SP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PmatDetMem.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PmatDetMem.lean#L33-L48

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_55.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PmatDetMem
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem Formalism.MainNotions.PairMembershipBlocks.restSP : RestSP := by sorry
