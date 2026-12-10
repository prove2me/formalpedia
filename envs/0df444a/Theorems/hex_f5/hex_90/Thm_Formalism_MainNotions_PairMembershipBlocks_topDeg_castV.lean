-- Prove2me | Theorems.hex_f5.hex_90.Thm_Formalism_MainNotions_PairMembershipBlocks_topDeg_castV
-- name    : Formalism.MainNotions.PairMembershipBlocks.topDeg_castV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T20:45:23.911387+00:00
-- url     : https://prove2.me/theorems/f59086f0-88fe-5f90-9fd2-282245056943
-- title:
--   Pair Membership Blocks: top Deg cast V
-- statement:
--   The Pair Membership Blocks construction uses the top Deg cast V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlanePairsOnBlocksAt.lean#L97-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PlanePairsOnBlocksAt.lean#L97-L104

import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
import Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords

theorem Formalism.MainNotions.PairMembershipBlocks.topDeg_castV {n' m r K : ℕ} (hk : m + 1 = r + K) (b : Fin n' × Fin (r + K) →₀ ℕ) (t : Fin n') :
    topDeg (b.mapDomain (castV hk)) t = ∑ c, b (t, c) := by sorry
