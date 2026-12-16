-- Prove2me | Theorems.hex_f7.hex_5a.Thm_Formalism_MainNotions_PairMembershipBlocks_restGeo
-- name    : Formalism.MainNotions.PairMembershipBlocks.restGeo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:06:14.983435+00:00
-- url     : https://prove2.me/theorems/f75a943d-734d-5f22-81ee-75032c303413
-- title:
--   Pair Membership Blocks: rest Geo
-- statement:
--   The Pair Membership Blocks construction uses the rest Geo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/FrameZeroLe.lean#L46-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/FrameZeroLe.lean#L46-L87

import Definitions.hex_d2.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_SymGSupport
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_52.hex_d0.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FrameZeroLe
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
open Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem Formalism.MainNotions.PairMembershipBlocks.restGeo : RestGeo := by sorry
