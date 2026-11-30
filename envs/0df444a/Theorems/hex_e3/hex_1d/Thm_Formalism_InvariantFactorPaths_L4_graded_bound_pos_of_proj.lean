-- Prove2me | Theorems.hex_e3.hex_1d.Thm_Formalism_InvariantFactorPaths_L4_graded_bound_pos_of_proj
-- name    : Formalism.InvariantFactorPaths.L4.graded_bound_pos_of_proj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T02:23:55.535692+00:00
-- url     : https://prove2.me/theorems/e31dc278-13fd-5603-96bd-5febc7d81722
-- title:
--   L4: graded bound pos of proj
-- statement:
--   The L4 construction uses the graded bound pos of proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/GramBoundPosOfProjSat.lean#L51-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/GramBoundPosOfProjSat.lean#L51-L68

import Definitions.hex_24.hex_09.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementH
import Definitions.hex_1e.hex_03.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundUnconditionalOfSat
import Definitions.hex_85.hex_2e.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_Vanish
import Definitions.hex_71.hex_b2.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundPosOfProjSat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW MvPolynomial Finset

theorem Formalism.InvariantFactorPaths.L4.graded_bound_pos_of_proj (hX : HighestVectorProjectionPos) : GradedBoundOfSaturationPos := by sorry
