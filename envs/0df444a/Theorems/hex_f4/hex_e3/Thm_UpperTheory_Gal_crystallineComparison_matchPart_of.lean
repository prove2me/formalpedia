-- Prove2me | Theorems.hex_f4.hex_e3.Thm_UpperTheory_Gal_crystallineComparison_matchPart_of
-- name    : UpperTheory.Gal.crystallineComparison.matchPart_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:55.289222+00:00
-- url     : https://prove2.me/theorems/f4e37c14-231a-545f-8479-2b8883a37d7b
-- title:
--   crystalline Comparison: match Part of
-- statement:
--   The crystalline Comparison construction uses the match Part of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PMatchPart.lean#L7-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PMatchPart.lean#L7-L92

import Mathlib
import Definitions.hex_2d.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_SameNormBasic
import Definitions.hex_38.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PMatchPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct
open UpperTheory.Gal.crystallineComparison

theorem UpperTheory.Gal.crystallineComparison.matchPart_of :
    SameNormBasic → Matching → PermOfMap → MatchPart := by sorry
