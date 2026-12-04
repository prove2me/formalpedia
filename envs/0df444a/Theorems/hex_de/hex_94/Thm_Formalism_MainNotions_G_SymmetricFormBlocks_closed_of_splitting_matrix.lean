-- Prove2me | Theorems.hex_de.hex_94.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_splitting_matrix
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_splitting_matrix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T13:00:08.02923+00:00
-- url     : https://prove2.me/theorems/de94d22f-85eb-56c8-ba7b-733f4e1b9a56
-- title:
--   Symmetric Form Blocks: closed of splitting matrix
-- statement:
--   The Symmetric Form Blocks construction uses the closed of splitting matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ClosedOfSplittingMatrix.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ClosedOfSplittingMatrix.lean#L8-L10

import Definitions.hex_7e.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOrthogonalSplitting
import Definitions.hex_1e.hex_97.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_GoodLeSmallMat
import Definitions.hex_74.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfSplittingMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks

theorem Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_splitting_matrix (D : Formalism.BasicNotions.D7) (hS : OrthSplit) (hM : GoodLeSmallMat) (h : RestWinE D) :
    Formalism.MainNotions.flipOneThree.IntegralityFromMetricForLargeConstants D := by sorry
