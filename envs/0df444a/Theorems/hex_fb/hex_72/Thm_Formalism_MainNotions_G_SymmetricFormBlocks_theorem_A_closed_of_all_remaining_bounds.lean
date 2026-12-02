-- Prove2me | Theorems.hex_fb.hex_72.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_theorem_A_closed_of_all_remaining_bounds
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.theorem_A_closed_of_all_remaining_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:09:03.649373+00:00
-- url     : https://prove2.me/theorems/fb7298ca-cef0-5973-ba78-f6a8a8f014ef
-- title:
--   Symmetric Form Blocks: theorem A closed of all remaining bounds
-- statement:
--   The Symmetric Form Blocks construction uses the theorem A closed of all remaining bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SegmentWeightedCountingBoundOfAllRemainingBounds.lean#L187-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SegmentWeightedCountingBoundOfAllRemainingBounds.lean#L187-L188

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_76.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_Imports
import Definitions.hex_57.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SegmentWeightedCountingBoundOfAllRemainingBounds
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.theorem_A_closed_of_all_remaining_bounds (D : Formalism.BasicNotions.D7) (h : RestAllE D) : IntegralityFromMetricForLargeConstants D := by sorry
