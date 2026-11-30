-- Prove2me | Theorems.hex_f4.hex_41.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restDimBC_proved
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restDimBC_proved
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:57:04.033657+00:00
-- url     : https://prove2.me/theorems/f441d540-cd00-50a4-8ce6-c65c6d0388b3
-- title:
--   Symmetric Form Blocks: rest Dim BC proved
-- statement:
--   The Symmetric Form Blocks construction uses the rest Dim BC proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestDimBCProved.lean#L12-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestDimBCProved.lean#L12-L42

import Definitions.hex_38.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDirOf
import Definitions.hex_44.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LiMap
import Definitions.hex_33.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDimBCProved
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
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restDimBC_proved : RestDimBC C0 CE1 CE2 X := by sorry
