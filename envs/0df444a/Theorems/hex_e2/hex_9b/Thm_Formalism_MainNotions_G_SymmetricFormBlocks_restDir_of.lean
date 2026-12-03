-- Prove2me | Theorems.hex_e2.hex_9b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restDir_of
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restDir_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:51:15.042485+00:00
-- url     : https://prove2.me/theorems/e29b6ae7-1819-5220-81be-b345afeae6c4
-- title:
--   Symmetric Form Blocks: rest Dir of
-- statement:
--   The Symmetric Form Blocks construction uses the rest Dir of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestDirOf.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestDirOf.lean#L31-L32

import Definitions.hex_8e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MemIntPolIff
import Definitions.hex_38.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDirOf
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
variable {C0 CE1 CE2 X}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restDir_of (hQ : RestDirQ C0 CE1 CE2 X) (hB : RestDimBC C0 CE1 CE2 X) : RestDir C0 CE1 CE2 X := by sorry
