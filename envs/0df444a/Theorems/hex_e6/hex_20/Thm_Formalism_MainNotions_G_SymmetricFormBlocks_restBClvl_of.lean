-- Prove2me | Theorems.hex_e6.hex_20.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restBClvl_of
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restBClvl_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:21:30.576216+00:00
-- url     : https://prove2.me/theorems/e6207689-9ae6-572e-9942-c1be525c8fb4
-- title:
--   Symmetric Form Blocks: rest BClvl of
-- statement:
--   The Symmetric Form Blocks construction uses the rest BClvl of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestBCdimOfYbc.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestBCdimOfYbc.lean#L108-L111

import Definitions.hex_06.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankLjjSpan
import Definitions.hex_2c.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestBCdimOfYbc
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
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.CountingStatementReduction
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restBClvl_of (hY : RestYbc) : RestBClvl C0 CE1 CE2 X := by sorry
