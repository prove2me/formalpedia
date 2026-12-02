-- Prove2me | Theorems.hex_f3.hex_48.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restSymm_of
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restSymm_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:15:44.483811+00:00
-- url     : https://prove2.me/theorems/f348d258-069f-5cc6-946c-2fbc6f109379
-- title:
--   Symmetric Form Blocks: rest Symm of
-- statement:
--   The Symmetric Form Blocks construction uses the rest Symm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PhisBSelfAdj.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/PhisBSelfAdj.lean#L70-L74

import Definitions.hex_86.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiAddLeft
import Definitions.hex_56.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfLatticeInclusion
import Definitions.hex_ea.hex_08.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamDeg
import Definitions.hex_31.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBSelfAdj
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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restSymm_of (hT : RestTieComm) (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst) : RestSymm C0 CE1 CE2 X := by sorry
