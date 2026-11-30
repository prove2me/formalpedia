-- Prove2me | Theorems.hex_fd.hex_76.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restDecomp_proved
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restDecomp_proved
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:51:53.439135+00:00
-- url     : https://prove2.me/theorems/fd76eb82-b174-55f3-b12e-ae3de03df53b
-- title:
--   Symmetric Form Blocks: rest Decomp proved
-- statement:
--   The Symmetric Form Blocks construction uses the rest Decomp proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestDecompProved.lean#L89-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RestDecompProved.lean#L89-L118

import Definitions.hex_f0.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankEqSpanGen
import Definitions.hex_68.hex_6f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_TheoremM
import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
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
open MvPolynomial Finset Formalism.MainNotions.G

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restDecomp_proved : RestDecomp := by sorry
