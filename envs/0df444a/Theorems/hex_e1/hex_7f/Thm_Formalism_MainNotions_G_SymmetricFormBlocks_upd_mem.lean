-- Prove2me | Theorems.hex_e1.hex_7f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_upd_mem
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.upd_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:51:56.885224+00:00
-- url     : https://prove2.me/theorems/e17fde2d-da79-5198-9cd1-b89c4e503368
-- title:
--   Symmetric Form Blocks: upd mem
-- statement:
--   The Symmetric Form Blocks construction uses the upd mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RatioConditionOfSegFacts.lean#L46-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RatioConditionOfSegFacts.lean#L46-L61

import Definitions.hex_63.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DigitsOKOfCompat
import Definitions.hex_30.hex_31.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RatioConditionOfSegFacts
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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.upd_mem (dl : DCl X) (aTop : Fin X.s → ℕ) (ha : aTop ∈ cbox C0 CE1 CE2 X dl) (i : Fin (X.S C0 CE1 CE2).t) :
    upd C0 CE1 CE2 X dl aTop i ∈ cbox C0 CE1 CE2 X dl := by sorry
