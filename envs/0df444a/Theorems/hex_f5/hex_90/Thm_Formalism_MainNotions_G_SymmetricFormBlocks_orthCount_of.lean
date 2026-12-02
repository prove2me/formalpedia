-- Prove2me | Theorems.hex_f5.hex_90.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_orthCount_of
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.orthCount_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:19:06.022609+00:00
-- url     : https://prove2.me/theorems/f59079bb-20d5-59da-975e-9d67e8c2f4f2
-- title:
--   Symmetric Form Blocks: orth Count of
-- statement:
--   The Symmetric Form Blocks construction uses the orth Count of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/OrthCountOf.lean#L44-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/OrthCountOf.lean#L44-L62

import Definitions.hex_86.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiAddLeft
import Definitions.hex_07.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthCountOf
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
open MvPolynomial Finset
open Classical

theorem Formalism.MainNotions.G.SymmetricFormBlocks.orthCount_of (h : GoodLeSmall) : OrthCount := by sorry
