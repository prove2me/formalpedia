-- Prove2me | Theorems.hex_de.hex_60.Thm_Formalism_MainNotions_flipOneThree_Pf_restTensor
-- name    : Formalism.MainNotions.flipOneThree.Pf.restTensor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:03:55.946505+00:00
-- url     : https://prove2.me/theorems/de605aec-6024-51a1-9692-37615c7f41db
-- title:
--   Pf: rest Tensor
-- statement:
--   The Pf construction uses the rest Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RestTensor.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RestTensor.lean#L17-L17

import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
import Definitions.hex_72.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RestTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.restTensor : RestTensor := by sorry
