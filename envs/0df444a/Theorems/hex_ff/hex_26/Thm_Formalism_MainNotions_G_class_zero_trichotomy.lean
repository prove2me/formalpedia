-- Prove2me | Theorems.hex_ff.hex_26.Thm_Formalism_MainNotions_G_class_zero_trichotomy
-- name    : Formalism.MainNotions.G.class_zero_trichotomy
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:32:13.456083+00:00
-- url     : https://prove2.me/theorems/ff26a0db-6d3b-550c-94be-77a494ac60e7
-- title:
--   G: class zero trichotomy
-- statement:
--   The G construction uses the class zero trichotomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IsResidueClassZero.lean#L116-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IsResidueClassZero.lean#L116-L121

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G

theorem Formalism.MainNotions.G.class_zero_trichotomy {D : D7} {p : ℕ} (h : IsResidueClassZero D p) : HEv D p ∨ hP D p = 0 ∨ IsCs D p := by sorry
