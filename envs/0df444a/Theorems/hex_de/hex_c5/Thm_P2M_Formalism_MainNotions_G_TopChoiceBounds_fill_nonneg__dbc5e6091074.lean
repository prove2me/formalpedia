-- Prove2me | Theorems.hex_de.hex_c5.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_fill_nonneg__dbc5e6091074
-- name    : P2M_Formalism_MainNotions_G_TopChoiceBounds_fill_nonneg__dbc5e6091074
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:53.566447+00:00
-- url     : https://prove2.me/theorems/dec53129-89ae-516a-abe4-618dec83d51a
-- title:
--   P2 M Formalism Main Notions G Top Choice Bounds fill nonneg  dbc5e6091074: P2 M Formalism Main Notions G Top Choice Bounds fill nonneg  dbc5e6091074
-- statement:
--   The P2 M Formalism Main Notions G Top Choice Bounds fill nonneg  dbc5e6091074 construction uses the P2 M Formalism Main Notions G Top Choice Bounds fill nonneg  dbc5e6091074 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L4176-L4196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L4176-L4196

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}

theorem P2M_Formalism_MainNotions_G_TopChoiceBounds_fill_nonneg__dbc5e6091074 (X : Inst D L) (j : ℕ) (z : Bool × HH D) : 0 ≤ fill X (bL L) j z := by sorry

alias «Formalism».«MainNotions».«G».«TopChoiceBounds».«fill_nonneg₂» := P2M_Formalism_MainNotions_G_TopChoiceBounds_fill_nonneg__dbc5e6091074
