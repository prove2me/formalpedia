-- Prove2me | Theorems.hex_e4.hex_9e.Thm_Formalism_MainNotions_Inhab_thetaZero_bm
-- name    : Formalism.MainNotions.Inhab.thetaZero_bm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:34:01.085624+00:00
-- url     : https://prove2.me/theorems/e49e4010-da53-5650-9eb6-bf015b210560
-- title:
--   Inhab: theta Zero bm
-- statement:
--   The Inhab construction uses the theta Zero bm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraTheta.lean#L193-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraTheta.lean#L193-L194

import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.BasicNotions.Examples₂ NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.Inhab.thetaZero_bm (D : D7) (h : ∀ u μ φ F, D.what₂.perCol u μ φ F = 0) : (thetaZero D).TieBm := by sorry
