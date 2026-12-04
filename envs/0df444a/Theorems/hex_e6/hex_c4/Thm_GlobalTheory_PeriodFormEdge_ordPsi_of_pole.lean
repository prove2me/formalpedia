-- Prove2me | Theorems.hex_e6.hex_c4.Thm_GlobalTheory_PeriodFormEdge_ordPsi_of_pole
-- name    : GlobalTheory.PeriodFormEdge.ordPsi_of_pole
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:21:15.251729+00:00
-- url     : https://prove2.me/theorems/e6c4a1d5-d1d5-52d2-bbba-0dc1d738d0ee
-- title:
--   Period Form Edge: ord Psi of pole
-- statement:
--   The Period Form Edge construction uses the ord Psi of pole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/BetaAtClosedPoint.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/BetaAtClosedPoint.lean#L17-L19

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PeriodFormEdge
open ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]

theorem GlobalTheory.PeriodFormEdge.ordPsi_of_pole (D : DegPre R) (χ : D.X) (h : ¬ D.PsiIn χ ⊤) : ordPsi D χ = 0 := by sorry
