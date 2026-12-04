-- Prove2me | Theorems.hex_f3.hex_f9.Thm_GlobalTheory_Amb_polyCovered_pSpace
-- name    : GlobalTheory.Amb.polyCovered_pSpace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:57:37.937468+00:00
-- url     : https://prove2.me/theorems/f3f98ebc-7a0a-5a65-8a7b-0a2b30ae0dd0
-- title:
--   Amb: poly Covered p Space
-- statement:
--   The Amb construction uses the poly Covered p Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/TopologicalKrullDimOfPolyCovered.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ArakelovSingularities/TopologicalKrullDimOfPolyCovered.lean#L18-L19

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Definitions.hex_93.hex_4a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyCons
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyPb
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_62.hex_17.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_TopologicalKrullDimOfPolyCovered
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Amb
variable {k : Type} [CommRing k]

theorem GlobalTheory.Amb.polyCovered_pSpace [IsDomain k] (N : ℕ) : PolyCovered (PSpace.str k N) N := by sorry
