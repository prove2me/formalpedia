-- Prove2me | Theorems.hex_e7.hex_c0.Thm_CompanionTheory_WaveGrid_thrS_le
-- name    : CompanionTheory.WaveGrid.thrS_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T23:53:49.873485+00:00
-- url     : https://prove2.me/theorems/e7c0e58c-e520-5e76-8732-0e831065acf0
-- title:
--   Wave Grid: thr S le
-- statement:
--   The Wave Grid construction uses the thr S le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WeightedBoundRotatedUniformOfCubicThreshold.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WeightedBoundRotatedUniformOfCubicThreshold.lean#L49-L52

import Definitions.hex_d6.hex_07.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WeightedUniformRotatedOfExpansion
import Definitions.hex_fd.hex_fe.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EndpointDifferentTypesThreshold
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_c6.hex_c1.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckDualTThrS
import Definitions.hex_a4.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DiscreteSeriesUniqueLargeGap
import Definitions.hex_a0.hex_29.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WeightedBoundRotatedUniformOfCubicThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.BasicNotions CompanionTheory.LimBd.Main

theorem CompanionTheory.WaveGrid.thrS_le (n : ℕ) (ε : Fin n → Bool) (hn : 1 ≤ n) : ReciprocityTheory.ChartRestriction.DS.G2.thrS ε ≤ 43 * (n : ℝ) ^ 3 := by sorry
