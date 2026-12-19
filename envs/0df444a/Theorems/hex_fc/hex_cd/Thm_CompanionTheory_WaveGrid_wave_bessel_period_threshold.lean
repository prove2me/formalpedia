-- Prove2me | Theorems.hex_fc.hex_cd.Thm_CompanionTheory_WaveGrid_wave_bessel_period_threshold
-- name    : CompanionTheory.WaveGrid.wave_bessel_period_threshold
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T23:53:28.448272+00:00
-- url     : https://prove2.me/theorems/fccd1979-5dcf-5ae5-9891-2251c86d7ba7
-- title:
--   Wave Grid: wave bessel period threshold
-- statement:
--   The Wave Grid construction uses the wave bessel period threshold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WeightedBoundRotatedUniformOfCubicThreshold.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WeightedBoundRotatedUniformOfCubicThreshold.lean#L23-L28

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

theorem CompanionTheory.WaveGrid.wave_bessel_period_threshold {t : ∀ n : ℕ, (Fin n → Bool) → ℝ} {Ct : ℝ} (hCt : 0 ≤ Ct) (ht : ∀ n ε, 1 ≤ n → t n ε ≤ Ct * (n : ℝ) ^ 3)
    (hZ : ZuckT t) (hZd : ZuckDualT t) (H : WEnd.In91) (Cb : ℝ) : WEnd.WBp Cb := by sorry
