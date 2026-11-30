-- Prove2me | Theorems.hex_e6.hex_31.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_l_dvd_pow
-- name    : PositivityTheory.CompleteLocalMinorRing.Minor.l_dvd_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:23:22.1073+00:00
-- url     : https://prove2.me/theorems/e6317f48-3131-4c31-9ca5-6153fc769a61
-- title:
--   Minor: l dvd pow
-- statement:
--   The Minor construction uses the l dvd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AdicCompleteSpans/MinorC.lean#L116-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AdicCompleteSpans/MinorC.lean#L116-L123

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.CompleteLocalMinorRing PositivityTheory.CompleteLocalMinorRing.Minor
open PowerSeries GlobalTheory.BK Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K]
variable (l : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
omit [IsUltrametricDist K]

theorem PositivityTheory.CompleteLocalMinorRing.Minor.l_dvd_pow [IsLocalRing O] (K : Type) [NormedField K] [Algebra O K] [IsUnitBall O K]
    [NormedAlgebra ℚ_[l] K] : ∀ c ∈ IsLocalRing.maximalIdeal O, ∃ n : ℕ, (l : O) ∣ c ^ n := by sorry
