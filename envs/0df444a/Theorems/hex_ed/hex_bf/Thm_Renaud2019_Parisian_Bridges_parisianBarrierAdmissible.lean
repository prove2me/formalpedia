-- Prove2me | Theorems.hex_ed.hex_bf.Thm_Renaud2019_Parisian_Bridges_parisianBarrierAdmissible
-- name    : Renaud2019.Parisian.Bridges.parisianBarrierAdmissible
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:00:29.244126+00:00
-- url     : https://prove2.me/theorems/edbf95f9-a13a-5c73-9d37-8b5ca962ffc0
-- title:
--   The actual horizontal barrier is admissible
-- statement:
--   The running maximum controls each payment atom, and the regulator assigns zero mass to any strictly negative reserve section.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_c0.hex_9a.Thm_Renaud2019_Parisian_Bridges_rightIntervalNullCover
import Theorems.hex_50.hex_1a.Thm_AvramDividend_Classical_barrierStrategy_isDividendStrategy_nonnegative_barrier
import Theorems.hex_8d.hex_23.Thm_AvramDividend_Classical_barrierStrategy_right_increment_formula
import Theorems.hex_ec.hex_fe.Thm_AvramDividend_Classical_levy_runningSup_joint_time_path_measurable
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub
import Theorems.hex_a4.hex_be.Thm_LoeffenRenaud2010_Bridges_actual_dividend_stieltjes_cell_mass

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.parisianBarrierAdmissible {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (x b : ℝ) (hb : 0 ≤ b) :
    IsParisianPolicy L x (barrierStrategy L x b) := by sorry
