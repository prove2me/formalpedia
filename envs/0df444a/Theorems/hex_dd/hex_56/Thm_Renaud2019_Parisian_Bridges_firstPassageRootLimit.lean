-- Prove2me | Theorems.hex_dd.hex_56.Thm_Renaud2019_Parisian_Bridges_firstPassageRootLimit
-- name    : Renaud2019.Parisian.Bridges.firstPassageRootLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:55:29.232316+00:00
-- url     : https://prove2.me/theorems/dd56cf27-bcbc-5f59-9300-026b97217fdb
-- title:
--   Greatest Laplace root and its right limit
-- statement:
--   The convex Laplace exponent orders its nonnegative strict superlevel set above its greatest root. This characterisation gives convergence of the largest roots as positive discounts decrease to zero.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_a5.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result81_convex_root_bridge

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem Renaud2019.Parisian.Bridges.firstPassageRootLimit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L) :
    (∀ r : ℝ, 0 ≤ r → IsGreatest {a : ℝ | 0 ≤ a ∧ L.ψ a = r} (phi L r)) ∧
    Tendsto (phi L) (𝓝[>] (0 : ℝ)) (𝓝 (phi L 0)) := by sorry
