-- Prove2me | Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
-- name    : Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:53.032138+00:00
-- url     : https://prove2.me/theorems/e91b53da-ca92-5afd-a06e-b53b08632718
-- title:
--   Positive scale root and its transform domain
-- statement:
--   For a process in the periodic risk model and a positive discount, the greatest nonnegative exponent root is positive, and the exponent exceeds the discount exactly above that root.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_a5.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result81_convex_root_bridge
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_1f.hex_a2.Thm_AvramDividend_Classical_levy_laplace_exponent_continuousOn_nonnegative
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) :
    0 < phi L q ∧ IsGreatest {θ : ℝ | 0 ≤ θ ∧ L.ψ θ = q} (phi L q) ∧
        ∀ θ : ℝ, 0 ≤ θ → (phi L q < θ ↔ q < L.ψ θ) := by sorry
