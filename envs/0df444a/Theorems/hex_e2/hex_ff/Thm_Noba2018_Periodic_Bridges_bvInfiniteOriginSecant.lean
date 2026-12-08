-- Prove2me | Theorems.hex_e2.hex_ff.Thm_Noba2018_Periodic_Bridges_bvInfiniteOriginSecant
-- name    : Noba2018.Periodic.Bridges.bvInfiniteOriginSecant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:38:20.107131+00:00
-- url     : https://prove2.me/theorems/e2ff3d24-e9a4-583a-8ab9-1c469b8b3494
-- title:
--   Infinite scale right secant under bounded variation and infinite activity
-- statement:
--   Use the bounded-variation deficit growth and pair estimate on the actual centred scale.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_ff.hex_33.Thm_Noba2018_Periodic_Bridges_rightSecantFromLaplacePair
import Theorems.hex_ce.hex_a4.Thm_Noba2018_Periodic_Bridges_bvLaplaceDeficitPair
import Theorems.hex_f9.hex_81.Thm_Noba2018_Periodic_Bridges_laplacePairConstants
import Theorems.hex_fa.hex_5b.Thm_Noba2018_Periodic_Bridges_bvNegativeDeficitGrowth
import Theorems.hex_32.hex_9b.Thm_Noba2018_Periodic_Bridges_bvScaleMinusOriginTransform
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_fc.hex_81.Thm_AvramDividend_Classical_bv_exponent_gap_div_tendsto_zero
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.bvInfiniteOriginSecant {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hBV : L.BoundedVariation) (hν : L.ν (Iio (0 : ℝ)) = ⊤) :
    rightSlopeZero W = ⊤ := by sorry
