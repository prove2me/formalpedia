-- Prove2me | Theorems.hex_ee.hex_e6.Thm_Eden_tendsto_radialRate_average
-- name    : Eden.tendsto_radialRate_average
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:02:12.811465+00:00
-- url     : https://prove2.me/theorems/eee677a5-da4d-44f4-9caf-423e55e433e7
-- title:
--   Eden: tendsto radial Rate average
-- statement:
--   The radial integral average converges along all real positive times.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FactorLimits.lean#L51-L57
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FactorLimits.lean#L51-L57

import Definitions.hex_59.hex_1b.Def_Eden_RealTimeAverages
import Definitions.hex_a7.hex_c9.Def_Eden_GrowthRates
import Definitions.hex_df.hex_a5.Def_Eden_InvariantSets
import Definitions.hex_46.hex_26.Def_Eden_DerivativeDecomposition
import Definitions.hex_02.hex_44.Def_Eden_FactorLimits
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
open Eden

theorem Eden.tendsto_radialRate_average {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun t => (∫ τ in (0 : ℝ)..t,
      radialRate (squaredRadiusEvolution τ s)) / t) atTop
      (𝓝 (radialRate (limitingSquaredRadius s))) := by sorry
