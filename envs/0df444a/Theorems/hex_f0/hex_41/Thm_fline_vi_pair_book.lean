-- Prove2me | Theorems.hex_f0.hex_41.Thm_fline_vi_pair_book
-- name    : fline_vi_pair_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T18:20:22.278849+00:00
-- url     : https://prove2.me/theorems/f041d400-fe00-54a8-9d14-2e19f84e13da
-- statement:
--   临界线 Mellin–Plancherel 事实与竖线积分界打包。

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Definitions.hex_8f.hex_6e.Def_Helfgott_MellinRotate
import Definitions.hex_95.hex_b5.Def_Helfgott_LineAPI
import Definitions.hex_b9.hex_b1.Def_Helfgott_ZetaConsts

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real Topology
open Helfgott

theorem fline_vi_pair_book :
    (∀ (δ t : ℝ), HasDerivAt (fline δ) (flineD δ t) t) ∧
    (∀ δ : ℝ, Continuous (flineD δ)) ∧
    (∀ δ : ℝ, Integrable fun t => ‖fline δ t‖ ^ 2) ∧
    (∀ δ : ℝ, Integrable fun t => ‖flineD δ t‖ ^ 2) ∧
    (∀ δ : ℝ, ∫ t, ‖fline δ t‖ ^ 2 ≤ 2 * π * 0.6647) ∧
    (∀ δ : ℝ, ∫ t, ‖flineD δ t‖ ^ 2 ≤ 2 * π * 0.1707) ∧
    (∀ (δ : ℝ) (t : ℝ), mellin (fδ δ) (((1 / 2 : ℝ) : ℂ) + t * I) = fline δ t) ∧
    (∀ (delta : ℝ) {x : ℝ}, 0 < x →
      ‖∫ y : ℝ, hZeta (fδ delta) x (((- 1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
        x ^ (-(1 / 2) : ℝ) * Vzc delta) := by
  sorry
