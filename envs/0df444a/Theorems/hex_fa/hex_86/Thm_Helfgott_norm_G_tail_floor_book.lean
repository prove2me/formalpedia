-- Prove2me | Theorems.hex_fa.hex_86.Thm_Helfgott_norm_G_tail_floor_book
-- name    : Helfgott.norm_G_tail_floor_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T12:37:18.335486+00:00
-- url     : https://prove2.me/theorems/fa863efc-3c5c-5401-9268-8adf87c4cbba
-- statement:
--   G_δ 尾界的 floor 形式：ℑs>T0 时 |G_r(s,δ,0)| ≤ EB·rhoB^⌊(ℑs-T0)/4.4⌋ + EA·rhoA^⌊…⌋，供零点求和几何窗口装配。

import Mathlib
import Definitions.hex_8f.hex_6e.Def_Helfgott_MellinRotate
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI

open Complex MeasureTheory Set Filter Topology
open scoped Real
open Helfgott

theorem Helfgott.norm_G_tail_floor_book :
    ∀ {δ T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0) {s : ℂ} (hr1 : -1 ≤ s.re)
      (hr2 : s.re ≤ 1) (hτ : T0 < |s.im|),
      ‖Gr s δ 0‖ ≤ EB T0 * rhoB ^ ⌊(|s.im| - T0) / 4.4⌋₊ +
        EA T0 δ * rhoA δ ^ ⌊(|s.im| - T0) / 4.4⌋₊ := by
  sorry
