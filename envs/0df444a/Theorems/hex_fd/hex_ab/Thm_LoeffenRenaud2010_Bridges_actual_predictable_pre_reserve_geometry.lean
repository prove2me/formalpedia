-- Prove2me | Theorems.hex_fd.hex_ab.Thm_LoeffenRenaud2010_Bridges_actual_predictable_pre_reserve_geometry
-- name    : LoeffenRenaud2010.Bridges.actual_predictable_pre_reserve_geometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:27:55.78461+00:00
-- url     : https://prove2.me/theorems/fdab3b94-5a8b-57ec-9fd3-450c0b6a32a4
-- title:
--   The left reserve agrees with the pre-payment path and is nonnegative before ruin
-- statement:
--   Left continuity of dividends identifies their right-limit extension at the time just before a jump.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Order.LeftRightLim

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_predictable_pre_reserve_geometry {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : Ω) (t : ℝ≥0) (ht : 0 < t) (hR : (t : ℝ≥0∞) ≤ ruinTime X x D w) :
    let Z := Function.leftLim (fun u => x+X.X u w-rightLimit D u w) t
    Z = x+Function.leftLim (fun u => X.X u w) t-D t w ∧ 0 ≤ Z := by
  sorry
