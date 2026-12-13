-- Prove2me | Theorems.hex_f5.hex_68.Thm_HlibiciucLeahu2026_coro_5_2_bounds
-- name    : HlibiciucLeahu2026.coro_5_2_bounds
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:06:38.5234+00:00
-- url     : https://prove2.me/theorems/f568c0e4-8707-5770-a90b-4cf382cfe407
-- title:
--   Corollary 5.2 remarks: bounds on the rank-one misfit Γ
-- statement:
--   For |R̂| ≤ 1/4, Γ = inf over v ∈ [-1/2, 1/2]^m of max |R̂ij - vi vj| satisfies Γ ≤ 1/4 and Γ ≥ max_i (-R̂ii)+. The probability bound itself is not formalized.
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Corollary 5.2 and remarks

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem coro_5_2_bounds (m : ℕ) (hm : 0 < m) (R : Fin m → Fin m → ℝ)
    (hR : ∀ i j, |R i j| ≤ 1 / 4) :
    (⨅ v : {v : Fin m → ℝ // ∀ i, |v i| ≤ 1 / 2}, ⨆ i, ⨆ j, |R i j - v.1 i * v.1 j|) ≤ 1 / 4 ∧
    ∀ i, max (-R i i) 0 ≤
      ⨅ v : {v : Fin m → ℝ // ∀ i, |v i| ≤ 1 / 2}, ⨆ i, ⨆ j, |R i j - v.1 i * v.1 j| := by
  sorry

end HlibiciucLeahu2026
