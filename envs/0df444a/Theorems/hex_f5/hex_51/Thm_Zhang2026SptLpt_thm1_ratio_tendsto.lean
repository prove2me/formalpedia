-- Prove2me | Theorems.hex_f5.hex_51.Thm_Zhang2026SptLpt_thm1_ratio_tendsto
-- name    : Zhang2026SptLpt.thm1_ratio_tendsto
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:11.3395+00:00
-- url     : https://prove2.me/theorems/f5511e0b-39ad-59dc-b692-ef86b273f2ed
-- title:
--   Theorem 1 proof: the lower-bound ratio tends to m/h
-- statement:
--   With F(σ) = h m l(m l + 1)/2 + (m-h) m l and F^ = m h l (h l + 1)/2 + (m-h)(m+h) l, the ratio F(σ)/F^ tends to m/h as l tends to infinity.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 3, proof of Theorem 1

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem thm1_ratio_tendsto (m h : ℝ) (hh : 0 < h) (hm : 0 < m) :
    Tendsto (fun ℓ : ℕ => (h * m * ℓ * (m * ℓ + 1) / 2 + (m - h) * m * ℓ) /
      (m * h * ℓ * (h * ℓ + 1) / 2 + (m - h) * (m + h) * ℓ)) atTop (𝓝 (m / h)) := by
  sorry

end Zhang2026SptLpt
