-- Prove2me | Theorems.hex_e7.hex_ca.Thm_Noba2021_Bridges_finiteAlternatingGapBounds
-- name    : Noba2021.Bridges.finiteAlternatingGapBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:24:22.10725+00:00
-- url     : https://prove2.me/theorems/e7ca9d61-cb09-551d-bc82-fde4004a059a
-- title:
--   Bounds for finite alternating cash gaps
-- statement:
--   A recursion of upper and lower clipped regulator increments keeps the reserve gap in the band increment and bounds either cumulative cash gap by the cycle count times that increment.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_17.hex_97.Thm_Noba2021_Bridges_clippedGapSaturation
import Mathlib
open Set
set_option autoImplicit false

theorem Noba2021.Bridges.finiteAlternatingGapBounds (ε : ℝ) (hε : 0 ≤ ε) (u d : ℕ → ℝ)
    (g L R : ℕ → ℝ) (hg₀ : g 0 = 0) (hL₀ : L 0 = 0) (hR₀ : R 0 = 0)
    (hstep : ∀ i,
      let a := max 0 (u i)-max 0 (u i-(ε-g i))
      let b := max 0 (d i)-max 0 (d i-(g i+a))
      g (i+1) = g i+a-b ∧ L (i+1) = L i+a ∧ R (i+1) = R i+b) :
    ∀ i, g i ∈ Icc 0 ε ∧ L i ∈ Icc 0 (i*ε) ∧ R i ∈ Icc 0 (i*ε) := by sorry
