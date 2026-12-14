-- Prove2me | Theorems.hex_e1.hex_91.Thm_BuenoPerez2026_tau_irrational
-- name    : BuenoPerez2026.tau_irrational
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:26:28.545021+00:00
-- url     : https://prove2.me/theorems/e1919e40-9480-5f9e-adc1-fc05521f20bf
-- title:
--   tau_n is irrational for n >= 4
-- statement:
--   For n >= 4, tau_n is an irrational number.
-- source:
--   M. I. Bueno and J. Pérez, Algebraic connectivity of complementary graphs at fixed order, arXiv:2612.17055 (2026), Supplementary fact about tau_n (not stated in the paper)

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

namespace BuenoPerez2026

open Matrix

theorem tau_irrational (n : ℕ) (hn : 4 ≤ n) : Irrational (tau n) := by
  sorry

end BuenoPerez2026
