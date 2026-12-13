-- Prove2me | Theorems.hex_f5.hex_d0.Thm_ElliottHalberstam_absorb
-- name    : ElliottHalberstam.absorb
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:32:23.92929+00:00
-- url     : https://prove2.me/theorems/f5d0cfb1-52f0-5588-90b6-1bcec5fce315
-- title:
--   (log x)^k x^β ≤ C x/(log x)^A for β < 1
-- statement:
--   For $k \in \mathbb{N}$, $\beta < 1$ and $A > 0$ there is $C > 0$ such that for all $x > 2$,
--   $$(\log x)^k\, x^\beta \le C\, \frac{x}{(\log x)^A}.$$
--
--   _Role:_ absorbs power savings into the final $x/(\log x)^A$ bound.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Asymptotics.lean#L20-L43

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.absorb (k : ℕ) {β A : ℝ} (hβ : β < 1) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      Real.log x ^ k * x ^ β ≤ C * (x / Real.log x ^ A) := by sorry
