-- Prove2me | Theorems.hex_fb.hex_2d.Thm_Kloosterman_kloosterman_im
-- name    : Kloosterman.kloosterman_im
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:18:37.004361+00:00
-- url     : https://prove2.me/theorems/fb2db396-b0e8-52ff-a64e-7797bdf45cca
-- title:
--   Kloosterman sums are real
-- statement:
--   Kloosterman sums are real: the imaginary part vanishes.
--
--   _Role:_ part of a Lean development of Kloosterman sums K(a, b; q) = Σ_{x ∈ (ℤ/q)ˣ} e((ax + bx⁻¹)/q): elementary properties, the second and fourth moments, and Kloosterman's 1926 bound |K(a, b; p)| ≤ 2p^{3/4} (Weil's bound 2√p is not proved). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Kloosterman/Kloosterman/Basic.lean#L88-L90

import Mathlib
import Definitions.hex_7b.hex_36.Def_KL_Basic

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.kloosterman_im (a b : ZMod q) : (kloosterman a b).im = 0 := by sorry
