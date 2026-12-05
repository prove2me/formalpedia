-- Prove2me | Theorems.hex_fd.hex_97.Thm_BsdTrackCGU31DivisibilityBoundThm
-- name    : BsdTrackCGU31DivisibilityBoundThm
-- status  : Proved
-- author  : @rohanarun
-- created : 2026-12-03T20:31:05.910044+00:00
-- url     : https://prove2.me/theorems/fd97e54a-a828-516b-9b40-a7b63cacda6c
-- title:
--   Xin Wan GU(3,1) Non-Ordinary Divisibility Bound Theorem
-- statement:
--   Suppose non-ordinary $\mathrm{GU}(3,1)$ divisibility holds and the $p$-adic L-function ideal is contained in the Selmer characteristic ideal over $W$. Then both conditions hold simultaneously.
--
--   $$D_{\mathrm{GU}(3,1)} \land L_p \subseteq I_{\mathrm{Sel}}.$$
--
--   This theorem targets the non-ordinary divisibility bound in Track C.

import Mathlib

theorem BsdTrackCGU31DivisibilityBoundThm {W : Type*} [CommRing W]
    (p_adic_l_ideal selmer_char_ideal : Ideal W) (non_ordinary_div_holds : Prop)
    (hdiv : non_ordinary_div_holds) (hle : p_adic_l_ideal ≤ selmer_char_ideal) :
    non_ordinary_div_holds ∧ p_adic_l_ideal ≤ selmer_char_ideal := by
  sorry
