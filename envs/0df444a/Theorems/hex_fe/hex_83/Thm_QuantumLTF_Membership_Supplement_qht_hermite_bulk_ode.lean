-- Prove2me | Theorems.hex_fe.hex_83.Thm_QuantumLTF_Membership_Supplement_qht_hermite_bulk_ode
-- name    : QuantumLTF.Membership.Supplement.qht_hermite_bulk_ode
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T10:42:10.289632+00:00
-- url     : https://prove2.me/theorems/fe83610b-c326-5aae-8bfe-c4d82439728b
-- title:
--   Harmonic oscillator equation in the mission coordinates
-- statement:
--   Differentiate the lower Hermite ladder identity. The three-term recurrence cancels the neighboring terms and gives the second derivative (x²/4−k−1/2) times the mission Hermite wave.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
import Theorems.hex_7a.hex_72.Thm_QuantumLTF_Membership_Supplement_qht_wave_hasDerivAt
import Theorems.hex_dc.hex_1d.Thm_Aux_w_53_hermite_x_mul_h1D_eq
open QuantumLTF.Membership.Supplement Aux_w_53_hermite
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem QuantumLTF.Membership.Supplement.qht_hermite_bulk_ode (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (section5_hermite_wave k))
      ((x^2/4-((k:ℝ)+1/2))*section5_hermite_wave k x) x := by sorry
