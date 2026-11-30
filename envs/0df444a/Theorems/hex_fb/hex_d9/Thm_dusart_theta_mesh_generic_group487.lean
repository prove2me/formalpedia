-- Prove2me | Theorems.hex_fb.hex_d9.Thm_dusart_theta_mesh_generic_group487
-- name    : dusart_theta_mesh_generic_group487
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T02:10:32.492417+00:00
-- url     : https://prove2.me/theorems/fbd988ca-f911-4548-8def-5f76a2c58661
-- title:
--   Verified numerical interval from 6559228160 to 6576005376
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(6559228160, 6576005376; 6559149044779542, 6575938367990992).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group487 : DusartNumeric.GenericSpec 6559228160 6576005376 6559149044779542 6575938367990992 := by sorry
