-- Prove2me | Theorems.hex_f8.hex_09.Thm_dusart_theta_mesh_generic_group373
-- name    : dusart_theta_mesh_generic_group373
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:55:10.800595+00:00
-- url     : https://prove2.me/theorems/f809a419-326c-4821-a7f7-e3c7c6e7bafb
-- title:
--   Verified numerical interval from 4646625536 to 4663402752
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(4646625536, 4663402752; 4646560854027854, 4663332238770371).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group373 : DusartNumeric.GenericSpec 4646625536 4663402752 4646560854027854 4663332238770371 := by sorry
