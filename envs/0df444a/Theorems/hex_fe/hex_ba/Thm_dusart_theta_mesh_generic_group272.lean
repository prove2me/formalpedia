-- Prove2me | Theorems.hex_fe.hex_ba.Thm_dusart_theta_mesh_generic_group272
-- name    : dusart_theta_mesh_generic_group272
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:44:20.803987+00:00
-- url     : https://prove2.me/theorems/feba6b6b-97e3-4669-80b8-c50b5c6647e3
-- title:
--   Verified numerical interval from 2952126720 to 2968903936
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(2952126720, 2968903936; 2952090443107997, 2968860180781066).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group272 : DusartNumeric.GenericSpec 2952126720 2968903936 2952090443107997 2968860180781066 := by sorry
