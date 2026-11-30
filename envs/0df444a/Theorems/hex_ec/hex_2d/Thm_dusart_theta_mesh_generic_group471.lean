-- Prove2me | Theorems.hex_ec.hex_2d.Thm_dusart_theta_mesh_generic_group471
-- name    : dusart_theta_mesh_generic_group471
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T02:06:06.217418+00:00
-- url     : https://prove2.me/theorems/ec2df1a8-62dc-49d4-858a-9603a70f9169
-- title:
--   Verified numerical interval from 6290792704 to 6307569920
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(6290792704, 6307569920; 6290748202129363, 6307532163252222).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group471 : DusartNumeric.GenericSpec 6290792704 6307569920 6290748202129363 6307532163252222 := by sorry
