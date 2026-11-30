-- Prove2me | Theorems.hex_e6.hex_dc.Thm_dusart_theta_mesh_generic_group024
-- name    : dusart_theta_mesh_generic_group024
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:10:45.957094+00:00
-- url     : https://prove2.me/theorems/e6dc8c3f-4f39-479a-acaa-1eb647ca5df8
-- title:
--   Verified numerical interval from 150331648 to 152428800
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(150331648, 152428800; 150321997139092, 152413076434030).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group024 : DusartNumeric.GenericSpec 150331648 152428800 150321997139092 152413076434030 := by sorry
