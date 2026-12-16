-- Prove2me | Theorems.hex_fe.hex_c0.Thm_P07ATheorem
-- name    : P07ATheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T00:06:56.22023+00:00
-- url     : https://prove2.me/theorems/fec0e148-3a7c-50cc-933b-2c63d0dc0599
-- title:
--   Exact filtered annihilator counts for every binary quadratic by a two-variable recurrence
-- statement:
--   For every Boolean quadratic q on an n-dimensional binary vector space, the base-two logarithm of the number of annihilators of degree strictly less than d is determined simultaneously for all d by the radical dimension t, half polar rank r, and sign of the bias. The formula is the recurrence A(r+1,t,d) = 2 A(r,t,d−1) + V(2r+t,d−2), where V(n,d) counts monomials of degree <d. At rank zero the values are V(t,d), 0, or V(t−1,d−1) for a zero, unit or balanced residual, respectively. Truncations at negative indices are zero. The degree convention uses finite differences. No enumeration cutoff on dimension is assumed.
-- source:
--   P07, 20261206T051030Z.

import Definitions.hex_f6.hex_bd.Def_P07AResult

theorem P07ATheorem : QFilter.Classification := by sorry
