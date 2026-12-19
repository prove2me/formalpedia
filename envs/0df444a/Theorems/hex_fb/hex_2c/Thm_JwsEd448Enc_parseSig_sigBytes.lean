-- Prove2me | Theorems.hex_fb.hex_2c.Thm_JwsEd448Enc_parseSig_sigBytes
-- name    : JwsEd448Enc.parseSig_sigBytes
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:37:37.915772+00:00
-- url     : https://prove2.me/theorems/fb2c7df9-148e-52a7-9d1f-04d4fdb21515
-- title:
--   Ed448 signature parsing inverts the layout
-- statement:
--   For all $x,y,S$ with $y<p$ and $S<L$: `parseSig (sigBytes x y S) = some ((y, x mod 2), S)`. Source: RFC 8032 §5.2.6 step 6 and §5.2.7 step 1.
-- source:
--   RFC 8032 sections 5.2.6 step 6 and 5.2.7 step 1

import Mathlib
import Definitions.hex_67.hex_aa.Def_JwsEd448Enc

namespace JwsEd448Enc

/-- Parsing an honestly laid-out signature returns the point data and the scalar. -/
theorem parseSig_sigBytes (x y S : ℕ) (hy : y < p) (hS : S < L) :
    parseSig (sigBytes x y S) = some ((y, x % 2), S) := by sorry

end JwsEd448Enc
