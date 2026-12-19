-- Prove2me | Theorems.hex_dc.hex_cb.Thm_JwsEd25519Curve_neg_one_square
-- name    : JwsEd25519Curve.neg_one_square
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:17:34.210485+00:00
-- url     : https://prove2.me/theorems/dccb6de5-405b-5f2a-b48e-d21b8c02a520
-- title:
--   Ed25519: a = -1 is a square in GF(2^255 - 19)
-- statement:
--   There is $i\in\mathbb{F}_p$ with $i^2=-1$, because $p\equiv1\pmod 4$ ($\mathbb{F}_p$ has $\sqrt{-1}$). Together with `d_nonsquare` this is the hypothesis of RFC 8032 §5.1.4 ("a=-1, square a, and non-square d").
-- source:
--   RFC 8032 section 5.1.4

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- -1 is a square in GF(p); this is the hypothesis `a = -1 is a square` of RFC 8032 section 5.1.4. -/
theorem neg_one_square :
    ∃ i : Fp, i * i = -1 := by sorry

end JwsEd25519Curve
