-- Prove2me | Theorems.hex_f2.hex_86.Thm_JwsEd25519Curve_decode_zero_sign
-- name    : JwsEd25519Curve.decode_zero_sign
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:24:19.386482+00:00
-- url     : https://prove2.me/theorems/f286cd29-4b07-5733-9380-de3a24ec7a94
-- title:
--   Ed25519: x = 0 with the sign bit set is rejected
-- statement:
--   The encoding of $(0,1)$ (octet string $01\,00\ldots00$) decodes to the neutral point, while the same string with bit 255 set (`encodePoint 1 1`, $y=1$, $x_0=1$) is rejected: $u=y^2-1=0$ so $x=0$, and §5.1.3 step 4 says "If x = 0, and x_0 = 1, decoding fails".
-- source:
--   RFC 8032 section 5.1.3 (https://www.rfc-editor.org/rfc/rfc8032.html#section-5.1.3) step 4 ("If x = 0, and x_0 = 1, decoding fails")

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- The neutral point decodes with sign bit 0 and is rejected with sign bit 1. -/
theorem decode_zero_sign :
    decodePoint (encodePoint 0 1) = some zero ∧ decodePoint (encodePoint 1 1) = none := by sorry

end JwsEd25519Curve
