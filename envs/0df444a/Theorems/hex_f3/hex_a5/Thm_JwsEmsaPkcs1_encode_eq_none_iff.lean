-- Prove2me | Theorems.hex_f3.hex_a5.Thm_JwsEmsaPkcs1_encode_eq_none_iff
-- name    : JwsEmsaPkcs1.encode_eq_none_iff
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T20:57:19.161495+00:00
-- url     : https://prove2.me/theorems/f3a53ffb-caae-59dc-b751-d20c4553794b
-- title:
--   EMSA-PKCS1-v1_5 fails exactly when the hash rejects or emLen is below tLen+11
-- statement:
--   **When EMSA-PKCS1-v1_5 fails.** Let $\mathrm{Hash}$ output exactly $h$ octets on every input, let the prefix of the `DigestInfo` structure have $p$ octets (so $t=p+h$), and let $\mathrm{tooLong}$ mark the messages the hash rejects. For every message $M$ and intended length $\mathrm{emLen}$, encoding produces an error if and only if the hash rejects $M$ or $\mathrm{emLen}<t+11$. This is the pair of error conditions of RFC 8017 section 9.2, steps 1 and 3: the bound that matters is on the intended encoded length (equivalently on the modulus size), not on the length of $M$. For SHA-256 with its standard 19-octet prefix, $t=51$ and a 2048-bit modulus ($k=256$) always suffices.
-- source:
--   RFC 8017 (Moriarty, Kaliski, Jonsson, Rusch, Nov 2016), https://www.rfc-editor.org/rfc/rfc8017.html#section-9.2, sections 8.2.1, 8.2.2, 9.2

import Mathlib
import Definitions.hex_00.hex_9a.Def_JwsEmsaPkcs1

namespace JwsEmsaPkcs1

/-- RFC 8017 section 9.2: EMSA-PKCS1-v1_5-ENCODE outputs an error exactly when the hash
reports "message too long" or `emLen < tLen + 11`, where `tLen = pfx.length + hLen`. -/
theorem encode_eq_none_iff (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (hLen : ℕ) (hH : ∀ M, (Hash M).length = hLen)
    (M : List UInt8) (emLen : ℕ) :
    encode Hash tooLong pfx M emLen = none ↔
      tooLong M = true ∨ emLen < pfx.length + hLen + 11 := by sorry

end JwsEmsaPkcs1
