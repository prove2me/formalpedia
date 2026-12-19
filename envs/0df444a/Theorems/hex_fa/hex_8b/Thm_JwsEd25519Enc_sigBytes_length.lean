-- Prove2me | Theorems.hex_fa.hex_8b.Thm_JwsEd25519Enc_sigBytes_length
-- name    : JwsEd25519Enc.sigBytes_length
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:10:11.214207+00:00
-- url     : https://prove2.me/theorems/fa8b06ab-0a09-5246-b1f7-139ef33c4804
-- title:
--   Ed25519 signature length
-- statement:
--   For all $x,y,S$, `sigBytes x y S` (the 32 octets of the encoded point followed by the 32 octets of the encoded scalar) has exactly $64$ octets. Source: RFC 8032 §5.1.6 step 6.
-- source:
--   RFC 8032 section 5.1.6 step 6

import Mathlib
import Definitions.hex_89.hex_20.Def_JwsEd25519Enc

namespace JwsEd25519Enc

/-- An Ed25519 signature has 64 octets. -/
theorem sigBytes_length (x y S : ℕ) :
    (sigBytes x y S).length = 64 := by sorry

end JwsEd25519Enc
