-- Prove2me | Theorems.hex_f2.hex_53.Thm_JwsEd25519Verify_sign_length
-- name    : JwsEd25519Verify.sign_length
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:19:30.31358+00:00
-- url     : https://prove2.me/theorems/f253d8d6-2b1e-5cc1-9d56-6107ec31c3b8
-- title:
--   Ed25519: a signature has 64 octets
-- statement:
--   For any function $H$ from octet strings to naturals, secret scalar $s$, nonce $r$ and message $M$, the 64 octets `encode(R) ++ encodeScalar(S)` of a signature, $R=[r]B$, $S=(r+H(R\,\|\,A\,\|\,M)\,s)\bmod L$, $A=[s]B$.
-- source:
--   RFC 8032 section 5.1.6 step 6

import Mathlib
import Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- A signature produced by `sign` has 64 octets. -/
theorem sign_length (H : List Byte → ℕ) (s r : ℕ) (M : List Byte) :
    (sign H s r M).length = 64 := by sorry

end JwsEd25519Verify
