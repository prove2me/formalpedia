-- Prove2me | Theorems.hex_f3.hex_74.Thm_JwsEd25519Enc_encodeScalar_top_bits
-- name    : JwsEd25519Enc.encodeScalar_top_bits
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:09:42.776106+00:00
-- url     : https://prove2.me/theorems/f374a20f-c55b-5e98-85bf-b4882e939c08
-- title:
--   Ed25519 scalar encoding: three top bits zero
-- statement:
--   For every $S<L$ the final (32nd) octet of `encodeScalar S` exists and is below $32$, so the three most significant bits of the final octet are zero. Source: RFC 8032 §5.1.6 step 6 ("the three most significant bits of the final octet are always zero").
-- source:
--   RFC 8032 section 5.1.6 step 6

import Mathlib
import Definitions.hex_89.hex_20.Def_JwsEd25519Enc

namespace JwsEd25519Enc

/-- The final octet of an encoded scalar below L is below 32, so its three top bits are zero. -/
theorem encodeScalar_top_bits (S : ℕ) (h : S < L) :
    ∃ b : Byte, (encodeScalar S).getLast? = some b ∧ b.val < 32 := by sorry

end JwsEd25519Enc
