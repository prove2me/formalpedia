-- Prove2me | Theorems.hex_eb.hex_bf.Thm_JwsEd25519Enc_decodeScalar_noncanonical
-- name    : JwsEd25519Enc.decodeScalar_noncanonical
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:09:17.580387+00:00
-- url     : https://prove2.me/theorems/ebbfff97-94cd-593b-b9d1-0d4c755aaf02
-- title:
--   Ed25519 scalar decoding rejects S at least L
-- statement:
--   For every integer $S$ with $L\le S<2^{256}$, decoding the 32-octet little-endian string of $S$ fails (returns nothing). In particular an encoding of $S+L$ is rejected for every $S$ with $S+L<2^{256}$. Source: RFC 8032 §5.1.7 step 1 (the integer must be in the range $0\le S<L$; otherwise the signature is invalid).
-- source:
--   RFC 8032 section 5.1.7 step 1

import Mathlib
import Definitions.hex_89.hex_20.Def_JwsEd25519Enc

namespace JwsEd25519Enc

/-- A scalar in [L, 2^256) is rejected. -/
theorem decodeScalar_noncanonical (S : ℕ) (h1 : L ≤ S) (h2 : S < 2 ^ 256) :
    decodeScalar (encodeScalar S) = none := by sorry

end JwsEd25519Enc
