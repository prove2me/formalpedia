-- Prove2me | Theorems.hex_f1.hex_de.Thm_JwsEd25519Verify_L_prime
-- name    : JwsEd25519Verify.L_prime
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:18:36.23617+00:00
-- url     : https://prove2.me/theorems/f1de2f52-1add-519a-b59b-4e476a89473c
-- title:
--   Ed25519: the group order L is prime
-- statement:
--   The integer $L=2^{252}+27742317777372353535851937790883648493$ of Table 1 is prime. The proof is a Pratt certificate checked in the kernel: $L-1=2^2\cdot3\cdot11\cdot a\cdot b$ with $a$ (108 bits) and $b$ (138 bits) prime, certified recursively (36 primes in all) with explicit primitive-root witnesses. No `native_decide`.
-- source:
--   RFC 8032 Table 1

import Mathlib
import Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- The group order L = 2^252 + 27742317777372353535851937790883648493 is prime. -/
theorem L_prime :
    Nat.Prime L := by sorry

end JwsEd25519Verify
