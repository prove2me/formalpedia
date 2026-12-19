-- Prove2me | Theorems.hex_f9.hex_73.Thm_JwsEd25519Verify_smul_add
-- name    : JwsEd25519Verify.smul_add
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:15:55.130337+00:00
-- url     : https://prove2.me/theorems/f973a62f-01f9-5acb-b2e0-d0a0c25aedb1
-- title:
--   Ed25519: [m+n]P = [m]P + [n]P
-- statement:
--   For all $m,n$ and $P$ on the curve, $[m+n]P=[m]P+[n]P$. The curve points form an abelian group (closure, associativity, commutativity, neutral element and negatives of `JwsEd25519Curve`); `smul` is its power map.
-- source:
--   RFC 8032 section 5.1.5

import Mathlib
import Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- [m+n]P = [m]P + [n]P on curve points. -/
theorem smul_add (m n : ℕ) (P : Fp × Fp) (hP : OnCurve P) :
    smul (m + n) P = add (smul m P) (smul n P) := by sorry

end JwsEd25519Verify
