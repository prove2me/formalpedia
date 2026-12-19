-- Prove2me | Theorems.hex_e7.hex_f6.Thm_JwsEd25519Verify_smul_add_point
-- name    : JwsEd25519Verify.smul_add_point
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:16:36.636769+00:00
-- url     : https://prove2.me/theorems/e7f6b6e3-9926-54af-b75b-6cbd4b4384b1
-- title:
--   Ed25519: [n](P+Q) = [n]P + [n]Q
-- statement:
--   For all $n$ and curve points $P,Q$, $[n](P+Q)=[n]P+[n]Q$ (the group is commutative). This is what lets a cofactored equation $[8][S]B=[8]R+[8][k]A$ follow from the cofactorless one.
-- source:
--   RFC 8032 section 5.1.7 step 3 (the cofactor multiplications distribute over the group equation)

import Mathlib
import Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- [n](P+Q) = [n]P + [n]Q on curve points. -/
theorem smul_add_point (n : ℕ) (P Q : Fp × Fp) (hP : OnCurve P) (hQ : OnCurve Q) :
    smul n (add P Q) = add (smul n P) (smul n Q) := by sorry

end JwsEd25519Verify
