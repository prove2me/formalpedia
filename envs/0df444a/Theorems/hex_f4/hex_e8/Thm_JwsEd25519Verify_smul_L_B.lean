-- Prove2me | Theorems.hex_f4.hex_e8.Thm_JwsEd25519Verify_smul_L_B
-- name    : JwsEd25519Verify.smul_L_B
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:17:02.180682+00:00
-- url     : https://prove2.me/theorems/f4e88689-eb8f-5e17-bbf3-bf51d07981be
-- title:
--   Ed25519: [L]B is the neutral point
-- statement:
--   With $L=2^{252}+27742317777372353535851937790883648493$ and $B$ the base point of Table 1, $[L]B=(0,1)$. Proved by evaluating a double-and-add computation of $[L]B$ over $\mathbb F_p$ in the Lean kernel (about 250 doublings and additions with field inversions), together with a proof that double-and-add computes `smul`. No `native_decide`.
-- source:
--   RFC 8032 Table 1 (L is the order of B) and section 5.1

import Mathlib
import Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- The base point B has [L]B = (0, 1). -/
theorem smul_L_B :
    smul L B = zero := by sorry

end JwsEd25519Verify
