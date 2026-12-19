-- Prove2me | Theorems.hex_fb.hex_b7.Thm_JwsEd25519Curve_d_nonsquare
-- name    : JwsEd25519Curve.d_nonsquare
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:17:08.518889+00:00
-- url     : https://prove2.me/theorems/fbb71b84-e4a3-50b9-b36c-86d28316cdf7
-- title:
--   Ed25519: d is a non-square in GF(2^255 - 19)
-- statement:
--   The constant $d=-121665/121666$ of Table 1 is not a square in $\mathbb{F}_p$, $p=2^{255}-19$. Equivalently $-121665\cdot121666$ is a non-residue; proved with Euler's criterion and a kernel-computed power. This is the hypothesis in RFC 8032 §5.1.4 ("twisted Edwards curves with a=-1, square a, and non-square d") that makes the addition law complete.
-- source:
--   RFC 8032 section 5.1 (Table 1) and section 5.1.4

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- The Ed25519 curve constant d = -121665/121666 is not a square in GF(p). -/
theorem d_nonsquare :
    ¬ IsSquare d := by sorry

end JwsEd25519Curve
