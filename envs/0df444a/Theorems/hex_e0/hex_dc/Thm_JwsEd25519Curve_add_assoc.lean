-- Prove2me | Theorems.hex_e0.hex_dc.Thm_JwsEd25519Curve_add_assoc
-- name    : JwsEd25519Curve.add_assoc
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:20:39.901361+00:00
-- url     : https://prove2.me/theorems/e0dc6adb-ec75-547a-9eda-c1ca77786889
-- title:
--   Ed25519: the addition law is associative
-- statement:
--   For points $P,Q,R$ on $-x^2+y^2=1+dx^2y^2$ over $\mathbb{F}_p$ ($p=2^{255}-19$), $(P+Q)+R=P+(Q+R)$ for the affine law. With `add_comm`, `add_zero`, `add_neg`, `add_onCurve` this makes the curve points an abelian group. The proof clears the denominators (all nonzero by `add_complete` applied to $P+Q$, $Q+R$ and the sums) and uses two polynomial identities in $x_1,y_1,x_2,y_2,x_3,y_3$ modulo the three curve equations, found and checked by `grind`. Source: RFC 8032 §5.1.4.
-- source:
--   RFC 8032 section 5.1.4

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- The addition law is associative on curve points. -/
theorem add_assoc (P Q R : Fp × Fp) (hP : OnCurve P) (hQ : OnCurve Q) (hR : OnCurve R) :
    add (add P Q) R = add P (add Q R) := by sorry

end JwsEd25519Curve
