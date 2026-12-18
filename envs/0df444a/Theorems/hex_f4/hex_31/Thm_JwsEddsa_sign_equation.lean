-- Prove2me | Theorems.hex_f4.hex_31.Thm_JwsEddsa_sign_equation
-- name    : JwsEddsa.sign_equation
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T20:11:31.64349+00:00
-- url     : https://prove2.me/theorems/f4318794-1de0-5bee-99fb-ca56f85c8bfa
-- title:
--   EdDSA verification equation (cofactorless) holds for honest scalars
-- statement:
--   **The EdDSA verification equation, cofactorless form.** Let $G$ be an additive abelian group, $B\in G$ and $L,r,k,s\in\mathbb N$ with $L\cdot B=0$. Put $S=(r+ks)\bmod L$. Then
--   $$[S]B \;=\; [r]B + [k]\big([s]B\big),$$
--   that is, $[S]B=R+[k]A$ for $R=[r]B$ and $A=[s]B$. The secret scalar $s$ is not assumed reduced modulo $L$, as in RFC 8032 section 5.2.5. This is the algebra behind RFC 8032 section 5.2.7 step 3 (second form). For $L=0$ the hypothesis says $0=0$ and the reduction $x\bmod 0=x$ makes the statement trivial. Nothing here concerns Ed448 arithmetic, hashing, encodings or implementations.
-- source:
--   RFC 8032 (Josefsson, Liusvaara, Jan 2017), https://www.rfc-editor.org/rfc/rfc8032.html, sections 3.3, 3.4, 5.2.6, 5.2.7

import Mathlib
import Definitions.hex_a6.hex_d8.Def_JwsEddsa

namespace JwsEddsa

/-- RFC 8032 section 3.3 and 5.2.7: for `S = (r + k * s) mod L` with `L • B = 0`, the
cofactorless verification equation `[S]B = R + [k]A` holds, where `R = [r]B` and `A = [s]B`.
The scalar `s` is not assumed reduced modulo `L`. -/
theorem sign_equation {G : Type} [AddCommGroup G] (B : G) (L r k s : ℕ) (hLB : L • B = 0) :
    scalarS L r k s • B = r • B + k • (s • B) := by sorry

end JwsEddsa
