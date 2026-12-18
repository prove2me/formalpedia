-- Prove2me | Theorems.hex_e3.hex_07.Thm_JwsEddsa_equation_iff
-- name    : JwsEddsa.equation_iff
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T20:25:06.366053+00:00
-- url     : https://prove2.me/theorems/e3074a16-0c87-5e28-b6fa-6a1602785cfd
-- title:
--   The EdDSA equation holds for all scalars iff L times B is zero
-- statement:
--   **The hypothesis $L\cdot B=0$ is necessary.** For an additive abelian group $G$, a point $B\in G$ and $L\in\mathbb N$: the equation $[(r+ks)\bmod L]B=[r]B+[k]([s]B)$ holds for all natural numbers $r,k,s$ if and only if $L\cdot B=0$. So the order condition used by the EdDSA correctness theorems cannot be dropped: without it, reducing $S$ modulo $L$ breaks the verification equation for some choice of scalars. This justifies reading RFC 8032's "$L$ is the order of $B$" as exactly the property $L\cdot B=0$.
-- source:
--   RFC 8032 (Josefsson, Liusvaara, Jan 2017), https://www.rfc-editor.org/rfc/rfc8032.html, sections 3.3, 3.4, 5.2.6, 5.2.7

import Mathlib
import Definitions.hex_a6.hex_d8.Def_JwsEddsa

namespace JwsEddsa

/-- The cofactorless equation holds for all scalars `r, k, s` exactly when `L • B = 0`:
the hypothesis `L • B = 0` of `sign_equation` cannot be dropped. -/
theorem equation_iff {G : Type} [AddCommGroup G] (B : G) (L : ℕ) :
    (∀ r k s : ℕ, scalarS L r k s • B = r • B + k • (s • B)) ↔ L • B = 0 := by sorry

end JwsEddsa
