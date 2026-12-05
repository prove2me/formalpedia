-- Prove2me | Theorems.hex_f8.hex_4b.Thm_WeilConjectures_Duality_poincare_of_constructiblePoincare
-- name    : WeilConjectures.Duality.poincare_of_constructiblePoincare
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T12:09:46.807156+00:00
-- url     : https://prove2.me/theorems/f84b0c99-ee0a-55c2-ad67-12ca6a3f1b94
-- title:
--   Poincaré duality in dimension d
-- statement:
--   $Q=\mathbb Q_\ell/\mathbb Z_\ell$, and $Q_X$ is the constant sheaf. For $U=\bar X\setminus Z$ (inclusion $\bar\jmath$), a trace $\operatorname{Tr}:H^{2d}(\bar X,\bar\jmath_!Q_U)\to Q$ and a sheaf $F$ on $U$, trace duality (Lean `TraceDuality`) means: for $r+s=2d$, $y\mapsto(x\mapsto\operatorname{Tr}(x\circ\bar\jmath_!y))$ is a bijection $\operatorname{Ext}^s_U(F,Q_U)\cong\operatorname{Hom}(H^r(\bar X,\bar\jmath_!F),Q)$. For every $d$, `PoincareDim ℓ d` holds: for every algebraically closed $K$ with $\ell\neq0$, proper and locally projective $\bar X$ over $K$ and closed $Z$ with $\bar X\setminus Z$ smooth of relative dimension $d$, there is a trace $\operatorname{Tr}:H^{2d}(\bar X,\bar\jmath_!Q)\to Q$ for which trace duality holds for every finite locally constant sheaf on $\bar X\setminus Z$ killed by a power of $\ell$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, Theorem 1.13 (Poincaré duality), p. 144 (PDF p. 160). J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Theorem 24.1 (Poincaré duality for a nonsingular variety over an algebraically closed field), p. 144. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_9c.Def_WeilConjectures_PoincareDuality_RelDuality

set_option autoImplicit false

theorem WeilConjectures.Duality.poincare_of_constructiblePoincare
    (ell : ℕ) [Fact ell.Prime] (d : ℕ) :
    WeilConjectures.PoincareDuality.PoincareDim ell d := by sorry
