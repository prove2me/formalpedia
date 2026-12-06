-- Prove2me | Theorems.hex_fe.hex_71.Thm_FiniteEnergyPlane_norm_le_of_symm_of_norm_dbar_le
-- name    : FiniteEnergyPlane.norm_le_of_symm_of_norm_dbar_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:31:18.487625+00:00
-- url     : https://prove2.me/theorems/fe711ce1-65bc-54cf-a53f-c7cc7185194e
-- title:
--   Symmetric real-bilinear maps on C are bounded by one partial map and the Cauchy-Riemann part
-- statement:
--   Let $B:\mathbb{C}\times\mathbb{C}\to\mathbb{C}$ be real-bilinear and symmetric, $B(v,u)=B(u,v)$. Suppose $M\in\mathbb{R}$ satisfies
--   $$|B(v,1)+i\,B(v,i)|\le M\,|v|\quad\text{for all }v\in\mathbb{C}.$$
--   Then for every $\zeta\ne0$,
--   $$\|B\|\le 2\Big(\frac{\|B(\zeta,\cdot)\|}{|\zeta|}+M\Big).$$
--
--   Role: a second derivative $D^2w(z)$ is controlled by the derivative of $\partial_sw+i\partial_tw$ together with the second derivative in a single nonzero direction.
--
--   **Formalization Note** $B$ is `B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ` with operator norm `‖B‖`, and $B(\zeta,\cdot)$ is `B ζ`.
-- source:
--   Elementary; used for the W^{2,p} boundary estimate of H. Hofer, Invent. Math. 114 (1993), § 3

import Mathlib

namespace FiniteEnergyPlane

/-- A symmetric real-bilinear map `B : ℂ × ℂ → ℂ` is controlled by one partial map and its
Cauchy–Riemann part: if `‖B v 1 + i B v i‖ ≤ M ‖v‖` for all `v`, then for every `ζ ≠ 0`,
`‖B‖ ≤ 2 (‖B ζ‖ / ‖ζ‖ + M)`. -/
theorem norm_le_of_symm_of_norm_dbar_le (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)
    (hB : ∀ v u, B v u = B u v) (ζ : ℂ) (hζ : ζ ≠ 0) (M : ℝ)
    (hM : ∀ v, ‖B v 1 + Complex.I * B v Complex.I‖ ≤ M * ‖v‖) :
    ‖B‖ ≤ 2 * (‖B ζ‖ / ‖ζ‖ + M) := by
  sorry

end FiniteEnergyPlane
