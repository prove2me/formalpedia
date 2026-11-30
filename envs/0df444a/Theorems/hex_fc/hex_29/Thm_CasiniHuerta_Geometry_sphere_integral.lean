-- Prove2me | Theorems.hex_fc.hex_29.Thm_CasiniHuerta_Geometry_sphere_integral
-- name    : CasiniHuerta.Geometry.sphere_integral
-- status  : Open
-- author  : @naimengye
-- created : 2026-11-25T18:32:48.128702+00:00
-- url     : https://prove2.me/theorems/fc295845-8605-4202-9d42-ca01269ef1db
-- title:
--   Eq. (39) — the mutual information between a ball and the exterior of a concentric sphere
-- statement:
--   Conformal extensive theory with $C\equiv c$ in $D\ge3$ dimensions, so $F\equiv c$ and $H(l) = -C_D/l^{2D-4}$ with $C_D = c/(2(D-1)(D-2))$ (28). Let $A$ be the open ball of radius $R_A$ about the origin of the hyperplane $\mathbb R^{D-1}$, $B = \{y : |y|>R_B\}$ the exterior of the concentric sphere of radius $R_B>R_A$, and $x = R_A/R_B\in(0,1)$. Then
--   $$I(A,B) = \int_A\!\int_B\frac{c\,dx\,dy}{|x-y|^{2(D-1)}} = \int_{\partial A}\!\int_{\partial B}H(|x-y|)\,(\vec\eta^{\,A}\cdot\vec\eta^{\,B})\,d\sigma\,d\sigma$$
--   $$= C_D\int d\Omega_A\int d\Omega_B\,R_A^{D-2}R_B^{D-2}\frac{\vec\Omega_A\cdot\vec\Omega_B}{|\vec\Omega_AR_A - \vec\Omega_BR_B|^{2D-4}} = C_D\,x^{D-2}\,V(S^{D-2})\,V(S^{D-3})\int_0^\pi d\theta\,\frac{\cos\theta\,\sin^{D-3}\theta}{\big((1+x^2)-2x\cos\theta\big)^{D-2}}, \qquad (39)$$
--   where $d\Omega$ is the surface measure of the unit sphere $S^{D-2}$ and the outward normal of $B$ points towards the origin.
--
--   These closed forms, evaluated in (40)–(41), show that the extensive function is analytic in $x$, unlike the holographic ansatz.
--
--   Differences from the source:
--   - reading: I(A, B) for the ball and the exterior region → the volume form (13) ∫_A ∫_B c/|x − y|^{2(D−1)}, equated with the boundary form (27) and then with the two expressions of (39); reason: I(A, B) is the extensive mutual information (13), with F = C(0) = c in the conformal case; the first equality is (27) for these sets
--   - encoding: dσ, dΩ surface elements → normalized (D−2)-dimensional Hausdorff measure on the spheres; reason: it is the surface area measure
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 9 (PDF 9), Section 4.4, Eq. (39)

import Mathlib
import Definitions.hex_de.hex_29.Def_CasiniHuerta_Current_hFunction
import Definitions.hex_b5.hex_55.Def_CasiniHuerta_Geometry_Hyperplane
import Definitions.hex_f7.hex_4f.Def_CasiniHuerta_Geometry_Sphere

open MeasureTheory CasiniHuerta.Current

namespace CasiniHuerta.Geometry

/-- arXiv:0812.1773v2, Eq. (39), p. 9 (PDF 9). Conformal extensive theory with `C = c` in
`D ≥ 3` space-time dimensions (`F = c`, `H(l) = -C_D / l^{2D-4}` by (28)). Let `A` be the open ball
of radius `R_A` and `B = {|y| > R_B}` the exterior of a concentric sphere of radius `R_B > R_A`
in the hyperplane `ℝ^{D-1}`, and `x = R_A / R_B ∈ (0, 1)`. Then the mutual information
`I(A, B) = ∫_A ∫_B c / |x - y|^{2(D-1)}` equals the boundary form (27), which equals
`C_D ∫ dΩ_A ∫ dΩ_B R_A^{D-2} R_B^{D-2} (Ω_A · Ω_B) / |Ω_A R_A - Ω_B R_B|^{2D-4}`
(integrals over the unit sphere `S^{D-2}`), which equals
`C_D x^{D-2} V(S^{D-2}) V(S^{D-3}) ∫_0^π cos θ sin^{D-3} θ / ((1 + x²) - 2x cos θ)^{D-2} dθ`. -/
theorem sphere_integral (D : ℕ) (hD : 3 ≤ D) (c RA RB : ℝ) (hRA : 0 < RA) (hRAB : RA < RB) :
    hyperplaneMI D (fun _ => c) (Metric.ball 0 RA) {y | RB < ‖y‖} =
      boundaryForm D (fun l => -conformalConst D c / l ^ (2 * D - 4))
        (Metric.ball 0 RA) {y | RB < ‖y‖} ∧
    boundaryForm D (fun l => -conformalConst D c / l ^ (2 * D - 4))
        (Metric.ball 0 RA) {y | RB < ‖y‖} =
      conformalConst D c *
        ∫ ωA in Metric.sphere (0 : EuclideanSpace ℝ (Fin (D - 1))) 1,
          ∫ ωB in Metric.sphere (0 : EuclideanSpace ℝ (Fin (D - 1))) 1,
            RA ^ (D - 2) * RB ^ (D - 2) * inner ℝ ωA ωB / ‖RA • ωA - RB • ωB‖ ^ (2 * D - 4)
              ∂(surfaceMeasure (D - 2) (D - 1)) ∂(surfaceMeasure (D - 2) (D - 1)) ∧
    conformalConst D c *
        ∫ ωA in Metric.sphere (0 : EuclideanSpace ℝ (Fin (D - 1))) 1,
          ∫ ωB in Metric.sphere (0 : EuclideanSpace ℝ (Fin (D - 1))) 1,
            RA ^ (D - 2) * RB ^ (D - 2) * inner ℝ ωA ωB / ‖RA • ωA - RB • ωB‖ ^ (2 * D - 4)
              ∂(surfaceMeasure (D - 2) (D - 1)) ∂(surfaceMeasure (D - 2) (D - 1)) =
      sphereMI D c (RA / RB) := by sorry

end CasiniHuerta.Geometry
