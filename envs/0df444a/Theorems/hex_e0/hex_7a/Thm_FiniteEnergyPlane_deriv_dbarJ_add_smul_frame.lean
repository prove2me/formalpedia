-- Prove2me | Theorems.hex_e0.hex_7a.Thm_FiniteEnergyPlane_deriv_dbarJ_add_smul_frame
-- name    : FiniteEnergyPlane.deriv_dbarJ_add_smul_frame
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T21:22:47.483741+00:00
-- url     : https://prove2.me/theorems/e07a15f0-eb06-54bd-b805-026b4bf3cbe6
-- title:
--   The linearized Cauchy-Riemann operator at a holomorphic disk in a complex tangent-normal frame
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, with boundary on an embedded disk $e$ in $S$ (the hypothesis `IsEmbeddedHoloDisk`).
--
--   Let $N:\bar D\to\mathrm{Hom}_{\mathbb{R}}(\mathbb{C},\mathbb{R}^4)$ be smooth on the closed unit disk $\bar D$ with $N(z)(i\nu)=\tilde J_0(u_0(z))\,N(z)\nu$ for all $z\in\bar D$, $\nu\in\mathbb{C}$, and let $a,b:\bar D\to\mathbb{C}$ be smooth. For a vector field $\eta$ put $L\eta(z)=\frac{d}{d\tau}\big|_{\tau=0}\big(\partial_s+\tilde J_0(u_0+\tau\eta)\partial_t\big)(u_0+\tau\eta)(z)$. Then for every $z$ in the open unit disk $D$, the field $\eta=Du_0\,a+N\,b$ satisfies
--   $$L\eta(z)=Du_0(z)\big(\partial_sa+i\,\partial_ta\big)(z)+N(z)\big(\partial_sb+i\,\partial_tb\big)(z)+K(z)\,b(z),$$
--   $$K(z)=\partial_sN(z)+\tilde J_0(u_0(z))\,\partial_tN(z)+D\tilde J_0(u_0(z))\big[N(z)\,\cdot\,\big]\,\partial_tu_0(z).$$
--
--   Role: expresses the linearized Cauchy–Riemann operator at an embedded holomorphic disk in a complex frame made of the tangent map $Du_0$ and a $\tilde J_0$-complex normal field $N$; reusable for any statement about $L$ in such a frame.
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1`, $\tilde J$ is `Jtilde H J`, and $u\mapsto\partial_su+\tilde J(u)\partial_tu$ is `JHolomorphic.dbarJ (Jtilde H J)`. The hypothesis on $u_0$ is `IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀`. $Du_0$, $\partial_sN$, $\partial_tN$ are derivatives within `closedBall 0 1` (`fderivWithin`), and $\partial_s a$, $\partial_t a$ are `ds a`, `dt a`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Setting as in `FiniteEnergyPlane.exists_holoDisk_C1_close_of_linearization_onto`. Let `N z : ℂ → ℝ⁴`
be real-linear, smooth in `z` on the closed unit disk `D̄`, with `N z (i ν) = J̃₀(u₀ z) (N z ν)`, and let `a, b`
be smooth on `D̄`. For `z` in the open disk, the linearization
`L ξ = d/dτ|₀ (∂ₛ + J̃₀ ∂ₜ)(u₀ + τ ξ)` of the field `ξ = Du₀ a + N b` is
`L ξ (z) = Du₀(z)(∂ₛa + i ∂ₜa) + N z (∂ₛb + i ∂ₜb) + K z (b z)` with
`K z = ∂ₛN(z) + J̃₀(u₀ z) ∂ₜN(z) + DJ̃₀(u₀ z)[N z ·] ∂ₜu₀(z)`, derivatives within `D̄`. -/
theorem deriv_dbarJ_add_smul_frame (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (z₀ : ℂ) (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀)
    (u₀ : ℂ → V 1) (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀)
    (N : ℂ → ℂ →L[ℝ] V 1) (hN : ContDiffOn ℝ ∞ N (closedBall 0 1))
    (hNJ : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ ν : ℂ,
        N z (Complex.I * ν) = Jtilde H J₀ (u₀ z) (N z ν))
    (a b : ℂ → ℂ) (has : ContDiffOn ℝ ∞ a (closedBall 0 1))
    (hbs : ContDiffOn ℝ ∞ b (closedBall 0 1)) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀)
        (u₀ + τ • fun w => fderivWithin ℝ u₀ (closedBall 0 1) w (a w) + N w (b w)) z) 0 =
      fderivWithin ℝ u₀ (closedBall 0 1) z (ds a z + Complex.I * dt a z) +
        N z (ds b z + Complex.I * dt b z) +
        (fderivWithin ℝ N (closedBall 0 1) z 1 +
          (Jtilde H J₀ (u₀ z)).comp (fderivWithin ℝ N (closedBall 0 1) z Complex.I) +
          ((fderiv ℝ (Jtilde H J₀) (u₀ z)).flip
            (fderivWithin ℝ u₀ (closedBall 0 1) z Complex.I)).comp (N z)) (b z) := by
  sorry

end FiniteEnergyPlane
