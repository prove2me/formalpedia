-- Prove2me | Theorems.hex_f7.hex_b8.Thm_CarbonPricingTraffic_lemma_4_1_monotonicity_necessary
-- name    : CarbonPricingTraffic.lemma_4_1_monotonicity_necessary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:26:27.302989+00:00
-- url     : https://prove2.me/theorems/f7b8a7ca-2a83-5d2d-b1f6-09bbbecdf2b6
-- title:
--   Lemma 4.1 fails without a convex potential (non-monotone travel times)
-- statement:
--   Consider one commodity with demand $1$ that chooses between two parallel paths:
--
--   1. path $0$ with travel time $\tau_0(x)=2(1-x_0)$, which **decreases** in its own flow $x_0$, and emission factor $g_0=1$;
--   2. path $1$ with constant travel time $\tau_1(x)=1$ and emission factor $g_1=0$.
--
--   The total emission is $G(x)=x_0$. The travel times are continuous and have the potential $\Phi(x)=2x_0-x_0^2+x_1$, which is concave rather than convex. They are not monotone: for the two flows $x^1=(0,1)$ and $x^2=(1,0)$,
--   $$\langle\tau(x^2)-\tau(x^1),\,x^2-x^1\rangle=-2<0.$$
--   Then:
--
--   - at price $\lambda=0$, the flow $x^1$, which uses only path $1$, is a Wardrop equilibrium with $G(x^1)=0$;
--   - at the larger price $\lambda=\tfrac12$, the flow $x^2$, which uses only path $0$, is a Wardrop equilibrium with $G(x^2)=1$.
--
--   So the total externality can **increase** with the price. Lemma 4.1 asserts $G(x^1)\ge G(x^2)$ for all $\lambda_1<\lambda_2$ and all $x^k\in\mathrm{WE}(\lambda_k)$ when $\tau$ has a convex potential and $g$ is constant. This example shows that the convexity assumption cannot be dropped, even with constant externalities. The monotone-cost version of Lemma 4.1 shows that monotonicity of $\tau$ suffices instead.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25 (hypothesis: τ has a convex potential); sharpness example with a concave potential

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Lemma 4.1 needs a convex potential or monotone travel times** (sharpness example for
Lemma 4.1 of Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, p. 25, which assumes that `τ` has a convex potential). One commodity with
demand `1` chooses between two parallel paths: path `0` with travel time `2 (1 − x₀)` (decreasing
in its own flow; its potential `2x₀ − x₀²` is concave) and emission factor `1`, and path `1` with
travel time `1` and emission factor `0`. The travel times are continuous but not monotone. At
price `0` the flow `x₁` using only path `1` is an equilibrium with `G(x₁) = 0`; at the larger
price `1/2` the flow `x₂` using only path `0` is an equilibrium with `G(x₂) = 1`. So the total
externality can increase with the price. -/
theorem lemma_4_1_monotonicity_necessary :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then 2 * (1 - x ⟨(), 0⟩) else 1
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let x₁ : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let x₂ : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    Continuous τ ∧ x₁ ∈ N.WE1 τ g0 0 ∧ x₂ ∈ N.WE1 τ g0 (1 / 2) ∧
      N.G1 g0 x₁ = 0 ∧ N.G1 g0 x₂ = 1 ∧
      ∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) = -2 := by sorry

end CarbonPricingTraffic
