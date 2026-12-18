-- Prove2me | Theorems.hex_de.hex_0e.Thm_CarbonPricingTraffic_theorem_5_1_algorithm
-- name    : CarbonPricingTraffic.theorem_5_1_algorithm
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-17T21:09:59.061222+00:00
-- url     : https://prove2.me/theorems/de0e27ba-d688-59ad-b260-eb7caf9c8aa1
-- title:
--   Theorem 5.1 (computation clause): the equilibrium curve is computable for rational data
-- statement:
--   Consider the networks with separable, continuous, strictly increasing, piecewise affine edge costs $c^\lambda_e(x_e)=c^0_e(x_e)+\lambda g_e$ of Section 5 (equation (10)), with $|I|$ commodities, $|E|$ edges and at most $K+1$ affine parts per cost function. Suppose all input data (demands, breakpoints, slopes, offsets and externality factors) are rational.
--
--   **Theorem 5.1 (computation clause).** There are a constant $C>0$ and a single algorithm with the following property. On the binary encoding of any well-formed rational network, it outputs rational knots $0=t_0<t_1<\dots<t_n$ and rational commodity–edge flows $X_0,\dots,X_n\in\mathbb Q^{I\times E}$, with
--   $$
--   n\le C\cdot 2^{|I||E|}(K+1)^{|E|}.
--   $$
--   Moreover, the curve $f$ that interpolates them is an equilibrium curve: for every $\lambda\ge0$, $f(\lambda)$ is the commodity–edge flow of a Wardrop equilibrium in $WE(\lambda)$. Here $f$ is affine on each $[t_{k-1},t_k]$, satisfies $f(t_k)=X_k$, and is constant equal to $X_n$ from $t_n$ on.
--
--   This is the algorithmic half of Theorem 5.1: for rational inputs, the equilibrium curve can be computed exactly in finite time.
--
--   **Formalization Note.** "Algorithm" is Mathlib's `Computable` for a function `List Bool → List Bool`, applied to the encodings `RatNetwork.encode` and `encCurve` of `Def_CarbonPricingTraffic_Computation`. "Interpolates" is `IsInterpolant` from `Def_CarbonPricingTraffic_PiecewiseAffine`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27, and Section 5.1

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_09.hex_ca.Def_CarbonPricingTraffic_Computation

namespace CarbonPricingTraffic

/-- **Theorem 5.1, computation clause** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing
in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27). For rational input data, the
equilibrium curve `λ ↦ x(λ)` can be computed exactly in finite time: one computable map on bit
strings sends the binary encoding of every well-formed rational network to the encoding of rational
knots `0 = t_0 < … < t_n` and rational commodity–edge flows `X_0, …, X_n` such that the curve
interpolating them maps every `λ ≥ 0` to an equilibrium flow, with `n = O(2^{|I||E|}(K+1)^{|E|})`. -/
theorem theorem_5_1_algorithm :
    ∃ C : ℝ, 0 < C ∧
      ∃ alg : List Bool → List Bool, Computable alg ∧
        ∀ (D : RatNetwork) (hD : D.toPANetwork.WellFormed),
          ∃ (n : ℕ) (t : Fin (n + 1) → ℚ) (X : Fin (n + 1) → Fin D.nI × Fin D.nE → ℚ),
            alg D.encode = encCurve n t X ∧ t 0 = 0 ∧ StrictMono t ∧
            (n : ℝ) ≤ C * 2 ^ (D.nI * D.nE) * ((D.K : ℝ) + 1) ^ D.nE ∧
            ∀ f : ℝ → Fin D.nI × Fin D.nE → ℝ,
              IsInterpolant f (fun k => (t k : ℝ)) (fun k ie => (X k ie : ℝ)) →
                ∀ s : ℝ, 0 ≤ s → ∃ y ∈ D.toPANetwork.WEq hD s, D.toPANetwork.ceFlow y = f s := by sorry

end CarbonPricingTraffic
