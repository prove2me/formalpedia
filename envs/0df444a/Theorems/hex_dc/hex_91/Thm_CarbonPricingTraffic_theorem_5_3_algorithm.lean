-- Prove2me | Theorems.hex_dc.hex_91.Thm_CarbonPricingTraffic_theorem_5_3_algorithm
-- name    : CarbonPricingTraffic.theorem_5_3_algorithm
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-17T19:55:18.891171+00:00
-- url     : https://prove2.me/theorems/dc9131d7-ecaa-5eb3-b2f2-38d0d669b74d
-- title:
--   Theorem 5.3, algorithmic part: polynomial-time market equilibria and price interval
-- statement:
--   Consider rational Section 5 networks (separable, continuous, strictly increasing, piecewise affine travel times, edge charges $g_e\ge0$) together with a feasible tradable credit scheme $(B,g)$ with rational $B\ge0$, encoded in binary as in Theorems 5.2 and 5.3.
--
--   **Claim.**
--
--   1. There is a Turing machine running in polynomial time in the input length which, on every such input, outputs a rational price $\lambda$ and a rational commodity–edge flow $X$ such that $X$ is the commodity–edge flow of a path flow $x$ with $(x,\lambda)$ a market equilibrium, i.e. $\lambda\ge0$, $x\in WE(\lambda)$, $G(x)\le B$ and $\lambda(G(x)-B)=0$.
--   2. There is a Turing machine running in polynomial time which, on every such input, outputs the encoding of the interval of market equilibrium prices. Precisely: whenever that set equals $[\ell,h]$ (respectively $[\ell,\infty)$) with rational $\ell,h$, the output is the encoding of $\ell$ and $h$ (respectively of $\ell$ and $\infty$).
--
--   These are the algorithmic statements of Theorem 5.3. The existence of such a rational description of the price set is proved separately (Theorem 5.3, interval part). Since that set is nonempty, its description by $\ell$ and $h$ (or $\infty$) is unique.
--
--   **Formalization Note.** "Polynomial time" is `PolyTimeBits`: one Mathlib `TM2` machine on bit strings computes the map within a polynomial time bound. The encodings `encRat`, `encEdgeFlow` and `encInterval` are those of `Def_CarbonPricingTraffic_Computation`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.3 and its proof, p. 35

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_09.hex_ca.Def_CarbonPricingTraffic_Computation
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **Theorem 5.3, algorithmic part** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Theorem 5.3, p. 35). (1) One Turing machine computes, in
polynomial time, a market equilibrium `(x, λ)` (rational price and rational commodity–edge flow)
of every rational Section 5 network with a feasible tradable credit scheme `(B, g)`, `B ≥ 0`.
(2) One Turing machine maps every such input, in polynomial time, to the encoding of the interval
of market equilibrium prices, whenever that set is `[lo, hi]` (`hi = some h`) or `[lo, ∞)`
(`hi = none`) with rational `lo, h`. -/
theorem theorem_5_3_algorithm :
    (∃ alg : List Bool → List Bool, PolyTimeBits alg ∧
      ∀ (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed), 0 ≤ B →
        (∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B) →
        ∃ (q : ℚ) (X : Fin D.nI × Fin D.nE → ℚ),
          alg (D.encodeWithBudget B) = encRat q ++ encEdgeFlow X ∧
          ∃ x : D.toPANetwork.PFlow,
            (D.toPANetwork.toInst hD).IsMarketEquilibrium D.toPANetwork.tau
              D.toPANetwork.pathExt B x q ∧
            D.toPANetwork.ceFlow x = fun ie => (X ie : ℝ)) ∧
    (∃ alg : List Bool → List Bool, PolyTimeBits alg ∧
      ∀ (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed), 0 ≤ B →
        (∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B) →
        ∀ (lo : ℚ) (hi : Option ℚ),
          {s : ℝ | (D.toPANetwork.toInst hD).IsMarketEqPrice D.toPANetwork.tau
              D.toPANetwork.pathExt B s} =
            (match hi with
              | none => Set.Ici (lo : ℝ)
              | some h => Set.Icc (lo : ℝ) (h : ℝ)) →
          alg (D.encodeWithBudget B) = encInterval lo hi) := by sorry

end CarbonPricingTraffic
