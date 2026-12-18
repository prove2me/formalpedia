-- Prove2me | Theorems.hex_e5.hex_e0.Thm_CarbonPricingTraffic_theorem_5_2_scaling
-- name    : CarbonPricingTraffic.theorem_5_2_scaling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:05:43.408799+00:00
-- url     : https://prove2.me/theorems/e5e0f740-8f86-55da-849a-3ee87b7c6851
-- title:
--   Theorem 5.2 (proof): scaling data does not change the implementing prices
-- statement:
--   Consider a network with separable, continuous, strictly increasing piecewise affine travel times
--
--   $$c^\lambda_e(z)=a_{e,k}\,z+b_{e,k}+g_e\lambda\qquad\text{for } z\in[\sigma_{e,k},\sigma_{e,k+1}),$$
--
--   with demands $d_i>0$ and a single externality class $G(x)=\sum_e g_e x_e$. For a budget $B$, let
--
--   $$\Lambda(B)=\{\lambda\ge0 : \text{some } x\in WE(\lambda) \text{ satisfies } G(x)\le B\}$$
--
--   be the set of prices implementing $B$. Fix $M>0$.
--
--   1. **Scaling flows.** Replace $d_i$ by $Md_i$, $\sigma_{e,k}$ by $M\sigma_{e,k}$ and $a_{e,k}$ by $a_{e,k}/M$, keeping $b_{e,k}$ and $g_e$. The resulting network is again well-formed, and its set of prices implementing $MB$ equals $\Lambda(B)$.
--   2. **Scaling costs.** Replace $a_{e,k},b_{e,k},g_e$ by $Ma_{e,k},Mb_{e,k},Mg_e$. The resulting network is again well-formed, and its set of prices implementing $MB$ equals $\Lambda(B)$.
--
--   In particular, the minimal price implementing the scaled budget in the scaled network coincides with the minimal price implementing $B$ in the original network. This is the normalisation step at the start of the proof of Theorem 5.2: by choosing $M$ as a common denominator, one may assume that demands, breakpoints, cost coefficients and budget are integers.
--
--   **Formalization Note.** The scaled networks are written as structure updates `{ N with … }` of the original network; their graph, commodities and paths are those of `N`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2 (p. 32), second paragraph (scaling to integer data)

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Theorem 5.2, scaling step** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, p. 32). Let `M > 0`.
1. Multiplying the demands `d_i`, the breakpoints `σ_{e,k}` and the budget `B` by `M` and dividing
   the slopes `a_{e,k}` by `M` gives a well-formed network whose prices `λ ≥ 0` with an equilibrium
   respecting `M·B` are exactly the prices with an equilibrium respecting `B` in the original
   network.
2. Multiplying the cost coefficients `a_{e,k}`, `b_{e,k}`, `g_e` and the budget `B` by `M` likewise
   gives a well-formed network with the same set of such prices.
In particular the minimal implementing price is unchanged by either scaling. -/
theorem theorem_5_2_scaling (N : PANetwork) (hN : N.WellFormed) (M : ℝ) (hM : 0 < M) (B : ℝ) :
    (∃ hN' : ({ N with
          dem := fun i => M * N.dem i, bp := fun e k => M * N.bp e k,
          slope := fun e k => N.slope e k / M } : PANetwork).WellFormed,
      {s : ℝ | 0 ≤ s ∧ ∃ x ∈ ({ N with
          dem := fun i => M * N.dem i, bp := fun e k => M * N.bp e k,
          slope := fun e k => N.slope e k / M } : PANetwork).WEq hN' s,
        ({ N with
          dem := fun i => M * N.dem i, bp := fun e k => M * N.bp e k,
          slope := fun e k => N.slope e k / M } : PANetwork).Gx x ≤ M * B} =
      {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B}) ∧
    (∃ hN' : ({ N with
          slope := fun e k => M * N.slope e k,
          offset := fun e k => M * N.offset e k, ext := fun e => M * N.ext e } : PANetwork).WellFormed,
      {s : ℝ | 0 ≤ s ∧ ∃ x ∈ ({ N with
          slope := fun e k => M * N.slope e k,
          offset := fun e k => M * N.offset e k, ext := fun e => M * N.ext e } : PANetwork).WEq hN' s,
        ({ N with
          slope := fun e k => M * N.slope e k,
          offset := fun e k => M * N.offset e k, ext := fun e => M * N.ext e } : PANetwork).Gx x ≤ M * B} =
      {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B}) := by sorry

end CarbonPricingTraffic
