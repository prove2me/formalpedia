-- Prove2me | Theorems.hex_e6.hex_c7.Thm_CarbonPricingTraffic_theorem_5_2
-- name    : CarbonPricingTraffic.theorem_5_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:35:01.283988+00:00
-- url     : https://prove2.me/theorems/e6c7c83c-e873-5b7a-9089-1e5a0124e070
-- title:
--   Theorem 5.2 — the minimal price implementing a feasible budget is computable in polynomial time
-- statement:
--   There is a polynomial-time Turing machine that, given a rational Section 5 network (one externality class, separable continuous strictly increasing piecewise affine travel times, separable constant externality) and a rational feasible budget $B\ge0$, outputs a rational number $q$ which is the least price $\lambda\ge0$ for which some (equivalently every) $x\in\mathrm{WE}(\lambda)$ has $G(x)\le B$; in particular this minimum exists.
--
--   Differences from the source:
--   - encoding: directed graph G = (V, E), commodities I → nodes Fin nV, edges Fin nE with tail/head, commodities Fin nI (PANetwork); reason: every finite network is isomorphic to one indexed by Fin; simple paths are duplicate-free node-simple edge walks
--   - encoding: rational input, polynomial time → binary encodings of the rational data (RatNetwork.encodeWithBudget) and PolyTimeBits: a Mathlib TM2 machine computing the map within a polynomial of the input length; reason: the standard bit-complexity meaning of polynomial time for rational inputs
--   - reading: the minimal price λ with G(x(λ)) ≤ B → IsLeast {λ ≥ 0 | ∃ x ∈ WE(λ), G(x) ≤ B} q; reason: G takes a single value on WE(λ) in this setting (unique edge loads, constant g, p. 32), so G(x(λ)) does not depend on the chosen equilibrium
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.2, p. 32

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_09.hex_ca.Def_CarbonPricingTraffic_Computation

namespace CarbonPricingTraffic

/-- **Theorem 5.2** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Theorem 5.2, p. 32). Assume `|J| = 1`, `τ` is separable, piecewise
affine, continuous and strictly increasing, the externality function is separable and constant,
and `B` is feasible. If the input is rational, the minimal price `λ` with `G(x(λ)) ≤ B` can be
found in polynomial time.

**Formalization Note.** Rational Section 5 networks (`RatNetwork`, cast to reals) with a rational
budget `B ≥ 0` that is feasible (some feasible flow has `G(x) ≤ B`). The minimal price is the least
element of `{λ ≥ 0 | ∃ x ∈ WE(λ), G(x) ≤ B}` (`G` takes one value on `WE(λ)` here, p. 32, so this is
`G(x(λ)) ≤ B`); its existence and rationality are part of the claim. "Found in polynomial time":
one Turing machine (`PolyTimeBits`) maps the binary encoding of `(network, B)` to the binary
encoding of that rational number, in time polynomial in the input length. -/
theorem theorem_5_2 :
    ∃ alg : List Bool → List Bool, PolyTimeBits alg ∧
      ∀ (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed), 0 ≤ B →
        (∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B) →
        ∃ q : ℚ, alg (D.encodeWithBudget B) = encRat q ∧
          IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ D.toPANetwork.WEq hD s, D.toPANetwork.Gx x ≤ B}
            (q : ℝ) := by sorry

end CarbonPricingTraffic
