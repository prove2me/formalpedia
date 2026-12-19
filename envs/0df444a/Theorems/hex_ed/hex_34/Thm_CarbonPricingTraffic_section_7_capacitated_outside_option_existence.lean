-- Prove2me | Theorems.hex_ed.hex_34.Thm_CarbonPricingTraffic_section_7_capacitated_outside_option_existence
-- name    : CarbonPricingTraffic.section_7_capacitated_outside_option_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:09:26.908687+00:00
-- url     : https://prove2.me/theorems/ed34eeef-eab6-5f29-9e44-e364a749dff5
-- title:
--   Equilibria exist with capacitated, crowded public transport (capacity surcharges)
-- statement:
--   Section 7 (pp. 39–40) proposes modelling elastic demand with an outside option such as public transport. It leaves open the case in which public-transport capacities and crowding depend on participation. This theorem shows that equilibria always exist in that setting: road travel times and crowding costs only need to be continuous, and a capacity-full public-transport option carries a nonnegative surcharge (a waiting or rationing cost).
--
--   **Setting.** Each commodity $i$ uses either a road path $p\in\mathcal P_i$ or its outside option $\varnothing$. Let $q_i=x_{i,\varnothing}$ be the participation in the outside option of commodity $i$. Its cost is $o_i(q_i)$, where $o_i:\mathbb R\to\mathbb R$ is continuous; crowding is allowed, and no monotonicity is required. Its capacity is $C_i\ge0$. Road paths have travel times $\tau_{i,p}$ of the road flow, continuous on $\mathbb R^{\mathcal P}_{\ge0}$ and otherwise arbitrary. Each demand $d_i$ is split between road paths and the outside option.
--
--   **Statement.** There are surcharges $\nu_i\ge0$ and a flow $x$ of this extended game such that:
--
--   1. $x$ is a Wardrop equilibrium when the cost of the outside option of each commodity $i$ is raised to $o_i(q_i)+\nu_i$;
--   2. $q_i\le C_i$ for every commodity $i$;
--   3. $\nu_i\,(q_i-C_i)=0$ for every $i$, so a surcharge is charged only where public transport is full.
--
--   Together with the characterization of such flows as side-constrained equilibria, this settles existence for capacitated and crowded public transport. The theorem needs no potential and no monotonicity, so it covers crowding cost functions of any continuous shape.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, pp. 39-40 (outside option / public transport with participation-dependent capacities and crowding left open); proof via market equilibrium existence (Section 5.3) and Theorem 3.2, p. 11

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Existence of equilibria with capacitated public transport** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, pp. 39–40: elastic
demand via an outside option such as public transport, with capacities and crowding depending on
participation left for future research; proof via the existence of market equilibria, Section 5.3,
and Theorem 3.2, p. 11). Each commodity `i` uses a road path or the outside option `none`, whose cost
`o_i(q_i)` depends continuously on the participation `q_i`, and whose capacity is `C_i ≥ 0`. If the
road travel times `τ` are continuous on `ℝ^P_{≥0}`, then there are surcharges `ν_i ≥ 0` and a flow
`x` of the extended game such that `x` is a Wardrop equilibrium when `ν_i` is added to the cost of the
outside option of commodity `i`, `q_i ≤ C_i` for all `i`, and `ν_i (q_i − C_i) = 0`. -/
theorem section_7_capacitated_outside_option_existence (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ {x | ∀ ip, 0 ≤ x ip}) (o : N.I → ℝ → ℝ) (ho : ∀ i, Continuous (o i))
    (C : N.I → ℝ) (hC : ∀ i, 0 ≤ C i) :
    let N' : Inst := { I := N.I, P := fun i => Option (N.P i), d := N.d, d_pos := N.d_pos }
    let road : N'.Flow → N.Flow := fun x ip => x ⟨ip.1, some ip.2⟩
    let τ' : N'.Flow → N'.Flow := fun x ip =>
      Option.elim (ip.2 : Option (N.P ip.1)) (o ip.1 (x ⟨ip.1, none⟩))
        (fun p => τ (road x) ⟨ip.1, p⟩)
    ∃ ν : N.I → ℝ, (∀ i, 0 ≤ ν i) ∧ ∃ x : N'.Flow,
      N'.IsWardrop (fun y ip => τ' y ip +
        Option.elim (ip.2 : Option (N.P ip.1)) (ν ip.1) (fun _ => 0)) x ∧
      (∀ i, x ⟨i, none⟩ ≤ C i) ∧ ∀ i, ν i * (x ⟨i, none⟩ - C i) = 0 := by sorry

end CarbonPricingTraffic
