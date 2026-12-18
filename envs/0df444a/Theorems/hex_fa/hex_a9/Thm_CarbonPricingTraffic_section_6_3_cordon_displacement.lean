-- Prove2me | Theorems.hex_fa.hex_a9.Thm_CarbonPricingTraffic_section_6_3_cordon_displacement
-- name    : CarbonPricingTraffic.section_6_3_cordon_displacement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:58:48.667774+00:00
-- url     : https://prove2.me/theorems/faa98b7b-8ff9-5a81-a944-6cb43609c7e6
-- title:
--   Cordon pricing can increase total emission and travel time
-- statement:
--   Consider one commodity with demand $1$ and two routes:
--
--   - a short route through the city center, with travel time $0$, CO$_2$ emission $1$ and cordon externality $1$;
--   - a longer bypass, with travel time $1$, emission $2$ and cordon externality $0$.
--
--   A cordon charge $t\ge0$ is levied on the cordon externality, so the priced costs are $t$ for the central route and $1$ for the bypass. Write $K(x)$ for the cordon flow, $E(x)$ for the total emission and $T(x)=\sum_p\tau_p x_p$ for the total travel time. Then:
--
--   1. for $0\le t<1$, every Wardrop equilibrium $x$ satisfies $K(x)=1$, $E(x)=1$ and $T(x)=0$;
--   2. for $t>1$, every Wardrop equilibrium $x$ satisfies $K(x)=0$, $E(x)=2$ and $T(x)=1$;
--   3. Wardrop equilibria exist for every $t\ge0$.
--
--   Raising the cordon charge therefore reduces the traffic inside the cordon, as Lemma 4.1 guarantees, but increases both the total emission and the total travel time of the network. This is the displacement effect observed in the Berlin study of Section 6.3, where drivers take longer, less efficient routes to avoid the fee.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.3, p. 39 ('as the price increases, the total emission in the entire network increases slightly, which is a consequence of drivers taking longer, less efficient routes to avoid the fee') and Section 7, p. 40

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Cordon pricing displaces traffic onto longer routes** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.3, p. 39: "as the price
increases, the total emission in the entire network increases slightly, which is a consequence of
drivers taking longer, less efficient routes to avoid the fee", and Section 7, p. 40). One commodity
with demand `1` chooses between a short route through the city center (travel time `0`, emission
`1`, cordon externality `1`) and a longer bypass (travel time `1`, emission `2`, cordon
externality `0`). For a cordon charge `t ∈ [0, 1)` every Wardrop equilibrium drives through the
center (cordon flow `1`, total emission `1`, total travel time `0`); for `t > 1` every Wardrop
equilibrium takes the bypass (cordon flow `0`, total emission `2`, total travel time `1`); and
equilibria exist for every `t ≥ 0`. Raising the cordon charge thus lowers the cordon flow but raises
the total emission and the total travel time of the network. -/
theorem section_6_3_cordon_displacement :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let cord : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let em : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 2
    (∀ t, 0 ≤ t → t < 1 → ∀ x ∈ N.WE1 τ cord t,
      N.G1 cord x = 1 ∧ N.G1 em x = 1 ∧ ∑ ip, τ x ip * x ip = 0) ∧
    (∀ t, 1 < t → ∀ x ∈ N.WE1 τ cord t,
      N.G1 cord x = 0 ∧ N.G1 em x = 2 ∧ ∑ ip, τ x ip * x ip = 1) ∧
    ∀ t, 0 ≤ t → (N.WE1 τ cord t).Nonempty := by sorry

end CarbonPricingTraffic
