-- Prove2me | Theorems.hex_f7.hex_1c.Thm_CarbonPricingTraffic_example_6_1
-- name    : CarbonPricingTraffic.example_6_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:26:15.932619+00:00
-- url     : https://prove2.me/theorems/f71c26c2-36fa-504a-b086-3a9cd84aebd4
-- title:
--   Example 6.1: emission is neither convex nor concave, travel time is not monotone in the price
-- statement:
--   Consider the network of Figure 6, with nodes $s,u,v,w,t$ and a single commodity routing demand $d=4$ from $s$ to $t$. Each edge carries a travel time $\tau_e(x_e)$ and an externality factor $g_e$, so that its cost at price $\lambda\ge0$ is $\tau_e(x_e)+\lambda g_e$:
--
--   1. $s\to u$ and $v\to w$: $\tau_e(x_e)=1+x_e^4/4$, $g_e=0$;
--   2. $s\to v$ and $u\to w$: $\tau_e=17$, $g_e=0$;
--   3. the Braess edge $u\to v$: $\tau_e=0$, $g_e=1$;
--   4. two parallel edges $w\to t$: an upper edge with $\tau_e=16$, $g_e=0$, and a lower edge with $\tau_e=1$, $g_e=1$.
--
--   For a flow $x$, the total emission is $G(x)=\sum_e g_e x_e$ and the total travel time is $T(x)=\sum_e\tau_e(x_e)\,x_e$.
--
--   **Example 6.1.** Wardrop equilibria exist for every price $\lambda\ge0$. Moreover, for every choice of equilibria $x(\lambda)\in WE(\lambda)$, $\lambda\ge0$:
--
--   1. the total emission $\lambda\mapsto G(x(\lambda))$ is neither convex nor concave on $[0,\infty)$;
--   2. the total travel time $\lambda\mapsto T(x(\lambda))$ is neither monotonically increasing nor monotonically decreasing on $[0,\infty)$.
--
--   Low prices make the Braess edge $(u,v)$ attractive, and raising its price lowers the total travel time. For prices above $15$ the upper, slower edge from $w$ to $t$ (with $g_e=0$) becomes cheaper than the faster lower edge, and the total travel time jumps up. The example shows that the monotonicity of the total externality (Lemma 4.1) does not extend to convexity of the emission curve or to monotonicity of the travel time.
--
--   **Formalization Note.** The single commodity is `Unit`, and its six paths are indexed by `Fin 3 × Fin 2`. The first coordinate chooses the route through the Braess part: $0$ is $s\to u\to w$, $1$ is $s\to v\to w$, and $2$ is $s\to u\to v\to w$. The second chooses the edge from $w$ to $t$: $0$ is the upper edge, $1$ the lower one. Travel times and externalities are summed along paths. The total emission is `N.G1 g0` with the path externalities $g_p=\sum_{e\in p}g_e$, and the total travel time is $\sum_p\tau_p(x)x_p$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 6.1 (p. 37) and Figure 6 (p. 39)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Example 6.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Example 6.1 and Figure 6, pp. 37 and 39). In the Braess-inspired network of
Figure 6 (demand `d = 4`; edges `s→u : 1 + x⁴/4`, `s→v : 17`, `u→v : 0 + λ·1`, `u→w : 17`,
`v→w : 1 + x⁴/4`, and two parallel edges `w→t : 16 + λ·0` and `w→t : 1 + λ·1`), equilibria exist
for every price, and along every choice of equilibria the total emission is neither convex nor
concave in the price, and the total travel time is not monotone in the price. -/
theorem example_6_1 :
    let N : Inst := { I := Unit, P := fun _ => Fin 3 × Fin 2, d := fun _ => 4, d_pos := fun _ => four_pos }
    let A : ℝ → ℝ := fun z => 1 + z ^ 4 / 4
    let a : N.Flow → ℝ := fun x => ∑ w : Fin 2, (x ⟨(), (0, w)⟩ + x ⟨(), (2, w)⟩)
    let b : N.Flow → ℝ := fun x => ∑ w : Fin 2, (x ⟨(), (1, w)⟩ + x ⟨(), (2, w)⟩)
    let τ : N.Flow → N.Flow := fun x ip =>
      (if ip.2.1 = 0 then A (a x) + 17 else if ip.2.1 = 1 then 17 + A (b x) else A (a x) + A (b x)) +
        (if ip.2.2 = 0 then 16 else 1)
    let g0 : N.Path → ℝ := fun ip => (if ip.2.1 = 2 then 1 else 0) + (if ip.2.2 = 1 then 1 else 0)
    let TT : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (∃ x : ℝ → N.Flow, ∀ t, 0 ≤ t → x t ∈ N.WE1 τ g0 t) ∧
    ∀ x : ℝ → N.Flow, (∀ t, 0 ≤ t → x t ∈ N.WE1 τ g0 t) →
      ¬ ConvexOn ℝ (Set.Ici 0) (fun t => N.G1 g0 (x t)) ∧
      ¬ ConcaveOn ℝ (Set.Ici 0) (fun t => N.G1 g0 (x t)) ∧
      ¬ MonotoneOn (fun t => TT (x t)) (Set.Ici 0) ∧
      ¬ AntitoneOn (fun t => TT (x t)) (Set.Ici 0) := by sorry

end CarbonPricingTraffic
