-- Prove2me | Theorems.hex_f3.hex_26.Thm_CarbonPricingTraffic_example_4_3
-- name    : CarbonPricingTraffic.example_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:08.439814+00:00
-- url     : https://prove2.me/theorems/f3263ab0-9042-5b41-8e5f-149f65441076
-- title:
--   Example 4.3: total externality can increase with the price (Braess network)
-- statement:
--   Consider the Braess-inspired network of Figure 2. It has nodes $s,v,w,t$, a single commodity from $s$ to $t$ with demand $d=2$, and a single externality class. Each edge has cost $\tau_e(x_e)+\lambda\,g_e(x_e)$:
--   $$
--   (s,v),(w,t):\ 0+\lambda x_e,\qquad (v,t),(s,w):\ 0+\lambda\cdot\tfrac52,\qquad (v,w):\ \tfrac14+\lambda\cdot 0 .
--   $$
--   There are three paths: the upper path $(s,v,t)$, the lower path $(s,w,t)$ and the zig-zag path $(s,v,w,t)$. The total externality of a flow is $G(x)=\sum_p g_p(x)\,x_p$, where $g_p(x)=\sum_{e\in p}g_e(x_e)$.
--
--   **Claim (Example 4.3).**
--
--   1. For every price $\lambda>\tfrac12$ the unique Wardrop equilibrium $x$ routes both units over the zig-zag path. Its cost is $4\lambda+\tfrac14<\tfrac92\lambda$, and $G(x)=8$.
--   2. For every price $0<\lambda<\tfrac16$ the unique Wardrop equilibrium $y$ routes one unit over each of the upper and lower paths, and $G(y)=7$.
--
--   So for non-constant (here affine) externalities, the total externality is not monotonically nonincreasing in the price, in contrast to Lemma 4.1 for constant externalities.
--
--   **Formalization Note.** The instance is built inline in the path formulation: one commodity (`Unit`) with path set `Fin 3`, where $0$ is upper, $1$ is lower and $2$ is zig-zag. The loads of $(s,v)$ and $(w,t)$ are $x_0+x_2$ and $x_1+x_2$. The path externalities $g_p(x)$ are the sums of the edge externalities along $p$, and the path travel times are $\tau_p=\tfrac14$ for the zig-zag path and $0$ otherwise. Uniqueness is stated as $WE(\lambda)=\{x\}$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.3 and Figure 2, p. 26

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Example 4.3** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Example 4.3 and Figure 2, p. 26). The Braess-inspired network with demand
`d = 2` and edge costs `τ_e(x_e) + λ g_e(x_e)`: `(s,v)` and `(w,t)` have `0 + λ x_e`, `(v,t)` and
`(s,w)` have `0 + λ · 5/2`, and `(v,w)` has `1/4 + λ · 0`. For every price `λ > 1/2` the unique
equilibrium routes all flow over the zig-zag path `(s,v,w,t)` and has total externality `8`; for every
`0 < λ < 1/6` the unique equilibrium sends one unit over each of `(s,v,t)` and `(s,w,t)` and has
total externality `7`. So with non-constant externalities the total externality can increase with
the price. -/
theorem example_4_3 :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 2, d_pos := fun _ => two_pos }
    -- paths: 0 = upper (s,v,t), 1 = lower (s,w,t), 2 = zig-zag (s,v,w,t)
    let xsv : N.Flow → ℝ := fun x => x ⟨(), 0⟩ + x ⟨(), 2⟩
    let xwt : N.Flow → ℝ := fun x => x ⟨(), 1⟩ + x ⟨(), 2⟩
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 3) = 2 then 1 / 4 else 0
    let g : Unit → N.Flow → N.Flow := fun _ x ip =>
      if (ip.2 : Fin 3) = 0 then xsv x + 5 / 2 else
        if (ip.2 : Fin 3) = 1 then 5 / 2 + xwt x else xsv x + xwt x
    let xz : N.Flow := fun ip => if (ip.2 : Fin 3) = 2 then 2 else 0
    let yb : N.Flow := fun ip => if (ip.2 : Fin 3) = 2 then 0 else 1
    (∀ t : ℝ, 1 / 2 < t → N.WE τ g (fun _ => t) = {xz} ∧ Inst.totalExt g () xz = 8) ∧
      (∀ t : ℝ, 0 < t → t < 1 / 6 → N.WE τ g (fun _ => t) = {yb} ∧ Inst.totalExt g () yb = 7) := by sorry

end CarbonPricingTraffic
