-- Prove2me | Theorems.hex_e5.hex_a1.Thm_CarbonPricingTraffic_example_3_2
-- name    : CarbonPricingTraffic.example_3_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:40:11.060626+00:00
-- url     : https://prove2.me/theorems/e5a17cf7-f9e6-5d79-8eff-40707aa818b8
-- title:
--   Example 3.2: a Pareto-minimal budget that is not strictly implementable
-- statement:
--   Consider a network with a single commodity of demand $1$ that can use two parallel edges $e_1,e_2$, both with zero travel time. There are two externality classes $j\in\{1,2\}$ with constant externality factors
--   $$
--   g_{e_1}=(1,0),\qquad g_{e_2}=(0,1),
--   $$
--   so the total externalities of a flow $x$ are $G_1(x)=x_{e_1}$ and $G_2(x)=x_{e_2}$. For a price vector $\lambda=(\lambda_1,\lambda_2)$ the priced cost of $e_k$ is $\lambda_k$.
--
--   **Claim (Example 3.2).**
--
--   1. The budget vector $B=(\tfrac12,\tfrac12)$ is Pareto-minimal: it is feasible, and no other feasible budget vector $B'\le B$ exists.
--   2. The only feasible flow respecting $B$ is $x=(\tfrac12,\tfrac12)$.
--   3. If $x\in WE(\lambda)$, then $\lambda_1=\lambda_2$.
--   4. $B$ is not strictly implementable: for every price vector, either no equilibrium respects $B$ or some equilibrium violates it.
--
--   The example shows that Theorem 3.2's implementability of feasible budgets cannot be strengthened to strict implementability when there are several externality classes. In the single-class case, by contrast, Corollary 3.1 gives strict implementability.
--
--   **Formalization Note.** The instance is built inline: one commodity (`Unit`) with path set `Fin 2`, and the classes indexed by `Fin 2`. Path $0$ is $e_1$ and path $1$ is $e_2$. The externalities are constant (`constExt`); `ParetoMinimal` and `StrictlyImplementable` are the platform's definitions from Section 2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 3.2, p. 13

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Example 3.2** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Example 3.2, p. 13). Two externality classes, two parallel edges `e₁, e₂`
(the two paths of a single commodity with demand 1) with externality factors `g_{e₁} = (1, 0)` and
`g_{e₂} = (0, 1)` and zero travel time. The budget `B = (1/2, 1/2)` is Pareto-minimal, the unique
flow respecting it is `x = (1/2, 1/2)`, every price vector `λ` with `x ∈ WE(λ)` has `λ₁ = λ₂`, and
`B` is not strictly implementable. -/
theorem example_3_2 :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ _ => 0
    let g : Fin 2 → N.Flow → N.Flow :=
      Inst.constExt (fun j (ip : N.Path) => if (ip.2 : Fin 2) = j then 1 else 0)
    N.ParetoMinimal g (fun _ => 1 / 2) ∧
      (∀ x ∈ N.feasible, N.Respects g (fun _ => 1 / 2) x → ∀ ip, x ip = 1 / 2) ∧
      (∀ price : Fin 2 → ℝ, (fun _ => 1 / 2) ∈ N.WE τ g price → price 0 = price 1) ∧
      ¬ N.StrictlyImplementable τ g (fun _ => 1 / 2) := by sorry

end CarbonPricingTraffic
