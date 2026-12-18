-- Prove2me | Theorems.hex_f1.hex_c8.Thm_CarbonPricingTraffic_theorem_3_2_fstar
-- name    : CarbonPricingTraffic.theorem_3_2_fstar
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T00:29:49.747382+00:00
-- url     : https://prove2.me/theorems/f1c84f64-42ee-5321-9f0d-04616f3428cf
-- title:
--   Theorem 3.2 (proof): $\mathcal F^*$ is a nonempty compact convex set and $\Gamma$ has nonempty values
-- statement:
--   Consider a network instance with feasible flows $\mathcal F$ and constant externality factors $g_{i,p,j}$, so that $G_j(x)=\sum_{(i,p)}g_{i,p,j}\,x_{i,p}$. Let $B$ be a feasible budget vector, and let
--   $$
--   \mathcal F^*=\{x\in\mathcal F\mid G_j(x)\le B_j\ \text{for all }j\in J\}
--   $$
--   be the set of feasible flows respecting $B$. Then:
--
--   1. $\mathcal F^*$ is nonempty;
--   2. $\mathcal F^*$ is compact;
--   3. $\mathcal F^*$ is convex;
--   4. for every cost vector $c\in\mathbb R^{\mathcal P}$, the linear program $\min_{x\in\mathcal F^*}\langle c,x\rangle$ has an optimal solution.
--
--   These are the hypotheses on the domain and the nonemptiness of the values of $\Gamma(u)=\arg\min_{x\in\mathcal F^*}\sum_{(i,p)}\tau_{i,p}(u)\,x_{i,p}$ that are verified before applying Kakutani's fixed-point theorem in the proof of Theorem 3.2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.2 (Kakutani conditions), p. 12

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Properties of `F*` and nonempty values of `Γ` in the proof of Theorem 3.2** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 12:
"`F*` is nonempty, compact and convex: The set is a bounded polytope and nonempty by feasibility of
`B`" and "`Γ(x)` is the set of optimal solutions for a linear problem over the polytope `F*`").
For constant externality factors `g0` and a feasible budget `B`, the set
`F* = {x ∈ F | G(x) ≤ B}` is nonempty, compact and convex, and for every cost vector `c` the linear
program `min_{x ∈ F*} ⟨c, x⟩` has an optimal solution. -/
theorem theorem_3_2_fstar (N : Inst) {J : Type} [Fintype J] (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : N.BudgetFeasible (Inst.constExt g0) B) :
    {x : N.Flow | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x}.Nonempty ∧
    IsCompact {x : N.Flow | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x} ∧
    Convex ℝ {x : N.Flow | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x} ∧
    ∀ c : N.Flow, ∃ x ∈ {x : N.Flow | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x},
      ∀ y ∈ {x : N.Flow | x ∈ N.feasible ∧ N.Respects (Inst.constExt g0) B x},
        ∑ ip, c ip * x ip ≤ ∑ ip, c ip * y ip := by sorry

end CarbonPricingTraffic
