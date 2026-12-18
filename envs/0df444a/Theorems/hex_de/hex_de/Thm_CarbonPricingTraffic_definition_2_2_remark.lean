-- Prove2me | Theorems.hex_de.hex_de.Thm_CarbonPricingTraffic_definition_2_2_remark
-- name    : CarbonPricingTraffic.definition_2_2_remark
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:34:14.966616+00:00
-- url     : https://prove2.me/theorems/dede931c-0bd3-5a31-9ab1-3252e05ea67e
-- title:
--   Definition 2.2 (remark): strict implementability vs. strict feasibility
-- statement:
--   This records the relations between the notions of Definition 2.2 and the caveat stated right after it.
--
--   Consider a routing instance with feasible flows $F$, travel times $\tau$, finitely many externality classes $J$ with externality functions $g_j$, and a budget vector $B\in\mathbb R^J_{\ge0}$. Then:
--
--   1. if $B$ is strictly implementable, it is implementable;
--   2. if $B$ is implementable, it is feasible;
--   3. strict implementability does not give a flow that respects $B$ strictly. There is an instance whose budget is strictly implementable but not strictly feasible, i.e. no feasible flow at all satisfies $G_j(x)<B_j$ for all $j$.
--
--   The instance in (3) has one commodity with demand $d=1$ and a single path, travel time $\tau\equiv0$, one externality class with constant externality factor $g\equiv1$, and budget $B=1$. The unique feasible flow $x=1$ has $G(x)=1=B$. It is the unique Wardrop equilibrium for every price, so $B$ is strictly implementable (with $\lambda=0$), while $G(x)<B$ fails.
--
--   As the paper notes, strict implementability means that every equilibrium in $\mathrm{WE}(\lambda)$ fulfils the weak budget constraints; it does not imply that some equilibrium fulfils them strictly.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 2, p. 9, Definition 2.2 and the remark following it

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Remark after Definition 2.2** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Section 2, p. 9). Strict implementability implies
implementability, and implementability implies feasibility. However, strict implementability only
guarantees that every equilibrium in `WE(λ)` fulfils the weak budget constraints: there is an
instance (one commodity with a single path, `τ = 0`, constant externality `1`, budget `B = d = 1`)
whose budget is strictly implementable but not even strictly feasible. -/
theorem definition_2_2_remark :
    (∀ (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow)
        (B : J → ℝ), N.StrictlyImplementable τ g B → N.BudgetImplementable τ g B) ∧
    (∀ (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow)
        (B : J → ℝ), N.BudgetImplementable τ g B → N.BudgetFeasible g B) ∧
    ∃ (N : Inst) (τ : N.Flow → N.Flow) (g : Unit → N.Flow → N.Flow) (B : Unit → ℝ),
      N.StrictlyImplementable τ g B ∧ ¬ N.StrictlyFeasible g B := by sorry

end CarbonPricingTraffic
