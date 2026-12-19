-- Prove2me | Theorems.hex_f7.hex_e4.Thm_InterdepComplexity_small_as_possible
-- name    : InterdepComplexity.small_as_possible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:21:49.880551+00:00
-- url     : https://prove2.me/theorems/f7e4b387-9723-53ed-a912-2476a8bb70cf
-- title:
--   Algorithms 1–3 output the pointwise smallest $x_1$ of any truthful $\alpha$-approximate mechanism
-- statement:
--   The allocations built by Algorithms 1–3 are as small as possible: they are the pointwise smallest choices of $x_1$ among all truthful mechanisms that achieve the target ratio.
--
--   Let $\rho_1,\rho_2$ be ratios of two agents with $0<\rho_i(s)\le1$ and $\max(\rho_1(s),\rho_2(s))=1$ at every profile. Let $\sigma$ be signal orders with constraint relation $\prec$, and let $\alpha\ge1$. Then, for every profile $s$:
--
--   1. **(SaP$_v$, Algorithm 2.)** If $x\in T(\sigma)$ and $R_V(\rho,x)\le\alpha$, then $x_1(s)\ge x^{\mathrm{SaP}_v}_1(s)=\max(\{0\}\cup\{\mathrm{lp}(c):c\preceq s\})$.
--   2. **(SaP$_c$, Algorithm 3.)** If $x\in T(\sigma)$ and $R_C(\rho,x)\le\alpha$, then $x_1(s)\ge x^{\mathrm{SaP}_c}_1(s)=\max(\{0\}\cup\{\mathrm{lp}_c(c):c\preceq s\})$.
--   3. **(ZaP, Algorithm 1.)** If $x\in TD(\sigma)$ and $R(\rho,x)\le\alpha$, then $x_1(s)\ge x^{\mathrm{ZaP}}_1(s)=\mathbf 1[\exists c\preceq s:\rho_2(c)<1/\alpha]$.
--
--   Together with the correctness of the three algorithms (`equation_11`, `equation_11_cost`, `algorithm_1`), this shows that when no $\alpha$ conflict pair exists, each algorithm returns the pointwise minimum of $x_1$ over all truthful (resp. deterministic truthful) $\alpha$-approximate mechanisms. This explains the names "Small as Possible" and "Zero as Possible".
--
--   **Formalization Note.** $x_1$ is `x 0`; the allocations are `sapV`, `sapC`, `zapV`.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Algorithms 1-3 (ZaP, SaP_v, SaP_c) and proof of Lemma 4.15, pp. 23-26 (PDF 24-27)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents
import Definitions.hex_6b.hex_27.Def_InterdepComplexity_SaP
import Definitions.hex_d3.hex_5d.Def_InterdepComplexity_SaPCost
import Definitions.hex_e8.hex_b0.Def_InterdepComplexity_ZaP

namespace InterdepComplexity

theorem small_as_possible {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)
    (hρ : ∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) (hmax : ∀ s, ρ 0 s = 1 ∨ ρ 1 s = 1)
    (α : ℝ) (hα : 1 ≤ α) :
    (∀ x ∈ truthfulPolytope σ, ratioV ρ x ≤ α → ∀ s, sapV α ρ σ s ≤ x 0 s) ∧
    (∀ x ∈ truthfulPolytope σ, ratioC ρ x ≤ α → ∀ s, sapC α ρ σ s ≤ x 0 s) ∧
    (∀ x ∈ detTruthful σ, ratioD ρ x ≤ α → ∀ s, zapV α ρ σ s ≤ x 0 s) := by sorry

end InterdepComplexity
