-- Prove2me | Theorems.hex_ea.hex_72.Thm_ContractMechDesigner_benchmark_chain
-- name    : ContractMechDesigner.benchmark_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:00:21.252751+00:00
-- url     : https://prove2.me/theorems/ea72e67a-6005-5fb9-bf4f-1d589e437b97
-- title:
--   $U^* \le U_{sb} \le U_{fb}$ for identical agents
-- statement:
--   Consider an instance with $n \ge 1$ agents in which every agent has the same expected reward $r_i = r$ and the same contribution distribution $F$ (the law of $w_i = r - c_i$). Let $U^*$ be the principal's optimal payoff in the model with an intermediary, and let
--
--   $$
--   U_{sb} = \mathbb{E}_{w\sim F^{\otimes n}}\Big[\max_{i\in[n]} \big(\phi(w_i)\big)^+\Big], \qquad U_{fb} = \mathbb{E}_{w\sim F^{\otimes n}}\big[(w_{\max})^+\big]
--   $$
--
--   be the second-best and first-best benchmarks, where $\phi(z) = z - \frac{1-F(z)}{f(z)}$ is the virtual value. Then
--
--   $$
--   U^* \le U_{sb} \le U_{fb},
--   $$
--
--   that is, $1 \le \mathrm{PoDM} \le \mathrm{PoA}$ whenever $U^* > 0$.
--
--   This ordering of the three benchmarks is used implicitly throughout Section 4 (Definitions 4.1 and 4.2 and the discussion following them) and in the statements of Theorems 4.1–4.3 ("PoDM $\le$ PoA").
--
--   **Formalization Note.** Agents may have different expected reward profiles $\gamma_i$, as long as their total expected rewards $r_i$ coincide. No regularity assumption is needed: $U^*$ is the supremum over contracts $t \in \mathbb{R}^m_+$ of the principal's utility under the intermediary's mechanism of Proposition 3.2, as defined on the platform.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Definitions 4.1-4.2 and the discussion after them, pp. 17-18 (PDF 18-19); used in Theorems 4.1-4.3 (PoDM <= PoA)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner
theorem benchmark_chain {n m : ℕ} (I : Instance n m) (r : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hn : 0 < n) (hr : ∀ i, reward I i = r)
    (hF : ∀ i, contribLaw I i = μ) :
    optimalPayoff I ≤ secondBest μ n ∧ secondBest μ n ≤ firstBest μ n := by sorry
end ContractMechDesigner
