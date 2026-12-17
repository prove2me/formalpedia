-- Prove2me | Theorems.hex_fa.hex_c3.Thm_ContractMechDesigner_theorem_4_2_poa
-- name    : ContractMechDesigner.theorem_4_2_poa
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:46:18.663703+00:00
-- url     : https://prove2.me/theorems/fac37533-4f84-5fe9-8869-fc2a2e7193dd
-- title:
--   MHR, identical rewards: $U_{fb} \le e^2 U^*$ (Theorem 4.2, PoA upper bound)
-- statement:
--   Consider $n \ge 1$ agents with identical expected rewards $r$ whose contributions $w_i = r - c_i$ are i.i.d. with law $F$, where $F$ satisfies Assumption 2.3 and has a monotone (non-decreasing) hazard rate. Write $\phi$ for the virtual value of $F$, $U^*$ for the principal's optimal payoff over all contracts $t \in \mathbb R^m_{\ge 0}$, $U_{sb} = \mathbb E_{w\sim F^{\otimes n}}[\max_i \phi(w_i)^+]$ for the second-best benchmark, and $U_{fb} = \mathbb E_{w\sim F^{\otimes n}}[(\max_i w_i)^+]$ for the first-best benchmark.
--
--   **Upper bound on the price of anarchy.** For every such instance,
--
--   $$
--   U_{fb} \;\le\; e^2\, U^*.
--   $$
--
--   This is the upper-bound half of the statement "the tight PoA is $e^2$" in Theorem 4.2: delegating the choice of agent to a strategic intermediary costs the principal at most a factor $e^2$ relative to the first-best welfare when contributions have a monotone hazard rate.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 4.2, p. 19 (PDF 20); proof in §C.4, pp. 42–45 (PDF 43–46)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner
theorem theorem_4_2_poa :
    ∀ {n m : ℕ} (I : Instance n m) (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      0 < n → Assumption23 μ → IsMHR μ → (∀ i, reward I i = r) → (∀ i, contribLaw I i = μ) →
      firstBest μ n ≤ Real.exp 2 * optimalPayoff I := by sorry
end ContractMechDesigner
