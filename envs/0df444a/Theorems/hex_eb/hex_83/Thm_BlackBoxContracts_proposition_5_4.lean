-- Prove2me | Theorems.hex_eb.hex_83.Thm_BlackBoxContracts_proposition_5_4
-- name    : BlackBoxContracts.proposition_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:40.863308+00:00
-- url     : https://prove2.me/theorems/eb83c090-8ded-538b-99ba-2a4dce5803b7
-- title:
--   Proposition 5.4 (Supermodular Rewards, General Actions) (corrected: supermodular with j ∉ S') — best PNE utility 0, a CCE with utility 7/45
-- statement:
--   The instance of Table 5 (two agents, $A_1=\{1,2\}$, $A_2=\{3\}$, costs $0.75,8.5,0.25$) has a non-negative, normalized, monotone, supermodular reward and non-negative costs; every PNE under every contract gives the principal utility $\le0$; and under the contract $(0.925,1/18)$ the distribution with $\Pr[\{1,2,3\}]=0.8$, $\Pr[\emptyset]=0.2$ is a CCE with principal utility $7/45>0$.
--
--   Differences from the source:
--   - correction: supermodular: f(j | S) ≤ f(j | S') for S ⊆ S' and any j ∈ A (p. 12) → the same inequality for every j ∉ S' (IsSupermodular); reason: with j ∈ S' ∖ S the printed version forces f(j | S) ≤ 0, so a monotone f would be constant; Table 5 (p. 23), which the paper calls supermodular, violates it (f(2 | ∅) = 1 > f(2 | {1,2}) = 0); j ∉ S' is the standard definition the proofs use (p. 21: f(i | S ∖ {i}) ≤ f(i | S' ∖ {i}))
--   - reading: the gap between the best CCE and the best PNE is unbounded → every PNE under every contract has principal utility ≤ 0, while some CCE under some contract has positive principal utility; reason: this is what the proof shows; the ratio is then infinite, and no division by a zero best-PNE value is needed
--   - generalization: there exists an instance → the proof's instance (Table 5, costs 0.75, 8.5, 0.25), named explicitly, with all claimed properties; reason: a statement about the named instance implies the existence statement
--   - encoding: actions 1, 2, 3 and agents 1, 2; the contract written α⃗3 = (0.925, 1/18) → Fin 3 and Fin 2 (index k − 1); the contract (37/40, 1/18); reason: relabeling; 0.925 = 37/40
-- source:
--   arXiv:2511.19358v1, Proposition 5.4 (Supermodular Rewards, General Actions), p. 23

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses
import Definitions.hex_53.hex_fd.Def_BlackBoxContracts_Instances

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Proposition 5.4 (Supermodular Rewards, General Actions)** (arXiv:2511.19358v1, p. 23). There
exists an instance in which the gap between the principal's utilities under the best CCE and under
the best PNE is unbounded.

The instance of the proof (two agents, `A_1 = {1, 2}`, `A_2 = {3}`, reward of Table 5, costs
`0.75, 8.5, 0.25`): its reward is non-negative, normalized, monotone and supermodular and its costs
are non-negative; every PNE under every contract gives the principal utility at most `0`; and under
the contract `α = (0.925, 1/18)` the distribution putting probability `0.8` on `{1, 2, 3}` and `0.2`
on `∅` is a CCE with principal utility `7/45 > 0`. -/
theorem proposition_5_4 :
    IsNonneg table5Reward ∧ IsNormalized table5Reward ∧ IsMonotone table5Reward ∧
    IsSupermodular table5Reward ∧ (∀ j, 0 ≤ table5Cost j) ∧
    (∀ (α : Agents5 → ℝ) (S : Finset (Fin 3)), IsContract α → table5Model.IsPNE α S →
      table5Model.principalUtil α S ≤ 0) ∧
    IsContract (![37 / 40, 1 / 18] : Agents5 → ℝ) ∧
    ∃ D : PMF (Finset (Fin 3)), D Finset.univ = 4 / 5 ∧ D ∅ = 1 / 5 ∧
      table5Model.IsCCE ![37 / 40, 1 / 18] D ∧
      table5Model.principalUtilD ![37 / 40, 1 / 18] D = 7 / 45 := by sorry

end BlackBoxContracts
