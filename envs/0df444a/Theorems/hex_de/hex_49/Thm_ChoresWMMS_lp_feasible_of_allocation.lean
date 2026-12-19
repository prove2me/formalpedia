-- Prove2me | Theorems.hex_de.hex_49.Thm_ChoresWMMS_lp_feasible_of_allocation
-- name    : ChoresWMMS.lp_feasible_of_allocation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:20:21.849775+00:00
-- url     : https://prove2.me/theorems/de49a1c5-2bbf-5f38-b6a4-4d0f2dec755a
-- title:
--   An allocation with $v_i(A_i)\le T_i$ is a feasible 0/1 point of the App. A.2 LP
-- statement:
--   An integral allocation makes the assignment LP of Appendix A.2 feasible.
--
--   Let $I$ be a valid instance (positive weights, nonnegative costs) with agents $1,\dots,n$ and items $e_1,\dots,e_m$. Let $T_1,\dots,T_n$ be real thresholds, and let $A$ be an allocation with $v_i(A_i)\le T_i$ for every agent $i$. Then the $0/1$ matrix $x_{ij}=\mathbf 1[e_j\in A_i]$ satisfies
--   $$
--   x_{ij}\ge0,\qquad \sum_{i}x_{ij}=1,\qquad x_{ij}>0\Rightarrow v_i(e_j)\le T_i,\qquad \sum_{j}v_i(e_j)\,x_{ij}\le T_i .
--   $$
--
--   With $T_i=\alpha\,\mathrm{WMMS}_i$, or the PTAS thresholds $T_i\ge\alpha\,\mathrm{WMMS}_i$, this is the paper's remark: "Because there exists an integral $\alpha$-approximate WMMS allocation, this program has at least one feasible solution." The support condition holds because a single item costs no more than the whole bundle containing it, by nonnegativity of costs.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (p. 29): 'Because there exists an integral alpha-approximate WMMS allocation, this program has at least one feasible solution.'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem lp_feasible_of_allocation {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hI : I.Valid) (T : Fin n → ℝ)
    (A : Fin m → Fin n) (hA : ∀ i, I.cost i (bundle A i) ≤ T i) :
    ∃ x : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      (∀ i j, 0 < x i j → I.v i j ≤ T i) ∧ (∀ i, ∑ j, I.v i j * x i j ≤ T i) ∧
      (∀ i j, x i j = 1 ∨ x i j = 0) := by sorry

end ChoresWMMS
