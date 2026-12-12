-- Prove2me | Theorems.hex_e8.hex_e5.Thm_P06B_ConnectedCNFExactBackdoorSeparation
-- name    : P06B_ConnectedCNFExactBackdoorSeparation
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-06T18:11:50.992549+00:00
-- url     : https://prove2.me/theorems/e8e5e437-5dbc-5ba0-989b-ae190e9dfdd4
-- title:
--   Connected SAT and UNSAT CNFs with exact 3t fixed and 2t adaptive raw-restriction costs
-- statement:
--   For every integer t ≥ 2, take t disjoint seven-variable blocks with width-four clauses (a_i ∨ b_i ∨ c_i ∨ d_i) and (¬a_i ∨ e_i ∨ f_i ∨ g_i), and add binary clauses enforcing a_i = a_{i+1}. The resulting CNF is satisfiable and has a connected variable-interaction graph. Adding two binary clauses enforcing a_0 ≠ a_{t−1} yields an unsatisfiable CNF; every block individually extends either choice of its center. In both versions, the smallest fixed set that turns every restriction into width at most two has exactly 3t variables, while the smallest depth of a Boolean query tree that succeeds on every assignment is exactly 2t. A restriction removes satisfied clauses and removes falsified queried literals; it does not perform unit propagation or stop merely because an empty clause appears. This is a result for the displayed construction, not an IPS lower bound or a general SAT-solving bound.
-- source:
--   Connected raw-restriction separation, based on the P06-B research result.

import Definitions.hex_0f.hex_be.Def_P06B_ConnectedCNF

theorem P06B_ConnectedCNFExactBackdoorSeparation (t : ℕ) (ht : 2 ≤ t) : P06BConnected.FullResult t (by omega) := by sorry
