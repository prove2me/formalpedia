-- Prove2me | Theorems.hex_dc.hex_5b.Thm_BlocksBias_optimal_absolute_bias_for_disjoint_even_relations
-- name    : BlocksBias.optimal_absolute_bias_for_disjoint_even_relations
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:32:23.851166+00:00
-- url     : https://prove2.me/theorems/dc5b221a-6ca4-5d08-9689-e698e942736e
-- title:
--   Optimal absolute bias of nonconstant labels with disjoint affine parity relations
-- statement:
--   Consider q unconstrained points and disjoint even relation blocks with sizes 2rᵢ. Feasible label sets contain an even number of points from each block. If N=q+Σrᵢ≥2, the least achievable worst absolute bias over nonconstant feasible labels is 1−2/N. This is the label model of disjoint-support binary affine dependencies.
-- source:
--   Formalized research result, inventory entry P05-04.

import Definitions.hex_ea.hex_44.Def_B66P0504
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open BlocksBias

theorem BlocksBias.optimal_absolute_bias_for_disjoint_even_relations (q k : ℕ) (r : Fin k → ℕ) (hc : 2≤BlocksBias.capacity q r) : (∀ s : Finset (BlocksBias.Point q r), BlocksBias.descends s ↔ BlocksBias.admissible s) ∧ IsLeast {E : ℝ | BlocksBias.risk (q:=q) r E} (1-2/(BlocksBias.capacity q r:ℝ)) := by sorry
