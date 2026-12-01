-- Prove2me | Theorems.hex_fc.hex_5b.Thm_LeanPool_DrossFractionalTriangleDecomposition_dross_3_4_to_false_exact
-- name    : LeanPool.DrossFractionalTriangleDecomposition.dross_3_4_to_false_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:28:07.599601+00:00
-- url     : https://prove2.me/theorems/fc5b9c3a-b9f2-4759-a4eb-61b516138c12
-- title:
--   Dross Fractional Triangle Decomposition: dross 3 4 to false exact
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the dross 3 4 to false exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/ExactScalar.lean#L22-L54
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/ExactScalar.lean#L22-L54

module
public import Definitions.hex_d1.hex_2c.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutDensity
public import Mathlib.Tactic.Linarith
public import Definitions.hex_60.hex_f5.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactScalar
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset

theorem LeanPool.DrossFractionalTriangleDecomposition.dross_3_4_to_false_exact (n m k cc wΔ T_A T_B δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hcc : 0 < cc)
    (hccrel : 2 * wΔ = cc * (3 * n * (1 - δ) - 3))
    (hn : 20 ≤ n)
    (hTA1 : (1 - 2 * δ) * n ≤ T_A) (hTA2 : T_A ≤ n)
    (hTB1 : (1 - 2 * δ) * n ≤ T_B)
    (mbound : 2 * m ≤ (1 - δ + 2 * δ ^ 2) * n ^ 2 + 4 + n - 6 * δ * n)
    (ineq3 : cc * (T_A * (T_A - δ * n) / 2 - k) < T_A * wΔ - 1)
    (ineq4 : cc * (T_B * (T_B - δ * n) / 2 - (m - k)) < 1 - T_B * wΔ) :
    False := by sorry
