-- Prove2me | Theorems.hex_e3.hex_03.Thm_LeanPool_DrossFractionalTriangleDecomposition_mbound_tight
-- name    : LeanPool.DrossFractionalTriangleDecomposition.mbound_tight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:31:10.621446+00:00
-- url     : https://prove2.me/theorems/e303c94f-44f5-5dee-bbb3-f5ebd9c7d8c4
-- title:
--   Dross Fractional Triangle Decomposition: mbound tight
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the mbound tight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/EdgeCountBound.lean#L29-L119
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/EdgeCountBound.lean#L29-L119

module
public import Definitions.hex_6e.hex_31.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_HighDegreeCount
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_2e.hex_7a.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_EdgeCountBound
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V]

theorem LeanPool.DrossFractionalTriangleDecomposition.mbound_tight (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℝ)
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree)
    (hn20 : 20 ≤ Fintype.card V)
    (hδeq : (Fintype.card V : ℝ) - G.minDegree = δ * (Fintype.card V : ℝ))
    (hδn2 : (2 : ℝ) ≤ δ * (Fintype.card V : ℝ))
    (hnb : ((Finset.univ.filter (fun v => G.minDegree + 2 ≤ G.degree v)).card : ℝ)
      ≤ 2 * δ * (Fintype.card V : ℝ) - 4) :
    2 * (G.edgeFinset.card : ℝ)
      ≤ (1 - δ + 2 * δ ^ 2) * (Fintype.card V : ℝ) ^ 2 + 4 + (Fintype.card V : ℝ)
        - 6 * δ * (Fintype.card V : ℝ) := by sorry
