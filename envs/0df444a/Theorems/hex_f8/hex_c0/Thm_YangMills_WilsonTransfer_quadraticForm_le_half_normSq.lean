-- Prove2me | Theorems.hex_f8.hex_c0.Thm_YangMills_WilsonTransfer_quadraticForm_le_half_normSq
-- name    : YangMills.WilsonTransfer.quadraticForm_le_half_normSq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:21:57.184944+00:00
-- url     : https://prove2.me/theorems/f8c084e5-67b3-5b40-b4a3-1d3d31036a49
-- title:
--   Normalized contraction bound of the transfer quadratic form
-- statement:
--   For $q\le1$ and $x:\operatorname{Fin}2\to\mathbb R$, the explicit normalized quadratic form satisfies $$Q_q(x)\le\frac{x_0^2+x_1^2}{2}.$$ The proof also records the unused hypothesis $0\le q$ exactly as in the source statement.
-- source:
--   Direct development, results/yang-mills-spectral/FiniteTransfer.lean, declaration YangMills.WilsonTransfer.quadraticForm_le_half_normSq, lines 63-70; exact extracted statement/proof spans, scoped source audit, and Lean type-equality verification.

import Definitions.hex_23.hex_eb.Def_NormalizedFiniteTransfer_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.WilsonTransfer

theorem YangMills.WilsonTransfer.quadraticForm_le_half_normSq {q : ℝ} (_hq : 0 ≤ q) (hq1 : q ≤ 1)
    (x : Fin 2 → ℝ) : quadraticForm q x ≤ (x 0^2 + x 1^2) / 2 := by sorry
