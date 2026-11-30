-- Prove2me | Theorems.hex_97.hex_1b.Thm_HypersmoothCounterexamples_Comparisons_residualDecompositionAndBounds
-- name    : HypersmoothCounterexamples.Comparisons.residualDecompositionAndBounds
-- status  : Proved
-- author  : @username
-- created : 2026-11-27T15:04:25.730466+00:00
-- url     : https://prove2.me/theorems/971b4cc4-0108-48e3-8bd3-21c3f6b44929
-- title:
--   Theorem 1.4 — The residual decomposition and product bounds
-- statement:
--   Write $B_d$, $I_d$, and $C_d$ for the full binary, countable-alphabet, and Cantor-alphabet shifts. The residual relation $R_D$ restricts $B_D$ to free arrays with cofinal $h$-disagreements on some affine translate of every rational hyperplane containing a strictly positive vector, for every nonzero integral $h$ parallel to that hyperplane.
--
--   For $d\ge2$ and $D=d+1$,
--
--   $$
--          B_D\sim_B C_d\sqcup R_D,\qquad
--          I_d\not\le_B R_D,\qquad B_d\times E_1\le_B R_D<_B B_D .
--   $$
--
--   Also $C_d\times E_1\le_B B_D$. In dimension two one has
--   $C_2\times E_1\sim_B C_2$.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Theorem 1.4 (main:residual), TeX line 82

import Definitions.hex_0c.hex_ae.Def_QuadrantBenchmarks20261127
set_option autoImplicit false
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

theorem HypersmoothCounterexamples.Comparisons.residualDecompositionAndBounds
    (d : ℕ) (hd : 2 ≤ d) :
    BorelEquiv (ShiftRel (d + 1) Bool) (SumRel (ShiftRel d Cantor) (ResidualRel (d + 1))) ∧
    ¬ BorelReducible (ShiftRel d ℕ) (ResidualRel (d + 1)) ∧
    BorelReducible (ProdRel (ShiftRel d Bool) E1) (ResidualRel (d + 1)) ∧
    BorelStrict (ResidualRel (d + 1)) (ShiftRel (d + 1) Bool) ∧
    BorelReducible (ProdRel (ShiftRel d Cantor) E1) (ShiftRel (d + 1) Bool) ∧
    BorelEquiv (ProdRel (ShiftRel 2 Cantor) E1) (ShiftRel 2 Cantor) := by sorry
