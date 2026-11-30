-- Prove2me | Theorems.hex_c4.hex_3e.Thm_HypersmoothCounterexamples_Comparisons_binaryProductToResidual
-- name    : HypersmoothCounterexamples.Comparisons.binaryProductToResidual
-- status  : Proved
-- author  : @username
-- created : 2026-11-27T15:04:04.405148+00:00
-- url     : https://prove2.me/theorems/c43ef5ea-5664-524a-9d7b-c5b3608ba053
-- title:
--   Theorem 9.2 — The product of the binary shift and eventual equality reduces to the stronger residual part
-- statement:
--   The set $Y_s^*$ requires cofinal disagreements on some translate of each positive rational hyperplane for every nonzero integral displacement. The residual relation $R_s$ is the restriction of the binary shift to free arrays with this property for displacements parallel to the hyperplane.
--
--   For every $d\ge2$,
--
--   $$
--                        B_d\times E_1\ \le_B\
--                        B_{d+1}\restriction Y_{d+1}^*\
--                        \le_B R_{d+1}.
--   $$
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Theorem 9.2 (low:resproduct), TeX line 1376

import Definitions.hex_4c.hex_b3.Def_QuadrantResidual20261127
set_option autoImplicit false
open HypersmoothCounterexamples
open HypersmoothCounterexamples.Comparisons
open Filter

theorem HypersmoothCounterexamples.Comparisons.binaryProductToResidual
    (d : ℕ) (hd : 2 ≤ d) :
    BorelReducible (ProdRel (ShiftRel d Bool) E1) (StrongResidualRel (d + 1)) ∧
    BorelReducible (StrongResidualRel (d + 1)) (ResidualRel (d + 1)) := by sorry
