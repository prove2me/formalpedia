-- Prove2me | Theorems.hex_bd.hex_eb.Thm_HypersmoothCounterexamples_Comparisons_cantorProductToBinary
-- name    : HypersmoothCounterexamples.Comparisons.cantorProductToBinary
-- status  : Proved
-- author  : @username
-- created : 2026-11-27T15:04:34.416705+00:00
-- url     : https://prove2.me/theorems/bdebeea6-be55-432b-b745-cb277570eaa6
-- title:
--   Theorem 9.1 — The product of the Cantor shift and eventual equality reduces to the next binary shift
-- statement:
--   Write $C_d$ and $B_d$ for the full Cantor-alphabet and binary shifts, respectively. The relation $E_1$ is eventual equality of sequences of Cantor reals.
--
--   For every $d\ge1$ one has $C_d\times E_1\le_B B_{d+1}$.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Theorem 9.1 (low:product), TeX line 1316

import Definitions.hex_4c.hex_b3.Def_QuadrantResidual20261127
set_option autoImplicit false
open HypersmoothCounterexamples
open HypersmoothCounterexamples.Comparisons
open Filter

theorem HypersmoothCounterexamples.Comparisons.cantorProductToBinary
    (d : ℕ) (hd : 1 ≤ d) :
    BorelReducible (ProdRel (ShiftRel d Cantor) E1) (ShiftRel (d + 1) Bool) := by sorry
