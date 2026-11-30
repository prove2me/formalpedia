-- Prove2me | Theorems.hex_e3.hex_f1.Thm_N4Code_linPsi_eq_sum_diff
-- name    : N4Code.linPsi_eq_sum_diff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:07.127816+00:00
-- url     : https://prove2.me/theorems/e3f16b16-bca5-530f-abf9-2f160dce92a7
-- title:
--   N4 Code: lin Psi eq sum diff
-- statement:
--   Ψ_d telescopes to the pointwise differences α³(i+1) − α⁵(i).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5611-L5637
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5611-L5637

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linPsi_eq_sum_diff {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d) :
    linPsi C t d =
      ∑ i ∈ Finset.Icc 0 (d - 1), ((linAlpha3 C t (i + 1) : ℤ) - (linAlpha5 C t i : ℤ)) := by sorry
