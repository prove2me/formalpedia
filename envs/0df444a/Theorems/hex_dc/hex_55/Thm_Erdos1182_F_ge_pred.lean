-- Prove2me | Theorems.hex_dc.hex_55.Thm_Erdos1182_F_ge_pred
-- name    : Erdos1182.F_ge_pred
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:56:54.440076+00:00
-- url     : https://prove2.me/theorems/dc55cad2-73bd-5a7b-a7e5-bbd579f6ac7c
-- title:
--   F n ≥ n - 1, from Chvátal's theorem
-- statement:
--   `F n ≥ n - 1`, from Chvátal's theorem.
--
--   _Role:_ part of the partial results on Erdős Problem 1182 (erdosproblems.com/1182) on Ramsey-good sparse graphs: R(K₃, G) ≥ 2n − 1, Chvátal's theorem that trees are good, and bounds on F(n). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem1182/Erdos1182/Basic.lean#L308-L314

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.F_ge_pred {n : ℕ} (hn : 2 ≤ n) : n - 1 ≤ F n := by sorry
