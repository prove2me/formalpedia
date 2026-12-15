-- Prove2me | Theorems.hex_fd.hex_0b.Thm_Erdos1182_not_isContained_compl_bip
-- name    : Erdos1182.not_isContained_compl_bip
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:56:50.848455+00:00
-- url     : https://prove2.me/theorems/fd0b1848-7a2b-5647-ac7e-fd854448b850
-- title:
--   A connected graph on n vertices does not embed in the complement of bip n N when N ≤ 2n - 2
-- statement:
--   A connected graph on `n` vertices does not embed in the complement of `bip n N` when `N ≤ 2n - 2`: the complement is two cliques of size at most `n - 1`.
--
--   _Role:_ part of the partial results on Erdős Problem 1182 (erdosproblems.com/1182) on Ramsey-good sparse graphs: R(K₃, G) ≥ 2n − 1, Chvátal's theorem that trees are good, and bounds on F(n). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem1182/Erdos1182/Basic.lean#L159-L209

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.not_isContained_compl_bip {n N : ℕ} (hN : N ≤ 2 * n - 2) (G : SimpleGraph (Fin n))
    (hG : G.Connected) : ¬ G.IsContained (bip n N)ᶜ := by sorry
