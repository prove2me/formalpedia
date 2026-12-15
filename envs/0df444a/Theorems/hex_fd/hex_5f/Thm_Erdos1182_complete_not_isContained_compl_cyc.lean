-- Prove2me | Theorems.hex_fd.hex_5f.Thm_Erdos1182_complete_not_isContained_compl_cyc
-- name    : Erdos1182.complete_not_isContained_compl_cyc
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:57:04.016088+00:00
-- url     : https://prove2.me/theorems/fd5f8677-3d2e-569f-8776-2b5ad9c5fdaa
-- title:
--   An odd cycle C_{2n-1} has no independent set of size n, so Kₙ does not embed in its complement
-- statement:
--   An odd cycle `C_{2n-1}` has no independent set of size `n`, so `Kₙ` does not embed in its complement.
--
--   _Role:_ part of the partial results on Erdős Problem 1182 (erdosproblems.com/1182) on Ramsey-good sparse graphs: R(K₃, G) ≥ 2n − 1, Chvátal's theorem that trees are good, and bounds on F(n). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem1182/Erdos1182/Basic.lean#L364-L399

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.complete_not_isContained_compl_cyc {n : ℕ} (hn : 2 ≤ n) :
    ¬ (⊤ : SimpleGraph (Fin n)).IsContained (cyc (2 * n - 1))ᶜ := by sorry
