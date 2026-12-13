-- Prove2me | Theorems.hex_e8.hex_26.Thm_Erdos1056_factorials_congruent
-- name    : Erdos1056.factorials_congruent
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:57.529642+00:00
-- url     : https://prove2.me/theorems/e826fdb1-0d64-54e8-b031-b739cdb8e010
-- title:
--   Sixteen factorials congruent mod 34614961
-- statement:
--   Let $p = 34614961$ and $m_0 < \dots < m_{15}$ be
--   $$45566, 291444, 1119644, 3438999, 3614660, 4448849, 5767103, 11242336, 11684541, 12800791, 18784810, 19897411, 19969551, 23762668, 33505794, 34394461.$$
--   Then $m! \equiv 33919633 \pmod p$ for each of these 16 numbers $m$.
--
--   _Role:_ the 16 equal factorials found by the search for OEIS A060427 a(15); consecutive ones give the 15 intervals of Erdős Problem 1056.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset Nat

theorem Erdos1056.factorials_congruent : ∀ m ∈ ([45566, 291444, 1119644, 3438999, 3614660, 4448849, 5767103, 11242336, 11684541, 12800791, 18784810, 19897411, 19969551, 23762668, 33505794, 34394461] : List ℕ), m ! % 34614961 = 33919633 := by sorry
