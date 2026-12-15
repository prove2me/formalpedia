-- Prove2me | Theorems.hex_e4.hex_56.Thm_AugmentedRank_indF_singleton
-- name    : AugmentedRank.indF_singleton
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:32.989428+00:00
-- url     : https://prove2.me/theorems/e4569cf8-baa5-51e1-93a6-e6d00c6532ee
-- title:
--   Exponent vector of a single variable
-- statement:
--   For a single index `i`, the exponent vector `indF {i}` is `Finsupp.single i 1`, i.e. the monomial `x_i`.
--
--   _Role:_ a basic lemma in the formalisation of Nasernejad and Toledo's augmented-rank criterion (arXiv:2612.01060). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/AugmentedRank/AugmentedRank/Ideal.lean#L27-L28

import Mathlib
import Definitions.hex_1a.hex_4a.Def_AR_Ideal

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]

theorem AugmentedRank.indF_singleton (i : Fin n) : indF {i} = Finsupp.single i 1 := by sorry
