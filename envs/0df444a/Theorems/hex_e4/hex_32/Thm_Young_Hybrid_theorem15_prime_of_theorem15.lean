-- Prove2me | Theorems.hex_e4.hex_32.Thm_Young_Hybrid_theorem15_prime_of_theorem15
-- name    : Young.Hybrid.theorem15_prime_of_theorem15
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:07.769762+00:00
-- url     : https://prove2.me/theorems/e432d4ad-e56c-54e7-b0bb-5e4589b3e9be
-- title:
--   Theorem 1.5 in the uniform form
-- statement:
--   Young's Theorem 1.5, as stated in the paper, implies its reformulation Theorem15' for all characters.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Statement`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Statement.lean#L139-L145

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.theorem15_prime_of_theorem15 (h : Theorem15) : Theorem15' allΘ := by sorry
