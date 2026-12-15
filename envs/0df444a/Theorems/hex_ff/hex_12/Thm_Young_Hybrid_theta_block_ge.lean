-- Prove2me | Theorems.hex_ff.hex_12.Thm_Young_Hybrid_theta_block_ge
-- name    : Young.Hybrid.theta_block_ge
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:05.506873+00:00
-- url     : https://prove2.me/theorems/ff12f27f-52bb-5e0d-8879-52b55133e286
-- title:
--   Chebyshev lower bound theta(8P) - theta(P) >= P
-- statement:
--   $\theta (8P) - \theta (P) \ge  P$ for $P \ge  2^20$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PrimeBlock`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/PrimeBlock.lean#L32-L72

import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Mathlib

open Finset Real
open Young
open Young.Hybrid

theorem Young.Hybrid.theta_block_ge {P : ℝ} (hP : 2 ^ 20 ≤ P) :
    P ≤ Chebyshev.theta (8 * P) - Chebyshev.theta P := by sorry
