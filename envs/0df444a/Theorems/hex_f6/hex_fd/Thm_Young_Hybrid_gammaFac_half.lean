-- Prove2me | Theorems.hex_f6.hex_fd.Thm_Young_Hybrid_gammaFac_half
-- name    : Young.Hybrid.gammaFac_half
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:41.707369+00:00
-- url     : https://prove2.me/theorems/f6fd6f9e-c02f-5e58-8374-235717730dd7
-- title:
--   Gamma_{1/2}(r) = 1
-- statement:
--   $\gamma _{1/2}(r) = 1$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `LFunEq`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/LFunEq.lean#L104-L111

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Complex DirichletCharacter
open Young
open Young.Hybrid
variable {N : ℕ} [NeZero N]

theorem Young.Hybrid.gammaFac_half (r : ℝ) : gammaFac (1 / 2) r = 1 := by sorry
