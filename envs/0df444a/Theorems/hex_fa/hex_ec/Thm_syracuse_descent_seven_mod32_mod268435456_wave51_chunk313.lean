-- Prove2me | Theorems.hex_fa.hex_ec.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk313
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk313
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:05.42871+00:00
-- url     : https://prove2.me/theorems/faec9fc5-6f14-5931-8690-a8425a3ee800
-- title:
--   Syracuse 15-step descent, wave 51 chunk 313 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 313 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_22.hex_53.Def_syracuseSevenMod32New32Step18Wave51Chunk313Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk313 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk313Classes) :
    syracuseStep^[19] n < n := by sorry
