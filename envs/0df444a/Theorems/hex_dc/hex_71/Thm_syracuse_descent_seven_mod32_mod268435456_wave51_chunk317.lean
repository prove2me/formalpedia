-- Prove2me | Theorems.hex_dc.hex_71.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk317
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk317
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:05.742487+00:00
-- url     : https://prove2.me/theorems/dc71f87d-d7d6-5635-8597-57c12e664c48
-- title:
--   Syracuse 15-step descent, wave 51 chunk 317 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 317 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2b.hex_b3.Def_syracuseSevenMod32New32Step18Wave51Chunk317Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk317 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk317Classes) :
    syracuseStep^[19] n < n := by sorry
