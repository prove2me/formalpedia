-- Prove2me | Theorems.hex_f1.hex_da.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1366
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1366
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:03.778436+00:00
-- url     : https://prove2.me/theorems/f1daa1b4-b603-566e-bb63-b509360458d3
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1366 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1366 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dc.hex_9a.Def_syracuseSevenMod32New32Step18Wave104Chunk1366Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1366 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1366Classes) :
    syracuseStep^[19] n < n := by sorry
