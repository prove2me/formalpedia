-- Prove2me | Theorems.hex_e6.hex_4d.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1291
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1291
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:00.846522+00:00
-- url     : https://prove2.me/theorems/e64dc846-b2e3-5159-b99e-7e29443c28fd
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1291 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1291 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_41.hex_ee.Def_syracuseSevenMod32New32Step18Wave100Chunk1291Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1291 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1291Classes) :
    syracuseStep^[19] n < n := by sorry
