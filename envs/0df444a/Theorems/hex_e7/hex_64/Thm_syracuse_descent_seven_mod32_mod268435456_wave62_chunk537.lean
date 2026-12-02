-- Prove2me | Theorems.hex_e7.hex_64.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk537
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk537
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:42.210502+00:00
-- url     : https://prove2.me/theorems/e764beb3-f95b-55d0-8a8d-e8736a5df30e
-- title:
--   Syracuse 15-step descent, wave 62 chunk 537 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 537 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fa.hex_bb.Def_syracuseSevenMod32New32Step18Wave62Chunk537Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk537 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk537Classes) :
    syracuseStep^[19] n < n := by sorry
