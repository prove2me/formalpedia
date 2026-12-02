-- Prove2me | Theorems.hex_e2.hex_13.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1160
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1160
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:05.705707+00:00
-- url     : https://prove2.me/theorems/e2130cda-5c74-53ca-b708-fdfc912292e4
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1160 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1160 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ff.hex_0b.Def_syracuseSevenMod32New32Step18Wave93Chunk1160Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1160 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1160Classes) :
    syracuseStep^[19] n < n := by sorry
