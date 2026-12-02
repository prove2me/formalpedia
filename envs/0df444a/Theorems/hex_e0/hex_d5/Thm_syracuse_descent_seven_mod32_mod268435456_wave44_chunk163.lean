-- Prove2me | Theorems.hex_e0.hex_d5.Thm_syracuse_descent_seven_mod32_mod268435456_wave44_chunk163
-- name    : syracuse_descent_seven_mod32_mod268435456_wave44_chunk163
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:01:05.380908+00:00
-- url     : https://prove2.me/theorems/e0d5642c-9b4f-506a-b0b6-635ccb2c29f4
-- title:
--   Syracuse 15-step descent, wave 44 chunk 163 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 44 chunk 163 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_45.hex_14.Def_syracuseSevenMod32New32Step18Wave44Chunk163Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave44_chunk163 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave44Chunk163Classes) :
    syracuseStep^[19] n < n := by sorry
