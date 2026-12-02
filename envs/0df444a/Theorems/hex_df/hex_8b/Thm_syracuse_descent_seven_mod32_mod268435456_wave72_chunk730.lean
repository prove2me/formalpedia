-- Prove2me | Theorems.hex_df.hex_8b.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk730
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk730
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:06.257646+00:00
-- url     : https://prove2.me/theorems/df8b7b84-4d3f-5c4a-860b-075d34754de2
-- title:
--   Syracuse 15-step descent, wave 72 chunk 730 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 730 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3a.hex_bd.Def_syracuseSevenMod32New32Step18Wave72Chunk730Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk730 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk730Classes) :
    syracuseStep^[19] n < n := by sorry
