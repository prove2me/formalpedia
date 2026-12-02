-- Prove2me | Theorems.hex_df.hex_35.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk464
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk464
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:53.69739+00:00
-- url     : https://prove2.me/theorems/df35f307-2c7a-5242-9015-356cbac457f5
-- title:
--   Syracuse 15-step descent, wave 59 chunk 464 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 464 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5e.hex_d7.Def_syracuseSevenMod32New32Step18Wave59Chunk464Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk464 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk464Classes) :
    syracuseStep^[19] n < n := by sorry
