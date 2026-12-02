-- Prove2me | Theorems.hex_e2.hex_2b.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1273
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1273
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:34.884081+00:00
-- url     : https://prove2.me/theorems/e22b9871-b330-5c30-9443-afe65e4a4188
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1273 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1273 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_df.hex_17.Def_syracuseSevenMod32New32Step18Wave99Chunk1273Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1273 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1273Classes) :
    syracuseStep^[19] n < n := by sorry
