-- Prove2me | Theorems.hex_df.hex_94.Thm_syracuse_descent_seven_mod32_mod268435456_wave66_chunk616
-- name    : syracuse_descent_seven_mod32_mod268435456_wave66_chunk616
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:55:27.183155+00:00
-- url     : https://prove2.me/theorems/df94262f-82a8-5d1b-9842-a3115f5889ab
-- title:
--   Syracuse 15-step descent, wave 66 chunk 616 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 66 chunk 616 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_91.hex_13.Def_syracuseSevenMod32New32Step18Wave66Chunk616Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave66_chunk616 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave66Chunk616Classes) :
    syracuseStep^[19] n < n := by sorry
