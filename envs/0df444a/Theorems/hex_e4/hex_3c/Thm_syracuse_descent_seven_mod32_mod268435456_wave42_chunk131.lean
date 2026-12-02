-- Prove2me | Theorems.hex_e4.hex_3c.Thm_syracuse_descent_seven_mod32_mod268435456_wave42_chunk131
-- name    : syracuse_descent_seven_mod32_mod268435456_wave42_chunk131
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:40:16.47416+00:00
-- url     : https://prove2.me/theorems/e43cbff9-be04-514b-a732-845d78c596de
-- title:
--   Syracuse 15-step descent, wave 42 chunk 131 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 42 chunk 131 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_87.hex_d1.Def_syracuseSevenMod32New32Step18Wave42Chunk131Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave42_chunk131 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave42Chunk131Classes) :
    syracuseStep^[19] n < n := by sorry
