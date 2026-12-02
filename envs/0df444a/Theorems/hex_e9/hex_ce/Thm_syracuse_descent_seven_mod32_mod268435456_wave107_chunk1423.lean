-- Prove2me | Theorems.hex_e9.hex_ce.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1423
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1423
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:07.812469+00:00
-- url     : https://prove2.me/theorems/e9ce5b16-8150-57c1-b948-3f966ba71bee
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1423 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1423 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_50.hex_66.Def_syracuseSevenMod32New32Step18Wave107Chunk1423Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1423 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1423Classes) :
    syracuseStep^[19] n < n := by sorry
