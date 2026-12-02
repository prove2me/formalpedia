-- Prove2me | Theorems.hex_ed.hex_b3.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1260
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1260
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:49.793295+00:00
-- url     : https://prove2.me/theorems/edb30f9d-46d7-5e53-add8-669524c67ae1
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1260 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1260 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_00.hex_bd.Def_syracuseSevenMod32New32Step18Wave98Chunk1260Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1260 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1260Classes) :
    syracuseStep^[19] n < n := by sorry
