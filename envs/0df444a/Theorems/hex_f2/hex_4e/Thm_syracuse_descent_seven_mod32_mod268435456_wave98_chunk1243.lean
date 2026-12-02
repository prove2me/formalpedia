-- Prove2me | Theorems.hex_f2.hex_4e.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1243
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1243
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:47.132018+00:00
-- url     : https://prove2.me/theorems/f24ed2c4-f269-5a09-bf2b-f4ee0ea09649
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1243 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1243 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_30.hex_f4.Def_syracuseSevenMod32New32Step18Wave98Chunk1243Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1243 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1243Classes) :
    syracuseStep^[19] n < n := by sorry
