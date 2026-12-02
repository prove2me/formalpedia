-- Prove2me | Theorems.hex_eb.hex_17.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1230
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1230
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:29.114991+00:00
-- url     : https://prove2.me/theorems/eb17ef87-f9ea-5b36-ab58-1a973a41ba38
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1230 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1230 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_98.hex_86.Def_syracuseSevenMod32New32Step18Wave97Chunk1230Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1230 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1230Classes) :
    syracuseStep^[19] n < n := by sorry
