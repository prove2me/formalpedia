-- Prove2me | Theorems.hex_ef.hex_27.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1407
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1407
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:55.885321+00:00
-- url     : https://prove2.me/theorems/ef270da6-c84c-5058-8a41-75e7a3aa39af
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1407 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1407 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_94.hex_61.Def_syracuseSevenMod32New32Step18Wave106Chunk1407Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1407 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1407Classes) :
    syracuseStep^[19] n < n := by sorry
