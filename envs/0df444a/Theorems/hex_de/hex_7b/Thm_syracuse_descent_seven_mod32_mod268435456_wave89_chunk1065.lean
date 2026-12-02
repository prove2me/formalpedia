-- Prove2me | Theorems.hex_de.hex_7b.Thm_syracuse_descent_seven_mod32_mod268435456_wave89_chunk1065
-- name    : syracuse_descent_seven_mod32_mod268435456_wave89_chunk1065
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:05:05.16828+00:00
-- url     : https://prove2.me/theorems/de7b08d0-4765-5963-a1ce-2bd12ccf6fbe
-- title:
--   Syracuse 15-step descent, wave 89 chunk 1065 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 89 chunk 1065 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4b.hex_a5.Def_syracuseSevenMod32New32Step18Wave89Chunk1065Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave89_chunk1065 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave89Chunk1065Classes) :
    syracuseStep^[19] n < n := by sorry
