-- Prove2me | Theorems.hex_e6.hex_73.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk540
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk540
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:43.52951+00:00
-- url     : https://prove2.me/theorems/e6730300-83e9-57ed-8134-73d099c74a09
-- title:
--   Syracuse 15-step descent, wave 62 chunk 540 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 540 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d7.hex_77.Def_syracuseSevenMod32New32Step18Wave62Chunk540Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk540 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk540Classes) :
    syracuseStep^[19] n < n := by sorry
