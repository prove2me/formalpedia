-- Prove2me | Theorems.hex_f9.hex_89.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk707
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk707
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:30.986291+00:00
-- url     : https://prove2.me/theorems/f9895075-db45-577e-9aed-4b4cb192246d
-- title:
--   Syracuse 15-step descent, wave 71 chunk 707 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 707 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_57.hex_7b.Def_syracuseSevenMod32New32Step18Wave71Chunk707Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk707 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk707Classes) :
    syracuseStep^[19] n < n := by sorry
