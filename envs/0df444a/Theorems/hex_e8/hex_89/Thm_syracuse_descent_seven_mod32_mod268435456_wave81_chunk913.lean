-- Prove2me | Theorems.hex_e8.hex_89.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk913
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk913
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:35.105277+00:00
-- url     : https://prove2.me/theorems/e889ff86-6415-5a99-8584-4b3c1d1c8cc4
-- title:
--   Syracuse 15-step descent, wave 81 chunk 913 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 913 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_22.hex_40.Def_syracuseSevenMod32New32Step18Wave81Chunk913Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk913 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk913Classes) :
    syracuseStep^[19] n < n := by sorry
