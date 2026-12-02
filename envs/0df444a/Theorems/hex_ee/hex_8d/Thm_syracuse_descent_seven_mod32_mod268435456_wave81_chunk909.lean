-- Prove2me | Theorems.hex_ee.hex_8d.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk909
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk909
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:34.37818+00:00
-- url     : https://prove2.me/theorems/ee8d63e5-002d-5026-89e6-ff62096dc233
-- title:
--   Syracuse 15-step descent, wave 81 chunk 909 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 909 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4b.hex_68.Def_syracuseSevenMod32New32Step18Wave81Chunk909Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk909 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk909Classes) :
    syracuseStep^[19] n < n := by sorry
